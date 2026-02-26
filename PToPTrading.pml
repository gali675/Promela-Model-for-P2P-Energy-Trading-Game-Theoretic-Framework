#define MAXITER 20
#define ETA     5
#define EPS     2

/* ===================== Prices ===================== */
int P_pool_0 = 100;
int P_pool_1 = 100;
int P_inter  = 120;

/* ===================== Decisions ===================== */
int S_offer[4];
int B_bid[4];

/* ===================== Synchronization ===================== */
int ready_p[4];
int ready_c[4];

/* ===================== Convergence flags ===================== */
bool converged_pool_0 = false;
bool converged_pool_1 = false;
bool converged_inter  = false;
/* ===================== Net energy ===================== */
int E_net_0 = 0;
int E_net_1 = 0;

/* ===================== Limits ===================== */
int Gmax[4] = {8,8,8,8};
int Cmax[4] = {10,10,10,10};

#define IDX(mg,id) ((mg)*2 + (id))

/* ===================== Utilities ===================== */
inline myabs(x,r) {
    if
    :: x >= 0 -> r = x
    :: else   -> r = -x
    fi
}

/* ===================== PROSUMER ===================== */
proctype Prosumer(byte mg; byte id) {
    int idx = IDX(mg,id);
    int P,S,bestS,u,bestU;

    do
    :: true ->
        if
        :: mg==0 -> P = P_pool_0
        :: else  -> P = P_pool_1
        fi;

        bestU = -9999;
        bestS = 0;
        S = 0;

        do
        :: S <= Gmax[idx] ->
            u = P*S - S*S;
            if
            :: u > bestU -> bestU = u; bestS = S
            :: else -> skip
            fi;
            S++
        :: else -> break
        od;

        S_offer[idx] = bestS;
        ready_p[idx] = 1;

        /* wait until pool consumes decision */
        do
        :: ready_p[idx] == 0 -> break
        od
    od
}

/* ===================== CONSUMER ===================== */
proctype Consumer(byte mg; byte id) {
    int idx = IDX(mg,id);
    int P,B,bestB,u,bestU;

    do
    :: true ->
        if
        :: mg==0 -> P = P_pool_0
        :: else  -> P = P_pool_1
        fi;

        bestU = -9999;
        bestB = 0;
        B = 0;

        do
        :: B <= Cmax[idx] ->
            u = 15*B - B*B - P*B;
            if
            :: u > bestU -> bestU = u; bestB = B
            :: else -> skip
            fi;
            B++
        :: else -> break
        od;

        B_bid[idx] = bestB;
        ready_c[idx] = 1;

        /* wait until pool consumes decision */
        do
        :: ready_c[idx] == 0 -> break
        od
    od
}

/* ===================== POOL ===================== */
proctype Pool(byte mg) {
    int k,s,b,diff,absd;

    k = 0;
    do
    :: k < MAXITER ->
        if
        :: mg==0 ->
            ready_p[0]=0; ready_p[1]=0;
            ready_c[0]=0; ready_c[1]=0
        :: else ->
            ready_p[2]=0; ready_p[3]=0;
            ready_c[2]=0; ready_c[3]=0
        fi;

        /* wait for all agents */
        do
        :: (mg==0 && ready_p[0]+ready_p[1]==2 &&
                    ready_c[0]+ready_c[1]==2) -> break
        :: (mg==1 && ready_p[2]+ready_p[3]==2 &&
                    ready_c[2]+ready_c[3]==2) -> break
        od;

        if
        :: mg==0 ->
            s = S_offer[0]+S_offer[1];
            b = B_bid[0]+B_bid[1]
        :: else ->
            s = S_offer[2]+S_offer[3];
            b = B_bid[2]+B_bid[3]
        fi;

        diff = b - s;
        myabs(diff,absd);

        if
        :: absd <= EPS -> break
        :: else ->
            if
            :: mg==0 -> P_pool_0 = P_pool_0 + ETA*diff
            :: else  -> P_pool_1 = P_pool_1 + ETA*diff
            fi;
            k++
        fi
    :: else -> break
    od;

    if
    :: mg==0 -> converged_pool_0 = true; E_net_0 = 0
    :: else  -> converged_pool_1 = true; E_net_1 = 0
    fi
}

/* ===================== INTER AUCTION ===================== */
proctype InterAuctioneer() {
    int k,diff,absd;

    k = 0;
    do
    :: k < MAXITER ->
        /* wait until both pools converge */
        do
        :: converged_pool_0 && converged_pool_1 -> break
        od;

        diff = E_net_1 - E_net_0;
        myabs(diff,absd);

        if
        :: absd <= EPS -> break
        :: else ->
            P_inter = P_inter + ETA*diff;
            k++
        fi
    :: else -> break
    od;

    converged_inter = true
}

/* ===================== INIT ===================== */
init {
    run Prosumer(0,0); run Prosumer(0,1);
    run Prosumer(1,0); run Prosumer(1,1);

    run Consumer(0,0); run Consumer(0,1);
    run Consumer(1,0); run Consumer(1,1);

    run Pool(0);
    run Pool(1);

    run InterAuctioneer();
}

/* ===================== LTL1 ===================== */
ltl convergence_is_monotonic {
    [] (
        (converged_pool_0==1 -> X(converged_pool_0==1)) &&
        (converged_pool_1==1 -> X(converged_pool_1==1)) &&
        (converged_inter ==1 -> X(converged_inter ==1))
    )
}
/* ===================== LTL2 ===================== */
ltl consumers_prosumers_within_capacity {
[](S_offer[0] <= Gmax[0] && S_offer[1] <= Gmax[1]
&& S_offer[2] <= Gmax[2] && S_offer[3] <= Gmax[3]
&& B_bid[0] <= Cmax[0] && B_bid[1] <= Cmax[1]
&& B_bid[2] <= Cmax[2] && B_bid[3] <= Cmax[3]
)
}
/* ===================== LTL3 ===================== */
ltl pools_eventually_converge {
<> (converged_pool_0 && converged_pool_1)}

/* ===================== LTL4 ===================== */
ltl full_system_converges {
<>(converged_pool_0 && converged_pool_1 &&
converged_inter)
}
