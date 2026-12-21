/* Wave 25A: exhaustive two-block search at d=3 N=28 and d=4 N=37.
 * Count-vector lattice; q enumerated, F found by backtracking.
 * Compile: gcc -O3 -o /tmp/wave25a_tbk twoblock_d3_d4.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int binom2(int n, int k) {
    if (k < 0 || k > n) return 0;
    return ((k & n) == k) ? 1 : 0;
}
static int binom3(int n, int k) {
    if (k < 0 || k > n) return 0;
    static const int C[3][3] = {{1,0,0},{1,1,0},{1,2,1}};
    int r = 1;
    while (n || k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        r = (r * C[ni][ki]) % 3;
        n /= 3; k /= 3;
    }
    return r;
}

#define MAXD 4
#define MAXL 40
#define MAXF 32

typedef struct {
    int u, v;
} Typ;

static Typ types[MAXF];
static int ntypes;
static int feat2[MAXL][MAXL][MAXF];
static int feat3[MAXL][MAXL][MAXF];

static void build_types(int d) {
    ntypes = 0;
    for (int s = 1; s <= d; s++)
        for (int u = 0; u <= s; u++) {
            int v = s - u;
            types[ntypes].u = u;
            types[ntypes].v = v;
            ntypes++;
        }
}

static void build_feat(int a, int b) {
    for (int wA = 0; wA <= a; wA++)
        for (int wB = 0; wB <= b; wB++)
            for (int t = 0; t < ntypes; t++) {
                feat2[wA][wB][t] = binom2(wA, types[t].u) & binom2(wB, types[t].v);
                feat3[wA][wB][t] = (binom3(wA, types[t].u) * binom3(wB, types[t].v)) % 3;
            }
}

static int eval2(int wA, int wB, const int *c) {
    int v = 0;
    for (int t = 0; t < ntypes; t++) if (c[t] && feat2[wA][wB][t]) v ^= 1;
    return v;
}
static int eval3(int wA, int wB, const int *c) {
    int v = 0;
    for (int t = 0; t < ntypes; t++) v += c[t] * feat3[wA][wB][t];
    return v % 3;
}

/* Backtrack F coefficients so that F is nonzero on every listed zero of q. */
static int zA[MAXL*MAXL], zB[MAXL*MAXL], nz;
static int fcoeff[MAXF];
static int nF;
static long long nodes;

static int f_ok_partial_impossible(void) {
    /* no pruning beyond checking completed zeros after each assignment: done in search */
    return 0;
}

static int searchF(int idx) {
    nodes++;
    if (idx == nF) {
        for (int k = 0; k < nz; k++)
            if (eval3(zA[k], zB[k], fcoeff) == 0) return 0;
        return 1;
    }
    for (int v = 0; v < 3; v++) {
        fcoeff[idx] = v;
        /* prune: any zero whose remaining features are all zero already, and current eval 0 */
        int bad = 0;
        for (int k = 0; k < nz; k++) {
            int determined = 1;
            for (int t = idx + 1; t < nF; t++)
                if (feat3[zA[k]][zB[k]][t]) { determined = 0; break; }
            if (determined && eval3(zA[k], zB[k], fcoeff) == 0) { bad = 1; break; }
        }
        if (!bad && searchF(idx + 1)) return 1;
    }
    fcoeff[idx] = 0;
    return 0;
}

static int qcoeff[MAXF];

static int try_profile(int a, int b, int d, int *found_mq, int *found_mf_unused) {
    (void)d; (void)found_mf_unused;
    build_feat(a, b);
    int nq = 1 << ntypes;
    int hits = 0;
    clock_t t0 = clock();
    for (int mq = 0; mq < nq; mq++) {
        for (int t = 0; t < ntypes; t++) qcoeff[t] = (mq >> t) & 1;
        nz = 0;
        for (int wA = 0; wA <= a; wA++)
            for (int wB = 0; wB <= b; wB++) {
                if (!wA && !wB) continue;
                if (eval2(wA, wB, qcoeff) == 0) {
                    zA[nz] = wA; zB[nz] = wB; nz++;
                }
            }
        nF = ntypes;
        nodes = 0;
        memset(fcoeff, 0, sizeof fcoeff);
        if (nz == 0) {
            /* q never vanishes: would be a degree-d binary weak-OR. Record. */
            printf("Q_ONLY a=%d b=%d mq=%d\n", a, b, mq);
            hits++;
            *found_mq = mq;
            return 1;
        }
        if (searchF(0)) {
            printf("HIT a=%d b=%d mq=%d F=", a, b, mq);
            for (int t = 0; t < ntypes; t++) printf("%d", fcoeff[t]);
            printf(" q=");
            for (int t = 0; t < ntypes; t++) printf("%d", qcoeff[t]);
            printf(" nodes=%lld\n", nodes);
            hits++;
            *found_mq = mq;
            return 1;
        }
        if (mq && (mq & 1023) == 0) {
            double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
            if (sec > 150.0) {
                printf("TIMEOUT profile (%d,%d) mq=%d/%d\n", a, b, mq, nq);
                return -1;
            }
        }
    }
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("UNSAT profile (%d,%d) q=%d types=%d time=%.2fs\n", a, b, nq, ntypes, sec);
    return hits;
}

int main(int argc, char **argv) {
    int d = argc > 1 ? atoi(argv[1]) : 3;
    int N = argc > 2 ? atoi(argv[2]) : 28;
    int a0 = argc > 3 ? atoi(argv[3]) : 1;
    int a1 = argc > 4 ? atoi(argv[4]) : N / 2;
    build_types(d);
    printf("SEARCH d=%d N=%d types=%d a=%d..%d\n", d, N, ntypes, a0, a1);
    int captures = 0, unsat = 0, timeouts = 0;
    for (int a = a0; a <= a1; a++) {
        int b = N - a;
        int mq = -1, dummy = 0;
        int r = try_profile(a, b, d, &mq, &dummy);
        if (r > 0) captures++;
        else if (r < 0) timeouts++;
        else unsat++;
        fflush(stdout);
    }
    printf("SUMMARY d=%d N=%d captures=%d unsat=%d timeouts=%d\n",
           d, N, captures, unsat, timeouts);
    return captures ? 0 : 0;
}
