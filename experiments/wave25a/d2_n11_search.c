/* Wave 25A: degree-2 searches at N=11,12.
 * Families: two-block quadratics, Paley/QR graphs, local search.
 * Compile: gcc -O3 -o /tmp/wave25a_d2 d2_n11_search.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static int binom2(int n, int k) {
    if (k < 0 || k > n) return 0;
    /* Lucas mod 2 */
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

/* Two-block quadratic types: L_A, L_B, P_A, P_B, X (cross). */
static int twoblock_q(int wA, int wB, const int *c) {
    int v = 0;
    v ^= c[0] & binom2(wA, 1);
    v ^= c[1] & binom2(wB, 1);
    v ^= c[2] & binom2(wA, 2);
    v ^= c[3] & binom2(wB, 2);
    v ^= c[4] & (binom2(wA, 1) & binom2(wB, 1));
    return v;
}

static int twoblock_f(int wA, int wB, const int *c) {
    int v = 0;
    v += c[0] * binom3(wA, 1);
    v += c[1] * binom3(wB, 1);
    v += c[2] * binom3(wA, 2);
    v += c[3] * binom3(wB, 2);
    v += c[4] * (binom3(wA, 1) * binom3(wB, 1));
    return v % 3;
}

static int twoblock_ok(int a, int b, const int *cq, const int *cf) {
    for (int wA = 0; wA <= a; wA++)
        for (int wB = 0; wB <= b; wB++) {
            if (wA == 0 && wB == 0) continue;
            if (twoblock_q(wA, wB, cq) == 0 && twoblock_f(wA, wB, cf) == 0)
                return 0;
        }
    return 1;
}

static void search_twoblock(int N) {
    int hits = 0;
    int cq[5], cf[5];
    for (int a = 1; a < N; a++) {
        int b = N - a;
        if (a > b) break; /* unordered, plus we'll also try a==b */
        for (int mq = 0; mq < 32; mq++) {
            for (int i = 0; i < 5; i++) cq[i] = (mq >> i) & 1;
            for (int mf = 0; mf < 243; mf++) { /* 3^5 */
                int t = mf;
                for (int i = 0; i < 5; i++) { cf[i] = t % 3; t /= 3; }
                if (twoblock_ok(a, b, cq, cf)) {
                    hits++;
                    if (hits <= 12) {
                        printf("HIT twoblock N=%d blocks=(%d,%d) q=", N, a, b);
                        for (int i = 0; i < 5; i++) printf("%d", cq[i]);
                        printf(" F=");
                        for (int i = 0; i < 5; i++) printf("%d", cf[i]);
                        printf("\n");
                    }
                }
            }
        }
        printf("twoblock N=%d (%d,%d) cumulative_hits=%d\n", N, a, b, hits);
    }
    /* equal blocks if N even already covered when a==b via a>b break? N=12 a=6,b=6: a>b is false, a<N true, so covered. */
    printf("TWOBLOCK_N%d_HITS %d\n", N, hits);
}

/* Three-block quadratic: more types. Blocks a,b,c.
 * Types: LA,LB,LC, PA,PB,PC, XAB, XAC, XBC.  9 types.
 * 2^9 * 3^9 = 512 * 19683 ~ 10M, times lattice ~ 6^3=216 for N=11 ~ 2e9, maybe 10-20s.
 */
static int three_q(int wA, int wB, int wC, const int *c) {
    int v = 0;
    v ^= c[0] & binom2(wA,1);
    v ^= c[1] & binom2(wB,1);
    v ^= c[2] & binom2(wC,1);
    v ^= c[3] & binom2(wA,2);
    v ^= c[4] & binom2(wB,2);
    v ^= c[5] & binom2(wC,2);
    v ^= c[6] & (binom2(wA,1) & binom2(wB,1));
    v ^= c[7] & (binom2(wA,1) & binom2(wC,1));
    v ^= c[8] & (binom2(wB,1) & binom2(wC,1));
    return v;
}
static int three_f(int wA, int wB, int wC, const int *c) {
    int v = 0;
    v += c[0] * binom3(wA,1);
    v += c[1] * binom3(wB,1);
    v += c[2] * binom3(wC,1);
    v += c[3] * binom3(wA,2);
    v += c[4] * binom3(wB,2);
    v += c[5] * binom3(wC,2);
    v += c[6] * binom3(wA,1) * binom3(wB,1);
    v += c[7] * binom3(wA,1) * binom3(wC,1);
    v += c[8] * binom3(wB,1) * binom3(wC,1);
    return v % 3;
}

static int three_ok(int a, int b, int c, const int *cq, const int *cf) {
    for (int wA = 0; wA <= a; wA++)
    for (int wB = 0; wB <= b; wB++)
    for (int wC = 0; wC <= c; wC++) {
        if (!wA && !wB && !wC) continue;
        if (three_q(wA,wB,wC,cq)==0 && three_f(wA,wB,wC,cf)==0) return 0;
    }
    return 1;
}

static void search_threeblock_sample(int N, int time_ms_budget) {
    /* Exhaust q (512) and for each q walk F with early abort. Cap by clock. */
    clock_t t0 = clock();
    int hits = 0, profiles = 0, checked = 0;
    int cq[9], cf[9];
    for (int a = 1; a <= N-2; a++)
    for (int b = a; b <= N-a-1; b++) {
        int c = N - a - b;
        if (c < b) continue;
        profiles++;
        for (int mq = 0; mq < 512; mq++) {
            for (int i = 0; i < 9; i++) cq[i] = (mq >> i) & 1;
            /* collect zero lattice of q */
            int zA[512], zB[512], zC[512], nz = 0;
            for (int wA=0;wA<=a;wA++)
            for (int wB=0;wB<=b;wB++)
            for (int wC=0;wC<=c;wC++) {
                if (!wA && !wB && !wC) continue;
                if (three_q(wA,wB,wC,cq)==0) {
                    zA[nz]=wA; zB[nz]=wB; zC[nz]=wC; nz++;
                }
            }
            if (nz == 0) continue; /* q never zero: linear-or-better, still need F? weak-OR holds for any F, but deg q may be 0/1. Record only if we also pick F; actually if q never vanishes on nonempty, it is already a weak-OR pair with F=0, but F=0 is degree 0. Degree of the pair is max(deg q, deg F). If q never zero, deg pair = deg q. Linear q cannot do N=11 (N<=4d+1=9). So skip nz==0? Wait if q never zero, every nonempty has q!=0, weak-OR holds. Degree is deg q. For N=11, need deg q >= 2 and actually d=2 record hunt: if such q exists of degree 2, it would work even with F=0. Check later. */
            for (int mf = 0; mf < 19683; mf++) {
                int t = mf;
                for (int i = 0; i < 9; i++) { cf[i] = t % 3; t /= 3; }
                int ok = 1;
                for (int k = 0; k < nz; k++) {
                    if (three_f(zA[k], zB[k], zC[k], cf) == 0) { ok = 0; break; }
                }
                checked++;
                if (ok) {
                    hits++;
                    if (hits <= 8) {
                        printf("HIT threeblock N=%d (%d,%d,%d) mq=%d mf=%d\n",
                               N, a, b, c, mq, mf);
                    }
                    goto next_q;
                }
                if ((clock() - t0) * 1000 / CLOCKS_PER_SEC > time_ms_budget) {
                    printf("THREEBLOCK_TIMEOUT N=%d hits=%d checked=%d profiles=%d\n",
                           N, hits, checked, profiles);
                    return;
                }
            }
            next_q: ;
        }
        printf("threeblock profile (%d,%d,%d) hits=%d\n", a, b, c, hits);
    }
    printf("THREEBLOCK_N%d_HITS %d checked=%d\n", N, hits, checked);
}

/* Evaluate a general quadratic pair on the cube. */
static int common_zeros_quad(int N, const uint8_t *qlin, const uint8_t *qpair,
                             const uint8_t *flin, const uint8_t *fpair,
                             uint32_t *first) {
    uint32_t lim = 1u << N;
    int zeros = 0;
    int np = N * (N - 1) / 2;
    (void)np;
    for (uint32_t m = 1; m < lim; m++) {
        int q = 0, f = 0;
        for (int i = 0; i < N; i++) if ((m >> i) & 1u) {
            q ^= qlin[i];
            f += flin[i];
        }
        int idx = 0;
        for (int i = 0; i < N; i++) for (int j = i+1; j < N; j++, idx++) {
            if (((m >> i) & 1u) && ((m >> j) & 1u)) {
                q ^= qpair[idx];
                f += fpair[idx];
            }
        }
        q &= 1;
        f %= 3;
        if (q == 0 && f == 0) {
            if (zeros == 0 && first) *first = m;
            zeros++;
        }
    }
    return zeros;
}

static void local_search(int N, int restarts, int steps) {
    int np = N * (N - 1) / 2;
    uint8_t qlin[32], qpair[512], flin[32], fpair[512];
    uint8_t bqlin[32], bqpair[512], bflin[32], bfpair[512];
    int best = 1 << 30;
    uint32_t wit = 0;
    unsigned rng = 2463534242u;
    for (int r = 0; r < restarts; r++) {
        for (int i = 0; i < N; i++) {
            rng = rng * 1664525u + 1013904223u; qlin[i] = rng & 1;
            rng = rng * 1664525u + 1013904223u; flin[i] = rng % 3;
        }
        for (int i = 0; i < np; i++) {
            rng = rng * 1664525u + 1013904223u; qpair[i] = rng & 1;
            rng = rng * 1664525u + 1013904223u; fpair[i] = rng % 3;
        }
        int cur = common_zeros_quad(N, qlin, qpair, flin, fpair, &wit);
        for (int s = 0; s < steps; s++) {
            rng = rng * 1664525u + 1013904223u;
            int kind = rng % 4;
            int idx;
            uint8_t old;
            if (kind == 0) {
                idx = rng % N; old = qlin[idx]; qlin[idx] ^= 1;
            } else if (kind == 1) {
                idx = rng % np; old = qpair[idx]; qpair[idx] ^= 1;
            } else if (kind == 2) {
                idx = rng % N; old = flin[idx]; flin[idx] = (flin[idx] + 1 + (rng>>3)%2) % 3;
            } else {
                idx = rng % np; old = fpair[idx]; fpair[idx] = (fpair[idx] + 1 + (rng>>3)%2) % 3;
            }
            int nxt = common_zeros_quad(N, qlin, qpair, flin, fpair, &wit);
            if (nxt <= cur || ((rng >> 8) & 255) < 8) {
                cur = nxt;
            } else {
                if (kind == 0) qlin[idx] = old;
                else if (kind == 1) qpair[idx] = old;
                else if (kind == 2) flin[idx] = old;
                else fpair[idx] = old;
            }
            if (cur < best) {
                best = cur;
                memcpy(bqlin, qlin, N); memcpy(bqpair, qpair, np);
                memcpy(bflin, flin, N); memcpy(bfpair, fpair, np);
                printf("local N=%d restart=%d step=%d zeros=%d\n", N, r, s, best);
                if (best == 0) {
                    printf("LOCAL_CAPTURE N=%d\n", N);
                    printf("qlin:"); for (int i=0;i<N;i++) printf("%d", bqlin[i]); printf("\n");
                    printf("qpair:"); for (int i=0;i<np;i++) printf("%d", bqpair[i]); printf("\n");
                    printf("flin:"); for (int i=0;i<N;i++) printf("%d", bflin[i]); printf("\n");
                    printf("fpair:"); for (int i=0;i<np;i++) printf("%d", bfpair[i]); printf("\n");
                    return;
                }
            }
            if (cur == 0) break;
        }
    }
    printf("LOCAL_BEST N=%d zeros=%d restarts=%d\n", N, best, restarts);
}

/* Seeded from TB N=10 plus one extra bit with all quadratic connections tried sparsely. */
static void extend_tb(int Nextra_from) {
    /* N = 11: bits 0..9 use TB, bit 10 extra. Search connections of extra bit. */
    int N = Nextra_from + 1;
    int np = N * (N - 1) / 2;
    uint8_t qlin[32]={0}, qpair[512]={0}, flin[32]={0}, fpair[512]={0};
    /* TB: q = wt + pairs mod 2, F = wt + 2*pairs mod 3, pairs palindrome on first 10 if Nextra_from==10 */
    int base = Nextra_from;
    for (int i = 0; i < base; i++) { qlin[i] = 1; flin[i] = 1; }
    int idx = 0;
    int pair_of[32];
    for (int i = 0; i < 32; i++) pair_of[i] = -1;
    if (base % 2 == 0) {
        for (int i = 0; i < base/2; i++) {
            pair_of[i] = base - 1 - i;
            pair_of[base-1-i] = i;
        }
    }
    idx = 0;
    for (int i = 0; i < N; i++) for (int j = i+1; j < N; j++, idx++) {
        if (i < base && j < base && pair_of[i] == j) {
            qpair[idx] = 1; /* 5 mod 2 = 1 */
            fpair[idx] = 2; /* 5 mod 3 = 2 */
        }
    }
    /* Try extra linear and extra edges from new bit to all old bits: 2 * 3 * 2^10 * 3^10 ~ huge.
       Restrict: extra linear choices, extra edges uniform or to a prefix. */
    int hits = 0;
    uint32_t first = 0;
    int z0 = common_zeros_quad(N, qlin, qpair, flin, fpair, &first);
    printf("TB-extend seed N=%d zeros=%d first=%u\n", N, z0, first);

    /* extra bit linear q in {0,1}, F in {0,1,2}; extra edges: each old bit, q bit, F trit —  (2*3)^10 too big.
       Use: connect extra to a subset of palindrome pairs, same coeff. */
    for (int qL = 0; qL < 2; qL++)
    for (int fL = 0; fL < 3; fL++)
    for (int qE = 0; qE < 2; qE++)
    for (int fE = 0; fE < 3; fE++)
    for (int mode = 0; mode < 4; mode++) {
        uint8_t Ql[32], Qp[512], Fl[32], Fp[512];
        memcpy(Ql,qlin,N); memcpy(Qp,qpair,np); memcpy(Fl,flin,N); memcpy(Fp,fpair,np);
        Ql[N-1] = qL; Fl[N-1] = fL;
        idx = 0;
        for (int i = 0; i < N; i++) for (int j = i+1; j < N; j++, idx++) {
            if (j == N-1) {
                int use = 0;
                if (mode == 0) use = 1; /* all */
                if (mode == 1) use = (i < base/2); /* left half */
                if (mode == 2) use = (i % 2 == 0);
                if (mode == 3) use = (pair_of[i] >= 0 && i < pair_of[i]);
                if (use) { Qp[idx] = qE; Fp[idx] = fE; }
            }
        }
        int z = common_zeros_quad(N, Ql, Qp, Fl, Fp, &first);
        if (z == 0) {
            hits++;
            printf("HIT TB-extend N=%d qL=%d fL=%d qE=%d fE=%d mode=%d\n",
                   N, qL, fL, qE, fE, mode);
        }
    }
    printf("TB_EXTEND_HITS N=%d hits=%d\n", N, hits);
}

int main(int argc, char **argv) {
    const char *mode = argc > 1 ? argv[1] : "all";
    if (!strcmp(mode, "twoblock") || !strcmp(mode, "all")) {
        search_twoblock(11);
        search_twoblock(12);
    }
    if (!strcmp(mode, "threeblock") || !strcmp(mode, "all")) {
        search_threeblock_sample(11, 90000);
    }
    if (!strcmp(mode, "local") || !strcmp(mode, "all")) {
        local_search(11, 40, 400);
        local_search(12, 20, 300);
    }
    if (!strcmp(mode, "extend") || !strcmp(mode, "all")) {
        extend_tb(10);
    }
    return 0;
}
