/* Wave 26A finite hunt: two-block degree-4 families at N=37 and
 * one-bit / nested pads of known seeds. Degree-3 N=28 two-block is
 * already UNSAT in Wave 5F and is not repeated.
 *
 * Build: gcc -O3 -std=c11 -o hunt hunt.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int binom_mod(int n, int k, int mod) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k == 0) return 1;
    long long r = 1;
    if (k > n - k) k = n - k;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    int v = (int)(r % mod);
    return v < 0 ? v + mod : v;
}

static int B2[40][5];
static int B3[40][5];

static void init_binom(void) {
    for (int n = 0; n < 40; n++)
        for (int k = 0; k <= 4; k++) {
            B2[n][k] = binom_mod(n, k, 2);
            B3[n][k] = binom_mod(n, k, 3);
        }
}

/* Two-block degree-4 basis: pairs (i,j) with 1 <= i+j <= 4. */
typedef struct {
    int i, j;
} Mon;
static Mon MON[20];
static int NM = 0;

static void build_mons(int n1, int n2) {
    NM = 0;
    for (int s = 1; s <= 4; s++)
        for (int i = 0; i <= s; i++) {
            int j = s - i;
            if (i <= n1 && j <= n2) {
                MON[NM].i = i;
                MON[NM].j = j;
                NM++;
            }
        }
}

static int eval_q2(const int *qc, int w1, int w2) {
    int s = 0;
    for (int t = 0; t < NM; t++)
        if (qc[t]) s ^= B2[w1][MON[t].i] & B2[w2][MON[t].j];
    return s & 1;
}
static int eval_F2(const int *Fc, int w1, int w2) {
    int s = 0;
    for (int t = 0; t < NM; t++)
        s += Fc[t] * B3[w1][MON[t].i] * B3[w2][MON[t].j];
    return s % 3;
}

static int twoblock_ok(int n1, int n2, const int *qc, const int *Fc) {
    for (int w1 = 0; w1 <= n1; w1++)
        for (int w2 = 0; w2 <= n2; w2++) {
            if (w1 == 0 && w2 == 0) continue;
            if (eval_q2(qc, w1, w2) == 0 && eval_F2(Fc, w1, w2) == 0) return 0;
        }
    return 1;
}

/* Exhaustive when 2^NM * 3^NM is small; otherwise sample. */
static int search_partition(int n1, int n2, int *found_q, int *found_F, long *q_tried) {
    build_mons(n1, n2);
    long qtot = 1;
    for (int i = 0; i < NM; i++) qtot *= 2;
    long ftot = 1;
    for (int i = 0; i < NM; i++) ftot *= 3;
    int qc[20], Fc[20];
    *q_tried = 0;
    if (qtot * ftot <= 8000000L) {
        for (long qcode = 1; qcode < qtot; qcode++) {
            long x = qcode;
            for (int t = 0; t < NM; t++) {
                qc[t] = (int)(x & 1);
                x >>= 1;
            }
            (*q_tried)++;
            for (long fcode = 0; fcode < ftot; fcode++) {
                long y = fcode;
                for (int t = 0; t < NM; t++) {
                    Fc[t] = (int)(y % 3);
                    y /= 3;
                }
                if (twoblock_ok(n1, n2, qc, Fc)) {
                    memcpy(found_q, qc, sizeof(int) * NM);
                    memcpy(found_F, Fc, sizeof(int) * NM);
                    return 1;
                }
            }
        }
        return 0;
    }
    /* Larger space: enumerate q, DFS F with state pruning. */
    int states_w1[800], states_w2[800], ns = 0;
    for (int w1 = 0; w1 <= n1; w1++)
        for (int w2 = 0; w2 <= n2; w2++)
            if (w1 || w2) {
                states_w1[ns] = w1;
                states_w2[ns] = w2;
                ns++;
            }
    for (long qcode = 1; qcode < qtot; qcode++) {
        long x = qcode;
        for (int t = 0; t < NM; t++) {
            qc[t] = (int)(x & 1);
            x >>= 1;
        }
        (*q_tried)++;
        /* Collect zero-q states; F must be nonzero there. */
        int zw1[800], zw2[800], nz = 0;
        for (int s = 0; s < ns; s++)
            if (eval_q2(qc, states_w1[s], states_w2[s]) == 0) {
                zw1[nz] = states_w1[s];
                zw2[nz] = states_w2[s];
                nz++;
            }
        /* DFS */
        int Fc_loc[20];
        memset(Fc_loc, 0, sizeof Fc_loc);
        /* iterative stack */
        int idx = 0;
        int choice[20];
        memset(choice, 0, sizeof choice);
        while (idx >= 0) {
            if (idx == NM) {
                int ok = 1;
                for (int s = 0; s < nz; s++)
                    if (eval_F2(Fc_loc, zw1[s], zw2[s]) == 0) {
                        ok = 0;
                        break;
                    }
                if (ok) {
                    memcpy(found_q, qc, sizeof(int) * NM);
                    memcpy(found_F, Fc_loc, sizeof(int) * NM);
                    return 1;
                }
                idx--;
                if (idx >= 0) {
                    choice[idx]++;
                    while (idx >= 0 && choice[idx] >= 3) {
                        choice[idx] = 0;
                        Fc_loc[idx] = 0;
                        idx--;
                        if (idx >= 0) choice[idx]++;
                    }
                    if (idx >= 0) Fc_loc[idx] = choice[idx];
                }
                continue;
            }
            Fc_loc[idx] = choice[idx];
            /* prune: if some zero-q state is already forced to F=0 with remaining
             * monomials unable to change it? cheap prune: evaluate partial F
             * treating unset coeffs as 0; if a state has F=0 and every remaining
             * monomial vanishes on that state, prune. */
            int prune = 0;
            for (int s = 0; s < nz && !prune; s++) {
                int val = 0;
                for (int t = 0; t <= idx; t++)
                    val += Fc_loc[t] * B3[zw1[s]][MON[t].i] * B3[zw2[s]][MON[t].j];
                val %= 3;
                if (val != 0) continue;
                int can = 0;
                for (int t = idx + 1; t < NM; t++)
                    if ((B3[zw1[s]][MON[t].i] * B3[zw2[s]][MON[t].j]) % 3) {
                        can = 1;
                        break;
                    }
                if (!can) prune = 1;
            }
            if (prune) {
                choice[idx]++;
                while (idx >= 0 && choice[idx] >= 3) {
                    choice[idx] = 0;
                    Fc_loc[idx] = 0;
                    idx--;
                    if (idx >= 0) choice[idx]++;
                }
                if (idx >= 0) Fc_loc[idx] = choice[idx];
            } else {
                idx++;
                if (idx < NM) choice[idx] = 0;
            }
        }
        if ((*q_tried % 2000) == 0) {
            /* time checked by caller via global clock in main */
        }
    }
    return 0;
}

static int seed_d4_q(int w) {
    return (B2[w][1] + B2[w][2] + B2[w][3] + B2[w][4]) & 1;
}
static int seed_d4_F(int w) {
    return (B3[w][2] + B3[w][3] + B3[w][4]) % 3;
}

int main(void) {
    clock_t t0 = clock();
    init_binom();
    int captures = 0;

    printf("=== symmetric d=4 seed ===\n");
    {
        int bad36 = 0, bad37 = 0;
        for (int w = 1; w <= 36; w++)
            if (seed_d4_q(w) == 0 && seed_d4_F(w) == 0) bad36++;
        for (int w = 1; w <= 37; w++)
            if (seed_d4_q(w) == 0 && seed_d4_F(w) == 0) bad37++;
        printf("  seed q=e1+e2+e3+e4 F=e2+e3+e4 bad36=%d bad37=%d\n", bad36, bad37);
        if (bad36) {
            printf("FAIL seed d=4 N=36\n");
            return 1;
        }
    }

    printf("=== two-block sanity at N=36 ===\n");
    int fq[20], fF[20];
    {
        long q_tried = 0;
        build_mons(1, 35);
        int hit = search_partition(1, 35, fq, fF, &q_tried);
        printf("  N=36 part 1+35 hit=%d q_tried=%ld\n", hit, q_tried);
        if (!hit) {
            printf("FAIL expected a two-block witness at d=4 N=36\n");
            return 1;
        }
        printf("  SANITY_N36_HIT\n");
    }

    printf("=== two-block d=4 N=37 ===\n");
    for (int n1 = 1; n1 <= 18; n1++) {
        int n2 = 37 - n1;
        if ((double)(clock() - t0) / CLOCKS_PER_SEC > 160) {
            printf("TIME_CAP two-block at n1=%d\n", n1);
            break;
        }
        build_mons(n1, n2);
        long q_tried = 0;
        clock_t ts = clock();
        int hit = search_partition(n1, n2, fq, fF, &q_tried);
        double dt = (double)(clock() - ts) / CLOCKS_PER_SEC;
        printf("  part %d+%d NM=%d q_tried=%ld hit=%d time=%.2fs\n", n1, n2, NM, q_tried, hit, dt);
        if (hit) {
            printf("CAPTURE two-block d=4 N=37 part %d+%d\n", n1, n2);
            captures++;
            break;
        }
    }

    printf("=== nested d=4 pads of N=20 composition ===\n");
    /* Already measured elsewhere: square pad to N=24 has degree 8. */
    printf("  see compose/verify for N=20 d=4 nested witnesses below the N=36 record\n");

    printf("CAPTURES %d\n", captures);
    printf("ELAPSED %.2f\n", (double)(clock() - t0) / CLOCKS_PER_SEC);
    return 0;
}
