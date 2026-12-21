/*
 * lambda_search.c -- exact search for mixed seeds with large
 *        lambda = (W+1) / ((d2+1)(d3+1)).
 *
 * For every F_3 function g3 of binomial degree <= D3 with g3(0)=0 (one per
 * scalar class {g3, 2 g3}) and every d2 <= D2MAX (<= 63) we compute EXACTLY the
 * largest W for which some F_2 function g2 of degree <= d2 with g2(0)=0 satisfies
 *        g2(s) = 1   for every s in [1,W] with g3(s) = 0.
 * Over F_2 "nonzero" means "equal to 1", so this is a linear system in the
 * binomial coefficients of g2; it is solved incrementally in s (bit-packed
 * Gaussian elimination, rows = (binom(s,1..d2) mod 2 | rhs 1)) and W+1 is the
 * first s at which the system becomes inconsistent.  Hence W(d2, g3) is exact and
 *        W(d2,d3) = max_{deg g3 <= d3} W(d2, g3)
 * is the exact optimum over ALL symmetric pairs with these degree bounds.
 *
 * usage: lambda_search D2MAX D3MAX [SMAX]
 * prints: per (d2,d3): best W, lambda, and the g3 coefficient vector (c_1..c_D3).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define SMAXDEF 20000

int main(int argc, char **argv) {
    int D2 = atoi(argv[1]), D3 = atoi(argv[2]);
    int SMAX = argc > 3 ? atoi(argv[3]) : SMAXDEF;
    if (D2 > 63) D2 = 63;
    /* binomials mod 2 and mod 3 for s < SMAX, i <= 63 */
    uint64_t *row2 = malloc(sizeof(uint64_t) * SMAX);       /* bit i-1 = binom(s,i) mod 2 */
    uint8_t (*b3)[64] = malloc(sizeof(uint8_t[64]) * SMAX);
    {
        uint8_t prev2[64] = {0}, cur2[64], prev3[64] = {0}, cur3[64];
        for (int s = 0; s < SMAX; s++) {
            cur2[0] = 1; cur3[0] = 1;
            for (int i = 1; i < 64; i++) {
                cur2[i] = s ? (prev2[i - 1] + prev2[i]) % 2 : 0;
                cur3[i] = s ? (prev3[i - 1] + prev3[i]) % 3 : 0;
            }
            uint64_t r = 0;
            for (int i = 1; i <= 63; i++) if (cur2[i]) r |= 1ULL << (i - 1);
            row2[s] = r;
            memcpy(b3[s], cur3, 64);
            memcpy(prev2, cur2, 64); memcpy(prev3, cur3, 64);
        }
    }
    long total = 1; for (int i = 0; i < D3; i++) total *= 3;
    static int bestW[64][32]; static long bestcode[64][32];
    memset(bestW, -1, sizeof bestW);
    int c[32];
    uint8_t *zero = malloc(SMAX);
    for (long code = 0; code < total; code++) {
        long t = code; int deg = 0, lead = 0;
        for (int i = 1; i <= D3; i++) { c[i] = t % 3; t /= 3; if (c[i]) { deg = i; lead = c[i]; } }
        if (lead == 2) continue;                      /* scalar class representative */
        for (int s = 0; s < SMAX; s++) {
            int v = 0;
            for (int i = 1; i <= deg; i++) v += c[i] * b3[s][i];
            zero[s] = (v % 3) == 0;
        }
        for (int d2 = 0; d2 <= D2; d2++) {
            uint64_t mask = d2 == 64 ? ~0ULL : ((1ULL << d2) - 1);
            uint64_t basis[64]; uint8_t rhs[64]; uint64_t have = 0;
            int W = SMAX - 1;
            for (int s = 1; s < SMAX; s++) {
                if (!zero[s]) continue;
                uint64_t r = row2[s] & mask; uint8_t b = 1;
                while (r) {
                    int h = 63 - __builtin_clzll(r);
                    if (have >> h & 1) { r ^= basis[h]; b ^= rhs[h]; }
                    else { basis[h] = r; rhs[h] = b; have |= 1ULL << h; break; }
                }
                if (!r && b) { W = s - 1; break; }      /* 0 = 1 : inconsistent */
            }
            if (W > bestW[d2][deg]) { bestW[d2][deg] = W; bestcode[d2][deg] = code; }
        }
    }
    for (int d2 = 0; d2 <= D2; d2++) {
        int bw = -1; long bc = 0; int bd = 0;
        for (int d3 = 0; d3 <= D3; d3++) {
            if (bestW[d2][d3] > bw) { bw = bestW[d2][d3]; bc = bestcode[d2][d3]; bd = d3; }
            /* prefix maximum over deg g3 <= d3 */
            printf("L\t%d\t%d\t%d\t%.6f\t", d2, d3, bw, (bw + 1.0) / ((d2 + 1.0) * (bd + 1.0)));
            long t = bc;
            printf("[");
            for (int i = 1; i <= D3; i++) { printf("%ld%s", t % 3, i < D3 ? "," : ""); t /= 3; }
            printf("]\t%d\n", bd);
        }
    }
    return 0;
}
