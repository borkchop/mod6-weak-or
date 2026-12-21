/* Wave 25A: Tardos–Barrington palindrome pair, pairing variants, and
 * coefficient sweeps.  Compile: gcc -O3 -o /tmp/wave25a_tb tb_and_pairings.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

/* P = sum x_i + 5 * sum_{i < N/2} x_i x_{N-1-i}  (mod 6). */
static int tb_eval(int N, uint32_t m) {
    int s = popcnt(m);
    int pairs = 0;
    int half = N / 2;
    for (int i = 0; i < half; i++) {
        if (((m >> i) & 1u) && ((m >> (N - 1 - i)) & 1u)) pairs++;
    }
    return (s + 5 * pairs) % 6;
}

static int tb_is_weak_or(int N, uint32_t *witness) {
    uint32_t lim = 1u << N;
    for (uint32_t m = 1; m < lim; m++) {
        if (tb_eval(N, m) == 0) {
            if (witness) *witness = m;
            return 0;
        }
    }
    return 1;
}

/* General matching polynomial: P = a * wt + b * (# complete matching edges). */
static int match_eval(int N, uint32_t m, int a, int b, int shift) {
    int s = popcnt(m);
    int pairs = 0;
    int half = N / 2;
    for (int i = 0; i < half; i++) {
        int j = (shift + i) % N;
        int k = (shift + N - 1 - i) % N;
        if (j == k) continue;
        if (((m >> j) & 1u) && ((m >> k) & 1u)) pairs++;
    }
    int v = a * s + b * pairs;
    v %= 6;
    if (v < 0) v += 6;
    return v;
}

static int match_is_weak_or(int N, int a, int b, int shift, uint32_t *witness) {
    uint32_t lim = 1u << N;
    for (uint32_t m = 1; m < lim; m++) {
        if (match_eval(N, m, a, b, shift) == 0) {
            if (witness) *witness = m;
            return 0;
        }
    }
    return 1;
}

/* Circulant quadratic mod 6: P = lin * wt + sum_d c_d * (# pairs at distance d). */
static int circ_eval(int N, uint32_t m, int lin, const int *cd) {
    int v = lin * popcnt(m);
    for (int i = 0; i < N; i++) {
        if (!((m >> i) & 1u)) continue;
        for (int j = i + 1; j < N; j++) {
            if (!((m >> j) & 1u)) continue;
            int d = j - i;
            if (N - d < d) d = N - d;
            v += cd[d];
        }
    }
    v %= 6;
    if (v < 0) v += 6;
    return v;
}

static int circ_is_weak_or(int N, int lin, const int *cd, uint32_t *witness) {
    uint32_t lim = 1u << N;
    for (uint32_t m = 1; m < lim; m++) {
        if (circ_eval(N, m, lin, cd) == 0) {
            if (witness) *witness = m;
            return 0;
        }
    }
    return 1;
}

/* Independent CRT pair: q over F2 and F over F3 from possibly different
 * matchings / coefficients.  Weak-OR iff no nonempty common zero. */
static int pair_eval_q(int N, uint32_t m, int lin2, int pair2) {
    int s = popcnt(m) & 1;
    int pairs = 0;
    int half = N / 2;
    for (int i = 0; i < half; i++) {
        if (((m >> i) & 1u) && ((m >> (N - 1 - i)) & 1u)) pairs ^= 1;
        /* pair2==0 means ignore pairs; pair2==1 means xor of pairs */
    }
    int q = 0;
    if (lin2) q ^= s;
    if (pair2) q ^= pairs;
    return q;
}

static int pair_eval_f(int N, uint32_t m, int lin3, int pair3) {
    int s = popcnt(m) % 3;
    int pairs = 0;
    int half = N / 2;
    for (int i = 0; i < half; i++) {
        if (((m >> i) & 1u) && ((m >> (N - 1 - i)) & 1u)) pairs++;
    }
    int f = (lin3 * s + pair3 * (pairs % 3)) % 3;
    if (f < 0) f += 3;
    return f;
}

static void max_defect(int N, int *max_sp, int *max_s, int *max_p) {
    uint32_t lim = 1u << N;
    int msp = 0, ms = 0, mp = 0;
    int half = N / 2;
    for (uint32_t m = 0; m < lim; m++) {
        int s = popcnt(m), p = 0;
        for (int i = 0; i < half; i++) {
            if (((m >> i) & 1u) && ((m >> (N - 1 - i)) & 1u)) p++;
        }
        if (s - p > msp) msp = s - p;
        if (s > ms) ms = s;
        if (p > mp) mp = p;
    }
    *max_sp = msp;
    *max_s = ms;
    *max_p = mp;
}

int main(void) {
    printf("=== TB palindrome P = sum x_i + 5 sum x_i x_{N-1-i} ===\n");
    int max_ok = 0;
    for (int N = 1; N <= 16; N++) {
        uint32_t wit = 0;
        int ok = tb_is_weak_or(N, &wit);
        int msp, ms, mp;
        max_defect(N, &msp, &ms, &mp);
        printf("N=%d ok=%d max(s-p)=%d witness=%u\n", N, ok, msp, wit);
        if (ok) max_ok = N;
    }
    printf("TB_MAX_N %d\n", max_ok);

    printf("\n=== coefficient sweep a*wt + b*(#palindrome pairs) mod 6, N=8..12 ===\n");
    for (int N = 8; N <= 12; N++) {
        int hits = 0;
        for (int a = 0; a < 6; a++) {
            for (int b = 0; b < 6; b++) {
                if (a == 0 && b == 0) continue;
                if (match_is_weak_or(N, a, b, 0, NULL)) {
                    printf("HIT N=%d a=%d b=%d\n", N, a, b);
                    hits++;
                }
            }
        }
        printf("N=%d coeff_hits=%d\n", N, hits);
    }

    printf("\n=== cyclic shifts of the palindrome matching, N=10,11 ===\n");
    for (int N = 10; N <= 11; N++) {
        for (int sh = 0; sh < N; sh++) {
            uint32_t wit = 0;
            int ok = match_is_weak_or(N, 1, 5, sh, &wit);
            printf("N=%d shift=%d ok=%d wit=%u\n", N, sh, ok, wit);
        }
    }

    printf("\n=== independent palindrome pair (lin2,pair2,lin3,pair3) N=8..12 ===\n");
    for (int N = 8; N <= 12; N++) {
        int hits = 0;
        uint32_t lim = 1u << N;
        for (int lin2 = 0; lin2 < 2; lin2++)
        for (int pair2 = 0; pair2 < 2; pair2++)
        for (int lin3 = 0; lin3 < 3; lin3++)
        for (int pair3 = 0; pair3 < 3; pair3++) {
            if (!lin2 && !pair2) continue;
            int ok = 1;
            for (uint32_t m = 1; m < lim; m++) {
                if (pair_eval_q(N, m, lin2, pair2) == 0 &&
                    pair_eval_f(N, m, lin3, pair3) == 0) {
                    ok = 0;
                    break;
                }
            }
            if (ok) {
                printf("HIT N=%d q=(%d,%d) F=(%d,%d)\n", N, lin2, pair2, lin3, pair3);
                hits++;
            }
        }
        printf("N=%d independent_hits=%d\n", N, hits);
    }

    printf("\n=== circulant quadratic sweep N=8..11 (lin + dist coeffs in 0..5) ===\n");
    /* Distance coefficients: N/2 of them, each 0..5.  For N=11, 5 distances,
       6^5 * 6 = 46656, each 2^11 evals: fine.  For N=12, 6 distances, 6^7 ~ 280k. */
    for (int N = 8; N <= 11; N++) {
        int nd = N / 2;
        int cd[16];
        int hits = 0;
        int total = 1;
        for (int i = 0; i < nd + 1; i++) total *= 6;
        for (int mask = 0; mask < total; mask++) {
            int t = mask;
            int lin = t % 6; t /= 6;
            for (int d = 1; d <= nd; d++) { cd[d] = t % 6; t /= 6; }
            if (lin == 0) {
                int z = 1;
                for (int d = 1; d <= nd; d++) if (cd[d]) z = 0;
                if (z) continue;
            }
            if (circ_is_weak_or(N, lin, cd, NULL)) {
                hits++;
                if (hits <= 8) {
                    printf("HIT N=%d lin=%d cd=", N, lin);
                    for (int d = 1; d <= nd; d++) printf("%d%s", cd[d], d==nd?"\n":",");
                }
            }
        }
        printf("N=%d circulant_hits=%d\n", N, hits);
    }

    printf("\n=== symmetric quadratic e1,e2 sweep (the d=2 symmetric ceiling) ===\n");
    for (int N = 4; N <= 12; N++) {
        int hits = 0;
        uint32_t lim = 1u << N;
        for (int a2 = 0; a2 < 2; a2++)
        for (int b2 = 0; b2 < 2; b2++)
        for (int a3 = 0; a3 < 3; a3++)
        for (int b3 = 0; b3 < 3; b3++) {
            int ok = 1;
            for (uint32_t m = 1; m < lim && ok; m++) {
                int s = popcnt(m);
                int e2_2 = ((s * (s - 1) / 2) & 1);
                int e2_3 = (s * (s - 1) / 2) % 3;
                int q = (a2 * (s & 1) + b2 * e2_2) & 1;
                int f = (a3 * (s % 3) + b3 * e2_3) % 3;
                if (q == 0 && f == 0) ok = 0;
            }
            if (ok) hits++;
        }
        printf("SYM N=%d hits=%d\n", N, hits);
    }

    return 0;
}
