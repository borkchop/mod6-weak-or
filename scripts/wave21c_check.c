/* Standalone full-cube checker for symmetric mod-6 weak-OR witnesses. */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static int eval_sym(const int *c, int d, int w, int p) {
    long long s = 0;
    for (int k = 1; k <= d; k++) {
        if (k <= w) s += (long long)c[k] * binom_ll(w, k);
    }
    s %= p;
    if (s < 0) s += p;
    return (int)s;
}

static int crt6(int a2, int a3) {
    for (int t = 0; t < 6; t++)
        if ((t % 2) == (a2 % 2) && (t % 3) == (a3 % 3)) return t;
    return -1;
}

static int parse_coeffs(const char *s, int *c, int d) {
    if ((int)strlen(s) != d) return 0;
    c[0] = 0;
    for (int i = 0; i < d; i++) {
        if (s[i] < '0' || s[i] > '9') return 0;
        c[i + 1] = s[i] - '0';
    }
    return 1;
}

/* usage: wave21c_check N d2 c2 d3 c3
 * c2/c3 are digit strings of length d, coefficients of e_1..e_d.
 * Exit 0 iff F(0)=0 mod 6 and F(x) != 0 for every nonzero x in {0,1}^N,
 * for N<=27 by full cube enumeration; for larger N by all weights, which
 * is equivalent because the witness is symmetric.
 */
int main(int argc, char **argv) {
    if (argc != 6) {
        fprintf(stderr, "usage: %s N d2 c2 d3 c3\n", argv[0]);
        return 2;
    }
    int N = atoi(argv[1]);
    int d2 = atoi(argv[2]);
    int d3 = atoi(argv[4]);
    int c2[16] = {0}, c3[16] = {0};
    if (!parse_coeffs(argv[3], c2, d2) || !parse_coeffs(argv[5], c3, d3)) {
        fprintf(stderr, "bad coefficients\n");
        return 2;
    }
    if (crt6(eval_sym(c2, d2, 0, 2), eval_sym(c3, d3, 0, 3)) != 0) {
        printf("FAIL origin\n");
        return 1;
    }
    if (N <= 27) {
        uint64_t total = 1ULL << N;
        uint64_t zeros = 0;
        for (uint64_t x = 0; x < total; x++) {
            int w = __builtin_popcountll(x);
            int f = crt6(eval_sym(c2, d2, w, 2), eval_sym(c3, d3, w, 3));
            if (f == 0) {
                zeros++;
                if (x != 0) {
                    printf("FAIL x=%llu w=%d\n", (unsigned long long)x, w);
                    return 1;
                }
            }
        }
        if (zeros != 1) {
            printf("FAIL zeros=%llu\n", (unsigned long long)zeros);
            return 1;
        }
        printf("FULLCUBE_OK N=%d points=%llu\n", N, (unsigned long long)total);
        return 0;
    }
    for (int w = 1; w <= N; w++) {
        int f = crt6(eval_sym(c2, d2, w, 2), eval_sym(c3, d3, w, 3));
        if (f == 0) {
            printf("FAIL weight=%d\n", w);
            return 1;
        }
    }
    printf("SYMMETRIC_WEIGHTS_OK N=%d\n", N);
    return 0;
}
