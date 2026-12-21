/* zeta_check: exact common-zero search for a weak-OR candidate (q over F_2, F over F_3).
 *
 * usage: zeta_check N K < input
 * input : nq, then nq bitmasks (q monomials, coefficient 1);
 *         nf, then nf pairs "mask coeff" (F monomials, coeff in {1,2}).
 * Computes q(x) and F(x) for every x in {0,1}^N by subset-sum (zeta) transforms,
 * then prints "COUNT c" (number of nonzero x with q(x)=0 and F(x)=0 mod 3)
 * followed by up to K of those x (as masks), lowest weight first within
 * a reservoir-style spread.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

int main(int argc, char **argv) {
    int N = atoi(argv[1]);
    long K = atol(argv[2]);
    uint64_t S = 1ULL << N;
    uint8_t *q = calloc(S, 1), *f = calloc(S, 1);
    if (!q || !f) { fprintf(stderr, "alloc\n"); return 1; }
    long nq, nf;
    if (scanf("%ld", &nq) != 1) return 1;
    for (long i = 0; i < nq; i++) { uint64_t m; if (scanf("%lu", &m) != 1) return 1; q[m] ^= 1; }
    if (scanf("%ld", &nf) != 1) return 1;
    for (long i = 0; i < nf; i++) {
        uint64_t m; int c;
        if (scanf("%lu %d", &m, &c) != 2) return 1;
        f[m] = (uint8_t)((f[m] + c) % 3);
    }
    for (int b = 0; b < N; b++) {
        uint64_t bit = 1ULL << b;
        for (uint64_t x = 0; x < S; x++)
            if (x & bit) {
                q[x] ^= q[x ^ bit];
                uint8_t v = f[x] + f[x ^ bit];
                f[x] = v >= 3 ? v - 3 : v;
            }
    }
    /* collect: count, and keep up to K by weight bucket (low weights first) */
    uint64_t count = 0;
    long *bucket = calloc(N + 1, sizeof(long));
    for (uint64_t x = 1; x < S; x++)
        if (!q[x] && !f[x]) { count++; bucket[__builtin_popcountll(x)]++; }
    printf("COUNT %lu\n", count);
    long left = K;
    for (int w = 1; w <= N && left > 0; w++) {
        if (!bucket[w]) continue;
        long take = bucket[w] < left ? bucket[w] : left;
        long stride = bucket[w] / take, seen = 0, out = 0;
        for (uint64_t x = 1; x < S && out < take; x++)
            if (!q[x] && !f[x] && __builtin_popcountll(x) == w) {
                if (seen++ % stride == 0) { printf("%lu\n", x); out++; }
            }
        left -= out;
    }
    return 0;
}
