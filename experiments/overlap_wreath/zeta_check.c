/* Exact check of an explicit (q, b) on ALL 2^N inputs via subset-sum (zeta) transforms.
   stdin: N M, then M lines "mask c2 c3" (monomial bitmask, F_2 coeff, F_3 coeff).
   stdout: number of nonzero x with q(x)=0 mod 2 and b(x)=0 mod 3, then up to K such x (spread). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
    int K = argc > 1 ? atoi(argv[1]) : 200;
    int N; long M;
    if (scanf("%d %ld", &N, &M) != 2) return 2;
    uint64_t S = 1ULL << N;
    uint8_t *q = calloc(S, 1), *b = calloc(S, 1);
    if (!q || !b) return 3;
    for (long i = 0; i < M; i++) {
        unsigned long long m; int c2, c3;
        if (scanf("%llu %d %d", &m, &c2, &c3) != 3) return 2;
        if (m == 0) { fprintf(stderr, "constant term not allowed\n"); return 4; }
        q[m] = (q[m] + c2) & 1; b[m] = (b[m] + c3) % 3;
    }
    for (int i = 0; i < N; i++) {
        uint64_t bit = 1ULL << i;
        for (uint64_t x = 0; x < S; x++) if (x & bit) {
            q[x] ^= q[x ^ bit];
            uint8_t t = b[x] + b[x ^ bit]; b[x] = t >= 3 ? t - 3 : t;
        }
    }
    uint64_t bad = 0;
    for (uint64_t x = 1; x < S; x++) if (!q[x] && !b[x]) bad++;
    printf("%llu\n", (unsigned long long)bad);
    if (bad) {
        uint64_t stride = bad / K + 1, seen = 0; int out = 0;
        for (uint64_t x = 1; x < S && out < K; x++) if (!q[x] && !b[x]) {
            if (seen++ % stride == 0) { printf("%llu\n", (unsigned long long)x); out++; }
        }
    }
    return 0;
}
