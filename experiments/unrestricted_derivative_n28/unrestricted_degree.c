/* Unrestricted F3 origin degree by the origin_interpolate algorithm is used
 * for N<=18. This helper prints the derivative truth-table size and the
 * even-even zero count for weight ≡ 2 (mod 4).
 *
 * Build: gcc -O3 -std=c11 -o unrestricted_degree unrestricted_degree.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int popcnt(uint32_t x) { return __builtin_popcount(x); }
static int q_e123(uint32_t x) { return (popcnt(x) % 4) != 0; }

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: unrestricted_degree N wa\n");
        return 1;
    }
    int N = atoi(argv[1]), wa = atoi(argv[2]);
    if (N < 1 || N > 28 || wa < 0 || wa > N) return 1;
    uint32_t a = wa == 0 ? 0 : ((wa == 32) ? 0xffffffffu : ((1u << wa) - 1u));
    if (N == 28 && wa == 2) a = 0b11;
    long zeros = 0;
    uint32_t L = 1u << N;
    if (N <= 20) {
        for (uint32_t x = 0; x < L; x++) {
            int D = q_e123(x ^ a) ^ q_e123(x) ^ q_e123(a);
            if (!D) zeros++;
        }
    } else {
        /* Count by weight types. */
        long C[29][29];
        for (int n = 0; n <= N; n++) {
            C[n][0] = 1;
            for (int k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
            for (int k = n + 1; k <= N; k++) C[n][k] = 0;
        }
        for (int i = 0; i <= wa; i++)
            for (int j = 0; j <= N - wa; j++) {
                int D = q_e123((uint32_t)((wa - i) + j)) ^ q_e123((uint32_t)(i + j)) ^
                        q_e123(a);
                if (!D) zeros += C[wa][i] * C[N - wa][j];
            }
    }
    printf("DERIV N=%d wa=%d q=%d zeros=%ld\n", N, wa, wa ? q_e123(a) : 0, zeros);
    return 0;
}
