/* Mod-6 annealing.  P(x) = sum_i w_i x_i + sum_{i<j} c_ij x_i x_j  (+ 3 * sum_{|m|=3} t_m x^m if k = 3), mod 6.
   Pair: g = 1 + (P mod 2) (degree <= k), F = P mod 3 (degree <= 2).  Valid iff P(x) != 0 mod 6 for all x != 0.
   Objective: escapes = #{x != 0 : P(x) = 0 mod 6}, exact and incremental.
   mode graph: w_i in Z6, c_ij in {0, 5} (= -1: the N=10 witness's shape); mode full: c_ij in Z6.
   usage: p6sa N k mode seed seconds */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
static int N, K, full; static uint8_t *P; static int w[24], c[24][24]; static uint8_t *t3; static uint32_t *cub; static int ncub;
static uint64_t rs = 0x9E3779B97F4A7C15ULL;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static long delta(uint32_t m, int dv, int apply)
{
    uint32_t comp = ((1u << N) - 1) & ~m, s = comp; long d = 0;
    for (;;) { uint32_t x = m | s; int nv = (P[x] + dv) % 6; if (x) d += (nv == 0) - (P[x] == 0); if (apply) P[x] = nv; if (!s) break; s = (s - 1) & comp; }
    return d;
}
int main(int argc, char **argv)
{
    N = atoi(argv[1]); K = atoi(argv[2]); full = !strcmp(argv[3], "full"); int seed = atoi(argv[4]); double secs = atof(argv[5]);
    rs ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    P = calloc(1u << N, 1);
    ncub = 0; cub = malloc(4 * 2000); t3 = calloc(2000, 1);
    if (K >= 3) for (uint32_t m = 0; m < (1u << N); m++) if (__builtin_popcount(m) == 3) cub[ncub++] = m;
    for (int i = 0; i < N; i++) { w[i] = 1 + rnd() % 5; delta(1u << i, w[i], 1); }
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { c[i][j] = full ? rnd() % 6 : (rnd() % 3 == 0 ? 5 : 0); if (c[i][j]) delta((1u << i) | (1u << j), c[i][j], 1); }
    long E = 0; for (uint32_t x = 1; x < (1u << N); x++) E += P[x] == 0;
    long best = E; double T = 2.0; long it = 0; clock_t t0 = clock();
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        it++; double r = urand(); uint32_t m; int dv; int kind, i = rnd() % N, j = rnd() % N, ci = 0;
        if (r < 0.25) { kind = 0; m = 1u << i; dv = 1 + rnd() % 5; }
        else if (r < 0.85 || ncub == 0) {
            if (i == j) continue; if (i > j) { int t = i; i = j; j = t; } kind = 1; m = (1u << i) | (1u << j);
            if (full) dv = 1 + rnd() % 5; else dv = c[i][j] ? 1 : 5;   /* toggle edge: 5 <-> 0 */
        } else { kind = 2; ci = rnd() % ncub; m = cub[ci]; dv = 3; }
        long d = delta(m, dv, 0);
        if (d <= 0 || urand() < exp(-d / T)) {
            delta(m, dv, 1); E += d;
            if (kind == 0) w[i] = (w[i] + dv) % 6; else if (kind == 1) c[i][j] = (c[i][j] + dv) % 6; else t3[ci] ^= 1;
        }
        T *= 0.999995; if (T < 0.1) T = 1.5;
        if (E < best) best = E;
        if (E == 0) {
            char fn[96]; sprintf(fn, "p6hit_N%d_k%d_%s_s%d.txt", N, K, argv[3], seed); FILE *f = fopen(fn, "w");
            /* write in the pair format: lin/Q are P mod 3; g monomials from P mod 2 (constant 1 added) */
            fprintf(f, "N %d k %d\nlin", N, K); for (int a = 0; a < N; a++) fprintf(f, " %d", w[a] % 3);
            fprintf(f, "\nQ"); for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) fprintf(f, " %d", c[a][b] % 3);
            fprintf(f, "\ng 0"); for (int a = 0; a < N; a++) if (w[a] & 1) fprintf(f, " %u", 1u << a);
            for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (c[a][b] & 1) fprintf(f, " %u", (1u << a) | (1u << b));
            for (int t = 0; t < ncub; t++) if (t3[t]) fprintf(f, " %u", cub[t]);
            fprintf(f, "\n"); fclose(f);
            printf("HIT N %d k %d %s seed %d its %ld\n", N, K, argv[3], seed, it); return 0;
        }
    }
    printf("N %d k %d %s seed %d its %ld best_escapes %ld\n", N, K, argv[3], seed, it, best); return 0;
}
