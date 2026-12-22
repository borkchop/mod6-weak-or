/* Joint annealing for a (d,2) pair on N variables: ternary quadratic F (F(0)=0) and binary g of degree <= k with
   g(0)=1.  Objective E = #{x != 0 : F(x) = 0 and g(x) = 1}  (escapes).  E = 0 is a valid pair, so o2(Z(F)) <= k.
   usage: sa2 N k seed seconds [gmode]   gmode: free (default) | fixed:<file with monomial masks, one per line>
   On success writes hit_N<N>_k<k>_s<seed>.txt with lin[], Q[][], and the g monomials. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
static int N, K; static uint8_t *Fv, *Gv; static int lin[24], Q[24][24];
static uint32_t mons[20000]; static int nm; static uint8_t gc[20000];
static uint64_t rs = 0x9E3779B97F4A7C15ULL;
static inline uint64_t rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static long E;
/* delta for adding c (mod 3) to F on all x >= m */
static long dF(uint32_t m, int c, int apply)
{
    uint32_t comp = ((1u << N) - 1) & ~m; long d = 0; uint32_t s = comp;
    for (;;) {
        uint32_t x = m | s;
        if (x) {
            int b = (Fv[x] == 0 && Gv[x]); int nv = (Fv[x] + c) % 3; int a = (nv == 0 && Gv[x]);
            d += a - b; if (apply) Fv[x] = nv;
        }
        if (s == 0) break; s = (s - 1) & comp;
    }
    return d;
}
static long dG(uint32_t m, int apply)
{
    uint32_t comp = ((1u << N) - 1) & ~m; long d = 0; uint32_t s = comp;
    for (;;) {
        uint32_t x = m | s;
        if (x && Fv[x] == 0) d += Gv[x] ? -1 : 1;
        if (apply) Gv[x] ^= 1;
        if (s == 0) break; s = (s - 1) & comp;
    }
    return d;
}
int main(int argc, char **argv)
{
    N = atoi(argv[1]); K = atoi(argv[2]); int seed = atoi(argv[3]); double secs = atof(argv[4]);
    int gfixed = argc > 5 && strncmp(argv[5], "fixed:", 6) == 0;
    rs ^= (uint64_t)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    uint32_t NX = 1u << N; Fv = calloc(NX, 1); Gv = malloc(NX);
    nm = 0;
    if (!gfixed) { for (uint32_t m = 1; m < NX; m++) if (__builtin_popcount(m) <= K) mons[nm++] = m; }
    memset(Gv, 1, NX);   /* g = 1 constant */
    if (gfixed) {
        FILE *f = fopen(argv[5] + 6, "r"); unsigned v;
        while (fscanf(f, "%u", &v) == 1) { mons[nm] = v; gc[nm] = 1; dG(v, 1); nm++; }
        fclose(f);
    }
    /* random F */
    for (int i = 0; i < N; i++) { lin[i] = rnd() % 3; if (lin[i]) dF(1u << i, lin[i], 1); }
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { Q[i][j] = rnd() % 3; if (Q[i][j]) dF((1u << i) | (1u << j), Q[i][j], 1); }
    E = 0; for (uint32_t x = 1; x < NX; x++) E += (Fv[x] == 0 && Gv[x]);
    long best = E; clock_t t0 = clock(); long it = 0; double T = 2.0; long restarts = 0;
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        it++;
        double r = urand();
        if (!gfixed && r < 0.4) {
            int t = rnd() % nm; long d = dG(mons[t], 0);
            if (d <= 0 || urand() < exp(-d / T)) { dG(mons[t], 1); gc[t] ^= 1; E += d; }
        } else if (r < 0.52) {
            int i = rnd() % N, c = 1 + rnd() % 2; long d = dF(1u << i, c, 0);
            if (d <= 0 || urand() < exp(-d / T)) { dF(1u << i, c, 1); lin[i] = (lin[i] + c) % 3; E += d; }
        } else {
            int i = rnd() % N, j = rnd() % N; if (i == j) continue; if (i > j) { int t = i; i = j; j = t; }
            int c = 1 + rnd() % 2; long d = dF((1u << i) | (1u << j), c, 0);
            if (d <= 0 || urand() < exp(-d / T)) { dF((1u << i) | (1u << j), c, 1); Q[i][j] = (Q[i][j] + c) % 3; E += d; }
        }
        T *= 0.99999; if (T < 0.08) { T = 1.5; restarts++; }
        if (E < best) { best = E; }
        if (E == 0) {
            char fn[96]; sprintf(fn, "hit_N%d_k%d_s%d.txt", N, K, seed); FILE *f = fopen(fn, "w");
            fprintf(f, "N %d k %d\nlin", N, K); for (int i = 0; i < N; i++) fprintf(f, " %d", lin[i]);
            fprintf(f, "\nQ"); for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) fprintf(f, " %d", Q[i][j]);
            fprintf(f, "\ng"); for (int t = 0; t < nm; t++) if (gc[t]) fprintf(f, " %u", mons[t]);
            fprintf(f, "\n"); fclose(f);
            printf("HIT N %d k %d seed %d its %ld\n", N, K, seed, it); return 0;
        }
    }
    printf("N %d k %d seed %d its %ld best_escapes %ld restarts %ld\n", N, K, seed, it, best, restarts);
    return 0;
}
