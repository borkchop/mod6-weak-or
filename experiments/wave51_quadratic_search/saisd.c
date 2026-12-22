/* Anneal ternary quadratic F (F(0)=0) on N variables to make o2(Z(F)) <= k.
   Objective: min escapes #{z in Z(F)\{0} : g(z) = 1} over binary g = 1 + sum_{1<=|m|<=k} c_m x^m, estimated by Prange
   information-set decoding (R random elimination orders, plus the previous best c).  Escapes = 0 <=> o2 <= k.
   usage: saisd N k seed seconds [R] [init]   init: random (default) | squares (start near the 3d+4 family) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <math.h>
#define MW 64
typedef uint64_t u64;
static int N, K, NM, W; static uint32_t mons[5000]; static uint8_t *Fv; static int lin[24], Q[24][24];
static u64 *rowbits;   /* per x: monomial evaluation bits (nonconstant monomials) */
static u64 rs = 0x9E3779B97F4A7C15ULL;
static inline u64 rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }
static uint32_t *zl; static int nz;
static u64 basis[5000][MW]; static int bpiv[5000], brhs[5000], nb;
static u64 cbest[MW], ccur[MW];
static void collectZ(void) { nz = 0; for (uint32_t x = 1; x < (1u << N); x++) if (Fv[x] == 0) zl[nz++] = x; }
static int escapes_of(const u64 *c)
{
    int e = 0;
    for (int t = 0; t < nz; t++) { const u64 *r = rowbits + (size_t)zl[t] * W; int par = 0; for (int w = 0; w < W; w++) par ^= __builtin_parityll(r[w] & c[w]); e += (par == 0); }
    return e;
}
static int prange(u64 *cout)
{
    /* random order */
    for (int t = nz - 1; t > 0; t--) { int j = rnd() % (t + 1); uint32_t s = zl[t]; zl[t] = zl[j]; zl[j] = s; }
    nb = 0; u64 r[MW];
    for (int t = 0; t < nz; t++) {
        memcpy(r, rowbits + (size_t)zl[t] * W, W * 8); int rhs = 1;
        for (int b = 0; b < nb; b++) if (r[bpiv[b] >> 6] >> (bpiv[b] & 63) & 1) { for (int w = 0; w < W; w++) r[w] ^= basis[b][w]; rhs ^= brhs[b]; }
        int p = -1; for (int w = 0; w < W && p < 0; w++) if (r[w]) p = w * 64 + __builtin_ctzll(r[w]);
        if (p < 0) continue;
        for (int b = 0; b < nb; b++) if (basis[b][p >> 6] >> (p & 63) & 1) { for (int w = 0; w < W; w++) basis[b][w] ^= r[w]; brhs[b] ^= rhs; }
        memcpy(basis[nb], r, W * 8); bpiv[nb] = p; brhs[nb] = rhs; nb++;
        if (nb == NM) break;
    }
    memset(cout, 0, W * 8);
    for (int b = 0; b < nb; b++) if (brhs[b]) cout[bpiv[b] >> 6] |= 1ULL << (bpiv[b] & 63);
    return escapes_of(cout);
}
static int R;
static int evaluate(u64 *cb)
{
    collectZ();
    int best = escapes_of(cbest); memcpy(cb, cbest, W * 8);
    for (int t = 0; t < R && best > 0; t++) { u64 c[MW]; int e = prange(c); if (e < best) { best = e; memcpy(cb, c, W * 8); } }
    return best;
}
static void addF(uint32_t m, int c)
{
    uint32_t comp = ((1u << N) - 1) & ~m, s = comp;
    for (;;) { uint32_t x = m | s; Fv[x] = (Fv[x] + c) % 3; if (!s) break; s = (s - 1) & comp; }
}
int main(int argc, char **argv)
{
    N = atoi(argv[1]); K = atoi(argv[2]); int seed = atoi(argv[3]); double secs = atof(argv[4]);
    R = argc > 5 ? atoi(argv[5]) : 8; int sq = argc > 6 && !strcmp(argv[6], "squares");
    rs ^= (u64)seed * 0xD1B54A32D192ED03ULL; for (int i = 0; i < 20; i++) rnd();
    NM = 0; for (uint32_t m = 1; m < (1u << N); m++) if (__builtin_popcount(m) <= K) mons[NM++] = m;
    W = (NM + 63) / 64;
    uint32_t NX = 1u << N; rowbits = calloc((size_t)NX * W, 8); Fv = calloc(NX, 1); zl = malloc(4 * NX);
    for (uint32_t x = 0; x < NX; x++) for (int t = 0; t < NM; t++) if ((x & mons[t]) == mons[t]) rowbits[(size_t)x * W + (t >> 6)] |= 1ULL << (t & 63);
    memset(lin, 0, sizeof lin); memset(Q, 0, sizeof Q);
    if (sq) {   /* (x_1+..+x_n)^2 + (y1+y2)^2, n = N-2: lin = 1, Q = 2 inside blocks; then perturb lightly */
        for (int i = 0; i < N; i++) lin[i] = 1;
        for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) Q[i][j] = ((i < N - 2) == (j < N - 2)) ? 2 : 0;
    } else { for (int i = 0; i < N; i++) lin[i] = rnd() % 3; for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) Q[i][j] = rnd() % 3; }
    for (int i = 0; i < N; i++) if (lin[i]) addF(1u << i, lin[i]);
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) if (Q[i][j]) addF((1u << i) | (1u << j), Q[i][j]);
    memset(cbest, 0, sizeof cbest);
    int cur = evaluate(cbest), best = cur; u64 cb[MW];
    double T = 3.0; long it = 0; clock_t t0 = clock();
    while ((double)(clock() - t0) / CLOCKS_PER_SEC < secs) {
        it++;
        int i = rnd() % N, j = rnd() % N, c = 1 + rnd() % 2; uint32_t m;
        if (i == j || rnd() % 5 == 0) { m = 1u << i; } else m = (1u << i) | (1u << j);
        addF(m, c);
        int v = evaluate(cb);
        if (v <= cur || urand() < exp((cur - v) / T)) {
            cur = v; memcpy(cbest, cb, W * 8);
            if (__builtin_popcount(m) == 1) lin[i] = (lin[i] + c) % 3; else { int a = i < j ? i : j, b = i < j ? j : i; Q[a][b] = (Q[a][b] + c) % 3; }
        } else addF(m, 3 - c);
        if (cur < best) best = cur;
        T *= 0.9995; if (T < 0.15) T = 2.0;
        if (cur == 0) {
            char fn[96]; sprintf(fn, "hit_N%d_k%d_s%d.txt", N, K, seed); FILE *f = fopen(fn, "w");
            fprintf(f, "N %d k %d\nlin", N, K); for (int a = 0; a < N; a++) fprintf(f, " %d", lin[a]);
            fprintf(f, "\nQ"); for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) fprintf(f, " %d", Q[a][b]);
            fprintf(f, "\ng 0"); for (int t = 0; t < NM; t++) if (cbest[t >> 6] >> (t & 63) & 1) fprintf(f, " %u", mons[t]);
            fprintf(f, "\n"); fclose(f);
            printf("HIT N %d k %d seed %d its %ld |Z| %d\n", N, K, seed, it, nz); fflush(stdout); return 0;
        }
    }
    printf("N %d k %d seed %d its %ld best_escapes %d\n", N, K, seed, it, best); return 0;
}
