/* Gray-code weak-OR scanner for degree <= 3, N <= 28.
 * Coefficient files: "mask coeff".
 * Compile: gcc -O3 -o scan_fast scan_fast.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 28

static int N, DQ, DF;
static uint8_t lin2[MAXN], lin3[MAXN];
static uint8_t quad2[MAXN][MAXN], quad3[MAXN][MAXN];
static uint8_t cub2[MAXN][MAXN][MAXN], cub3[MAXN][MAXN][MAXN];

static inline int popcnt(uint32_t x) { return __builtin_popcount(x); }

static int load_poly(const char *path, int n, int deg, int mod, int which) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return -1; }
    unsigned mask, coeff;
    while (fscanf(f, "%u %u", &mask, &coeff) == 2) {
        if (mask == 0 || mask >= (1u << n) || popcnt(mask) > deg) {
            fprintf(stderr, "bad monomial %u in %s\n", mask, path);
            fclose(f);
            return -1;
        }
        int c = (int)(coeff % (unsigned)mod);
        int b[3], w = 0;
        uint32_t t = mask;
        while (t) {
            b[w++] = __builtin_ctz(t);
            t &= t - 1;
        }
        if (w == 1) {
            if (which == 2) lin2[b[0]] = (uint8_t)c;
            else lin3[b[0]] = (uint8_t)c;
        } else if (w == 2) {
            int i = b[0], j = b[1];
            if (which == 2) quad2[i][j] = quad2[j][i] = (uint8_t)c;
            else quad3[i][j] = quad3[j][i] = (uint8_t)c;
        } else if (w == 3) {
            int i = b[0], j = b[1], k = b[2];
            if (which == 2) {
                cub2[i][j][k] = cub2[i][k][j] = cub2[j][i][k] =  (uint8_t)c;
                cub2[j][k][i] = cub2[k][i][j] = cub2[k][j][i] = (uint8_t)c;
            } else {
                cub3[i][j][k] = cub3[i][k][j] = cub3[j][i][k] =  (uint8_t)c;
                cub3[j][k][i] = cub3[k][i][j] = cub3[k][j][i] = (uint8_t)c;
            }
        }
    }
    fclose(f);
    return 0;
}

/* Recompute from scratch using set bits — used to refresh Gray state rarely
 * and to report witnesses. Incremental Gray is the main loop. */
static void eval_pair(uint32_t x, uint8_t *qv, uint8_t *fv) {
    int b[MAXN], w = 0;
    uint32_t t = x;
    while (t) {
        b[w++] = __builtin_ctz(t);
        t &= t - 1;
    }
    uint8_t q = 0;
    int f = 0;
    int i, j, k;
    if (DQ >= 1) for (i = 0; i < w; i++) q ^= lin2[b[i]];
    if (DF >= 1) for (i = 0; i < w; i++) f += lin3[b[i]];
    if (DQ >= 2)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++) q ^= quad2[b[i]][b[j]];
    if (DF >= 2)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++) f += quad3[b[i]][b[j]];
    if (DQ >= 3)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                for (k = j + 1; k < w; k++) q ^= cub2[b[i]][b[j]][b[k]];
    if (DF >= 3)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                for (k = j + 1; k < w; k++) f += cub3[b[i]][b[j]][b[k]];
    *qv = q;
    *fv = (uint8_t)(f % 3);
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s N degQ degF q.coeff f.coeff\n", argv[0]);
        return 2;
    }
    N = atoi(argv[1]);
    DQ = atoi(argv[2]);
    DF = atoi(argv[3]);
    if (N < 1 || N > MAXN || DQ > 3 || DF > 3) {
        fprintf(stderr, "scan_fast supports N<=28 and degree<=3\n");
        return 2;
    }
    memset(lin2, 0, sizeof lin2);
    memset(lin3, 0, sizeof lin3);
    memset(quad2, 0, sizeof quad2);
    memset(quad3, 0, sizeof quad3);
    memset(cub2, 0, sizeof cub2);
    memset(cub3, 0, sizeof cub3);
    if (load_poly(argv[4], N, DQ, 2, 2) || load_poly(argv[5], N, DF, 3, 3))
        return 2;

    uint32_t limit = 1u << N;
    uint8_t qv = 0, fv = 0;
    uint32_t x = 0;
    long bad = 0;
    uint32_t wit = 0;
    clock_t t0 = clock();
    for (uint32_t step = 1; step < limit; step++) {
        uint32_t gprev = (step - 1) ^ ((step - 1) >> 1);
        uint32_t g = step ^ (step >> 1);
        uint32_t flip = g ^ gprev;
        int i = __builtin_ctz(flip);
        /* bits that stay on, excluding i */
        uint32_t rest = g & ~flip;
        int on = (gprev >> i) & 1; /* 1 if i was on before flip */
        /* delta from toggling i, using bits that are on in the intersection = rest */
        uint8_t dq = 0;
        int df = 0;
        if (DQ >= 1) dq ^= lin2[i];
        if (DF >= 1) df += lin3[i];
        uint32_t r = rest;
        int js[MAXN], w = 0;
        while (r) {
            js[w++] = __builtin_ctz(r);
            r &= r - 1;
        }
        if (DQ >= 2) for (int a = 0; a < w; a++) dq ^= quad2[i][js[a]];
        if (DF >= 2) for (int a = 0; a < w; a++) df += quad3[i][js[a]];
        if (DQ >= 3)
            for (int a = 0; a < w; a++)
                for (int b = a + 1; b < w; b++)
                    dq ^= cub2[i][js[a]][js[b]];
        if (DF >= 3)
            for (int a = 0; a < w; a++)
                for (int b = a + 1; b < w; b++)
                    df += cub3[i][js[a]][js[b]];
        qv ^= dq;
        df %= 3;
        if (on) fv = (uint8_t)((fv + 3 - df) % 3);
        else fv = (uint8_t)((fv + df) % 3);
        x = g;
        if (qv == 0 && fv == 0) {
            if (bad == 0) wit = x;
            bad++;
        }
        /* periodic recompute to kill any drift */
        if ((step & 0xfffff) == 0) eval_pair(x, &qv, &fv);
    }
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (bad == 0) {
        printf("CUBE_OK N=%d bad=0 time=%.3f\n", N, sec);
        return 0;
    }
    uint8_t qw, fw;
    eval_pair(wit, &qw, &fw);
    printf("CUBE_FAIL N=%d bad=%ld witness=%u q=%u f=%u time=%.3f\n",
           N, bad, wit, qw, fw, sec);
    return 1;
}
