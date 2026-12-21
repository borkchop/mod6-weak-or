/* Fast Boolean-cube weak-OR scanner, degree <= 4, N <= 28.
 * Input coefficient files: lines "mask coeff" with 1-based? no, 0-bit masks.
 * Compile: gcc -O3 -o scan scan.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define MAXN 28

static int N, DQ, DF;
static uint8_t qc[1u << MAXN];
static uint8_t fc[1u << MAXN];

static inline int popcnt(uint32_t x) { return __builtin_popcount(x); }

/* Evaluate by enumerating submasks of size <= deg via nested loops on set bits. */
static void bits_of(uint32_t x, int *b, int *w) {
    int k = 0;
    while (x) {
        int i = __builtin_ctz(x);
        b[k++] = i;
        x &= x - 1;
    }
    *w = k;
}

static uint8_t eval2(uint32_t x) {
    int b[MAXN], w;
    bits_of(x, b, &w);
    uint8_t s = 0;
    int i, j, k, l;
    if (DQ >= 1)
        for (i = 0; i < w; i++) s ^= qc[1u << b[i]];
    if (DQ >= 2)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                s ^= qc[(1u << b[i]) | (1u << b[j])];
    if (DQ >= 3)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                for (k = j + 1; k < w; k++)
                    s ^= qc[(1u << b[i]) | (1u << b[j]) | (1u << b[k])];
    if (DQ >= 4)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                for (k = j + 1; k < w; k++)
                    for (l = k + 1; l < w; l++)
                        s ^= qc[(1u << b[i]) | (1u << b[j]) | (1u << b[k]) | (1u << b[l])];
    return s;
}

static uint8_t eval3(uint32_t x) {
    int b[MAXN], w;
    bits_of(x, b, &w);
    int s = 0;
    int i, j, k, l;
    if (DF >= 1)
        for (i = 0; i < w; i++) s += fc[1u << b[i]];
    if (DF >= 2)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                s += fc[(1u << b[i]) | (1u << b[j])];
    if (DF >= 3)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                for (k = j + 1; k < w; k++)
                    s += fc[(1u << b[i]) | (1u << b[j]) | (1u << b[k])];
    if (DF >= 4)
        for (i = 0; i < w; i++)
            for (j = i + 1; j < w; j++)
                for (k = j + 1; k < w; k++)
                    for (l = k + 1; l < w; l++)
                        s += fc[(1u << b[i]) | (1u << b[j]) | (1u << b[k]) | (1u << b[l])];
    s %= 3;
    if (s < 0) s += 3;
    return (uint8_t)s;
}

static int load_poly_table(const char *path, int n, int deg, uint8_t *tab, int mod) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); return -1; }
    memset(tab, 0, (size_t)1 << n);
    unsigned mask, coeff;
    while (fscanf(f, "%u %u", &mask, &coeff) == 2) {
        if (mask == 0 || mask >= (1u << n)) {
            fprintf(stderr, "bad mask %u in %s\n", mask, path);
            fclose(f);
            return -1;
        }
        if (popcnt(mask) > deg) {
            fprintf(stderr, "degree overflow mask %u pc=%d deg=%d in %s\n",
                    mask, popcnt(mask), deg, path);
            fclose(f);
            return -1;
        }
        tab[mask] = (uint8_t)(coeff % (unsigned)mod);
    }
    fclose(f);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s N degQ degF q.coeff f.coeff\n", argv[0]);
        return 2;
    }
    N = atoi(argv[1]);
    DQ = atoi(argv[2]);
    DF = atoi(argv[3]);
    if (N < 1 || N > MAXN || DQ < 0 || DQ > 4 || DF < 0 || DF > 4) {
        fprintf(stderr, "supports 1<=N<=28 and degrees <=4\n");
        return 2;
    }
    if (load_poly_table(argv[4], N, DQ, qc, 2) || load_poly_table(argv[5], N, DF, fc, 3))
        return 2;
    uint32_t limit = 1u << N;
    long bad = 0;
    uint32_t wit = 0;
    clock_t t0 = clock();
    for (uint32_t x = 1; x < limit; x++) {
        uint8_t qv = eval2(x);
        if (qv) continue;
        uint8_t fv = eval3(x);
        if (fv == 0) {
            if (bad == 0) wit = x;
            bad++;
            if (bad > 8) break; /* early: existence of a counterexample is enough */
        }
    }
    double sec = (double)(clock() - t0) / CLOCKS_PER_SEC;
    if (bad == 0) {
        printf("CUBE_OK N=%d bad=0 time=%.3f\n", N, sec);
        return 0;
    }
    printf("CUBE_FAIL N=%d bad_at_least=%ld witness=%u q=%u f=%u time=%.3f\n",
           N, bad, wit, eval2(wit), eval3(wit), sec);
    return 1;
}
