/* Incremental min-conflicts search for a square-form partner of degree <= D.
 * Compile: gcc -O3 -std=c11 -o sq_walk sq_walk.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, M, D, nmon;
static uint8_t *q, *b;
static int *mons, *coeff;
static int *zeros, nz;
static uint64_t rng = 88172645463325252ULL;

static uint64_t rnd(void) {
    rng ^= rng << 7; rng ^= rng >> 9; return rng;
}
static int wt(int x) { return __builtin_popcount((unsigned)x); }

static void add_mon(int m, int delta) {
    int freebits = (M - 1) ^ m;
    for (int s = freebits;; s = (s - 1) & freebits) {
        int x = s | m;
        int v = b[x] + delta;
        if (v >= 3) v -= 3;
        if (v < 0) v += 3;
        int was = (!q[x] && x && b[x] == 0);
        b[x] = (uint8_t)v;
        int now = (!q[x] && x && b[x] == 0);
        if (was && !now) nz--;
        if (!was && now) nz++;
        if (s == 0) break;
    }
}

static void rebuild_zeros(void) {
    nz = 0;
    for (int x = 1; x < M; x++) if (!q[x] && b[x] == 0) nz++;
}

static void fill(const char *fam, int n, int drop) {
    N = n; M = 1 << n;
    q = calloc(M, 1);
    if (!strcmp(fam, "parity")) {
        for (int x = 0; x < M; x++) q[x] = (uint8_t)(wt(x) & 1);
    } else if (!strcmp(fam, "e123")) {
        for (int x = 0; x < M; x++) q[x] = (uint8_t)((wt(x) % 4) != 0);
    } else if (!strcmp(fam, "dell")) {
        int r = n / 2;
        for (int x = 0; x < M; x++) {
            int s = 0;
            for (int i = 0; i < r - 1; i++)
                s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1);
            int a = (x >> (2 * r - 2)) & 1, bb = (x >> (2 * r - 1)) & 1;
            s ^= a ^ bb ^ (a & bb);
            q[x] = (uint8_t)s;
        }
    } else exit(1);
    if (drop) q[M - 1] = 1;
}

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "usage: sq_walk FAM N D restarts steps seed [drop]\n");
        return 1;
    }
    const char *fam = argv[1];
    int n = atoi(argv[2]);
    D = atoi(argv[3]);
    int restarts = atoi(argv[4]);
    int steps = atoi(argv[5]);
    rng = strtoull(argv[6], NULL, 10);
    int drop = argc > 7 ? atoi(argv[7]) : 0;
    fill(fam, n, drop);
    b = calloc(M, 1);
    coeff = calloc(M, sizeof(int));
    mons = malloc(sizeof(int) * M);
    nmon = 0;
    for (int m = 1; m < M; m++) if (wt(m) <= D) mons[nmon++] = m;
    zeros = malloc(sizeof(int) * M);

    int best = M;
    int *bestc = calloc(M, sizeof(int));
    for (int r = 0; r < restarts; r++) {
        memset(b, 0, M);
        memset(coeff, 0, sizeof(int) * M);
        for (int i = 0; i < nmon; i++) {
            int c = (int)(rnd() % 3);
            coeff[mons[i]] = c;
            if (c) add_mon(mons[i], c);
        }
        rebuild_zeros();
        for (int s = 0; s < steps && nz; s++) {
            /* collect current zeros */
            int zc = 0;
            for (int x = 1; x < M; x++) if (!q[x] && b[x] == 0) zeros[zc++] = x;
            int x = zeros[rnd() % zc];
            /* flip a random monomial contained in x */
            int m = -1, seen = 0;
            for (int i = 0; i < nmon; i++) if ((mons[i] & x) == mons[i]) {
                seen++;
                if ((rnd() % seen) == 0) m = mons[i];
            }
            if (m < 0) continue;
            int delta = 1 + (int)(rnd() % 2);
            int oldnz = nz;
            add_mon(m, delta);
            coeff[m] = (coeff[m] + delta) % 3;
            if (nz > oldnz && (rnd() % 8)) {
                add_mon(m, (3 - delta) % 3);
                coeff[m] = (coeff[m] + 3 - delta) % 3;
            }
        }
        rebuild_zeros();
        if (nz < best) {
            best = nz;
            memcpy(bestc, coeff, sizeof(int) * M);
            fprintf(stderr, "restart %d best=%d\n", r, best);
        }
        if (best == 0) break;
    }
    if (best == 0) {
        memset(b, 0, M);
        for (int i = 0; i < nmon; i++) if (bestc[mons[i]]) add_mon(mons[i], bestc[mons[i]]);
        printf("SAT\n");
        for (int x = 0; x < M; x++) printf("%d", b[x]);
        printf("\n");
        return 0;
    }
    printf("FAIL zeros=%d\n", best);
    return 2;
}
