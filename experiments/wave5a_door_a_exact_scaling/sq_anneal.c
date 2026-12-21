/* Simulated annealing search for square-form partners.
 * Re-evaluates b from ANF coefficients by a subset zeta transform.
 * Compile: gcc -O3 -std=c11 -o sq_anneal sq_anneal.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, M, D, nmon;
static uint8_t *q, *val;
static int *mons, *cof;
static uint64_t rng = 0x9e3779b97f4a7c15ULL;

static uint64_t rnd(void) {
    rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
    return rng * 0x2545F4914F6CDD1DULL;
}
static int wt(int x) { return __builtin_popcount((unsigned)x); }

static void fill(const char *fam, int drop) {
    q = calloc(M, 1);
    if (!strcmp(fam, "parity")) {
        for (int x = 0; x < M; x++) q[x] = (uint8_t)(wt(x) & 1);
    } else if (!strcmp(fam, "e123")) {
        for (int x = 0; x < M; x++) q[x] = (uint8_t)((wt(x) % 4) != 0);
    } else exit(1);
    if (drop) q[M - 1] = 1;
}

static void zeta_eval(void) {
    memset(val, 0, M);
    for (int i = 0; i < nmon; i++) val[mons[i]] = (uint8_t)cof[i];
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < M; x++) if (x & bit) {
            int v = val[x] + val[x ^ bit];
            val[x] = (uint8_t)(v >= 3 ? v - 3 : v);
        }
    }
}

static int cost(void) {
    int z = 0;
    for (int x = 1; x < M; x++) if (!q[x] && val[x] == 0) z++;
    return z;
}

int main(int argc, char **argv) {
    if (argc < 7) {
        fprintf(stderr, "usage: sq_anneal FAM N D iters restarts seed [drop]\n");
        return 1;
    }
    const char *fam = argv[1];
    N = atoi(argv[2]); D = atoi(argv[3]);
    int iters = atoi(argv[4]), restarts = atoi(argv[5]);
    rng = strtoull(argv[6], NULL, 10) | 1;
    int drop = argc > 7 ? atoi(argv[7]) : 0;
    M = 1 << N;
    fill(fam, drop);
    val = calloc(M, 1);
    mons = malloc(sizeof(int) * M);
    nmon = 0;
    for (int m = 1; m < M; m++) if (wt(m) <= D) mons[nmon++] = m;
    cof = calloc(nmon, sizeof(int));
    int *best = calloc(nmon, sizeof(int));
    int bestc = M;

    for (int r = 0; r < restarts; r++) {
        for (int i = 0; i < nmon; i++) cof[i] = (int)(rnd() % 3);
        zeta_eval();
        int cur = cost();
        for (int s = 0; s < iters && cur; s++) {
            int i = (int)(rnd() % nmon);
            int old = cof[i];
            int neu = (old + 1 + (int)(rnd() % 2)) % 3;
            cof[i] = neu;
            zeta_eval();
            int nxt = cost();
            int accept = nxt <= cur;
            if (!accept) {
                /* occasional uphill move, rarer as search proceeds */
                accept = (rnd() % (8 + s / 2000)) == 0;
            }
            if (accept) cur = nxt;
            else cof[i] = old;
        }
        zeta_eval();
        cur = cost();
        if (cur < bestc) {
            bestc = cur;
            memcpy(best, cof, sizeof(int) * nmon);
            fprintf(stderr, "restart %d best=%d\n", r, bestc);
        }
        if (bestc == 0) break;
    }
    if (bestc != 0) {
        printf("FAIL zeros=%d\n", bestc);
        return 2;
    }
    memcpy(cof, best, sizeof(int) * nmon);
    zeta_eval();
    printf("SAT\n");
    for (int x = 0; x < M; x++) printf("%d", val[x]);
    printf("\n");
    return 0;
}
