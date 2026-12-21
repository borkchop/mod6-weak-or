/* Exhaustive / DFS search for Aut(dickson_ell)-invariant square-form partners.
 * Compile: gcc -O3 -std=c11 -o dell_orbit dell_orbit.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int R, N, M, D;
static uint8_t *q;
static int nrep, nmon;
static int *rep;          /* representative mask of each orbit, weight <= D */
static int *orbit_of;     /* mask -> orbit id, or -1 */
static int *assign;       /* coefficient chosen for each orbit */
static int *mons;
static uint8_t *b;
static long long nodes;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int apply_map(int mask, const int *map) {
    int out = 0;
    for (int i = 0; i < N; i++) if (mask >> i & 1) out |= 1 << map[i];
    return out;
}

static void build_q(void) {
    for (int x = 0; x < M; x++) {
        int s = 0;
        for (int i = 0; i < R - 1; i++)
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1);
        int a = (x >> (2 * R - 2)) & 1, bb = (x >> (2 * R - 1)) & 1;
        s ^= a ^ bb ^ (a & bb);
        q[x] = (uint8_t)s;
    }
}

static void add_gen_closure(void) {
    /* Build orbits under pair swaps and hyperbolic pair transpositions. */
    orbit_of = malloc(sizeof(int) * M);
    for (int i = 0; i < M; i++) orbit_of[i] = -1;
    rep = malloc(sizeof(int) * M);
    nrep = 0;
    int gens[32][16];
    int ng = 0;
    for (int i = 0; i < R; i++) {
        for (int k = 0; k < N; k++) gens[ng][k] = k;
        int a = 2 * i, b = 2 * i + 1;
        gens[ng][a] = b; gens[ng][b] = a;
        ng++;
    }
    for (int i = 0; i < R - 2; i++) {
        for (int k = 0; k < N; k++) gens[ng][k] = k;
        gens[ng][2 * i] = 2 * (i + 1);
        gens[ng][2 * i + 1] = 2 * (i + 1) + 1;
        gens[ng][2 * (i + 1)] = 2 * i;
        gens[ng][2 * (i + 1) + 1] = 2 * i + 1;
        ng++;
    }
    int *stack = malloc(sizeof(int) * M);
    for (int mask = 1; mask < M; mask++) {
        if (wt(mask) > D || orbit_of[mask] >= 0) continue;
        int sp = 0;
        stack[sp++] = mask;
        orbit_of[mask] = nrep;
        int best = mask;
        while (sp) {
            int x = stack[--sp];
            if (x < best) best = x;
            for (int g = 0; g < ng; g++) {
                int y = apply_map(x, gens[g]);
                if (orbit_of[y] < 0) {
                    orbit_of[y] = nrep;
                    stack[sp++] = y;
                }
            }
        }
        rep[nrep++] = best;
    }
    free(stack);
}

static void eval_b(void) {
    memset(b, 0, M);
    for (int i = 0; i < nmon; i++) {
        int m = mons[i];
        int c = assign[orbit_of[m]];
        if (!c) continue;
        int freebits = (M - 1) ^ m;
        for (int s = freebits;; s = (s - 1) & freebits) {
            int x = s | m;
            int v = b[x] + c;
            b[x] = (uint8_t)(v >= 3 ? v - 3 : v);
            if (!s) break;
        }
    }
}

static int zeros_on_Z(void) {
    int z = 0;
    for (int x = 1; x < M; x++) if (!q[x] && !b[x]) z++;
    return z;
}

static int dfs(int k) {
    if (k == nrep) {
        nodes++;
        eval_b();
        return zeros_on_Z() == 0;
    }
    for (int c = 0; c < 3; c++) {
        assign[k] = c;
        /* partial prune: after fixing this orbit, recompute b and see? expensive.
           For D=3, nrep<=11, full enum is only 3^11. */
        if (dfs(k + 1)) return 1;
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: dell_orbit R D\n");
        return 1;
    }
    R = atoi(argv[1]); D = atoi(argv[2]);
    N = 2 * R; M = 1 << N;
    q = calloc(M, 1); b = calloc(M, 1);
    build_q();
    add_gen_closure();
    mons = malloc(sizeof(int) * M);
    nmon = 0;
    for (int m = 1; m < M; m++) if (wt(m) <= D) mons[nmon++] = m;
    assign = calloc(nrep, sizeof(int));
    fprintf(stderr, "R=%d D=%d orbits=%d mons=%d\n", R, D, nrep, nmon);
    nodes = 0;
    int sat = dfs(0);
    if (!sat) {
        printf("UNSAT_INVARIANT nodes=%lld\n", nodes);
        return 3;
    }
    eval_b();
    printf("SAT_INVARIANT\n");
    for (int x = 0; x < M; x++) printf("%d", b[x]);
    printf("\n");
    printf("coeffs");
    for (int i = 0; i < nrep; i++) printf(" %d:%d", rep[i], assign[i]);
    printf("\n");
    return 0;
}
