/* Square-form local search and low-degree exhaustive DFS over F3.
 *
 * d_3^sq: least deg b with b(0)=0 and b(x) in {1,2} on Z\{0}.
 *
 * Modes:
 *   local  N D seed restarts   — stochastic search for a witness
 *   dfs2   N                   — exhaustive D=2 (same recurrence as prior DFS)
 *   dfs3   N                   — exhaustive D=3 only for N<=8
 *
 * Input q on stdin as a bitstring of length 2^N, or generated internally
 * when the family flag is given:
 *   ./sq_local local parity 12 3 1 200
 *
 * Compile: gcc -O3 -std=c11 -o sq_local sq_local.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int N, M, D;
static uint8_t *q;      /* 1 if q(x)=1, 0 if zero */
static uint8_t *b;      /* values of candidate */
static int *coeff;      /* ANF coefficients, index = mask */
static int nmon;
static int *mons;

static uint64_t rng_state = 1;
static uint64_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return rng_state;
}

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static void build_mons(int n, int d) {
    nmon = 0;
    int cap = 1 << n;
    mons = malloc(sizeof(int) * cap);
    for (int m = 1; m < cap; m++)
        if (wt(m) <= d) mons[nmon++] = m;
}

static void eval_from_coeff(void) {
    /* b(x) = sum_{m subset x} coeff[m], coeff[0]=0 */
    memset(b, 0, M);
    for (int i = 0; i < nmon; i++) {
        int m = mons[i];
        int c = coeff[m];
        if (!c) continue;
        /* add c to every x that contains m */
        int freebits = ((M - 1) ^ m);
        for (int s = freebits;; s = (s - 1) & freebits) {
            int x = s | m;
            int v = b[x] + c;
            b[x] = (uint8_t)(v >= 3 ? v - 3 : v);
            if (s == 0) break;
        }
    }
}

static int zeros_on_Z(void) {
    int z = 0;
    for (int x = 1; x < M; x++)
        if (!q[x] && b[x] == 0) z++;
    return z;
}

static void random_coeff(void) {
    memset(coeff, 0, sizeof(int) * M);
    for (int i = 0; i < nmon; i++)
        coeff[mons[i]] = (int)(rnd() % 3);
}

static int local_search(int restarts, int steps) {
    int best = M;
    int *bestc = calloc(M, sizeof(int));
    for (int r = 0; r < restarts; r++) {
        random_coeff();
        eval_from_coeff();
        int cur = zeros_on_Z();
        for (int s = 0; s < steps && cur; s++) {
            int mi = (int)(rnd() % nmon);
            int m = mons[mi];
            int old = coeff[m];
            int neu = (old + 1 + (int)(rnd() % 2)) % 3;
            coeff[m] = neu;
            eval_from_coeff();
            int nxt = zeros_on_Z();
            if (nxt <= cur || (rnd() % 20) == 0) {
                cur = nxt;
            } else {
                coeff[m] = old;
            }
        }
        eval_from_coeff();
        cur = zeros_on_Z();
        if (cur < best) {
            best = cur;
            memcpy(bestc, coeff, sizeof(int) * M);
            fprintf(stderr, "restart %d best_zeros=%d\n", r, best);
        }
        if (best == 0) break;
    }
    memcpy(coeff, bestc, sizeof(int) * M);
    eval_from_coeff();
    free(bestc);
    return zeros_on_Z();
}

/* exhaustive D=2 DFS, copied in spirit from the Wave 4 engine */
static int a1[32], a2[32][32];
static int *bv;
static long long nodes;
static int dfs2(int k) {
    if (k == N) return 1;
    int nv = k + 1;
    long long tot = 1;
    for (int i = 0; i < nv; i++) tot *= 3;
    for (long long c = 0; c < tot; c++) {
        long long t = c;
        a1[k] = (int)(t % 3); t /= 3;
        for (int i = 0; i < k; i++) { a2[i][k] = (int)(t % 3); t /= 3; }
        nodes++;
        int ok = 1, base = 1 << k;
        for (int y = 0; y < base && ok; y++) {
            int s = bv[y] + a1[k];
            for (int i = 0; i < k; i++) if (y >> i & 1) s += a2[i][k];
            s %= 3;
            bv[y | base] = s;
            if (!q[y | base] && s == 0) ok = 0;
        }
        if (ok && dfs2(k + 1)) return 1;
    }
    return 0;
}

static void fill_family(const char *fam, int n, int drop_antipode) {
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
    } else {
        fprintf(stderr, "unknown family\n");
        exit(1);
    }
    if (drop_antipode) q[M - 1] = 1; /* remove 1^N from Z if it was a zero */
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: sq_local local|dfs2 FAM N [D restarts steps seed drop]\n");
        return 1;
    }
    const char *mode = argv[1];
    const char *fam = argv[2];
    int n = atoi(argv[3]);
    int drop = 0;
    if (!strcmp(mode, "local")) {
        D = atoi(argv[4]);
        int restarts = atoi(argv[5]);
        int steps = atoi(argv[6]);
        rng_state = argc > 7 ? strtoull(argv[7], NULL, 10) : 1;
        drop = argc > 8 ? atoi(argv[8]) : 0;
        fill_family(fam, n, drop);
        b = calloc(M, 1);
        coeff = calloc(M, sizeof(int));
        build_mons(N, D);
        int z = local_search(restarts, steps);
        if (z == 0) {
            printf("SAT zeros=0\n");
            for (int x = 0; x < M; x++) printf("%d", b[x]);
            printf("\n");
            return 0;
        }
        printf("FAIL zeros=%d\n", z);
        return 2;
    }
    if (!strcmp(mode, "dfs2")) {
        drop = argc > 4 ? atoi(argv[4]) : 0;
        fill_family(fam, n, drop);
        bv = calloc(M, sizeof(int));
        nodes = 0;
        int r = dfs2(0);
        printf("%s nodes=%lld\n", r ? "SAT" : "UNSAT", nodes);
        return r ? 0 : 3;
    }
    fprintf(stderr, "bad mode\n");
    return 1;
}
