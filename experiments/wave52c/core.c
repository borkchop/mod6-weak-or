/* Wave 52C kernels: symmetric covering search, F2 rank, zero-subspace dimension.
 * Compile: gcc -O3 -march=native -o core core.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    /* Lucas via successive division, fine for n <= 200. */
    int res = 1;
    while (n > 0 || k > 0) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        /* small binomial */
        int num = 1, den = 1;
        for (int i = 0; i < ki; i++) {
            num *= (ni - i);
            den *= (i + 1);
        }
        res = (res * (num / den)) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int eval_bin(const int *c, int d, int s, int p) {
    int acc = 0;
    for (int k = 1; k <= d; k++) {
        if (c[k]) acc += c[k] * binom_mod(s, k, p);
    }
    return acc % p;
}

/* Exhaustive max cover length for equal degree d, weights scanned up to limit. */
static void symmetric_best(int d, int limit) {
    int best = 0;
    int bh[16] = {0}, bf[16] = {0};
    int h[16] = {0}, f[16] = {0};
    long long total2 = 1, total3 = 1;
    for (int i = 0; i < d; i++) { total2 *= 2; total3 *= 3; }
    for (long long m2 = 1; m2 < total2; m2++) {
        long long t = m2;
        for (int k = 1; k <= d; k++) { h[k] = (int)(t % 2); t /= 2; }
        for (long long m3 = 1; m3 < total3; m3++) {
            t = m3;
            for (int k = 1; k <= d; k++) { f[k] = (int)(t % 3); t /= 3; }
            int w = 0;
            for (int s = 1; s <= limit; s++) {
                if (eval_bin(h, d, s, 2) == 0 && eval_bin(f, d, s, 3) == 0) break;
                w = s;
            }
            if (w > best) {
                best = w;
                memcpy(bh, h, sizeof(h));
                memcpy(bf, f, sizeof(f));
            }
        }
    }
    printf("W %d %d h", d, best);
    for (int k = 0; k <= d; k++) printf(" %d", bh[k]);
    printf(" F");
    for (int k = 0; k <= d; k++) printf(" %d", bf[k]);
    printf("\n");
}

static int f2_rank(uint8_t *a, int n) {
    int rank = 0, row = 0;
    for (int c = 0; c < n && row < n; c++) {
        int piv = -1;
        for (int r = row; r < n; r++) if (a[r * n + c]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = 0; j < n; j++) {
                uint8_t tmp = a[row * n + j];
                a[row * n + j] = a[piv * n + j];
                a[piv * n + j] = tmp;
            }
        }
        for (int r = 0; r < n; r++) if (r != row && a[r * n + c]) {
            for (int j = 0; j < n; j++) a[r * n + j] ^= a[row * n + j];
        }
        rank++;
        row++;
    }
    return rank;
}

/* Zero-subspace search. zero[x] = 1 iff h(x) = 0. */
static int g_n, g_best, g_nodes, g_limit, g_hit;
static uint8_t *g_zero;

static void dfs(int *span, int span_sz, int dim, int start) {
    if (g_hit) return;
    g_nodes++;
    if (g_nodes > g_limit) { g_hit = 1; return; }
    if (dim > g_best) g_best = dim;
    int N = 1 << g_n;
    for (int v = start; v < N; v++) {
        if (!g_zero[v]) continue;
        int in = 0;
        for (int i = 0; i < span_sz; i++) if (span[i] == v) { in = 1; break; }
        if (in) continue;
        int ok = 1;
        for (int i = 0; i < span_sz; i++) {
            if (!g_zero[span[i] ^ v]) { ok = 0; break; }
        }
        if (!ok) continue;
        int base = span_sz;
        for (int i = 0; i < base; i++) span[span_sz++] = span[i] ^ v;
        dfs(span, span_sz, dim + 1, v + 1);
        if (g_hit) return;
    }
}

static void max_zero_subspace(int n, const char *path, int limit) {
    if (n > 16) { fprintf(stderr, "n too big\n"); exit(1); }
    int N = 1 << n;
    g_zero = calloc(N, 1);
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror(path); exit(1); }
    if ((int)fread(g_zero, 1, N, fp) != N) { fprintf(stderr, "short read\n"); exit(1); }
    fclose(fp);
    if (!g_zero[0]) { fprintf(stderr, "origin not zero\n"); exit(1); }
    int *span = malloc(sizeof(int) * N);
    span[0] = 0;
    g_n = n; g_best = 0; g_nodes = 0; g_limit = limit; g_hit = 0;
    dfs(span, 1, 0, 1);
    printf("SUBSPACE %d exact %d nodes %d\n", g_best, g_hit ? 0 : 1, g_nodes);
    free(span);
    free(g_zero);
}

/* Quadratic symplectic rank from a value table: Moebius, then polar rank. */
static void quad_rank(int n, const char *path) {
    int N = 1 << n;
    uint8_t *a = calloc(N, 1);
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror(path); exit(1); }
    if ((int)fread(a, 1, N, fp) != N) { fprintf(stderr, "short read\n"); exit(1); }
    fclose(fp);
    for (int i = 0; i < n; i++) {
        int step = 1 << i;
        for (int mask = 0; mask < N; mask++) if (mask & step) a[mask] ^= a[mask ^ step];
    }
    int deg = 0;
    for (int mask = 0; mask < N; mask++) if (a[mask]) {
        int b = __builtin_popcount((unsigned)mask);
        if (b > deg) deg = b;
    }
    uint8_t *B = calloc(n * n, 1);
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        int mask = (1 << i) | (1 << j);
        if (a[mask]) { B[i * n + j] = 1; B[j * n + i] = 1; }
    }
    int rk = f2_rank(B, n);
    printf("RANK deg %d symprank %d\n", deg, rk);
    free(a); free(B);
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: core W d limit | SUB path n limit | RANK path n\n");
        return 1;
    }
    if (strcmp(argv[1], "W") == 0) {
        symmetric_best(atoi(argv[2]), atoi(argv[3]));
        return 0;
    }
    if (strcmp(argv[1], "SUB") == 0) {
        max_zero_subspace(atoi(argv[3]), argv[2], atoi(argv[4]));
        return 0;
    }
    if (strcmp(argv[1], "RANK") == 0) {
        quad_rank(atoi(argv[3]), argv[2]);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
