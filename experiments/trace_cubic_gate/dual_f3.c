/* Exact F3 dual measure for origin degree, bit-packed Gaussian elimination.
 *
 * Input (stdin):
 *   N K
 *   bitstring of length 2^N for q, q[0] = 0
 * Output:
 *   DUAL <support>
 *   <mask> <weight>
 *
 * Build: gcc -O3 -std=c11 -fopenmp -o dual_f3 dual_f3.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef struct { uint64_t one, two; } Block;

static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

static int read_cell(const Block *a, int i) {
    Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}

static void write_cell(Block *a, int i, int v) {
    uint64_t bit = 1ULL << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

/* row := row - f * pivot, f in {1,2}. Same bit-parallel F3 kernel as
 * experiments/origin_interpolate.cpp. */
static void eliminate_row(Block *a, const Block *b, int len, int f) {
    int flip = (f == 2);
    for (int j = 0; j < len; j++) {
        uint64_t p = a[j].one, m = a[j].two;
        uint64_t s = flip ? b[j].one : b[j].two;
        uint64_t t = flip ? b[j].two : b[j].one;
        uint64_t z = ~(p | m), w = ~(s | t);
        a[j].one = (p & w) | (m & t) | (z & s);
        a[j].two = (m & w) | (p & s) | (z & t);
    }
}

static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        uint64_t t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

static uint32_t *monomials(int N, int K, int *outM) {
    int cap = 1;
    for (int d = 1; d <= K; d++) {
        int c = 1;
        for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
        cap += c;
    }
    uint32_t *mons = malloc((size_t)cap * sizeof(uint32_t));
    int M = 0;
    mons[M++] = 0;
    int idx[16];
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            mons[M++] = m;
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    *outM = M;
    return mons;
}

int main(void) {
    int N, K;
    if (scanf("%d %d", &N, &K) != 2) return 1;
    if (N < 1 || N > 16 || K < 0 || K > N) return 1;
    int L = 1 << N;
    char *qs = malloc((size_t)L + 2);
    if (scanf("%s", qs) != 1) return 1;
    if ((int)strlen(qs) != L || qs[0] != '0') {
        fprintf(stderr, "bad q\n");
        return 1;
    }

    uint32_t *zeros = malloc((size_t)L * sizeof(uint32_t));
    int nZ = 0;
    for (int x = 0; x < L; x++)
        if (qs[x] == '0') zeros[nZ++] = (uint32_t)x;
    if (nZ == 0 || zeros[0] != 0) {
        fprintf(stderr, "origin missing\n");
        return 1;
    }

    int M = 0;
    uint32_t *mons = monomials(N, K, &M);
    int vars = nZ;             /* column vars is the RHS */
    int width = vars + 1;
    int len = (width + 63) >> 6;

    Block *A = calloc((size_t)M * (size_t)len, sizeof(Block));
    if (!A) {
        fprintf(stderr, "oom\n");
        return 1;
    }
    for (int e = 0; e < M; e++) {
        Block *row = A + (size_t)e * len;
        uint32_t m = mons[e];
        for (int v = 1; v < nZ; v++)
            if ((zeros[v] & m) == m) write_cell(row, v, 1);
        if (m == 0) write_cell(row, vars, 2);
    }

    int rank = 0;
    int *where = malloc((size_t)vars * sizeof(int));
    for (int c = 0; c < vars; c++) where[c] = -1;

    for (int col = 1; col < vars && rank < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (read_cell(A + (size_t)r * len, col)) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A + (size_t)piv * len;
            Block *rr = A + (size_t)rank * len;
            for (int j = 0; j < len; j++) {
                Block tmp = rp[j];
                rp[j] = rr[j];
                rr[j] = tmp;
            }
        }
        Block *prow = A + (size_t)rank * len;
        if (read_cell(prow, col) == 2) scale2(prow, len);

#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            Block *row = A + (size_t)r * len;
            int f = read_cell(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        where[col] = rank++;
    }

    for (int r = 0; r < M; r++) {
        Block *row = A + (size_t)r * len;
        int nz = 0;
        for (int c = 1; c < vars; c++)
            if (read_cell(row, c)) { nz = 1; break; }
        if (!nz && read_cell(row, vars)) {
            fprintf(stderr, "NO_DUAL N=%d K=%d zeros=%d mons=%d\n", N, K, nZ, M);
            return 2;
        }
    }

    uint8_t *mu = calloc((size_t)nZ, 1);
    mu[0] = 1;
    for (int c = 1; c < vars; c++)
        if (where[c] >= 0)
            mu[c] = (uint8_t)read_cell(A + (size_t)where[c] * len, vars);

    for (int e = 0; e < M; e++) {
        int s = 0;
        for (int v = 0; v < nZ; v++)
            if ((zeros[v] & mons[e]) == mons[e]) s += mu[v];
        if (mod3(s) != 0) {
            fprintf(stderr, "SELF_CHECK_FAIL mon=%u\n", mons[e]);
            return 3;
        }
    }

    int supp = 0;
    for (int v = 0; v < nZ; v++) if (mu[v]) supp++;
    printf("DUAL %d\n", supp);
    for (int v = 0; v < nZ; v++)
        if (mu[v]) printf("%u %u\n", zeros[v], mu[v]);

    free(A); free(where); free(mu); free(mons); free(zeros); free(qs);
    return 0;
}
