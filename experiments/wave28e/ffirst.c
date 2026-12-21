/* F-first solver: given a degree-<=d F over F3, decide whether any
 * degree-<=d q over F2 equals 1 on every nonzero zero of F.
 *
 * Build: gcc -O3 -fopenmp -std=c11 -o /tmp/wave28e_ffirst experiments/wave28e/ffirst.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <omp.h>

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static void mobius_f2(uint8_t *a, int n) {
    size_t L = 1ull << n;
    for (int i = 0; i < n; i++) {
        size_t bit = 1ull << i;
#pragma omp parallel for schedule(static)
        for (size_t m = 0; m < L; m++)
            if (m & bit) a[m] ^= a[m ^ bit];
    }
}
static void mobius_f3(uint8_t *a, int n) {
    size_t L = 1ull << n;
    for (int i = 0; i < n; i++) {
        size_t bit = 1ull << i;
#pragma omp parallel for schedule(static)
        for (size_t m = 0; m < L; m++)
            if (m & bit) {
                int v = a[m] + a[m ^ bit];
                a[m] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
    }
}

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int num = 1, den = 1;
        for (int i = 0; i < ki; i++) { num *= (ni - i); den *= (i + 1); }
        res = (res * (num / den)) % p;
        n /= p; k /= p;
    }
    return res;
}

static void set_sym_f3(uint8_t *anf, int n, const int *c, int d) {
    size_t L = 1ull << n;
    memset(anf, 0, L);
    for (size_t m = 1; m < L; m++) {
        int pc = __builtin_popcountll(m);
        if (pc <= d) anf[m] = (uint8_t)(c[pc] % 3);
    }
}
static void set_sym_f2(uint8_t *anf, int n, const int *c, int d) {
    size_t L = 1ull << n;
    memset(anf, 0, L);
    for (size_t m = 1; m < L; m++) {
        int pc = __builtin_popcountll(m);
        if (pc <= d) anf[m] = (uint8_t)(c[pc] & 1);
    }
}

/* column index of every monomial of degree 1..d, else -1 */
static int *build_index(int n, int d, uint32_t *mons, int *Mout) {
    size_t L = 1ull << n;
    int *idx = malloc(sizeof(int) * L);
    if (!idx) { fprintf(stderr, "oom idx\n"); exit(1); }
    for (size_t m = 0; m < L; m++) idx[m] = -1;
    int M = 0;
    for (size_t m = 1; m < L; m++) {
        if (__builtin_popcountll(m) <= d) {
            idx[m] = M;
            mons[M++] = (uint32_t)m;
        }
    }
    *Mout = M;
    return idx;
}

static void row_from_point(uint64_t *row, int words, uint32_t x, int d, const int *idx) {
    memset(row, 0, sizeof(uint64_t) * words);
    int bits[32], nb = 0;
    for (int i = 0; i < 32; i++) if (x & (1u << i)) bits[nb++] = i;
    for (int i = 0; i < nb; i++) {
        int c = idx[1u << bits[i]];
        if (c >= 0) row[c >> 6] |= 1ull << (c & 63);
    }
    if (d >= 2) for (int i = 0; i < nb; i++)
        for (int j = i + 1; j < nb; j++) {
            int c = idx[(1u << bits[i]) | (1u << bits[j])];
            if (c >= 0) row[c >> 6] |= 1ull << (c & 63);
        }
    if (d >= 3) for (int i = 0; i < nb; i++)
        for (int j = i + 1; j < nb; j++)
            for (int k = j + 1; k < nb; k++) {
                int c = idx[(1u << bits[i]) | (1u << bits[j]) | (1u << bits[k])];
                if (c >= 0) row[c >> 6] |= 1ull << (c & 63);
            }
    if (d >= 4) for (int i = 0; i < nb; i++)
        for (int j = i + 1; j < nb; j++)
            for (int k = j + 1; k < nb; k++)
                for (int l = k + 1; l < nb; l++) {
                    int c = idx[(1u << bits[i]) | (1u << bits[j]) | (1u << bits[k]) | (1u << bits[l])];
                    if (c >= 0) row[c >> 6] |= 1ull << (c & 63);
                }
}

static int add_equation(uint64_t *row, int rhs, int words, int M,
                        uint64_t *piv, uint8_t *prhs, int *pcol, int *rank) {
    for (int r = 0; r < *rank; r++) {
        int c = pcol[r];
        if ((row[c >> 6] >> (c & 63)) & 1ull) {
            uint64_t *prow = piv + (size_t)r * words;
            for (int w = 0; w < words; w++) row[w] ^= prow[w];
            rhs ^= prhs[r];
        }
    }
    int pivot = -1;
    for (int w = 0; w < words; w++) if (row[w]) { pivot = (w << 6) + __builtin_ctzll(row[w]); break; }
    if (pivot < 0 || pivot >= M) return rhs ? -1 : 0;
    for (int r = 0; r < *rank; r++) {
        uint64_t *prow = piv + (size_t)r * words;
        if ((prow[pivot >> 6] >> (pivot & 63)) & 1ull) {
            for (int w = 0; w < words; w++) prow[w] ^= row[w];
            prhs[r] ^= (uint8_t)rhs;
        }
    }
    memcpy(piv + (size_t)(*rank) * words, row, sizeof(uint64_t) * words);
    prhs[*rank] = (uint8_t)rhs;
    pcol[*rank] = pivot;
    (*rank)++;
    return 1;
}

static void extract_q(uint8_t *out_q, size_t L, int M, int words, int rank,
                      uint64_t *piv, uint8_t *prhs, int *pcol, uint32_t *mons) {
    uint8_t *sol = calloc(M, 1);
    for (int r = rank - 1; r >= 0; r--) {
        int c = pcol[r];
        int rhs = prhs[r];
        uint64_t *prow = piv + (size_t)r * words;
        for (int j = c + 1; j < M; j++)
            if ((prow[j >> 6] >> (j & 63)) & 1ull) rhs ^= sol[j];
        sol[c] = (uint8_t)(rhs & 1);
    }
    memset(out_q, 0, L);
    for (int j = 0; j < M; j++) out_q[mons[j]] = sol[j];
    free(sol);
}

/* Returns 1 if solvable. Writes q ANF if out_q non-NULL.
 * Exact: a reported failure is an F2 contradiction, not a timeout. */
static int solve_q(const uint8_t *ftt, int n, int d, uint8_t *out_q, long long *zeros_out, int *rank_out) {
    size_t L = 1ull << n;
    uint32_t *mons = malloc(sizeof(uint32_t) * L);
    int M = 0;
    int *idx = build_index(n, d, mons, &M);
    int words = (M + 63) / 64;
    uint64_t *piv = calloc((size_t)M * (size_t)words, 8);
    uint8_t *prhs = calloc(M, 1);
    int *pcol = malloc(sizeof(int) * M);
    uint64_t *row = malloc(sizeof(uint64_t) * words);
    uint8_t *qt = malloc(L);
    int rank = 0;
    long long zeros = 0;
    int ok = 1;

    for (size_t x = 1; x < L; x++) if (ftt[x] == 0) zeros++;

    /* High-weight zeros first: they involve more monomials and raise rank sooner. */
    for (size_t x = L - 1; x >= 1; x--) {
        if (ftt[x] != 0) continue;
        row_from_point(row, words, (uint32_t)x, d, idx);
        int st = add_equation(row, 1, words, M, piv, prhs, pcol, &rank);
        if (st < 0) { ok = 0; break; }
        if (rank == M) break;
    }

    int guard = 0;
    while (ok && out_q && guard++ < M + 2) {
        extract_q(out_q, L, M, words, rank, piv, prhs, pcol, mons);
        memcpy(qt, out_q, L);
        mobius_f2(qt, n);
        size_t miss = 0;
        int added = 0;
        for (size_t x = 1; x < L; x++) {
            if (ftt[x] == 0 && qt[x] == 0) {
                miss++;
                if (added < 64) {
                    row_from_point(row, words, (uint32_t)x, d, idx);
                    int st = add_equation(row, 1, words, M, piv, prhs, pcol, &rank);
                    if (st < 0) { ok = 0; break; }
                    if (st > 0) added++;
                }
            }
        }
        if (!ok) break;
        if (miss == 0) break;
        if (added == 0) { ok = 0; break; } /* misses implied but violated: impossible if extract is right; treat as fail */
        if (guard > M + 1) { ok = 0; break; }
    }

    if (zeros_out) *zeros_out = zeros;
    if (rank_out) *rank_out = rank;
    free(mons); free(idx); free(piv); free(prhs); free(pcol); free(row); free(qt);
    return ok;
}

static long long count_bad(const uint8_t *qanf, const uint8_t *fanf, int n) {
    size_t L = 1ull << n;
    uint8_t *qt = malloc(L), *ft = malloc(L);
    memcpy(qt, qanf, L); memcpy(ft, fanf, L);
    mobius_f2(qt, n); mobius_f3(ft, n);
    long long bad = 0;
    for (size_t x = 1; x < L; x++) if (qt[x] == 0 && ft[x] == 0) bad++;
    free(qt); free(ft);
    return bad;
}

static void try_F(const char *name, uint8_t *fanf, int n, int d) {
    size_t L = 1ull << n;
    uint8_t *ft = malloc(L);
    uint8_t *q = malloc(L);
    memcpy(ft, fanf, L);
    double t0 = now_sec();
    mobius_f3(ft, n);
    long long zeros = 0; int rank = 0;
    int ok = solve_q(ft, n, d, q, &zeros, &rank);
    double t1 = now_sec();
    printf("FFIRST %s N=%d d=%d zeros=%lld rank=%d solvable=%d time=%.2fs\n",
           name, n, d, zeros, rank, ok, t1 - t0);
    if (ok) {
        long long bad = count_bad(q, fanf, n);
        printf("  SOLVED bad=%lld\n", bad);
        if (bad == 0) printf("WITNESS %s\n", name);
    }
    fflush(stdout);
    free(ft); free(q);
}

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 28;
    int d = argc > 2 ? atoi(argv[2]) : 3;
    size_t L = 1ull << n;
    uint8_t *f = calloc(L, 1);

    /* sanity: at N=27 the symmetric F must admit the symmetric q */
    if (argc > 3 && !strcmp(argv[3], "sanity")) {
        int fc[8] = {0, 0, 2, 1};
        set_sym_f3(f, n, fc, 3);
        char name[64];
        snprintf(name, sizeof name, "sym021_N%d", n);
        try_F(name, f, n, d);
        free(f);
        return 0;
    }

    /* symmetric F catalogue, all nonzero coefficient tuples for small d */
    if (d <= 3) {
        int fc[8];
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                for (int c = 0; c < 3; c++) {
                    if (a == 0 && b == 0 && c == 0) continue;
                    fc[0] = 0; fc[1] = a; fc[2] = b; fc[3] = c;
                    /* skip pure zero */
                    set_sym_f3(f, n, fc, 3);
                    char name[64];
                    snprintf(name, sizeof name, "symF_%d%d%d", a, b, c);
                    try_F(name, f, n, d);
                }
    }

    /* cyclic cubic F with a few coefficient patterns */
    for (int dist = 1; dist <= 4; dist++) {
        memset(f, 0, L);
        for (int i = 0; i < n; i++) {
            int x = i, y = (i + dist) % n, z = (i + 2 * dist) % n;
            if (x == y || y == z || x == z) continue;
            uint32_t m = (1u << x) | (1u << y) | (1u << z);
            f[m] = 1;
            f[(1u << i) | (1u << y)] = 2;
            f[1u << i] = 1;
        }
        char name[64];
        snprintf(name, sizeof name, "cyc_d%d", dist);
        try_F(name, f, n, d);
    }

    free(f);
    return 0;
}
