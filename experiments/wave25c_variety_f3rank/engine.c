/* Wave 25C engine: F2 varieties, exact F3 origin-separator degree, ranks.
 *
 *   gcc -O3 -std=c11 -o engine engine.c
 *   ./engine selftest
 *   ./engine degree N     < anf
 *   ./engine stats N      < anf
 *   ./engine batch N      < many anf lines
 *   ./engine dual N K     < anf     # dual through degree K, or NONE
 *
 * ANF: comma-separated positive monomial masks, no constant term.
 */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 24
#define MAXMON 25000

static void die(const char *msg) {
    fprintf(stderr, "ENGINE_FAIL %s\n", msg);
    exit(1);
}

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static uint8_t sub3(uint8_t a, uint8_t b) {
    int v = (int)a - (int)b;
    return (uint8_t)(v < 0 ? v + 3 : v);
}

static void anf_to_eval(uint8_t *a, int n) {
    int m = 1 << n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int mask = 0; mask < m; ++mask)
            if (mask & bit) a[mask] ^= a[mask ^ bit];
    }
}

static void parse_anf_line(char *line, uint8_t *anf, int n, int *deg_out) {
    int m = 1 << n;
    memset(anf, 0, (size_t)m);
    int deg = 0;
    char *p = line;
    while (*p == ' ' || *p == '\t') ++p;
    if (*p == '\0' || *p == '\n') { *deg_out = 0; return; }
    while (*p && *p != '\n') {
        char *end = NULL;
        long v = strtol(p, &end, 10);
        if (end == p) die("bad ANF token");
        if (v <= 0 || v >= m) die("ANF mask out of range or constant term");
        anf[v] ^= 1;
        int w = popcnt((int)v);
        if (w > deg) deg = w;
        p = end;
        while (*p == ',' || *p == ' ') ++p;
    }
    *deg_out = deg;
}

static int fill_mons(int n, int K, int *mons) {
    int c = 0, m = 1 << n;
    for (int w = 0; w <= K; ++w)
        for (int s = 0; s < m; ++s)
            if (popcnt(s) == w) mons[c++] = s;
    return c;
}

static int zeros_count(const uint8_t *Qv, int n) {
    int m = 1 << n, z = 0;
    for (int x = 0; x < m; ++x) z += (Qv[x] == 0);
    return z;
}

static int collect_zeros(const uint8_t *Qv, int n, int *z) {
    int m = 1 << n, nz = 0;
    for (int x = 0; x < m; ++x)
        if (Qv[x] == 0) z[nz++] = x;
    return nz;
}

/* Forward elimination on augmented nz x (cols+1) matrix over F3.
   Returns 1 if consistent, 0 if not. Optionally writes a dual combination. */
static int solve_separator(const int *z, int nz, int n, int K,
                           uint8_t *dual_or_null) {
    int mons[MAXMON];
    int cols = fill_mons(n, K, mons);
    if (cols > MAXMON) die("too many monomials");
    int aug = cols + 1;
    uint8_t *A = (uint8_t *)calloc((size_t)nz * (size_t)aug, 1);
    /* Track row combinations if dual requested: too heavy; dual extracted separately. */
    (void)dual_or_null;
    if (!A) die("oom sep");
    for (int r = 0; r < nz; ++r) {
        int x = z[r];
        uint8_t *row = A + (size_t)r * aug;
        for (int c = 0; c < cols; ++c)
            row[c] = ((x & mons[c]) == mons[c]) ? 1 : 0;
        row[cols] = (x == 0) ? 1 : 0;
    }
    int rowi = 0;
    for (int c = 0; c < cols && rowi < nz; ++c) {
        int sel = -1;
        for (int r = rowi; r < nz; ++r)
            if (A[(size_t)r * aug + c]) { sel = r; break; }
        if (sel < 0) continue;
        if (sel != rowi) {
            uint8_t *a = A + (size_t)rowi * aug;
            uint8_t *b = A + (size_t)sel * aug;
            for (int j = c; j < aug; ++j) {
                uint8_t tmp = a[j]; a[j] = b[j]; b[j] = tmp;
            }
        }
        uint8_t *prow = A + (size_t)rowi * aug;
        if (prow[c] == 2) {
            for (int j = c; j < aug; ++j)
                prow[j] = (uint8_t)((prow[j] * 2) % 3);
        }
        for (int r = rowi + 1; r < nz; ++r) {
            uint8_t *row = A + (size_t)r * aug;
            uint8_t f = row[c];
            if (!f) continue;
            if (f == 1) {
                for (int j = c; j < aug; ++j) row[j] = sub3(row[j], prow[j]);
            } else {
                for (int j = c; j < aug; ++j) {
                    uint8_t twice = (uint8_t)((prow[j] * 2) % 3);
                    row[j] = sub3(row[j], twice);
                }
            }
        }
        rowi++;
    }
    int ok = 1;
    for (int r = rowi; r < nz; ++r) {
        uint8_t *row = A + (size_t)r * aug;
        int all0 = 1;
        for (int c = 0; c < cols; ++c)
            if (row[c]) { all0 = 0; break; }
        if (all0 && row[cols]) { ok = 0; break; }
    }
    free(A);
    return ok;
}

static int origin_degree_from_zeros(const int *z, int nz, int n, int startK) {
    if (nz <= 0 || z[0] != 0) {
        /* origin must be first if present; enforce */
    }
    int lo = startK < 0 ? 0 : startK;
    if (lo > n) lo = n;
    if (solve_separator(z, nz, n, lo, NULL)) {
        int best = lo;
        for (int K = lo - 1; K >= 0; --K) {
            if (solve_separator(z, nz, n, K, NULL)) best = K;
            else break;
        }
        return best;
    }
    for (int K = lo + 1; K <= n; ++K)
        if (solve_separator(z, nz, n, K, NULL)) return K;
    return n;
}

static int origin_degree(const uint8_t *Qv, int n, int startK) {
    int m = 1 << n;
    int *z = (int *)malloc((size_t)m * sizeof(int));
    if (!z) die("oom z");
    int nz = collect_zeros(Qv, n, z);
    /* put origin first */
    if (nz == 0 || z[0] != 0) { free(z); return -1; }
    int od = origin_degree_from_zeros(z, nz, n, startK);
    free(z);
    return od;
}

/* Dual through degree K: mu on zeros, mu(0)=1, all monomial moments 0.
   Constant moment is included, so sum mu = 0 as well. */
static int find_dual(const uint8_t *Qv, int n, int K, uint8_t *mu_out, int *z_out, int *nz_out) {
    int m = 1 << n;
    int *z = (int *)malloc((size_t)m * sizeof(int));
    int nz = collect_zeros(Qv, n, z);
    if (nz_out) *nz_out = nz;
    if (z_out) memcpy(z_out, z, (size_t)nz * sizeof(int));
    int mons[MAXMON];
    int rows = fill_mons(n, K, mons);
    /* Unknowns: mu[1..nz) with mu[0] fixed to 1, equations: sum_x mu(x) mon(x) = 0.
       Constant monomial: 1 + sum_{x!=0} mu(x) = 0. */
    int vars = nz - 1;
    int aug = vars + 1;
    uint8_t *A = (uint8_t *)calloc((size_t)rows * (size_t)aug, 1);
    if (!A) die("oom dual");
    for (int r = 0; r < rows; ++r) {
        int mon = mons[r];
        uint8_t *row = A + (size_t)r * aug;
        /* origin contribution */
        uint8_t origin = ((0 & mon) == mon) ? 1 : 0; /* always 1 for every monomial? 
            mon_T(0) = 1 iff T empty. */
        origin = (mon == 0) ? 1 : 0;
        for (int j = 0; j < vars; ++j) {
            int x = z[j + 1];
            row[j] = ((x & mon) == mon) ? 1 : 0;
        }
        /* equation: origin + A mu = 0 => A mu = -origin */
        row[vars] = origin ? 2 : 0; /* -1 = 2 in F3 */
    }
    int rowi = 0;
    int *pivot_col = (int *)malloc((size_t)rows * sizeof(int));
    for (int i = 0; i < rows; ++i) pivot_col[i] = -1;
    for (int c = 0; c < vars && rowi < rows; ++c) {
        int sel = -1;
        for (int r = rowi; r < rows; ++r)
            if (A[(size_t)r * aug + c]) { sel = r; break; }
        if (sel < 0) continue;
        if (sel != rowi) {
            for (int j = c; j < aug; ++j) {
                uint8_t tmp = A[(size_t)rowi * aug + j];
                A[(size_t)rowi * aug + j] = A[(size_t)sel * aug + j];
                A[(size_t)sel * aug + j] = tmp;
            }
        }
        uint8_t *prow = A + (size_t)rowi * aug;
        if (prow[c] == 2)
            for (int j = c; j < aug; ++j) prow[j] = (uint8_t)((prow[j] * 2) % 3);
        for (int r = 0; r < rows; ++r) {
            if (r == rowi) continue;
            uint8_t f = A[(size_t)r * aug + c];
            if (!f) continue;
            uint8_t *row = A + (size_t)r * aug;
            if (f == 1) for (int j = c; j < aug; ++j) row[j] = sub3(row[j], prow[j]);
            else for (int j = c; j < aug; ++j) row[j] = sub3(row[j], (uint8_t)((prow[j] * 2) % 3));
        }
        pivot_col[rowi] = c;
        rowi++;
    }
    int ok = 1;
    for (int r = 0; r < rows; ++r) {
        int all0 = 1;
        for (int c = 0; c < vars; ++c) if (A[(size_t)r * aug + c]) { all0 = 0; break; }
        if (all0 && A[(size_t)r * aug + vars]) { ok = 0; break; }
    }
    if (ok && mu_out) {
        memset(mu_out, 0, (size_t)nz);
        mu_out[0] = 1;
        /* free vars = 0, pivot vars from rhs */
        uint8_t *sol = (uint8_t *)calloc((size_t)vars, 1);
        for (int r = 0; r < rowi; ++r) {
            int c = pivot_col[r];
            if (c >= 0) sol[c] = A[(size_t)r * aug + vars];
        }
        for (int j = 0; j < vars; ++j) mu_out[j + 1] = sol[j];
        free(sol);
    }
    free(A); free(pivot_col); free(z);
    return ok;
}

static int max_coord_cube(const uint8_t *Qv, int n) {
    int best = 0;
    uint32_t rng = 0xC0FFEEu ^ (uint32_t)n * 17u;
    int trials = (n <= 16) ? 48 : 20;
    for (int t = 0; t < trials; ++t) {
        int order[MAXN];
        for (int i = 0; i < n; ++i) order[i] = i;
        for (int i = n - 1; i > 0; --i) {
            rng = rng * 1664525u + 1013904223u;
            int j = (int)(rng % (uint32_t)(i + 1));
            int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }
        int gens[MAXN], g = 0;
        for (int oi = 0; oi < n; ++oi) {
            int b = order[oi], dim = g + 1, ok = 1, lim = 1 << dim;
            for (int mask = 0; mask < lim; ++mask) {
                int x = 0;
                for (int k = 0; k < g; ++k) if (mask & (1 << k)) x |= 1 << gens[k];
                if (mask & (1 << g)) x |= 1 << b;
                if (Qv[x] != 0) { ok = 0; break; }
            }
            if (ok) gens[g++] = b;
        }
        if (g > best) best = g;
    }
    if (n <= 12) {
        int m = 1 << n;
        for (int S = 1; S < m; ++S) {
            int dim = popcnt(S);
            if (dim <= best) continue;
            int ok = 1;
            for (int x = S; ; x = (x - 1) & S) {
                if (Qv[x] != 0) { ok = 0; break; }
                if (x == 0) break;
            }
            if (ok) best = dim;
        }
        /* S=0 is the 0-cube, always contained if q(0)=0 */
        if (best < 0) best = 0;
        if (Qv[0] == 0 && best < 0) best = 0;
    }
    return best;
}

static int rank_f3_dense(uint8_t *A, int rows, int cols) {
    int rank = 0, rowi = 0;
    for (int c = 0; c < cols && rowi < rows; ++c) {
        int sel = -1;
        for (int r = rowi; r < rows; ++r) if (A[r * cols + c]) { sel = r; break; }
        if (sel < 0) continue;
        if (sel != rowi)
            for (int j = c; j < cols; ++j) {
                uint8_t tmp = A[rowi * cols + j];
                A[rowi * cols + j] = A[sel * cols + j];
                A[sel * cols + j] = tmp;
            }
        if (A[rowi * cols + c] == 2)
            for (int j = c; j < cols; ++j) A[rowi * cols + j] = (uint8_t)((A[rowi * cols + j] * 2) % 3);
        for (int r = rowi + 1; r < rows; ++r) {
            uint8_t f = A[r * cols + c];
            if (!f) continue;
            if (f == 1) for (int j = c; j < cols; ++j) A[r * cols + j] = sub3(A[r * cols + j], A[rowi * cols + j]);
            else for (int j = c; j < cols; ++j) A[r * cols + j] = sub3(A[r * cols + j], (uint8_t)((A[rowi * cols + j] * 2) % 3));
        }
        rank++; rowi++;
    }
    return rank;
}

static int eval_rank_f3(const int *z, int nz, int n, int K) {
    int mons[MAXMON];
    int cols = fill_mons(n, K, mons);
    if ((long long)nz * cols > 40LL * 1000 * 1000) return -1;
    uint8_t *A = (uint8_t *)calloc((size_t)nz * (size_t)cols, 1);
    if (!A) die("oom rank");
    for (int r = 0; r < nz; ++r)
        for (int c = 0; c < cols; ++c)
            A[(size_t)r * cols + c] = ((z[r] & mons[c]) == mons[c]) ? 1 : 0;
    int rk = rank_f3_dense(A, nz, cols);
    free(A);
    return rk;
}

static int sample_matrix_rank(const uint8_t *Qv, int n, int cap, int kind) {
    int m = 1 << n;
    int *z = (int *)malloc((size_t)m * sizeof(int));
    int nz = collect_zeros(Qv, n, z);
    int s = nz < cap ? nz : cap;
    uint8_t *A = (uint8_t *)calloc((size_t)s * (size_t)s, 1);
    for (int i = 0; i < s; ++i) {
        int x = (i == 0) ? 0 : z[(i * (nz / s + 1)) % nz];
        for (int j = 0; j < s; ++j) {
            int y = (j == 0) ? 0 : z[(j * (nz / s + 1)) % nz];
            int key = (kind == 0) ? (x ^ y) : (x | y);
            A[i * s + j] = (Qv[key] == 0) ? 1 : 0;
        }
    }
    int rk = rank_f3_dense(A, s, s);
    free(A); free(z);
    return rk;
}

static int face_origin_degree(const uint8_t *Qv, int n, int n0) {
    if (n0 > n) n0 = n;
    if (n0 > 12) n0 = 12;
    int m0 = 1 << n0;
    uint8_t *F = (uint8_t *)malloc((size_t)m0);
    for (int x = 0; x < m0; ++x) F[x] = Qv[x];
    int od = origin_degree(F, n0, 0);
    free(F);
    return od;
}

static void load_Q(uint8_t *anf, int n, uint8_t *out) {
    memcpy(out, anf, (size_t)1 << n);
    anf_to_eval(out, n);
}

static int selftest(void) {
    uint8_t anf[8] = {0}, ev[8];
    anf[1] = 1;
    load_Q(anf, 3, ev);
    if (zeros_count(ev, 3) != 4) die("selftest zeros");
    if (origin_degree(ev, 3, 0) != 2) die("selftest od x0");
    if (max_coord_cube(ev, 3) != 2) die("selftest cube x0");
    memset(anf, 0, 8);
    load_Q(anf, 3, ev);
    if (origin_degree(ev, 3, 0) != 3) die("selftest full cube");
    /* dual through degree 1 must exist for full 3-cube, not through degree 3 */
    uint8_t mu[8];
    if (!find_dual(ev, 3, 2, mu, NULL, NULL)) die("selftest dual K=2");
    if (find_dual(ev, 3, 3, mu, NULL, NULL)) die("selftest dual K=3");
    /* RM: degree 1 has >= 4 zeros */
    anf[1] = 1; load_Q(anf, 3, ev);
    if (zeros_count(ev, 3) < 4) die("selftest RM");
    printf("SELFTEST_OK\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) die("usage");
    if (strcmp(argv[1], "selftest") == 0) return selftest();
    if (argc < 3) die("need N");
    int N = atoi(argv[2]);
    if (N < 1 || N > MAXN) die("N range");
    int M = 1 << N;
    uint8_t *anf = (uint8_t *)malloc((size_t)M);
    uint8_t *Q = (uint8_t *)malloc((size_t)M);
    if (!anf || !Q) die("oom");
    char *line = NULL;
    size_t cap = 0;

    if (strcmp(argv[1], "batch") == 0) {
        while (getline(&line, &cap, stdin) != -1) {
            if (line[0] == '\n' || line[0] == '\0') continue;
            int deg = 0;
            parse_anf_line(line, anf, N, &deg);
            load_Q(anf, N, Q);
            if (Q[0] != 0) { printf("bad_q0\n"); continue; }
            int zc = zeros_count(Q, N);
            int cube = max_coord_cube(Q, N);
            if (N <= 12) {
                int od = origin_degree(Q, N, cube);
                printf("od %d zeros %d cube %d deg %d\n", od, zc, cube, deg);
            } else {
                int face = face_origin_degree(Q, N, 12);
                int lb = face > cube ? face : cube;
                printf("lb %d face %d zeros %d cube %d deg %d\n", lb, face, zc, cube, deg);
            }
        }
        free(anf); free(Q); free(line);
        return 0;
    }

    if (getline(&line, &cap, stdin) == -1) die("no anf");
    int deg = 0;
    parse_anf_line(line, anf, N, &deg);
    load_Q(anf, N, Q);
    if (Q[0] != 0) die("q(0)!=0");
    int zc = zeros_count(Q, N);
    int cube = max_coord_cube(Q, N);

    if (strcmp(argv[1], "degree") == 0) {
        if (N > 12) die("exact degree only N<=12");
        printf("%d\n", origin_degree(Q, N, cube));
    } else if (strcmp(argv[1], "dual") == 0) {
        if (argc < 4) die("need K");
        int K = atoi(argv[3]);
        int *z = (int *)malloc((size_t)M * sizeof(int));
        uint8_t *mu = (uint8_t *)malloc((size_t)M);
        int nz = 0;
        int ok = find_dual(Q, N, K, mu, z, &nz);
        if (!ok) printf("NONE\n");
        else {
            printf("DUAL nz %d K %d\n", nz, K);
            for (int i = 0; i < nz; ++i)
                if (mu[i]) printf("%d %d\n", z[i], mu[i]);
        }
        free(z); free(mu);
    } else if (strcmp(argv[1], "sepcheck") == 0) {
        if (argc < 4) die("need K");
        int K = atoi(argv[3]);
        int *z = (int *)malloc((size_t)M * sizeof(int));
        int nz = collect_zeros(Q, N, z);
        int ok = solve_separator(z, nz, N, K, NULL);
        printf("%s\n", ok ? "SEP" : "NOSEP");
        free(z);
    } else if (strcmp(argv[1], "stats") == 0) {
        int od = (N <= 12) ? origin_degree(Q, N, cube) : -1;
        int face = (N > 12) ? face_origin_degree(Q, N, 12) : od;
        int *z = (int *)malloc((size_t)M * sizeof(int));
        int nz = collect_zeros(Q, N, z);
        int K = 2;
        if (od > 0) K = od < 6 ? od : 6;
        else if (face > 0) K = face < 5 ? face : 5;
        int rk = -1;
        if (N <= 14 && nz <= 12000) rk = eval_rank_f3(z, nz, N, K);
        int xr = sample_matrix_rank(Q, N, 40, 0);
        int ur = sample_matrix_rank(Q, N, 40, 1);
        int rm = (deg >= N) ? 1 : (1 << (N - deg));
        printf("{\"N\":%d,\"deg\":%d,\"zeros\":%d,\"rm_min\":%d,\"cube\":%d,"
               "\"origin_degree\":%d,\"face_lb\":%d,\"eval_rank\":%d,\"eval_K\":%d,"
               "\"xor_rank\":%d,\"union_rank\":%d}\n",
               N, deg, zc, rm, cube, od, face, rk, K, xr, ur);
        free(z);
    } else die("unknown mode");
    free(anf); free(Q); free(line);
    return 0;
}
