/* Exact F3 ranks, origin-span tests, dual measures, and disjoint cubes.
 * Build: gcc -O3 -std=c11 dual_engine.c -o dual_engine
 *
 * Commands:
 *   rank N K npts p0 p1 ...
 *   span N K npts p0 p1 ...     # points include origin; 1 if 0-eval in span of others
 *   dual N K npts p0 p1 ...     # solve mu on the listed points, mu(0)=1
 *   cube N allowed_bits         # largest disjoint cube in allowed\{0}, origin implicit
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static int binom_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static int monomial_count(int n, int k) {
    int s = 0;
    for (int d = 0; d <= k && d <= n; d++) s += binom_small(n, d);
    return s;
}

static uint32_t *monomials(int n, int k, int *Mout) {
    int M = monomial_count(n, k);
    uint32_t *mons = malloc((size_t)M * sizeof(uint32_t));
    int idx[16];
    int t = 0;
    mons[t++] = 0;
    for (int d = 1; d <= k && d <= n; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            mons[t++] = m;
            int p = d - 1;
            while (p >= 0 && idx[p] == n - d + p) p--;
            if (p < 0) break;
            idx[p]++;
            for (int i = p + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    *Mout = M;
    return mons;
}

/* Row-reduce columns given as evaluation vectors of length M.
 * Returns rank. If kernel_out != NULL, writes one kernel vector with
 * coord0 = 1 if possible, else leaves *found = 0.
 */
/* Incremental F3 rank. Basis rows are kept in echelon form; old rows are not
 * rewritten, which is enough for rank and span tests. */
static int column_rank_and_dual(int M, int npts, uint8_t *cols, int origin_index,
                                uint8_t *mu_out, int *found) {
    uint8_t *basis = calloc((size_t)M * (size_t)M, 1);
    int *piv = malloc((size_t)M * sizeof(int));
    int rank = 0;
    uint8_t *col = malloc((size_t)M);
    (void)origin_index;
    (void)mu_out;
    (void)found;
    for (int c = 0; c < npts; c++) {
        memcpy(col, cols + (size_t)c * M, (size_t)M);
        for (int r = 0; r < rank; r++) {
            int p = piv[r];
            int f = col[p];
            if (!f) continue;
            uint8_t *b = basis + (size_t)r * M;
            for (int i = p; i < M; i++)
                col[i] = (uint8_t)mod3(col[i] - f * b[i]);
        }
        int p = -1;
        for (int i = 0; i < M; i++)
            if (col[i]) { p = i; break; }
        if (p < 0) continue;
        if (col[p] == 2)
            for (int i = p; i < M; i++) col[i] = (uint8_t)mod3(2 * col[i]);
        memcpy(basis + (size_t)rank * M, col, (size_t)M);
        piv[rank] = p;
        rank++;
        if (rank == M) break;
    }
    free(basis);
    free(piv);
    free(col);
    return rank;
}

static uint8_t *eval_columns(int n, int k, int npts, const uint32_t *pts, int *Mout) {
    int M;
    uint32_t *mons = monomials(n, k, &M);
    uint8_t *cols = malloc((size_t)npts * (size_t)M);
    for (int c = 0; c < npts; c++) {
        uint32_t x = pts[c];
        uint8_t *col = cols + (size_t)c * M;
        for (int i = 0; i < M; i++)
            col[i] = ((x & mons[i]) == mons[i]) ? 1 : 0;
    }
    free(mons);
    *Mout = M;
    return cols;
}

static int origin_in_span(int M, int npts, uint8_t *cols, int origin_index) {
    uint8_t *without = malloc((size_t)(npts - 1) * (size_t)M);
    int w = 0;
    uint8_t *origin = NULL;
    for (int c = 0; c < npts; c++) {
        if (c == origin_index) {
            origin = cols + (size_t)c * M;
            continue;
        }
        memcpy(without + (size_t)w * M, cols + (size_t)c * M, (size_t)M);
        w++;
    }
    if (!origin) {
        free(without);
        return 0;
    }
    uint8_t *basis = calloc((size_t)M * (size_t)M, 1);
    int *piv = malloc((size_t)M * sizeof(int));
    int rank = 0;
    uint8_t *col = malloc((size_t)M);
    for (int c = 0; c < w; c++) {
        memcpy(col, without + (size_t)c * M, (size_t)M);
        for (int r = 0; r < rank; r++) {
            int p = piv[r];
            int f = col[p];
            if (!f) continue;
            uint8_t *b = basis + (size_t)r * M;
            for (int i = p; i < M; i++)
                col[i] = (uint8_t)mod3(col[i] - f * b[i]);
        }
        int p = -1;
        for (int i = 0; i < M; i++)
            if (col[i]) { p = i; break; }
        if (p < 0) continue;
        if (col[p] == 2)
            for (int i = p; i < M; i++) col[i] = (uint8_t)mod3(2 * col[i]);
        memcpy(basis + (size_t)rank * M, col, (size_t)M);
        piv[rank++] = p;
        if (rank == M) break;
    }
    memcpy(col, origin, (size_t)M);
    for (int r = 0; r < rank; r++) {
        int p = piv[r];
        int f = col[p];
        if (!f) continue;
        uint8_t *b = basis + (size_t)r * M;
        for (int i = p; i < M; i++)
            col[i] = (uint8_t)mod3(col[i] - f * b[i]);
    }
    int inspan = 1;
    for (int i = 0; i < M; i++)
        if (col[i]) inspan = 0;
    free(without);
    free(basis);
    free(piv);
    free(col);
    return inspan;
}

/* Solve sum_j mu_j col_j = 0 with mu[origin]=1, over F3.
 * Unknowns are the npts weights. Equations are the M moments.
 * Returns 1 if a solution exists.
 */
static int solve_dual(int M, int npts, uint8_t *cols, int origin_index, uint8_t *mu) {
    /* Build matrix with rows = moments, cols = points, plus rhs.
     * We set mu[origin]=1 and move that column to the rhs: A' mu' = -col_origin.
     */
    if (origin_index < 0) return 0;
    int vars = npts - 1;
    int stride = vars + 1;
    uint8_t *A = calloc((size_t)M * (size_t)stride, 1);
    int v = 0;
    int *map = malloc((size_t)vars * sizeof(int));
    for (int c = 0; c < npts; c++) {
        if (c == origin_index) continue;
        map[v] = c;
        for (int r = 0; r < M; r++)
            A[r * stride + v] = cols[c * M + r];
        v++;
    }
    for (int r = 0; r < M; r++)
        A[r * stride + vars] = (uint8_t)mod3(-(int)cols[origin_index * M + r]);

    int rank = 0;
    int *where = malloc((size_t)vars * sizeof(int));
    for (int c = 0; c < vars; c++) where[c] = -1;
    for (int col = 0; col < vars && rank < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (A[r * stride + col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = 0; j < stride; j++) {
                uint8_t tmp = A[piv * stride + j];
                A[piv * stride + j] = A[rank * stride + j];
                A[rank * stride + j] = tmp;
            }
        }
        if (A[rank * stride + col] == 2)
            for (int j = 0; j < stride; j++)
                A[rank * stride + j] = (uint8_t)mod3(2 * A[rank * stride + j]);
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            int f = A[r * stride + col];
            if (!f) continue;
            for (int j = 0; j < stride; j++)
                A[r * stride + j] = (uint8_t)mod3(A[r * stride + j] - f * A[rank * stride + j]);
        }
        where[col] = rank++;
    }
    for (int r = 0; r < M; r++) {
        int nz = 0;
        for (int c = 0; c < vars; c++)
            if (A[r * stride + c]) nz = 1;
        if (!nz && A[r * stride + vars]) {
            free(A); free(map); free(where);
            return 0;
        }
    }
    memset(mu, 0, (size_t)npts);
    mu[origin_index] = 1;
    for (int c = 0; c < vars; c++)
        if (where[c] >= 0) mu[map[c]] = A[where[c] * stride + vars];
    free(A); free(map); free(where);
    return 1;
}

/* Disjoint-cube search. allowed[x]=1 means x may be used; origin is always allowed. */
static int g_n, g_best;
static uint8_t *g_allowed;
static uint32_t *g_cands;
static int g_ncands;
static uint32_t g_sums[1 << 12];
static long g_nodes, g_limit;

static int g_target;

static int cube_dfs(int depth, uint32_t used, int start) {
    if (depth >= g_target) return 1;
    if (g_nodes++ > g_limit) return -1;
    int unused = g_n - __builtin_popcount(used);
    if (unused < g_target - depth) return 0;
    int nsum = 1 << depth;
    for (int i = start; i < g_ncands; i++) {
        uint32_t v = g_cands[i];
        if (v & used) continue;
        int ok = 1;
        for (int s = 0; s < nsum; s++) {
            uint32_t t = g_sums[s] | v; /* disjoint supports: subset sum = bitwise or */
            if (t && !g_allowed[t]) { ok = 0; break; }
        }
        if (!ok) continue;
        for (int s = 0; s < nsum; s++) g_sums[nsum + s] = g_sums[s] | v;
        int rec = cube_dfs(depth + 1, used | v, i + 1);
        if (rec != 0) return rec;
    }
    return 0;
}

static int max_cube(int n, uint8_t *allowed, long limit, int *complete) {
    int L = 1 << n;
    g_n = n;
    g_allowed = allowed;
    g_cands = malloc((size_t)L * sizeof(uint32_t));
    g_ncands = 0;
    for (int x = 1; x < L; x++)
        if (allowed[x]) g_cands[g_ncands++] = (uint32_t)x;
    g_limit = limit;
    g_nodes = 0;
    int best = 0;
    *complete = 1;
    for (int m = 1; m <= n; m++) {
        g_target = m;
        g_sums[0] = 0;
        int rec = cube_dfs(0, 0, 0);
        if (rec < 0) {
            *complete = 0;
            break;
        }
        if (rec == 0) break;
        best = m;
    }
    free(g_cands);
    return best;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: dual_engine rank|span|dual|cube ...\n");
        return 1;
    }
    if (!strcmp(argv[1], "cube")) {
        int n = atoi(argv[2]);
        int L = 1 << n;
        uint8_t *allowed = calloc((size_t)L, 1);
        allowed[0] = 1;
        for (int i = 0; i < L; i++) {
            int c = getchar();
            while (c == '\n' || c == ' ') c = getchar();
            allowed[i] = (c == '1');
        }
        allowed[0] = 1;
        long limit = 200000000L;
        int complete = 0;
        int best = max_cube(n, allowed, limit, &complete);
        printf("CUBE %d complete=%d nodes=%ld\n", best, complete, g_nodes);
        free(allowed);
        return complete ? 0 : 2;
    }

    int n, k, npts;
    if (scanf("%d %d %d", &n, &k, &npts) != 3) return 1;
    uint32_t *pts = malloc((size_t)npts * sizeof(uint32_t));
    int origin_index = -1;
    for (int i = 0; i < npts; i++) {
        unsigned x;
        if (scanf("%u", &x) != 1) return 1;
        pts[i] = x;
        if (x == 0) origin_index = i;
    }
    int M;
    uint8_t *cols = eval_columns(n, k, npts, pts, &M);
    if (!strcmp(argv[1], "rank")) {
        int r = column_rank_and_dual(M, npts, cols, origin_index, NULL, NULL);
        printf("RANK %d mons=%d pts=%d\n", r, M, npts);
    } else if (!strcmp(argv[1], "span")) {
        int inspan = origin_in_span(M, npts, cols, origin_index);
        printf("SPAN %d\n", inspan);
    } else if (!strcmp(argv[1], "dual")) {
        uint8_t *mu = calloc((size_t)npts, 1);
        int ok = solve_dual(M, npts, cols, origin_index, mu);
        if (!ok) {
            printf("DUAL 0\n");
        } else {
            int supp = 0;
            for (int i = 0; i < npts; i++) if (mu[i]) supp++;
            printf("DUAL 1 %d\n", supp);
            for (int i = 0; i < npts; i++)
                if (mu[i]) printf("%u %u\n", pts[i], mu[i]);
        }
        free(mu);
    } else {
        fprintf(stderr, "unknown command\n");
        return 1;
    }
    free(pts);
    free(cols);
    return 0;
}
