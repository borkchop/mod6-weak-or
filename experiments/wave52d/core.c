/* Wave 52D core: binary evaluation, zero-subspace dimension, weak-OR check.
 *
 * Build: gcc -O3 -march=native -o experiments/wave52d/core experiments/wave52d/core.c
 *
 * Modes:
 *   zdim N time_limit_ms          read 2^N bytes of h values on stdin, print dim exact flag basis
 *   greedy N trials seed          same input, print a lower-bound dimension and a basis
 *   check N                       read h bytes then F bytes (F in {0,1,2}), print escapes
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int N, P;
static uint8_t *H;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6;
}

/* ---------- exact maximum zero subspace by incremental RREF ---------- */

static int target_hit;
static int best_dim;
static int best_basis[32];
static double deadline;
static int timed_out;
static long nodes;

static int row_vec[16];
static int pivcol[16];

static int span_zero_after_row(int dim) {
    /* All combinations of the current dim rows must be zeros of H.
       Combinations that exclude the newest row were checked earlier. */
    int last = dim - 1;
    int prev = 1 << last;
    for (int mask = 0; mask < prev; mask++) {
        int v = row_vec[last];
        for (int i = 0; i < last; i++) if ((mask >> i) & 1) v ^= row_vec[i];
        if (H[v] != 0) return 0;
    }
    return 1;
}

static void record_basis(int dim) {
    if (dim > best_dim) {
        best_dim = dim;
        for (int i = 0; i < dim; i++) best_basis[i] = row_vec[i];
    }
}

static void search_rows(int dim, int next_piv_min) {
    if (timed_out) return;
    nodes++;
    if ((nodes & 4095) == 0 && now_ms() > deadline) { timed_out = 1; return; }
    record_basis(dim);
    if (dim == N) return;
    /* Remaining coordinates limit the dimension. */
    if (dim + (N - next_piv_min) <= best_dim) return;

    for (int p = next_piv_min; p < N; p++) {
        /* Free columns are those > p that are not later pivots. We branch on
           free bits after the pivot is chosen, but later pivots are unknown.
           Standard approach: free columns are non-pivot columns to the right.
           Because later pivots are chosen afterwards, fill every column > p
           except we will reject rows whose later pivot columns are inconsistent
           when those pivots are chosen. Simpler exact method: free columns are
           all columns > p; when a later pivot q is chosen, require row entry
           at q to be 0 and the pivot row entry at earlier free positions...
           That double-counts. Use the classical RREF enumeration:
           pivot columns chosen first globally. */
        (void)p;
        break;
    }
}

/* Global pivot-set enumeration with free-bit DFS. Exact and complete. */

static int pivots[16];
static int free_i[256], free_j[256], nfree;
static int rowmask_free[16]; /* not used */

static int build_row_from_assign(int dim, const int *assign) {
    for (int i = 0; i < dim; i++) {
        int v = 1 << pivots[i];
        for (int t = 0; t < nfree; t++) if (free_i[t] == i && assign[t]) v |= 1 << free_j[t];
        /* RREF: zeros in other pivot columns */
        row_vec[i] = v;
    }
    /* Check every nonzero combination is a zero of H. */
    int lim = 1 << dim;
    for (int mask = 1; mask < lim; mask++) {
        int v = 0;
        for (int i = 0; i < dim; i++) if ((mask >> i) & 1) v ^= row_vec[i];
        if (H[v] != 0) return 0;
    }
    return 1;
}

static int dfs_assign(int dim, int t, int *assign) {
    if (timed_out) return 0;
    nodes++;
    if ((nodes & 2047) == 0 && now_ms() > deadline) { timed_out = 1; return 0; }
    if (t == nfree) {
        if (build_row_from_assign(dim, assign)) {
            record_basis(dim);
            target_hit = 1;
            return 1;
        }
        return 0;
    }
    /* Assign free bit t, but prune if the partial rows already force a nonzero. */
    for (int b = 0; b <= 1; b++) {
        assign[t] = b;
        /* Partial prune: if this free bit completes a row and some combination
           using completed rows fails, skip. Completed means all free bits of
           that row with index <= t are assigned. */
        int row = free_i[t];
        int row_done = 1;
        for (int u = t + 1; u < nfree; u++) if (free_i[u] == row) { row_done = 0; break; }
        if (row_done) {
            /* Build rows 0..row and check combinations that use row `row` and
               only earlier rows. */
            for (int i = 0; i <= row; i++) {
                int v = 1 << pivots[i];
                for (int s = 0; s < nfree; s++) {
                    if (free_i[s] == i && s <= t && assign[s]) v |= 1 << free_j[s];
                }
                row_vec[i] = v;
            }
            int bad = 0;
            int lim = 1 << row;
            for (int mask = 0; mask < lim; mask++) {
                int v = row_vec[row];
                for (int i = 0; i < row; i++) if ((mask >> i) & 1) v ^= row_vec[i];
                if (H[v] != 0) { bad = 1; break; }
            }
            if (bad) continue;
        }
        if (dfs_assign(dim, t + 1, assign)) return 1;
        if (timed_out) return 0;
    }
    return 0;
}

static int exists_dim(int dim) {
    if (dim <= 0) return 1;
    if (dim > N) return 0;
    /* Enumerate pivot sets in lexicographic order. */
    int idx[16];
    for (int i = 0; i < dim; i++) idx[i] = i;
    int assign[256];
    while (1) {
        for (int i = 0; i < dim; i++) pivots[i] = idx[i];
        nfree = 0;
        for (int i = 0; i < dim; i++) {
            for (int j = pivots[i] + 1; j < N; j++) {
                int is_piv = 0;
                for (int k = 0; k < dim; k++) if (pivots[k] == j) is_piv = 1;
                if (!is_piv) { free_i[nfree] = i; free_j[nfree] = j; nfree++; }
            }
        }
        memset(assign, 0, sizeof assign);
        target_hit = 0;
        if (dfs_assign(dim, 0, assign)) return 1;
        if (timed_out) return -1;
        /* next combination */
        int p = dim - 1;
        while (p >= 0 && idx[p] == N - dim + p) p--;
        if (p < 0) break;
        idx[p]++;
        for (int i = p + 1; i < dim; i++) idx[i] = idx[i - 1] + 1;
    }
    return 0;
}

static int exact_zdim_from(int lower) {
    best_dim = 0;
    /* Every nonzero zero-vector spans a 1-dimensional zero subspace, and {0} is 0-dimensional. */
    for (int x = 1; x < P; x++) if (H[x] == 0) { best_dim = 1; best_basis[0] = x; break; }
    if (H[0] != 0) return -2;
    if (lower > best_dim) best_dim = lower; /* caller must pass a verified lower bound, basis optional */
    /* Search upward from the lower bound: the first missing dimension is one above the maximum. */
    for (int k = best_dim + 1; k <= N; k++) {
        int saved = best_dim;
        int saved_basis[32];
        memcpy(saved_basis, best_basis, sizeof saved_basis);
        int r = exists_dim(k);
        if (r < 0) {
            best_dim = saved;
            memcpy(best_basis, saved_basis, sizeof saved_basis);
            return -1;
        }
        if (r == 0) {
            best_dim = saved;
            memcpy(best_basis, saved_basis, sizeof saved_basis);
            return best_dim;
        }
        /* exists_dim records the basis of dimension k */
    }
    return best_dim;
}

/* ---------- randomized greedy lower bound ---------- */

static uint64_t rng_state;
static uint64_t rnd64(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 7;
    rng_state ^= rng_state << 17;
    return rng_state;
}

static int greedy_once(int *basis_out) {
    int span[1 << 12];
    int dim = 0;
    int sz = 1;
    span[0] = 0;
    /* Collect zeros */
    int zeros[1 << 16];
    int nz = 0;
    int cap = P;
    if (cap > (1 << 16)) cap = 1 << 16;
    for (int x = 1; x < P; x++) if (H[x] == 0) {
        if (nz < (1 << 16)) zeros[nz++] = x;
    }
    /* shuffle */
    for (int i = nz - 1; i > 0; i--) {
        int j = (int)(rnd64() % (uint64_t)(i + 1));
        int tmp = zeros[i]; zeros[i] = zeros[j]; zeros[j] = tmp;
    }
    for (int t = 0; t < nz && dim < 12; t++) {
        int v = zeros[t];
        int inside = 0;
        for (int i = 0; i < sz; i++) if (span[i] == v) { inside = 1; break; }
        if (inside) continue;
        int ok = 1;
        for (int i = 0; i < sz; i++) if (H[span[i] ^ v] != 0) { ok = 0; break; }
        if (!ok) continue;
        for (int i = 0; i < sz; i++) span[sz + i] = span[i] ^ v;
        sz *= 2;
        basis_out[dim++] = v;
        if (sz > (1 << 12)) break;
    }
    return dim;
}

static void read_table(uint8_t *dst) {
    size_t got = fread(dst, 1, (size_t)P, stdin);
    if (got != (size_t)P) {
        fprintf(stderr, "expected %d bytes, got %zu\n", P, got);
        exit(2);
    }
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: core zdim|greedy|check N ...\n");
        return 2;
    }
    const char *mode = argv[1];
    N = atoi(argv[2]);
    if (N < 1 || N > 16) { fprintf(stderr, "N must be in 1..16 for table modes\n"); return 2; }
    P = 1 << N;
    H = malloc((size_t)P);
    read_table(H);

    if (!strcmp(mode, "exists")) {
        int k = argc > 3 ? atoi(argv[3]) : 1;
        double limit = argc > 4 ? atof(argv[4]) : 5000.0;
        deadline = now_ms() + limit;
        timed_out = 0;
        nodes = 0;
        best_dim = 0;
        int r = exists_dim(k);
        if (r < 0 || timed_out) { printf("TIMEOUT nodes %ld\n", nodes); return 3; }
        printf("%s nodes %ld", r ? "YES" : "NO", nodes);
        if (r) {
            printf(" BASIS");
            for (int i = 0; i < k; i++) printf(" %d", best_basis[i]);
        }
        printf("\n");
        return 0;
    }

    if (!strcmp(mode, "zdim")) {
        double limit = argc > 3 ? atof(argv[3]) : 5000.0;
        int lower = argc > 4 ? atoi(argv[4]) : 0;
        deadline = now_ms() + limit;
        timed_out = 0;
        nodes = 0;
        int d = exact_zdim_from(lower);
        if (d == -2) { printf("BAD_ORIGIN\n"); return 1; }
        if (d < 0 || timed_out) {
            printf("TIMEOUT best_lower_unknown nodes %ld\n", nodes);
            return 3;
        }
        printf("DIM %d EXACT 1 NODES %ld BASIS", d, nodes);
        for (int i = 0; i < d; i++) printf(" %d", best_basis[i]);
        printf("\n");
        return 0;
    }

    if (!strcmp(mode, "greedy")) {
        int trials = argc > 3 ? atoi(argv[3]) : 64;
        rng_state = argc > 4 ? (uint64_t)strtoull(argv[4], NULL, 10) : 1;
        if (rng_state == 0) rng_state = 1;
        int best = 0, bb[16];
        int basis[16];
        for (int t = 0; t < trials; t++) {
            int d = greedy_once(basis);
            if (d > best) { best = d; memcpy(bb, basis, sizeof bb); }
        }
        printf("DIM %d EXACT 0 BASIS", best);
        for (int i = 0; i < best; i++) printf(" %d", bb[i]);
        printf("\n");
        return 0;
    }

    if (!strcmp(mode, "check")) {
        uint8_t *F = malloc((size_t)P);
        read_table(F);
        int escapes = 0, first = -1;
        if (H[0] != 0 || F[0] != 0) {
            printf("ORIGIN h=%d F=%d\n", H[0], F[0]);
            return 1;
        }
        for (int x = 1; x < P; x++) {
            if (H[x] == 0 && F[x] == 0) {
                if (first < 0) first = x;
                escapes++;
            }
        }
        printf("ESCAPES %d FIRST %d\n", escapes, first);
        return escapes ? 1 : 0;
    }

    fprintf(stderr, "unknown mode\n");
    return 2;
}
