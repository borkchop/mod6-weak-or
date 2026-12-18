/* Exact F_3 origin degree, Hilbert footprints, and Fourier rank
   for zero sets inside the boolean cube.

   Origin degree o_{F_3}(Z) is the least K such that some multilinear
   polynomial over F_3 of degree <= K equals 1 at 0 and 0 on Z\{0}.

   Build: gcc -O3 -o f3engine f3engine.c
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

enum { MAXN = 18, MAXM = 9000, BUDGET_DEFAULT = 400000000 };

static int g_nodes;

static int popc(uint32_t x) { return __builtin_popcount(x); }

static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

/* ---------- column order: graded colex (a monomial order) ---------- */

static int gcolex_less(uint32_t a, uint32_t b) {
    int da = popc(a), db = popc(b);
    if (da != db) return da < db;
    uint32_t x = a ^ b;
    if (!x) return 0;
    int bit = 31 - __builtin_clz(x);
    /* colex: the set that contains the largest differing element is larger */
    return ((a >> bit) & 1) == 0;
}

static int cmp_u32_gcolex(const void *pa, const void *pb) {
    uint32_t a = *(const uint32_t *)pa, b = *(const uint32_t *)pb;
    if (a == b) return 0;
    return gcolex_less(a, b) ? -1 : 1;
}

/* ---------- solver ---------- */

typedef struct {
    int M;
    int stride;          /* M+1 */
    int8_t *basis;       /* rank rows, echelon */
    int *piv;            /* pivot column of each basis row */
    int rank;
    int contradiction;
    uint32_t *cols;
} Solver;

static Solver *solver_new(uint32_t *cols, int M) {
    Solver *S = calloc(1, sizeof(Solver));
    S->M = M;
    S->stride = M + 1;
    S->basis = calloc((size_t)(M + 1) * (size_t)(M + 1), 1);
    S->piv = malloc((size_t)(M + 1) * sizeof(int));
    S->cols = cols;
    S->rank = 0;
    S->contradiction = 0;
    return S;
}

static void solver_free(Solver *S) {
    if (!S) return;
    free(S->basis);
    free(S->piv);
    free(S);
}

static void row_scale_to_pivot_one(int8_t *row, int pc, int M) {
    if (row[pc] == 1) return;
    /* inverse of 2 mod 3 is 2 */
    for (int j = pc; j <= M; j++) {
        int t = 2 * (int)row[j];
        t %= 3;
        row[j] = (int8_t)t;
    }
}

static void row_submul(int8_t *dst, const int8_t *src, int factor, int from, int M) {
    if (factor == 0) return;
    if (factor == 1) {
        for (int j = from; j <= M; j++) {
            int t = (int)dst[j] - (int)src[j];
            if (t < 0) t += 3;
            dst[j] = (int8_t)t;
        }
    } else {
        /* factor 2: dst := dst - 2 src ≡ dst + src */
        for (int j = from; j <= M; j++) {
            int t = (int)dst[j] + (int)src[j];
            if (t >= 3) t -= 3;
            dst[j] = (int8_t)t;
        }
    }
}

/* Insert one linear constraint. Maintains a full RREF.
   row has length M+1 (last entry is RHS) and is clobbered. */
static void solver_insert(Solver *S, int8_t *row) {
    int M = S->M;
    if (S->contradiction) return;
    for (int r = 0; r < S->rank; r++) {
        int pc = S->piv[r];
        int8_t factor = row[pc];
        if (!factor) continue;
        int8_t *b = S->basis + (size_t)r * (size_t)S->stride;
        row_submul(row, b, factor, pc, M);
    }
    int pc = -1;
    for (int j = 0; j < M; j++) if (row[j]) { pc = j; break; }
    if (pc < 0) {
        if (row[M]) S->contradiction = 1;
        return;
    }
    row_scale_to_pivot_one(row, pc, M);
    /* Clear this new pivot out of every previous basis row. */
    for (int r = 0; r < S->rank; r++) {
        int8_t *b = S->basis + (size_t)r * (size_t)S->stride;
        int8_t factor = b[pc];
        if (factor) row_submul(b, row, factor, pc, M);
    }
    int8_t *dst = S->basis + (size_t)S->rank * (size_t)S->stride;
    memcpy(dst, row, (size_t)(M + 1));
    S->piv[S->rank] = pc;
    S->rank++;
}

/* Particular solution with free variables set to 0.
   In RREF this is just the pivot RHS entries. */
static void solver_particular(const Solver *S, int8_t *c) {
    memset(c, 0, (size_t)S->M);
    for (int r = 0; r < S->rank; r++) {
        int pc = S->piv[r];
        int8_t *b = S->basis + (size_t)r * (size_t)S->stride;
        c[pc] = b[S->M];
    }
}

static void build_columns(int N, int K, int include_const, uint32_t **cols_out, int *M_out) {
    int cap = 1;
    for (int i = 0; i < N && i < K; i++) cap *= 2; /* rough */
    /* exact count */
    int M = include_const ? 1 : 0;
    /* enumerate */
    int L = 1 << N;
    uint32_t *tmp = malloc((size_t)L * sizeof(uint32_t));
    int n = 0;
    for (uint32_t m = 0; m < (uint32_t)L; m++) {
        int d = popc(m);
        if (d > K) continue;
        if (!include_const && d == 0) continue;
        tmp[n++] = m;
    }
    qsort(tmp, (size_t)n, sizeof(uint32_t), cmp_u32_gcolex);
    *cols_out = tmp;
    *M_out = n;
    (void)M;
}

static void row_of_point(uint32_t z, const uint32_t *cols, int nvars, int8_t rhs, int8_t *row) {
    for (int j = 0; j < nvars; j++) {
        uint32_t s = cols[j];
        row[j] = ((z & s) == s) ? 1 : 0;
    }
    row[nvars] = rhs;
}

/* Fast zeta: out[z] = sum_{s subset z} coeff[s] over F_3. coeff length 2^N. */
static void zeta_f3(int8_t *a, int N) {
    int L = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) {
            int t = (int)a[m] + (int)a[m ^ bit];
            if (t >= 3) t -= 3;
            a[m] = (int8_t)t;
        }
    }
}

/* Return 1 if polynomials of degree <= K represent the origin indicator on Z.
   Writes one coefficient array into sol_mask (length 2^N) when non-NULL and solvable.
   Returns -1 if the monomial count exceeds MAXM. */
static int origin_solvable(const uint8_t *inZ, int N, int K, int8_t *sol_mask) {
    if (K < 0) return 0;
    int L = 1 << N;
    int any = 0;
    for (int z = 1; z < L; z++) if (inZ[z]) { any = 1; break; }
    if (!any) {
        if (sol_mask) {
            memset(sol_mask, 0, (size_t)L);
            sol_mask[0] = 1;
        }
        return 1;
    }
    if (K == 0) return 0;

    uint32_t *cols = NULL;
    int M = 0;
    build_columns(N, K, 0, &cols, &M);
    if (M > MAXM) {
        free(cols);
        return -1;
    }
    Solver *S = solver_new(cols, M);
    int8_t *row = malloc((size_t)(M + 1));
    int saw_all = 1;
    for (int z = 1; z < L; z++) {
        if (!inZ[z]) continue;
        row_of_point((uint32_t)z, cols, M, /*RHS*/ 2, row);
        solver_insert(S, row);
        if (S->contradiction) break;
        if (S->rank == M) { saw_all = 0; break; }
    }

    int ok = 0;
    if (!S->contradiction) {
        int8_t *c = calloc((size_t)M, 1);
        solver_particular(S, c);
        int8_t *eval = calloc((size_t)L, 1);
        eval[0] = 1;
        for (int j = 0; j < M; j++) eval[cols[j]] = c[j];
        zeta_f3(eval, N);
        ok = (eval[0] == 1);
        for (int z = 1; z < L && ok; z++) if (inZ[z] && eval[z]) ok = 0;
        if (!ok && saw_all) {
            /* Consistent full system, so some solution exists. Free coordinates
               were set to 0; if that witness fails, the RREF particular solution
               is still a solution of every inserted row. Re-check rows directly. */
            int bad = 0;
            for (int z = 1; z < L && !bad; z++) if (inZ[z]) {
                int s = 1;
                for (int j = 0; j < M; j++) if (c[j] && ((uint32_t)z & cols[j]) == cols[j]) {
                    s += c[j];
                    if (s >= 3) s -= 3;
                }
                if (s) bad = 1;
            }
            if (bad) {
                fprintf(stderr, "internal: consistent system but particular solution fails N=%d K=%d rank=%d M=%d\n",
                        N, K, S->rank, M);
                ok = 0;
            } else ok = 1;
        }
        if (ok && sol_mask) {
            memset(sol_mask, 0, (size_t)L);
            sol_mask[0] = 1;
            for (int j = 0; j < M; j++) sol_mask[cols[j]] = c[j];
        }
        free(eval);
        free(c);
    }
    free(row);
    solver_free(S);
    free(cols);
    return ok;
}

/* Cumulative Hilbert function of degree <= K, including constants.
   Also records the number of gcolex standard monomials per degree
   (length K+1) and whether they form a down-set. */
static int hilbert_leq(const uint8_t *inZ, int N, int K,
                        int *h_out, int *downset_ok, int *maxdeg) {
    uint32_t *cols = NULL;
    int M = 0;
    build_columns(N, K, 1, &cols, &M);
    if (M > MAXM) { free(cols); return -1; }
    Solver *S = solver_new(cols, M);
    int8_t *row = malloc((size_t)(M + 1));
    int L = 1 << N;
    for (int z = 0; z < L; z++) {
        if (!inZ[z]) continue;
        row_of_point((uint32_t)z, cols, M, 0, row);
        solver_insert(S, row);
        if (S->rank == M) break;
    }
    if (h_out) {
        for (int d = 0; d <= K; d++) h_out[d] = 0;
        for (int r = 0; r < S->rank; r++) h_out[popc(cols[S->piv[r]])]++;
    }
    int md = 0;
    if (maxdeg) {
        for (int r = 0; r < S->rank; r++) {
            int d = popc(cols[S->piv[r]]);
            if (d > md) md = d;
        }
        *maxdeg = md;
    }
    if (downset_ok) {
        uint8_t *std = calloc((size_t)L, 1);
        for (int r = 0; r < S->rank; r++) std[cols[S->piv[r]]] = 1;
        int ok = 1;
        for (uint32_t m = 0; m < (uint32_t)L && ok; m++) if (std[m]) {
            for (int i = 0; i < N; i++) if (m & (1u << i)) {
                if (!std[m ^ (1u << i)]) ok = 0;
            }
        }
        /* Only a full footprint (rank == |Z|) is guaranteed to be a down-set
           of the true leading ideal. If rank < |Z|, higher monomials exist and
           a truncated pivot set need not be a down-set of the full footprint;
           still check internal divisor closure among the columns we kept, which
           MUST hold for a graded order. */
        *downset_ok = ok;
        free(std);
    }
    int rank = S->rank;
    free(row);
    solver_free(S);
    free(cols);
    return rank;
}

/* ---------- Fourier / communication rank over F_3 ---------- */

static void fwht_f3(int *a, int N) {
    int L = 1 << N;
    for (int len = 1; len < L; len <<= 1) {
        for (int i = 0; i < L; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                int u = a[i + j];
                int v = a[i + j + len];
                int s = u + v; if (s >= 3) s -= 3;
                int d = u - v; if (d < 0) d += 3;
                a[i + j] = s;
                a[i + j + len] = d;
            }
        }
    }
}

/* Rank of the Cayley matrix 1_{x XOR y in Z} over F_3, and the F_3-degree
   of the indicator 1_Z (max Fourier weight). */
static void fourier_stats(const uint8_t *inZ, int N, int *rank, int *deg) {
    int L = 1 << N;
    int *a = malloc((size_t)L * sizeof(int));
    for (int i = 0; i < L; i++) a[i] = inZ[i] ? 1 : 0;
    fwht_f3(a, N);
    int r = 0, md = 0;
    for (int i = 0; i < L; i++) if (a[i]) {
        r++;
        int d = popc((uint32_t)i);
        if (d > md) md = d;
    }
    *rank = r;
    *deg = md;
    free(a);
}

/* ---------- set constructors ---------- */

static void clear_set(uint8_t *inZ, int N) {
    memset(inZ, 0, (size_t)(1 << N));
}

static int card_set(const uint8_t *inZ, int N) {
    int L = 1 << N, c = 0;
    for (int i = 0; i < L; i++) c += inZ[i];
    return c;
}

static void set_weight_mod(uint8_t *inZ, int N, int m) {
    int L = 1 << N;
    for (int z = 0; z < L; z++) inZ[z] = (popc((uint32_t)z) % m == 0);
}

/* v(w) = 0 iff w ≡ 0 (mod m), else 1. ANF degree of this symmetric F_2 function. */
static int anf_degree_weight_mod(int N, int m) {
    /* a_k = sum_j C(k,j) v(j) mod 2, v(j)=0 iff m divides j. */
    int deg = 0;
    for (int k = 0; k <= N; k++) {
        int s = 0;
        for (int j = 0; j <= k; j++) {
            if ((j & k) != j) continue;          /* C(k,j) even */
            if (j % m != 0) s ^= 1;
        }
        if (s) deg = k;
    }
    return deg;
}

/* e_r = 0 over F_2, i.e. bit-support of r is not contained in the weight. */
static void set_elem_zero(uint8_t *inZ, int N, int r) {
    int L = 1 << N;
    for (int z = 0; z < L; z++) {
        int w = popc((uint32_t)z);
        inZ[z] = ((w & r) != r);
    }
}

static int deg_elem(int r) { return r; } /* e_r has degree r */

/* q = e_1 + ... + e_r over F_2. Value on weight w is sum_{j=1..r} C(w,j) mod 2. */
static int symsum_of_weight(int w, int r) {
    int s = 0;
    int rr = r < w ? r : w;
    for (int j = 1; j <= rr; j++) if ((j & w) == j) s ^= 1;
    return s;
}

static void set_symsum_zero(uint8_t *inZ, int N, int r) {
    int L = 1 << N;
    for (int z = 0; z < L; z++) inZ[z] = (symsum_of_weight(popc((uint32_t)z), r) == 0);
}

static int anf_degree_symsum(int N, int r) {
    int deg = 0;
    for (int k = 0; k <= N; k++) {
        int s = 0;
        for (int j = 0; j <= k; j++) if ((j & k) == j) {
            if (symsum_of_weight(j, r)) s ^= 1;
        }
        if (s) deg = k;
    }
    return deg;
}

/* Coordinate-subcube dimension: largest d with some d coordinates free (rest 0)
   entirely contained in Z. */
static int coord_cube_dim(const uint8_t *inZ, int N) {
    int L = 1 << N;
    uint8_t *full = calloc((size_t)L, 1);
    full[0] = 1;
    int best = 0;
    for (int m = 1; m < L; m++) {
        int ok = inZ[m];
        if (ok) {
            int bit = m & -m;
            /* check every one-bit deletion, which generates all submasks by induction */
            int mm = m;
            while (mm && ok) {
                int b = mm & -mm;
                if (!full[m ^ b]) ok = 0;
                mm ^= b;
            }
        }
        full[m] = (uint8_t)ok;
        if (ok) {
            int d = popc((uint32_t)m);
            if (d > best) best = d;
        }
    }
    free(full);
    return best;
}

/* Block-embedding dimension: max number of nonempty disjoint blocks such that
   every union of blocks lies in Z. Exact for modest N; node-capped otherwise
   (then *exact = 0 and the return value is a lower bound). */
static const uint8_t *E_in;
static int E_N, E_best, E_exact;
static int E_budget;

static void embed_rec(uint32_t used, int m, uint32_t *sums, int ns) {
    if (E_budget-- <= 0) { E_exact = 0; return; }
    if (m > E_best) E_best = m;
    uint32_t rem = ((1u << E_N) - 1u) ^ used;
    int prem = popc(rem);
    if (m + prem <= E_best || rem == 0 || !E_exact) return;
    uint32_t low = rem & -rem;
    for (uint32_t B = rem; B; B = (B - 1) & rem) {
        if (!(B & low)) continue;
        int ok = 1;
        for (int i = 0; i < ns; i++) {
            if (!E_in[sums[i] | B]) { ok = 0; break; }
        }
        if (!ok) continue;
        if (ns >= 2048) { E_exact = 0; return; }
        uint32_t *news = malloc((size_t)(2 * ns) * sizeof(uint32_t));
        for (int i = 0; i < ns; i++) {
            news[i] = sums[i];
            news[ns + i] = sums[i] | B;
        }
        embed_rec(used | B, m + 1, news, ns * 2);
        free(news);
        if (!E_exact) return;
    }
}

static int embed_dim(const uint8_t *inZ, int N, int *exact) {
    /* Seed with the coordinate subcube and with equal-size block packings
       for the weight-multiple case (handled by the caller when known). */
    E_in = inZ;
    E_N = N;
    E_best = coord_cube_dim(inZ, N);
    E_exact = 1;
    E_budget = 2000000;
    uint32_t sums0[1] = {0};
    embed_rec(0, 0, sums0, 1);
    *exact = E_exact;
    return E_best;
}

/* Greedy lower bound, no search explosion: pack smallest admissible blocks. */
static int embed_greedy(const uint8_t *inZ, int N) {
    uint32_t used = 0;
    uint32_t sums[4096];
    int ns = 1;
    sums[0] = 0;
    int m = 0;
    for (;;) {
        uint32_t rem = ((1u << N) - 1u) ^ used;
        if (!rem || ns >= 2048) break;
        uint32_t bestB = 0;
        int found = 0;
        for (uint32_t B = rem; B; B = (B - 1) & rem) {
            if (popc(B) > 6 && N > 12) continue;
            int ok = 1;
            for (int i = 0; i < ns; i++) if (!inZ[sums[i] | B]) { ok = 0; break; }
            if (!ok) continue;
            if (!found || popc(B) < popc(bestB) || (popc(B) == popc(bestB) && B < bestB)) {
                bestB = B;
                found = 1;
            }
        }
        /* If the weight cap skipped large blocks, try the full remaining set once. */
        if (!found) {
            uint32_t B = rem;
            int ok = 1;
            for (int i = 0; i < ns; i++) if (!inZ[sums[i] | B]) { ok = 0; break; }
            if (ok) { bestB = B; found = 1; }
        }
        if (!found) break;
        for (int i = 0; i < ns; i++) sums[ns + i] = sums[i] | bestB;
        ns *= 2;
        used |= bestB;
        m++;
    }
    return m;
}

static int anf_degree_from_truth(const uint8_t *f, int N) {
    int L = 1 << N;
    uint8_t *a = malloc((size_t)L);
    memcpy(a, f, (size_t)L);
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) a[m] ^= a[m ^ bit];
    }
    int deg = -1; /* identically 0 */
    for (int m = 0; m < L; m++) if (a[m]) {
        int d = popc((uint32_t)m);
        if (d > deg) deg = d;
    }
    free(a);
    return deg;
}

/* Random degree-<=r polynomial with zero constant term. */
static void random_poly_zero(uint8_t *inZ, int N, int r, uint32_t *rng, int *deg_out) {
    int L = 1 << N;
    uint8_t *c = calloc((size_t)L, 1);
    for (int m = 1; m < L; m++) if (popc((uint32_t)m) <= r) {
        *rng = *rng * 1664525u + 1013904223u;
        c[m] = (uint8_t)((*rng >> 28) & 1);
    }
    /* truth table = zeta of coeffs */
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) c[m] ^= c[m ^ bit];
    }
    memcpy(inZ, c, (size_t)L);
    *deg_out = anf_degree_from_truth(inZ, N);
    /* inZ currently holds q's truth table. Zero set: */
    for (int m = 0; m < L; m++) inZ[m] = (c[m] == 0);
    free(c);
}

/* Product of t random degree-<=s polynomials (as functions), zero constant each
   so the product vanishes at 0. */
static void random_product_zero(uint8_t *inZ, int N, int t, int s, uint32_t *rng, int *deg_out) {
    int L = 1 << N;
    uint8_t *prod = malloc((size_t)L);
    for (int i = 0; i < L; i++) prod[i] = 1;
    for (int k = 0; k < t; k++) {
        uint8_t *c = calloc((size_t)L, 1);
        for (int m = 1; m < L; m++) if (popc((uint32_t)m) <= s) {
            *rng = *rng * 1664525u + 1013904223u;
            c[m] = (uint8_t)((*rng >> 28) & 1);
        }
        for (int i = 0; i < N; i++) {
            int bit = 1 << i;
            for (int m = 0; m < L; m++) if (m & bit) c[m] ^= c[m ^ bit];
        }
        for (int m = 0; m < L; m++) prod[m] = (uint8_t)(prod[m] & c[m]);
        free(c);
    }
    *deg_out = anf_degree_from_truth(prod, N);
    for (int m = 0; m < L; m++) inZ[m] = (prod[m] == 0);
    free(prod);
}

/* q = 1 + prod_{i=1..d} (1+x_i): zero exactly on the coordinate subcube x_1=...=x_d=0. */
static void set_subcube_zero(uint8_t *inZ, int N, int d) {
    int L = 1 << N;
    uint32_t mask = (d >= 32) ? 0xffffffffu : ((1u << d) - 1u);
    if (d <= 0) mask = 0;
    for (int z = 0; z < L; z++) inZ[z] = ((z & (int)mask) == 0);
}

static int af_lower(int n_ones, int N) {
    /* o >= N - floor(log2(n_ones+1)), from Alon–Füredi on the cube:
       a degree-o nonzero multilinear polynomial is nonzero on >= 2^{N-o} points,
       and the nonzeros of the separator sit inside {0} union q^{-1}(1). */
    int allow = n_ones + 1;
    if (allow <= 1) return N;
    int t = 0;
    while ((1 << t) <= allow && t < 30) t++;
    t--; /* floor log2 */
    int o = N - t;
    return o < 0 ? 0 : o;
}

static int binom_sum(int N, int K) {
    int s = 0;
    /* compute sum_{j=0..K} C(N,j) carefully for N<=18 */
    int c = 1;
    s = 1;
    for (int j = 1; j <= K; j++) {
        c = c * (N - j + 1) / j;
        s += c;
    }
    return s;
}

/* ---------- self test ---------- */

static int tests_failed = 0;
static void expect_eq(const char *name, int got, int want) {
    if (got != want) {
        fprintf(stderr, "FAIL %s: got %d want %d\n", name, got, want);
        tests_failed++;
    } else {
        fprintf(stderr, "ok %s = %d\n", name, got);
    }
}

static void selftest(void) {
    for (int N = 1; N <= 6; N++) {
        int L = 1 << N;
        uint8_t *Z = calloc((size_t)L, 1);
        for (int i = 0; i < L; i++) Z[i] = 1; /* full cube */
        int o = -1;
        for (int K = 0; K <= N; K++) if (origin_solvable(Z, N, K, NULL)) { o = K; break; }
        char buf[64];
        snprintf(buf, sizeof buf, "full_cube_N%d", N);
        expect_eq(buf, o, N);
        int rank, deg;
        fourier_stats(Z, N, &rank, &deg);
        snprintf(buf, sizeof buf, "fourier_full_rank_N%d", N);
        expect_eq(buf, rank, 1);
        snprintf(buf, sizeof buf, "fourier_full_deg_N%d", N);
        expect_eq(buf, deg, 0);
        memset(Z, 0, (size_t)L);
        Z[0] = 1;
        o = -1;
        for (int K = 0; K <= N; K++) if (origin_solvable(Z, N, K, NULL)) { o = K; break; }
        snprintf(buf, sizeof buf, "origin_only_N%d", N);
        expect_eq(buf, o, 0);
        fourier_stats(Z, N, &rank, &deg);
        snprintf(buf, sizeof buf, "fourier_delta_rank_N%d", N);
        expect_eq(buf, rank, L);
        free(Z);
    }
    /* even N=2: o = 1; N=3: o = 1; N=4: o = 2 */
    for (int N = 2; N <= 5; N++) {
        int L = 1 << N;
        uint8_t *Z = calloc((size_t)L, 1);
        set_weight_mod(Z, N, 2);
        int o = -1;
        for (int K = 0; K <= N; K++) if (origin_solvable(Z, N, K, NULL)) { o = K; break; }
        char buf[64];
        snprintf(buf, sizeof buf, "even_o_N%d", N);
        fprintf(stderr, "info %s = %d (embed floor N/2 = %d)\n", buf, o, N / 2);
        free(Z);
    }
    if (tests_failed) {
        fprintf(stderr, "%d tests failed\n", tests_failed);
        exit(1);
    }
    fprintf(stderr, "selftest passed\n");
}

/* ---------- minimal origin degree ---------- */

static int origin_degree(const uint8_t *inZ, int N, int Kmax, int *exact) {
    int L = 1 << N;
    int any = 0;
    for (int z = 1; z < L; z++) if (inZ[z]) { any = 1; break; }
    if (!any) { *exact = 1; return 0; }
    for (int K = 1; K <= Kmax; K++) {
        int Mneed = binom_sum(N, K) - 1;
        if (Mneed > MAXM) { *exact = 0; return K; } /* means >= K, inexact */
        int ans = origin_solvable(inZ, N, K, NULL);
        if (ans < 0) { *exact = 0; return K; }
        if (ans == 1) { *exact = 1; return K; }
    }
    *exact = 0;
    return Kmax + 1; /* >= Kmax+1 */
}

static void usage(void) {
    fprintf(stderr,
        "usage:\n"
        "  f3engine selftest\n"
        "  f3engine one <family> <N> <param> <Kmax>\n"
        "families: weightmod, even, elem, symsum, full, random, product, subcube\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { usage(); return 1; }
    if (strcmp(argv[1], "selftest") == 0) { selftest(); return 0; }
    if (strcmp(argv[1], "one") != 0 || argc < 6) { usage(); return 1; }
    const char *fam = argv[2];
    int N = atoi(argv[3]);
    int param = atoi(argv[4]);
    int Kmax = atoi(argv[5]);
    unsigned seed = (argc >= 7) ? (unsigned)strtoul(argv[6], NULL, 10) : 1u;
    if (N < 1 || N > MAXN) { fprintf(stderr, "bad N\n"); return 1; }
    int L = 1 << N;
    uint8_t *Z = calloc((size_t)L, 1);
    int deg_q = -1;
    if (strcmp(fam, "weightmod") == 0) {
        set_weight_mod(Z, N, param);
        deg_q = anf_degree_weight_mod(N, param);
    } else if (strcmp(fam, "even") == 0) {
        set_weight_mod(Z, N, 2);
        deg_q = 1;
    } else if (strcmp(fam, "elem") == 0) {
        set_elem_zero(Z, N, param);
        deg_q = param;
    } else if (strcmp(fam, "symsum") == 0) {
        set_symsum_zero(Z, N, param);
        deg_q = anf_degree_symsum(N, param);
    } else if (strcmp(fam, "full") == 0) {
        for (int i = 0; i < L; i++) Z[i] = 1;
        deg_q = 0;
    } else if (strcmp(fam, "subcube") == 0) {
        set_subcube_zero(Z, N, param);
        deg_q = param;
    } else if (strcmp(fam, "random") == 0) {
        uint32_t rng = seed ? seed : 1u;
        random_poly_zero(Z, N, param, &rng, &deg_q);
    } else if (strcmp(fam, "product") == 0) {
        /* param = t*100 + s, seed required */
        int t = param / 100;
        int s = param % 100;
        uint32_t rng = seed ? seed : 1u;
        random_product_zero(Z, N, t, s, &rng, &deg_q);
    } else {
        fprintf(stderr, "unknown family\n");
        return 1;
    }
    int exact = 0;
    int o = origin_degree(Z, N, Kmax, &exact);
    int absZ = card_set(Z, N);
    int n_ones = L - absZ;
    int coord = coord_cube_dim(Z, N);
    int eg = embed_greedy(Z, N);
    if (coord > eg) eg = coord;
    /* Closed form for weight layers: multiples of m. */
    int embed = eg;
    int embed_exact_flag = 0;
    if (strcmp(fam, "weightmod") == 0 || strcmp(fam, "even") == 0) {
        int m = (strcmp(fam, "even") == 0) ? 2 : param;
        embed = N / m;
        embed_exact_flag = 1;
        if (eg > embed) {
            fprintf(stderr, "WARN greedy embed %d > closed %d\n", eg, embed);
        }
    } else if (strcmp(fam, "subcube") == 0) {
        embed = N - param;
        embed_exact_flag = 1;
    } else if (N <= 10) {
        int ex = 0;
        int ed = embed_dim(Z, N, &ex);
        if (ed < eg) ed = eg;
        embed = ed;
        embed_exact_flag = ex;
    }
    int afl = af_lower(n_ones, N);
    int rank = -1, fdeg = -1;
    if (N <= 16) fourier_stats(Z, N, &rank, &fdeg);

    int Kh = o;
    if (!exact) Kh = Kmax;
    if (Kh > Kmax) Kh = Kmax;
    if (Kh < 0) Kh = 0;
    /* Hilbert up to min(Kh, Kmax) but cap so binom <= MAXM */
    int H = -1, down = -1, fmax = -1;
    int hlev[MAXN + 1];
    memset(hlev, 0, sizeof hlev);
    int KK = Kh;
    while (KK > 0 && binom_sum(N, KK) > MAXM) KK--;
    if (KK >= 0 && binom_sum(N, KK) <= MAXM && !(strcmp(fam, "random") == 0 && N > 12)) {
        H = hilbert_leq(Z, N, KK, hlev, &down, &fmax);
    }
    /* print a single machine row */
    printf("fam=%s N=%d param=%d seed=%u deg_q=%d absZ=%d n_ones=%d o=%d o_exact=%d "
           "embed=%d embed_exact=%d coord=%d af=%d comm_rank=%d fourier_deg=%d "
           "H=%d H_K=%d downset=%d foot_maxdeg=%d",
           fam, N, param, seed, deg_q, absZ, n_ones, o, exact,
           embed, embed_exact_flag, coord, afl, rank, fdeg,
           H, KK, down, fmax);
    printf(" h=");
    for (int d = 0; d <= KK; d++) {
        if (d) printf(",");
        printf("%d", hlev[d]);
    }
    printf("\n");
    free(Z);
    return 0;
}
