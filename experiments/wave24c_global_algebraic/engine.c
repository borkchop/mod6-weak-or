/* Wave 24C global algebraic / communication engine.
 * Modes are documented in README.md. All arithmetic is exact. */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 24
#define MAXPTS (1 << 16)
#define MAXMON 20000

static int N;
static int POW;

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + ts.tv_nsec * 1e-9;
}

/* ---------- combinations / monomial lists ---------- */
static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int mon_count(int n, int d) {
    int s = 0;
    for (int k = 0; k <= d && k <= n; k++) s += binom(n, k);
    return s;
}

static int fill_monomials(int n, int d, uint32_t *out) {
    int m = 0;
    int lim = 1 << n;
    for (int mask = 0; mask < lim; mask++) {
        if (popcnt((unsigned)mask) <= d) out[m++] = (uint32_t)mask;
    }
    return m;
}

/* ---------- F2 ANF ---------- */
/* coeff[mask] in {0,1} for mask < 2^N, constant term forced 0 by caller. */
static void eval_f2_all(int n, const uint8_t *coeff, uint8_t *val) {
    int pts = 1 << n;
    memset(val, 0, pts);
    for (int mon = 0; mon < pts; mon++) {
        if (!coeff[mon]) continue;
        /* add 1 on the subcube where mon bits are set */
        int free = ((1 << n) - 1) ^ mon;
        for (int sub = free;; sub = (sub - 1) & free) {
            val[mon | sub] ^= 1;
            if (sub == 0) break;
        }
    }
}

static int anf_degree_f2(int n, const uint8_t *coeff) {
    int d = 0;
    int pts = 1 << n;
    for (int m = 1; m < pts; m++)
        if (coeff[m] && popcnt((unsigned)m) > d) d = popcnt((unsigned)m);
    return d;
}

static void anf_from_values_f2(int n, const uint8_t *val, uint8_t *coeff) {
    int pts = 1 << n;
    memcpy(coeff, val, pts);
    for (int i = 0; i < n; i++) {
        for (int mask = 0; mask < pts; mask++) {
            if (mask & (1 << i)) coeff[mask] ^= coeff[mask ^ (1 << i)];
        }
    }
}

/* ---------- F3 linear algebra ---------- */
static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

/* Rank of an nrows x ncols matrix over F3, row-major, entries 0,1,2.
 * Destroys A. */
static int rank_f3(int nrows, int ncols, uint8_t *A) {
    int rank = 0;
    int row = 0;
    for (int col = 0; col < ncols && row < nrows; col++) {
        int piv = -1;
        for (int r = row; r < nrows; r++) {
            if (A[r * ncols + col]) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = col; c < ncols; c++) {
                uint8_t tmp = A[row * ncols + c];
                A[row * ncols + c] = A[piv * ncols + c];
                A[piv * ncols + c] = tmp;
            }
        }
        uint8_t inv = A[row * ncols + col] == 1 ? 1 : 2; /* 2*2=1 mod 3 */
        for (int c = col; c < ncols; c++)
            A[row * ncols + c] = (uint8_t)mod3(A[row * ncols + c] * inv);
        for (int r = 0; r < nrows; r++) {
            if (r == row || !A[r * ncols + col]) continue;
            uint8_t f = A[r * ncols + col];
            for (int c = col; c < ncols; c++)
                A[r * ncols + c] = (uint8_t)mod3(A[r * ncols + c] - f * A[row * ncols + c]);
        }
        row++;
        rank++;
    }
    return rank;
}

static int rank_f2(int nrows, int ncols, uint8_t *A) {
    int rank = 0, row = 0;
    for (int col = 0; col < ncols && row < nrows; col++) {
        int piv = -1;
        for (int r = row; r < nrows; r++) {
            if (A[r * ncols + col] & 1) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = col; c < ncols; c++) {
                uint8_t tmp = A[row * ncols + c];
                A[row * ncols + c] = A[piv * ncols + c];
                A[piv * ncols + c] = tmp;
            }
        }
        for (int r = 0; r < nrows; r++) {
            if (r == row || !(A[r * ncols + col] & 1)) continue;
            for (int c = col; c < ncols; c++) A[r * ncols + c] ^= A[row * ncols + c];
        }
        row++;
        rank++;
    }
    return rank;
}

/* Evaluation matrix of monomials of degree <= K on the listed points.
 * Returns rank over F3. */
static int eval_rank_f3(int n, int K, const uint16_t *pts, int np) {
    uint32_t *mons = (uint32_t *)malloc(sizeof(uint32_t) * MAXMON);
    int nm = fill_monomials(n, K, mons);
    if (nm > MAXMON || np <= 0) {
        free(mons);
        return -1;
    }
    uint8_t *A = (uint8_t *)calloc((size_t)np * nm, 1);
    for (int i = 0; i < np; i++) {
        uint32_t x = pts[i];
        for (int j = 0; j < nm; j++)
            A[i * nm + j] = ((x & mons[j]) == mons[j]) ? 1 : 0;
    }
    int r = rank_f3(np, nm, A);
    free(A);
    free(mons);
    return r;
}

static int origin_degree_from_zeros(int n, const uint8_t *is_zero, int zcount) {
    uint16_t *Z = (uint16_t *)malloc(sizeof(uint16_t) * zcount);
    uint16_t *Zp = (uint16_t *)malloc(sizeof(uint16_t) * zcount);
    int nz = 0, np = 0;
    int pts = 1 << n;
    for (int x = 0; x < pts; x++) {
        if (!is_zero[x]) continue;
        Z[nz++] = (uint16_t)x;
        if (x) Zp[np++] = (uint16_t)x;
    }
    int o = n; /* origin indicator degree <= n */
    for (int K = 0; K <= n; K++) {
        int nm = mon_count(n, K);
        if (nm > MAXMON) break;
        int rZ = eval_rank_f3(n, K, Z, nz);
        int rP = (np == 0) ? 0 : eval_rank_f3(n, K, Zp, np);
        if (rZ == rP + 1) {
            o = K;
            break;
        }
    }
    free(Z);
    free(Zp);
    return o;
}

/* Hilbert ranks h_Z(k) for k=0..kmax */
static void hilbert_ranks(int n, const uint8_t *is_zero, int kmax, int *h) {
    int pts = 1 << n;
    int zc = 0;
    for (int x = 0; x < pts; x++) zc += is_zero[x];
    uint16_t *Z = (uint16_t *)malloc(sizeof(uint16_t) * zc);
    int nz = 0;
    for (int x = 0; x < pts; x++)
        if (is_zero[x]) Z[nz++] = (uint16_t)x;
    for (int k = 0; k <= kmax; k++) h[k] = eval_rank_f3(n, k, Z, nz);
    free(Z);
}

/* Max dimension of a coordinate subcube through the origin contained in zeros.
 * Equivalent to max |S| such that every x supported in S is a zero. */
static int max_origin_coord_subcube(int n, const uint8_t *is_zero) {
    int best = 0;
    /* DP over masks: ok[mask] = all submasks of mask are zeros. */
    int pts = 1 << n;
    uint8_t *ok = (uint8_t *)malloc(pts);
    ok[0] = is_zero[0];
    for (int mask = 1; mask < pts; mask++) {
        if (!is_zero[mask]) {
            ok[mask] = 0;
            continue;
        }
        int good = 1;
        for (int b = 0; b < n; b++) {
            if (mask & (1 << b)) {
                if (!ok[mask ^ (1 << b)]) {
                    good = 0;
                    break;
                }
            }
        }
        ok[mask] = (uint8_t)good;
        if (good && popcnt((unsigned)mask) > best) best = popcnt((unsigned)mask);
    }
    free(ok);
    return best;
}

/* Greedy lower bound on max linear subspace dimension inside zeros. */
static int greedy_subspace_dim(int n, const uint8_t *is_zero) {
    int pts = 1 << n;
    uint16_t basis[MAXN];
    int dim = 0;
    uint8_t *in_span = (uint8_t *)calloc(pts, 1);
    in_span[0] = 1;
    int span_sz = 1;
    for (int v = 1; v < pts; v++) {
        if (!is_zero[v] || in_span[v]) continue;
        /* check v + span subset zeros */
        int good = 1;
        for (int x = 0; x < pts; x++) {
            if (in_span[x] && !is_zero[x ^ v]) {
                good = 0;
                break;
            }
        }
        if (!good) continue;
        /* add coset */
        for (int x = 0; x < pts; x++) {
            if (in_span[x]) in_span[x ^ v] = 1;
        }
        basis[dim++] = (uint16_t)v;
        span_sz *= 2;
        (void)basis;
        (void)span_sz;
    }
    free(in_span);
    return dim;
}

/* Exact max linear subspace dimension, only for n <= 10. */
static int exact_subspace_dim_rec(int n, const uint8_t *S, uint32_t *span, int span_sz,
                                  int start, int dim, int *best) {
    if (dim > *best) *best = dim;
    int pts = 1 << n;
    if (*best >= n) return *best;
    for (int v = start; v < pts; v++) {
        if (!S[v]) continue;
        int in = 0;
        for (int i = 0; i < span_sz; i++)
            if (span[i] == (uint32_t)v) {
                in = 1;
                break;
            }
        if (in) continue;
        int good = 1;
        for (int i = 0; i < span_sz; i++) {
            if (!S[span[i] ^ (uint32_t)v]) {
                good = 0;
                break;
            }
        }
        if (!good) continue;
        int new_sz = span_sz;
        for (int i = 0; i < span_sz; i++) span[new_sz++] = span[i] ^ (uint32_t)v;
        exact_subspace_dim_rec(n, S, span, new_sz, v + 1, dim + 1, best);
        if (*best >= n) return *best;
    }
    return *best;
}

/* Enumerate k-dimensional subspaces in RREF and test containment in S. */
static int subspace_in_set_rref(int n, int k, const uint8_t *S, int *piv, uint32_t *rows) {
    (void)n;
    (void)piv;
    int pts_k = 1 << k;
    for (int mask = 0; mask < pts_k; mask++) {
        uint32_t v = 0;
        for (int i = 0; i < k; i++)
            if (mask & (1 << i)) v ^= rows[i];
        if (!S[v]) return 0;
    }
    (void)n;
    (void)piv;
    return 1;
}

static int rref_search(int n, int k, const uint8_t *S, int idx, int start_col, int *piv,
                       uint32_t *rows) {
    if (idx == k) return subspace_in_set_rref(n, k, S, piv, rows);
    for (int col = start_col; col <= n - (k - idx); col++) {
        piv[idx] = col;
        /* free columns are those > col that are not later pivots; we fill
         * free bits after all pivots chosen, so recurse pivots first. */
        if (rref_search(n, k, S, idx + 1, col + 1, piv, rows)) return 1;
    }
    return 0;
}

static int fill_free_and_test(int n, int k, const uint8_t *S, int *piv, uint32_t *rows,
                              int row, int bitpos, int *free_cols, int nfree) {
    if (row == k) return subspace_in_set_rref(n, k, S, piv, rows);
    if (bitpos == nfree) return fill_free_and_test(n, k, S, piv, rows, row + 1, 0, free_cols, nfree);
    /* try 0 then 1 on this free position of this row */
    uint32_t save = rows[row];
    rows[row] = save & ~(1u << free_cols[bitpos]);
    if (fill_free_and_test(n, k, S, piv, rows, row, bitpos + 1, free_cols, nfree)) return 1;
    rows[row] = save | (1u << free_cols[bitpos]);
    if (fill_free_and_test(n, k, S, piv, rows, row, bitpos + 1, free_cols, nfree)) return 1;
    rows[row] = save;
    return 0;
}

static int pivot_search(int n, int k, const uint8_t *S, int idx, int start_col, int *piv) {
    if (idx == k) {
        uint32_t rows[8];
        int free_cols[8];
        int nfree = 0;
        int is_piv[MAXN] = {0};
        for (int i = 0; i < k; i++) is_piv[piv[i]] = 1;
        for (int c = 0; c < n; c++)
            if (!is_piv[c]) free_cols[nfree++] = c;
        for (int i = 0; i < k; i++) {
            rows[i] = 1u << piv[i];
            /* later pivot columns must be 0 in RREF */
            for (int j = i + 1; j < k; j++) rows[i] &= ~(1u << piv[j]);
        }
        /* earlier pivot columns also 0 */
        for (int i = 0; i < k; i++)
            for (int j = 0; j < i; j++) rows[i] &= ~(1u << piv[j]);
        return fill_free_and_test(n, k, S, piv, rows, 0, 0, free_cols, nfree);
    }
    for (int col = start_col; col <= n - (k - idx); col++) {
        piv[idx] = col;
        if (pivot_search(n, k, S, idx + 1, col + 1, piv)) return 1;
    }
    return 0;
}

static int has_subspace_dim(int n, int k, const uint8_t *S) {
    if (k <= 0) return S[0] ? 1 : 0;
    if (k > n) return 0;
    int piv[8];
    return pivot_search(n, k, S, 0, 0, piv);
}

static int exact_subspace_dim(int n, const uint8_t *S) {
    if (n > 8) return -1;
    if (!S[0]) return -1;
    int best = 0;
    for (int k = 1; k <= n; k++) {
        if (has_subspace_dim(n, k, S)) best = k;
        else break;
    }
    return best;
}

/* Alon-Furedi style: min nonzeros of nonzero deg-d F2 function is 2^{n-d}. */
static int rm_zero_lower(int n, int d) {
    if (d >= n) return 1;
    return 1 << (n - d);
}

/* ---------- communication matrices ---------- */
static int rank_and_poly_f2(int n, const uint8_t *coeff) {
    /* Matrix M[x,y] = q(x & y) over F2, rank. n <= 6 exhaustive rows 2^n. */
    int pts = 1 << n;
    uint8_t val[1 << 12];
    eval_f2_all(n, coeff, val);
    uint8_t *A = (uint8_t *)malloc((size_t)pts * pts);
    for (int x = 0; x < pts; x++)
        for (int y = 0; y < pts; y++) A[x * pts + y] = val[x & y];
    int r = rank_f2(pts, pts, A);
    free(A);
    return r;
}

static int rank_disj_f2(int n) {
    int pts = 1 << n;
    uint8_t *A = (uint8_t *)malloc((size_t)pts * pts);
    for (int x = 0; x < pts; x++)
        for (int y = 0; y < pts; y++) A[x * pts + y] = ((x & y) == 0) ? 1 : 0;
    int r = rank_f2(pts, pts, A);
    free(A);
    return r;
}

static int rank_inner_f3(int n) {
    int pts = 1 << n;
    uint8_t *A = (uint8_t *)malloc((size_t)pts * pts);
    for (int x = 0; x < pts; x++)
        for (int y = 0; y < pts; y++) A[x * pts + y] = (uint8_t)(popcnt((unsigned)(x & y)) % 3);
    int r = rank_f3(pts, pts, A);
    free(A);
    return r;
}

/* Real/integer rank lower bound proxy: singleton fooling number. */
static int singleton_fooling(int n) { return n; }

/* ---------- F3 polynomial nonzero-set subspace ---------- */
static void eval_f3_all(int n, const uint8_t *coeff, uint8_t *val) {
    int pts = 1 << n;
    memset(val, 0, pts);
    for (int mon = 0; mon < pts; mon++) {
        if (!coeff[mon]) continue;
        int free = ((1 << n) - 1) ^ mon;
        for (int sub = free;; sub = (sub - 1) & free) {
            val[mon | sub] = (uint8_t)mod3(val[mon | sub] + coeff[mon]);
            if (sub == 0) break;
        }
    }
}

/* ---------- families ---------- */
static void set_zero_coeff(int n, uint8_t *c) { memset(c, 0, 1 << n); }

static void family_parity(int n, uint8_t *c) {
    set_zero_coeff(n, c);
    for (int i = 0; i < n; i++) c[1 << i] = 1;
}

static void family_e_d(int n, int d, uint8_t *c) {
    set_zero_coeff(n, c);
    if (d <= 0 || d > n) return;
    /* elementary symmetric e_d: every d-set */
    int pts = 1 << n;
    for (int m = 0; m < pts; m++)
        if (popcnt((unsigned)m) == d) c[m] = 1;
}

static void family_e1_plus_ed(int n, int d, uint8_t *c) {
    family_e_d(n, d, c);
    for (int i = 0; i < n; i++) c[1 << i] ^= 1;
}

static void family_matching(int n, uint8_t *c) {
    set_zero_coeff(n, c);
    for (int i = 0; i + 1 < n; i += 2) c[(1 << i) | (1 << (i + 1))] = 1;
}

static void family_and_block(int n, int d, uint8_t *c) {
    set_zero_coeff(n, c);
    if (d <= n) c[(1 << d) - 1] = 1;
}

static void family_random(int n, int d, uint8_t *c, unsigned seed) {
    set_zero_coeff(n, c);
    int pts = 1 << n;
    unsigned s = seed ? seed : 1;
    for (int m = 1; m < pts; m++) {
        if (popcnt((unsigned)m) > d) continue;
        s = s * 1664525u + 1013904223u;
        c[m] = (s >> 16) & 1;
    }
    /* ensure not identically zero */
    int any = 0;
    for (int m = 1; m < pts; m++) any |= c[m];
    if (!any) c[1] = 1;
}

/* Weight-mod-3 partner: F=0 iff weight % 3 == 0. Degree 2 over F3. */
static int weight_mod3_is_zero(int x) { return (popcnt((unsigned)x) % 3) == 0; }

static int is_weak_or_weight_mod3(int n, const uint8_t *qval) {
    int pts = 1 << n;
    if (qval[0] != 0) return 0;
    for (int x = 1; x < pts; x++) {
        if (qval[x] == 0 && weight_mod3_is_zero(x)) return 0;
    }
    return 1;
}

/* ---------- I/O helpers ---------- */
static void zeros_from_q(int n, const uint8_t *coeff, uint8_t *is_zero, uint8_t *qval, int *zc) {
    eval_f2_all(n, coeff, qval);
    int pts = 1 << n;
    *zc = 0;
    for (int x = 0; x < pts; x++) {
        is_zero[x] = (qval[x] == 0);
        *zc += is_zero[x];
    }
}

static void print_q_hex(int n, const uint8_t *coeff) {
    int pts = 1 << n;
    for (int m = 0; m < pts; m++) putchar(coeff[m] ? '1' : '0');
}

/* Parse bitstring of length 2^n into coeff. */
static int parse_q_bits(int n, const char *s, uint8_t *coeff) {
    int pts = 1 << n;
    if ((int)strlen(s) != pts) return 0;
    for (int i = 0; i < pts; i++) {
        if (s[i] != '0' && s[i] != '1') return 0;
        coeff[i] = (uint8_t)(s[i] - '0');
    }
    coeff[0] = 0;
    return 1;
}

/* ---------- modes ---------- */
static int mode_analyze(int n, const uint8_t *coeff) {
    N = n;
    POW = 1 << n;
    uint8_t *qval = (uint8_t *)malloc(POW);
    uint8_t *is_zero = (uint8_t *)malloc(POW);
    int zc = 0;
    zeros_from_q(n, coeff, is_zero, qval, &zc);
    int deg = anf_degree_f2(n, coeff);
    int o = origin_degree_from_zeros(n, is_zero, zc);
    int cube = max_origin_coord_subcube(n, is_zero);
    int gdim = greedy_subspace_dim(n, is_zero);
    int edim = exact_subspace_dim(n, is_zero);
    int kmax = n < 8 ? n : 8;
    int h[MAXN + 1];
    hilbert_ranks(n, is_zero, kmax, h);
    int ksat = -1;
    for (int k = 0; k <= kmax; k++)
        if (h[k] == zc) {
            ksat = k;
            break;
        }
    printf("N %d DEG %d Z %d O %d CUBE %d GSUB %d ESUB %d KSAT %d RMZ %d WMOD3 %d\n", n, deg, zc, o,
           cube, gdim, edim, ksat, rm_zero_lower(n, deg), is_weak_or_weight_mod3(n, qval));
    printf("HILB");
    for (int k = 0; k <= kmax; k++) printf(" %d", h[k]);
    printf("\nQBITS ");
    print_q_hex(n, coeff);
    printf("\n");
    free(qval);
    free(is_zero);
    return 0;
}

static int mode_family(int n, const char *name, int d, unsigned seed) {
    uint8_t *coeff = (uint8_t *)malloc(1 << n);
    if (!strcmp(name, "parity")) family_parity(n, coeff);
    else if (!strcmp(name, "ed")) family_e_d(n, d, coeff);
    else if (!strcmp(name, "e1ed")) family_e1_plus_ed(n, d, coeff);
    else if (!strcmp(name, "matching")) family_matching(n, coeff);
    else if (!strcmp(name, "and")) family_and_block(n, d, coeff);
    else if (!strcmp(name, "rand")) family_random(n, d, coeff, seed);
    else {
        fprintf(stderr, "unknown family\n");
        free(coeff);
        return 1;
    }
    int rc = mode_analyze(n, coeff);
    free(coeff);
    return rc;
}

/* Exhaustive census: every nonzero q of degree <= d, q(0)=0.
 * Records min origin degree and the adversary achieving it. */
static int mode_exhaustive(int n, int d) {
    if (n > 6) {
        fprintf(stderr, "exhaustive n<=6\n");
        return 1;
    }
    int pts = 1 << n;
    /* monomials of degree 1..d */
    int mons[64];
    int nm = 0;
    for (int m = 1; m < pts; m++)
        if (popcnt((unsigned)m) <= d) mons[nm++] = m;
    if (nm > 22) {
        fprintf(stderr, "too many monomials %d\n", nm);
        return 1;
    }
    uint8_t *coeff = (uint8_t *)malloc(pts);
    uint8_t *qval = (uint8_t *)malloc(pts);
    uint8_t *is_zero = (uint8_t *)malloc(pts);
    int total = 1 << nm;
    int min_o = 99, max_o = -1;
    int min_count = 0;
    int z_at_min = 0, cube_at_min = 0, gsub_at_min = 0;
    int hilb_full_at_min = 0;
    uint8_t best[64];
    int checked = 0;
    int weak_wmod3 = 0;
    double t0 = now_sec();
    for (int mask = 1; mask < total; mask++) {
        memset(coeff, 0, pts);
        for (int i = 0; i < nm; i++)
            if (mask & (1 << i)) coeff[mons[i]] = 1;
        int zc = 0;
        zeros_from_q(n, coeff, is_zero, qval, &zc);
        int o = origin_degree_from_zeros(n, is_zero, zc);
        checked++;
        if (is_weak_or_weight_mod3(n, qval)) weak_wmod3++;
        if (o < min_o) {
            min_o = o;
            min_count = 1;
            z_at_min = zc;
            memcpy(best, coeff, pts);
        } else if (o == min_o) {
            min_count++;
        }
        if (o > max_o) max_o = o;
        if (now_sec() - t0 > 170.0) {
            fprintf(stderr, "timeout exhaustive\n");
            break;
        }
    }
    memset(coeff, 0, pts);
    memcpy(coeff, best, pts);
    zeros_from_q(n, coeff, is_zero, qval, &z_at_min);
    cube_at_min = max_origin_coord_subcube(n, is_zero);
    gsub_at_min = greedy_subspace_dim(n, is_zero);
    {
        int h[8];
        int kmax = n < 7 ? n : 7;
        hilbert_ranks(n, is_zero, kmax, h);
        hilb_full_at_min = (min_o <= kmax) ? (h[min_o] == z_at_min) : -1;
    }
    printf("EXHAUSTIVE N %d D %d CHECKED %d MIN_O %d MAX_O %d MIN_COUNT %d ZMIN %d CUBEMIN %d "
           "GSUBMIN %d HFULLMIN %d WMOD3 %d TIME %.3f\n",
           n, d, checked, min_o, max_o, min_count, z_at_min, cube_at_min, gsub_at_min,
           hilb_full_at_min, weak_wmod3, now_sec() - t0);
    printf("ADVERSARY ");
    print_q_hex(n, best);
    printf("\n");
    free(coeff);
    free(qval);
    free(is_zero);
    return 0;
}

/* Adversarial hillclimb: minimize origin degree among deg<=d polynomials. */
static int mode_adversary(int n, int d, int steps, unsigned seed) {
    if (n > 12) {
        fprintf(stderr, "adversary n<=12 for exact origin degree\n");
        return 1;
    }
    int pts = 1 << n;
    uint8_t *coeff = (uint8_t *)malloc(pts);
    uint8_t *bestc = (uint8_t *)malloc(pts);
    uint8_t *qval = (uint8_t *)malloc(pts);
    uint8_t *is_zero = (uint8_t *)malloc(pts);
    family_random(n, d, coeff, seed);
    memcpy(bestc, coeff, pts);
    int zc = 0;
    zeros_from_q(n, coeff, is_zero, qval, &zc);
    int best_o = origin_degree_from_zeros(n, is_zero, zc);
    int best_z = zc;
    unsigned s = seed ? seed : 1;
    int mons[4096];
    int nm = 0;
    for (int m = 1; m < pts; m++)
        if (popcnt((unsigned)m) <= d) mons[nm++] = m;
    double t0 = now_sec();
    int acc = 0;
    for (int t = 0; t < steps; t++) {
        s = s * 1664525u + 1013904223u;
        int idx = (int)(s % (unsigned)nm);
        coeff[mons[idx]] ^= 1;
        int any = 0;
        for (int i = 0; i < nm; i++) any |= coeff[mons[i]];
        if (!any) {
            coeff[mons[idx]] ^= 1;
            continue;
        }
        zeros_from_q(n, coeff, is_zero, qval, &zc);
        int o = origin_degree_from_zeros(n, is_zero, zc);
        if (o < best_o || (o == best_o && zc < best_z)) {
            best_o = o;
            best_z = zc;
            memcpy(bestc, coeff, pts);
            acc++;
        } else {
            /* occasional sideways / uphill */
            s = s * 1664525u + 1013904223u;
            if ((s & 31) != 0) coeff[mons[idx]] ^= 1;
        }
        if (now_sec() - t0 > 170.0) break;
    }
    printf("ADVERSARY_SEARCH N %d D %d BEST_O %d BEST_Z %d ACCEPT %d TIME %.3f\n", n, d, best_o,
           best_z, acc, now_sec() - t0);
    memcpy(coeff, bestc, pts);
    free(qval);
    free(is_zero);
    int rc = mode_analyze(n, coeff);
    free(coeff);
    free(bestc);
    return rc;
}

/* Cheap invariants through N=24: |Z|, RM bound, origin coord cube, greedy subspace.
 * Exact origin degree omitted. */
static int mode_cheap(int n, const uint8_t *coeff) {
    if (n > 24) return 1;
    int pts = 1 << n;
    uint8_t *qval = (uint8_t *)malloc(pts);
    uint8_t *is_zero = (uint8_t *)malloc(pts);
    int zc = 0;
    zeros_from_q(n, coeff, is_zero, qval, &zc);
    int deg = anf_degree_f2(n, coeff);
    int cube = 0;
    if (n <= 20) cube = max_origin_coord_subcube(n, is_zero);
    else {
        /* greedy coordinate cube: grow a set of free coordinates */
        int freeb[MAXN];
        int f = 0;
        for (int i = 0; i < n; i++) {
            int good = 1;
            int nfree = f + 1;
            int lim = 1 << nfree;
            freeb[f] = i;
            for (int mask = 0; mask < lim; mask++) {
                int x = 0;
                for (int b = 0; b < nfree; b++)
                    if (mask & (1 << b)) x |= 1 << freeb[b];
                if (qval[x]) {
                    good = 0;
                    break;
                }
            }
            if (good) f++;
        }
        cube = f;
    }
    int gdim = (n <= 12) ? greedy_subspace_dim(n, is_zero) : -1;
    printf("CHEAP N %d DEG %d Z %d RMZ %d CUBE %d GSUB %d WMOD3 %d\n", n, deg, zc,
           rm_zero_lower(n, deg), cube, gdim, is_weak_or_weight_mod3(n, qval));
    free(qval);
    free(is_zero);
    return 0;
}

static int mode_cheap_family(int n, const char *name, int d, unsigned seed) {
    uint8_t *coeff = (uint8_t *)malloc(1 << n);
    if (!strcmp(name, "parity")) family_parity(n, coeff);
    else if (!strcmp(name, "ed")) family_e_d(n, d, coeff);
    else if (!strcmp(name, "e1ed")) family_e1_plus_ed(n, d, coeff);
    else if (!strcmp(name, "matching")) family_matching(n, coeff);
    else if (!strcmp(name, "and")) family_and_block(n, d, coeff);
    else if (!strcmp(name, "rand")) family_random(n, d, coeff, seed);
    else {
        free(coeff);
        return 1;
    }
    printf("FAMILY %s D %d SEED %u\n", name, d, seed);
    int rc = mode_cheap(n, coeff);
    free(coeff);
    return rc;
}

/* NZSpan tightness: search F3 polynomials of degree <= D with P(0)=1
 * minimizing exact subspace dimension of the nonzero set. n<=8. */
static int mode_nzspan(int n, int D, int samples, unsigned seed) {
    if (n > 8) {
        fprintf(stderr, "nzspan n<=8\n");
        return 1;
    }
    int pts = 1 << n;
    uint8_t *coeff = (uint8_t *)malloc(pts);
    uint8_t *val = (uint8_t *)malloc(pts);
    uint8_t *nz = (uint8_t *)malloc(pts);
    int mons[256];
    int nm = 0;
    for (int m = 1; m < pts; m++)
        if (popcnt((unsigned)m) <= D) mons[nm++] = m;
    unsigned s = seed ? seed : 1;
    int min_dim = 99, max_dim = -1;
    int min_nz = 0;
    uint8_t best[256];
    double t0 = now_sec();
    /* include the explicit product P = prod_{i<D} (1 - x_i) */
    memset(coeff, 0, pts);
    /* expand prod (1-x_i) for i<D: coeff of mask = (-1)^{wt} if mask subset of first D bits */
    int block = (D >= n) ? pts - 1 : ((1 << D) - 1);
    for (int m = 0; m < pts; m++) {
        if ((m & ~block) == 0) {
            int wt = popcnt((unsigned)m);
            coeff[m] = (wt % 2 == 0) ? 1 : 2; /* (-1)^wt mod 3: 1 or 2 */
        }
    }
    eval_f3_all(n, coeff, val);
    int nzc = 0;
    for (int x = 0; x < pts; x++) {
        nz[x] = val[x] != 0;
        nzc += nz[x];
    }
    int dim = exact_subspace_dim(n, nz);
    printf("NZ_PRODUCT N %d D %d NZ %d SUB %d P0 %d\n", n, D, nzc, dim, val[0]);

    for (int t = 0; t < samples; t++) {
        memset(coeff, 0, pts);
        coeff[0] = 1;
        for (int i = 0; i < nm; i++) {
            s = s * 1664525u + 1013904223u;
            coeff[mons[i]] = (uint8_t)((s >> 8) % 3);
        }
        eval_f3_all(n, coeff, val);
        if (val[0] == 0) continue;
        nzc = 0;
        for (int x = 0; x < pts; x++) {
            nz[x] = val[x] != 0;
            nzc += nz[x];
        }
        dim = exact_subspace_dim(n, nz);
        if (dim >= 0 && dim < min_dim) {
            min_dim = dim;
            min_nz = nzc;
            memcpy(best, coeff, pts);
        }
        if (dim > max_dim) max_dim = dim;
        if (now_sec() - t0 > 170.0) break;
    }
    printf("NZSPAN N %d D %d SAMPLES %d MIN_SUB %d MAX_SUB %d MIN_NZ %d TIME %.3f\n", n, D, samples,
           min_dim, max_dim, min_nz, now_sec() - t0);
    free(coeff);
    free(val);
    free(nz);
    return 0;
}

static int mode_comm(int n) {
    if (n > 6) {
        fprintf(stderr, "comm n<=6\n");
        return 1;
    }
    uint8_t *coeff = (uint8_t *)malloc(1 << n);
    family_parity(n, coeff);
    int r_par = rank_and_poly_f2(n, coeff);
    family_e_d(n, 2, coeff);
    int r_e2 = rank_and_poly_f2(n, coeff);
    family_matching(n, coeff);
    int r_match = rank_and_poly_f2(n, coeff);
    family_and_block(n, 2, coeff);
    int r_and = rank_and_poly_f2(n, coeff);
    int r_disj = rank_disj_f2(n);
    int r_in = rank_inner_f3(n);
    int md2 = mon_count(n, 2);
    int md3 = mon_count(n, 3);
    printf("COMM N %d RANK_DISJ_F2 %d RANK_INNER_F3 %d RANK_PARITY_AND %d RANK_E2_AND %d "
           "RANK_MATCH_AND %d RANK_AND2_AND %d MON_LE2 %d MON_LE3 %d FOOL %d\n",
           n, r_disj, r_in, r_par, r_e2, r_match, r_and, md2, md3, singleton_fooling(n));
    free(coeff);
    return 0;
}

/* Macaulay / evaluation growth: first k with h_Z(k) < mon_count, and ksat. */
static int mode_macaulay(int n, const uint8_t *coeff) {
    int pts = 1 << n;
    uint8_t *qval = (uint8_t *)malloc(pts);
    uint8_t *is_zero = (uint8_t *)malloc(pts);
    int zc = 0;
    zeros_from_q(n, coeff, is_zero, qval, &zc);
    int kmax = n;
    if (mon_count(n, kmax) > MAXMON) {
        while (kmax > 0 && mon_count(n, kmax) > MAXMON) kmax--;
    }
    printf("MACAULAY N %d Z %d", n, zc);
    int first_def = -1, ksat = -1;
    for (int k = 0; k <= kmax; k++) {
        int h = 0;
        int dummy_zc = zc;
        (void)dummy_zc;
        int tmp[MAXN + 1];
        hilbert_ranks(n, is_zero, k, tmp);
        h = tmp[k];
        int mc = mon_count(n, k);
        printf(" %d:%d/%d", k, h, mc);
        if (first_def < 0 && h < mc) first_def = k;
        if (ksat < 0 && h == zc) ksat = k;
    }
    printf(" FIRST_DEF %d KSAT %d\n", first_def, ksat);
    free(qval);
    free(is_zero);
    return 0;
}

static void usage(void) {
    fprintf(stderr,
            "usage:\n"
            "  engine analyze N BITS\n"
            "  engine family N NAME D [SEED]\n"
            "  engine exhaustive N D\n"
            "  engine adversary N D STEPS SEED\n"
            "  engine cheapfamily N NAME D [SEED]\n"
            "  engine nzspan N D SAMPLES SEED\n"
            "  engine comm N\n"
            "  engine macaulay N BITS\n");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        usage();
        return 1;
    }
    if (!strcmp(argv[1], "analyze") && argc == 4) {
        int n = atoi(argv[2]);
        uint8_t *coeff = (uint8_t *)malloc(1 << n);
        if (!parse_q_bits(n, argv[3], coeff)) return 1;
        int rc = mode_analyze(n, coeff);
        free(coeff);
        return rc;
    }
    if (!strcmp(argv[1], "family") && argc >= 5) {
        int n = atoi(argv[2]);
        int d = atoi(argv[4]);
        unsigned seed = argc >= 6 ? (unsigned)atoi(argv[5]) : 1u;
        return mode_family(n, argv[3], d, seed);
    }
    if (!strcmp(argv[1], "exhaustive") && argc == 4)
        return mode_exhaustive(atoi(argv[2]), atoi(argv[3]));
    if (!strcmp(argv[1], "adversary") && argc == 6)
        return mode_adversary(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), (unsigned)atoi(argv[5]));
    if (!strcmp(argv[1], "cheapfamily") && argc >= 5) {
        unsigned seed = argc >= 6 ? (unsigned)atoi(argv[5]) : 1u;
        return mode_cheap_family(atoi(argv[2]), argv[3], atoi(argv[4]), seed);
    }
    if (!strcmp(argv[1], "nzspan") && argc == 6)
        return mode_nzspan(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), (unsigned)atoi(argv[5]));
    if (!strcmp(argv[1], "comm") && argc == 3) return mode_comm(atoi(argv[2]));
    if (!strcmp(argv[1], "macaulay") && argc == 4) {
        int n = atoi(argv[2]);
        uint8_t *coeff = (uint8_t *)malloc(1 << n);
        if (!parse_q_bits(n, argv[3], coeff)) return 1;
        int rc = mode_macaulay(n, coeff);
        free(coeff);
        return rc;
    }
    usage();
    return 1;
}
