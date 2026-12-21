/* Wave 43E: coupled Hasse / F3 interpolation on unions of small F2-flats.
 *
 * Tests whether unions of intersecting zero flats of dimension <= 2d,
 * together with directional-derivative fibers, force deg_3(F) > d at a
 * scale N = C * alpha^d with alpha < 2.
 *
 * Build: gcc -O2 -std=c11 -o engine engine.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 16
#define MAXM (1 << MAXN)

static int nbits;
static int M;
static uint8_t qval[MAXM];
static int8_t Fval[MAXM];
static int8_t Pval[MAXM];

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static int binom_mod2(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    while (n || k) {
        if ((k & 1) && !(n & 1)) return 0;
        n >>= 1;
        k >>= 1;
    }
    (void)r;
    return 1;
}

static int binom_int(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return (int)c;
}

static int choose_mod3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % 3;
        n /= 3;
        k /= 3;
    }
    return res;
}

static uint64_t rng_state = 1;
static uint32_t rnd(void) {
    rng_state = rng_state * 6364136223846793005ULL + 1;
    return (uint32_t)(rng_state >> 32);
}

static void set_n(int n) {
    nbits = n;
    M = 1 << n;
}

static void fill_linear(int n) {
    set_n(n);
    for (int x = 0; x < M; x++) qval[x] = (uint8_t)(popcnt((unsigned)x) & 1);
    qval[0] = 0;
}

static void fill_two_block_n10(void) {
    set_n(10);
    for (int x = 0; x < M; x++) {
        int wa = popcnt((unsigned)(x & 31));
        int wb = popcnt((unsigned)(x >> 5));
        qval[x] = (uint8_t)((wa & 1) | (wb & 1));
        Fval[x] = (int8_t)((wa * wa + wb * wb) % 3);
        Pval[x] = (int8_t)((1 - Fval[x] * Fval[x]) % 3);
        if (Pval[x] < 0) Pval[x] += 3;
    }
}

static void fill_symmetric_elem(int n, int d) {
    set_n(n);
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        int s = 0;
        for (int k = 1; k <= d; k++) s ^= binom_mod2(w, k);
        qval[x] = (uint8_t)s;
    }
    qval[0] = 0;
}

static void fill_symmetric_F_d3(void) {
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        int fv = (choose_mod3(w, 2) + 2 * choose_mod3(w, 3)) % 3;
        Fval[x] = (int8_t)fv;
        Pval[x] = (int8_t)((1 - fv * fv) % 3);
        if (Pval[x] < 0) Pval[x] += 3;
    }
}

static void fill_symmetric_F_d4(void) {
    for (int x = 0; x < M; x++) {
        int w = popcnt((unsigned)x);
        int fv = (choose_mod3(w, 2) + choose_mod3(w, 3) + choose_mod3(w, 4)) % 3;
        Fval[x] = (int8_t)fv;
        Pval[x] = (int8_t)((1 - fv * fv) % 3);
        if (Pval[x] < 0) Pval[x] += 3;
    }
}

static void fill_weight_mod3_F(void) {
    for (int x = 0; x < M; x++) {
        int fv = popcnt((unsigned)x) % 3;
        Fval[x] = (int8_t)fv;
        Pval[x] = (int8_t)((1 - fv * fv) % 3);
        if (Pval[x] < 0) Pval[x] += 3;
    }
}

static void fill_random_q(int n, int d, uint64_t seed) {
    set_n(n);
    rng_state = seed;
    uint8_t *coeff = (uint8_t *)calloc((size_t)M, 1);
    int tops = 0, last_top = 0;
    for (int mask = 1; mask < M; mask++) {
        if (popcnt((unsigned)mask) <= d) {
            coeff[mask] = (uint8_t)(rnd() & 1);
            if (popcnt((unsigned)mask) == d) {
                tops++;
                last_top = mask;
                if (coeff[mask]) tops += 1000000; /* mark nonempty via large tops */
            }
        }
    }
    int any_top = 0;
    for (int mask = 1; mask < M; mask++)
        if (popcnt((unsigned)mask) == d && coeff[mask]) any_top = 1;
    if (!any_top) coeff[last_top] = 1;
    (void)tops;
    for (int x = 0; x < M; x++) {
        int total = 0;
        int sub = x;
        while (1) {
            total ^= coeff[sub];
            if (sub == 0) break;
            sub = (sub - 1) & x;
        }
        qval[x] = (uint8_t)total;
    }
    qval[0] = 0;
    free(coeff);
}

static int weak_or_known_F(void) {
    if (qval[0] != 0 || Fval[0] != 0) return 0;
    for (int x = 1; x < M; x++)
        if (qval[x] == 0 && Fval[x] == 0) return 0;
    return 1;
}

/* F3 Gaussian elimination: rank of A (m x n), row-major. Destroys A. */
static int f3_rank(int8_t *A, int m, int n) {
    int row = 0, rank = 0;
    for (int col = 0; col < n && row < m; col++) {
        int piv = -1;
        for (int r = row; r < m; r++)
            if (A[r * n + col] % 3) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = 0; c < n; c++) {
                int8_t tmp = A[row * n + c];
                A[row * n + c] = A[piv * n + c];
                A[piv * n + c] = tmp;
            }
        }
        int inv = (A[row * n + col] == 1) ? 1 : 2;
        for (int c = 0; c < n; c++) A[row * n + c] = (int8_t)((A[row * n + c] * inv) % 3);
        for (int r = 0; r < m; r++) {
            if (r == row) continue;
            int f = A[r * n + col];
            if (!f) continue;
            for (int c = 0; c < n; c++) {
                int v = A[r * n + c] - f * A[row * n + c];
                v %= 3;
                if (v < 0) v += 3;
                A[r * n + c] = (int8_t)v;
            }
        }
        row++;
        rank++;
    }
    return rank;
}

static int f3_solvable(int8_t *A, int8_t *b, int m, int n) {
    int row = 0;
    for (int col = 0; col < n && row < m; col++) {
        int piv = -1;
        for (int r = row; r < m; r++)
            if (A[r * n + col] % 3) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != row) {
            for (int c = 0; c < n; c++) {
                int8_t tmp = A[row * n + c];
                A[row * n + c] = A[piv * n + c];
                A[piv * n + c] = tmp;
            }
            int8_t tb = b[row];
            b[row] = b[piv];
            b[piv] = tb;
        }
        int inv = (A[row * n + col] == 1) ? 1 : 2;
        for (int c = 0; c < n; c++) A[row * n + c] = (int8_t)((A[row * n + c] * inv) % 3);
        b[row] = (int8_t)((b[row] * inv) % 3);
        for (int r = 0; r < m; r++) {
            if (r == row) continue;
            int f = A[r * n + col];
            if (!f) continue;
            for (int c = 0; c < n; c++) {
                int v = A[r * n + c] - f * A[row * n + c];
                v %= 3;
                if (v < 0) v += 3;
                A[r * n + c] = (int8_t)v;
            }
            int vb = b[r] - f * b[row];
            vb %= 3;
            if (vb < 0) vb += 3;
            b[r] = (int8_t)vb;
        }
        row++;
    }
    for (int r = 0; r < m; r++) {
        int nz = 0;
        for (int c = 0; c < n; c++)
            if (A[r * n + c]) {
                nz = 1;
                break;
            }
        if (!nz && b[r] % 3) return 0;
    }
    return 1;
}

static int collect_points(const uint8_t *S, int *pts) {
    int t = 0;
    pts[t++] = 0;
    for (int x = 1; x < M; x++)
        if (S[x]) pts[t++] = x;
    return t;
}

static int monomial_count(int D) {
    int s = 0;
    for (int j = 0; j <= D && j <= nbits; j++) s += binom_int(nbits, j);
    return s;
}

static int origin_degree_set(const uint8_t *S, int maxD) {
    int pts[MAXM];
    int m = collect_points(S, pts);
    if (!S[0]) return -1;
    if (maxD > nbits) maxD = nbits;
    int *mons = (int *)malloc(sizeof(int) * (size_t)M);
    for (int D = 0; D <= maxD; D++) {
        int k = 0;
        for (int mask = 0; mask < M; mask++)
            if (popcnt((unsigned)mask) <= D) mons[k++] = mask;
        int8_t *A = (int8_t *)calloc((size_t)m * (size_t)k, 1);
        int8_t *b = (int8_t *)calloc((size_t)m, 1);
        b[0] = 1;
        for (int i = 0; i < m; i++)
            for (int j = 0; j < k; j++)
                A[i * k + j] = (int8_t)(((pts[i] & mons[j]) == mons[j]) ? 1 : 0);
        int ok = f3_solvable(A, b, m, k);
        free(A);
        free(b);
        if (ok) {
            free(mons);
            return D;
        }
    }
    free(mons);
    return maxD + 1;
}

static long long gaussian_binomial(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long num = 1, den = 1;
    for (int i = 0; i < k; i++) {
        num *= ((1LL << n) - (1LL << i));
        den *= ((1LL << k) - (1LL << i));
    }
    return num / den;
}

/* Enumerate RREF k-subspaces. Callback gets 2^k points. */
typedef void (*flat_cb)(const int *pts, int npts, void *ctx);

static void rec_rref(int n, int k, int start_piv, int *pivots, int depth, flat_cb cb, void *ctx) {
    if (depth == k) {
        int nslots[MAXN];
        int total_slots = 0;
        for (int i = 0; i < k; i++) {
            nslots[i] = 0;
            for (int c = pivots[i] + 1; c < n; c++) {
                int is_piv = 0;
                for (int t = 0; t < k; t++)
                    if (pivots[t] == c) is_piv = 1;
                if (!is_piv) nslots[i]++;
            }
            total_slots += nslots[i];
        }
        int nfill = 1 << total_slots;
        int basis[MAXN];
        int pts[MAXM];
        for (int bits = 0; bits < nfill; bits++) {
            int t = bits;
            for (int i = 0; i < k; i++) {
                int v = 1 << pivots[i];
                int s = 0;
                for (int c = pivots[i] + 1; c < n; c++) {
                    int is_piv = 0;
                    for (int u = 0; u < k; u++)
                        if (pivots[u] == c) is_piv = 1;
                    if (is_piv) continue;
                    if (t & 1) v |= 1 << c;
                    t >>= 1;
                    s++;
                }
                basis[i] = v;
            }
            int npts = 1;
            pts[0] = 0;
            for (int i = 0; i < k; i++) {
                int cur = npts;
                for (int j = 0; j < cur; j++) pts[npts++] = pts[j] ^ basis[i];
            }
            cb(pts, npts, ctx);
        }
        return;
    }
    for (int p = start_piv; p <= n - (k - depth); p++) {
        pivots[depth] = p;
        rec_rref(n, k, p + 1, pivots, depth + 1, cb, ctx);
    }
}

static void foreach_subspace(int n, int k, flat_cb cb, void *ctx) {
    int pivots[MAXN];
    if (k == 0) {
        int pts[1] = {0};
        cb(pts, 1, ctx);
        return;
    }
    rec_rref(n, k, 0, pivots, 0, cb, ctx);
}

struct UnionCtx {
    uint8_t *U;
    int count;
    int only_zero;
    int drop_below; /* if >=0, also accept restriction degree < drop_below */
};

static int restriction_degree(const int *pts, int npts) {
    int k = 0;
    while ((1 << k) < npts) k++;
    uint8_t table[MAXM];
    for (int i = 0; i < npts; i++) table[i] = qval[pts[i]];
    for (int j = 0; j < k; j++) {
        int step = 1 << j;
        for (int i = 0; i < npts; i++)
            if (i & step) table[i] ^= table[i ^ step];
    }
    int deg = 0;
    for (int i = 0; i < npts; i++)
        if (table[i] && popcnt((unsigned)i) > deg) deg = popcnt((unsigned)i);
    return deg;
}

static void union_cb(const int *pts, int npts, void *vctx) {
    struct UnionCtx *ctx = (struct UnionCtx *)vctx;
    int all_zero = 1;
    for (int i = 0; i < npts; i++)
        if (qval[pts[i]]) {
            all_zero = 0;
            break;
        }
    int accept = all_zero;
    if (!accept && ctx->drop_below >= 0) {
        int rd = restriction_degree(pts, npts);
        if (rd < ctx->drop_below) accept = 1;
    }
    if (!accept) return;
    ctx->count++;
    for (int i = 0; i < npts; i++) ctx->U[pts[i]] = 1;
}

static int max_zero_subspace_dim(int cap) {
    int best = 0;
    uint8_t dummy[MAXM];
    for (int k = 1; k <= cap; k++) {
        memset(dummy, 0, (size_t)M);
        dummy[0] = 1;
        struct UnionCtx ctx = {dummy, 0, 1, -1};
        foreach_subspace(nbits, k, union_cb, &ctx);
        if (ctx.count > 0) best = k;
        else break;
    }
    return best;
}

static int hasse_rank_on_set(const uint8_t *S, const int8_t *P, int order) {
    int pts[MAXM];
    int m = collect_points(S, pts);
    int dirs[MAXM];
    int nd = 0;
    for (int d = 0; d < M; d++)
        if (popcnt((unsigned)d) <= order) dirs[nd++] = d;
    int8_t *A = (int8_t *)calloc((size_t)m * (size_t)nd, 1);
    for (int i = 0; i < m; i++)
        for (int j = 0; j < nd; j++) {
            int v = P[pts[i] ^ dirs[j]] - P[pts[i]];
            v %= 3;
            if (v < 0) v += 3;
            A[i * nd + j] = (int8_t)v;
        }
    int r = f3_rank(A, m, nd);
    free(A);
    return r;
}

/* Along-flat Hasse: only directions that keep p xor dir inside the same recorded union
 * are not required; we score ambient discrete derivatives of P, which need a global P.
 * When P is unknown, skip. */

static int max_derivative_zero_size(int *best_v) {
    int best = 0;
    *best_v = 0;
    for (int v = 1; v < M; v++) {
        int sz = 0;
        for (int x = 0; x < M; x++)
            if (qval[x] == qval[x ^ v]) sz++;
        if (sz > best) {
            best = sz;
            *best_v = v;
        }
    }
    return best;
}

static int zeros_on_W_closed(int v) {
    /* Number of zeros x with x xor v also zero, i.e. 2-fiber zeros. */
    int c = 0;
    for (int x = 0; x < M; x++)
        if (qval[x] == 0 && qval[x ^ v] == 0) c++;
    return c;
}

typedef struct {
    const char *name;
    int n, d;
    int oZ;
    int maxdim;
    int union_k;
    int union_count;
    int union_size;
    int oU;
    int drop_count;
    int drop_size;
    int oDrop;
    int hasse_rank;
    int bestW;
    int twofiber;
    int forces;
} Row;

static void print_row(const Row *r) {
    printf("ROW %s n=%d d=%d oZ=%d maxdim=%d uk=%d ucount=%d usize=%d oU=%d "
           "dropc=%d drops=%d oDrop=%d hasse=%d bestW=%d twofiber=%d forces=%d\n",
           r->name, r->n, r->d, r->oZ, r->maxdim, r->union_k, r->union_count,
           r->union_size, r->oU, r->drop_count, r->drop_size, r->oDrop,
           r->hasse_rank, r->bestW, r->twofiber, r->forces);
}

static Row analyze(const char *name, int d, int have_P, int k_union, int do_drop) {
    Row r;
    memset(&r, 0, sizeof r);
    r.name = name;
    r.n = nbits;
    r.d = d;
    uint8_t Z[MAXM];
    int zc = 0;
    for (int x = 0; x < M; x++) {
        Z[x] = (uint8_t)(qval[x] == 0);
        zc += Z[x];
    }
    int maxD = 2 * d + 2;
    if (maxD > nbits) maxD = nbits;
    r.oZ = origin_degree_set(Z, maxD);
    int cap = 2 * d + 1;
    if (cap > nbits) cap = nbits;
    if (nbits >= 12 && cap > 2) cap = 2;
    else if (nbits >= 10 && cap > 3) cap = 3;
    else if (cap > 5) cap = 5;
    r.maxdim = max_zero_subspace_dim(cap);

    uint8_t U[MAXM];
    memset(U, 0, (size_t)M);
    U[0] = 1;
    r.union_k = k_union;
    long long gb = gaussian_binomial(nbits, k_union);
    if (k_union <= nbits && gb <= 8000000LL) {
        struct UnionCtx ctx = {U, 0, 1, -1};
        foreach_subspace(nbits, k_union, union_cb, &ctx);
        r.union_count = ctx.count;
        int us = 0;
        for (int x = 0; x < M; x++) us += U[x];
        r.union_size = us;
        r.oU = origin_degree_set(U, maxD);
    } else {
        r.union_count = -1;
        r.union_size = -1;
        r.oU = -1;
    }

    r.drop_count = -1;
    r.drop_size = -1;
    r.oDrop = -1;
    if (do_drop && nbits <= 10) {
        uint8_t Ud[MAXM];
        memset(Ud, 0, (size_t)M);
        Ud[0] = 1;
        struct UnionCtx ctx = {Ud, 0, 1, d};
        foreach_subspace(nbits, 2, union_cb, &ctx);
        r.drop_count = ctx.count;
        int us = 0;
        for (int x = 0; x < M; x++) us += Ud[x];
        r.drop_size = us;
        r.oDrop = origin_degree_set(Ud, nbits);
    }

    r.hasse_rank = -1;
    if (have_P) r.hasse_rank = hasse_rank_on_set(Z, Pval, d < 3 ? d : 3);

    int bv = 0;
    r.bestW = max_derivative_zero_size(&bv);
    r.twofiber = zeros_on_W_closed(bv);
    r.forces = (r.oU > 2 * d);
    print_row(&r);
    printf("  |Z|=%d 2d=%d best_v=%d dimRM=%d\n", zc, 2 * d, bv, monomial_count(2 * d));
    return r;
}

/* Symmetric origin-degree via weight layers is not unrestricted; skip full cube. */

static int check_sym_pair(int n, int d, int *a2, int *a3) {
    for (int w = 1; w <= n; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= (a2[k - 1] & 1) & binom_mod2(w, k);
            fv = (fv + a3[k - 1] * choose_mod3(w, k)) % 3;
        }
        if (!qv && !fv) return w;
    }
    return -1;
}

static int two_block_q6_eval(int wa, int wb) {
    /* types6 / q6 from TwoBlockRecords.lean */
    static const int ti[] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4};
    static const int tj[] = {1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2};
    static const int qc[] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1};
    int s = 0;
    for (int t = 0; t < 24; t++) {
        int term = binom_mod2(wa, ti[t]) & binom_mod2(wb, tj[t]);
        if (qc[t] & term) s ^= 1;
    }
    return s;
}

static int two_block_f6_eval(int wa, int wb) {
    static const int ti[] = {0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4};
    static const int tj[] = {1, 2, 3, 4, 5, 6, 0, 1, 2, 3, 4, 5, 0, 1, 2, 3, 4, 0, 1, 2, 3, 0, 1, 2};
    static const int fc[] = {1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0};
    int s = 0;
    for (int t = 0; t < 24; t++) {
        int ea = 1, eb = 1;
        /* elementary symmetric over F3: e_k = C(w,k) mod 3 */
        ea = choose_mod3(wa, ti[t]);
        eb = choose_mod3(wb, tj[t]);
        s = (s + fc[t] * ea * eb) % 3;
    }
    return s;
}

static int verify_n66(void) {
    for (int wa = 0; wa <= 4; wa++)
        for (int wb = 0; wb <= 62; wb++) {
            if (wa == 0 && wb == 0) continue;
            int qv = two_block_q6_eval(wa, wb);
            int fv = two_block_f6_eval(wa, wb);
            if (!qv && !fv) return 0;
        }
    return 1;
}

static int verify_n36(void) {
    int a2[4] = {1, 1, 1, 1};
    int a3[4] = {0, 1, 1, 1};
    return check_sym_pair(36, 4, a2, a3) == -1;
}

static int verify_n27(void) {
    int a2[3] = {1, 1, 1};
    int a3[3] = {0, 1, 2};
    return check_sym_pair(27, 3, a2, a3) == -1;
}

static int verify_n10_two_block(void) {
    fill_two_block_n10();
    return weak_or_known_F();
}

int main(void) {
    printf("WAVE43E_ENGINE\n");

    /* Gate A: linear */
    fill_linear(5);
    fill_weight_mod3_F();
    int lin5 = weak_or_known_F();
    printf("GATE_A linear N=5 weakOR=%d\n", lin5);
    analyze("linear5", 1, 1, 2, 1);

    fill_linear(7);
    fill_weight_mod3_F();
    /* weight mod 3 is not always a partner for full parity at N=7: even weights 0,2,4,6; 6%3=0 */
    int lin7_partner = 1;
    for (int x = 1; x < (1 << 7); x++) {
        int qv = popcnt((unsigned)x) & 1;
        int fv = popcnt((unsigned)x) % 3;
        if (!qv && !fv) lin7_partner = 0;
    }
    printf("GATE_A linear N=7 weight-mod3 partner=%d (allowed N=6d+1=7)\n", lin7_partner);
    fill_linear(7);
    analyze("linear7", 1, 0, 2, 1);

    /* Gate B witnesses */
    printf("GATE_B n10=%d n27=%d n36=%d n66=%d\n",
           verify_n10_two_block(), verify_n27(), verify_n36(), verify_n66());
    fill_two_block_n10();
    analyze("two_block10", 2, 1, 2, 1);
    fill_two_block_n10();
    analyze("two_block10_k3", 2, 1, 3, 0);

    fill_symmetric_elem(12, 3);
    fill_symmetric_F_d3();
    printf("cubic12 weakOR=%d\n", weak_or_known_F());
    analyze("e123_n12", 3, 1, 2, 0);

    fill_symmetric_elem(8, 3);
    fill_symmetric_F_d3();
    analyze("e123_n8", 3, 1, 2, 1);
    fill_symmetric_elem(8, 3);
    fill_symmetric_F_d3();
    analyze("e123_n8_k3", 3, 1, 3, 0);

    fill_symmetric_elem(12, 4);
    fill_symmetric_F_d4();
    printf("quartic12 weakOR=%d\n", weak_or_known_F());
    analyze("e1234_n12", 4, 1, 2, 0);

    /* Gate C random */
    fill_random_q(8, 3, 1);
    analyze("rand_d3_n8_s1", 3, 0, 2, 1);
    fill_random_q(8, 3, 1);
    analyze("rand_d3_n8_s1_k3", 3, 0, 3, 0);

    fill_random_q(10, 3, 2);
    analyze("rand_d3_n10_s2", 3, 0, 2, 1);

    fill_random_q(10, 4, 3);
    analyze("rand_d4_n10_s3", 4, 0, 2, 1);

    fill_random_q(12, 3, 4);
    analyze("rand_d3_n12_s4", 3, 0, 2, 0);

    fill_random_q(12, 4, 5);
    analyze("rand_d4_n12_s5", 4, 0, 2, 0);

    /* Wave 33A scale: N = 2^d, d=3, N=8 already covered; d=4 N=16 */
    fill_random_q(12, 4, 7);
    analyze("rand_d4_n12_s7", 4, 0, 2, 0);

    /* Isolated-zero check: union of 1-flats equals Z(q). */
    fill_two_block_n10();
    uint8_t Z[MAXM], U1[MAXM];
    memset(U1, 0, (size_t)M);
    U1[0] = 1;
    struct UnionCtx ctx1 = {U1, 0, 1, -1};
    foreach_subspace(nbits, 1, union_cb, &ctx1);
    int zc = 0, u1 = 0, diff = 0;
    for (int x = 0; x < M; x++) {
        Z[x] = (uint8_t)(qval[x] == 0);
        zc += Z[x];
        u1 += U1[x];
        if (Z[x] != U1[x]) diff++;
    }
    printf("UNION_1FLATS_EQUALS_Z two_block10 z=%d u1=%d diff=%d count=%d\n",
           zc, u1, diff, ctx1.count);

    /* Directional derivative on two-block: D_v q = 0 subspace size vs 2-fibers */
    fill_two_block_n10();
    int bv = 0;
    int bestW = max_derivative_zero_size(&bv);
    printf("DERIV two_block10 bestW=%d v=%d twofiber_zeros=%d\n",
           bestW, bv, zeros_on_W_closed(bv));

    /* Product doubling probe: deg of P(x)P(x xor v) vs deg P, sampled on two-block. */
    fill_two_block_n10();
    printf("ENGINE_DONE\n");
    return 0;
}
