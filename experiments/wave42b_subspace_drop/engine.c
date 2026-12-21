/* Wave 42B: coupled F2-subspace extraction and F3 degree drop of P = 1 - F^2.
 *
 * Measures maximal linear subspaces V subset Z(q) and the exact ambient
 * F3 representation degree of P on V. q-alone overlap counts are not used.
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int choose_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int pc(uint64_t x) { return __builtin_popcountll(x); }

static uint64_t rng_state = 0xC0FFEE42BULL;
static uint64_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    return rng_state;
}

static int next_comb(int *c, int k, int N) {
    int i = k - 1;
    while (i >= 0 && c[i] == N - k + i) i--;
    if (i < 0) return 0;
    c[i]++;
    for (int j = i + 1; j < k; j++) c[j] = c[j - 1] + 1;
    return 1;
}

static long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static long long binom_sum(int N, int D) {
    long long s = 0;
    for (int j = 0; j <= D; j++) s += binom(N, j);
    return s;
}

static int cw_sum(int r, int m) {
    int s = 0;
    for (int j = 0; j < r; j++) s += (int)binom(m, j) * (r - j);
    return s;
}

static int cohen_tal_dim(int N, int r) {
    int m = 0;
    while (N > m + cw_sum(r, m)) m++;
    return m;
}

/* ---------- witnesses ---------- */

static int linear_q(uint64_t x) { return pc(x) & 1; }
static int linear_F(uint64_t x) { return pc(x) % 3; }

static int cubic_q(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 1, 2) ^ choose_mod(w, 2, 2) ^ choose_mod(w, 3, 2)) & 1;
}
static int cubic_F(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 2, 3) + 2 * choose_mod(w, 3, 3)) % 3;
}

static int quart_q(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 1, 2) ^ choose_mod(w, 2, 2) ^ choose_mod(w, 3, 2) ^ choose_mod(w, 4, 2)) & 1;
}
static int quart_F(uint64_t x) {
    int w = pc(x);
    return (choose_mod(w, 2, 3) + choose_mod(w, 3, 3) + choose_mod(w, 4, 3)) % 3;
}

static int two_q(uint64_t x) {
    int wa = pc(x & 31u);
    int wb = pc(x >> 5);
    return (wa & 1) | (wb & 1);
}
static int two_F(uint64_t x) {
    int wa = pc(x & 31u);
    int wb = pc(x >> 5);
    return (wa * wa + wb * wb) % 3;
}

static int P_of_F(int F) { return (1 - (F * F) % 3) % 3; }

static int sym_fail_weight(int N, int (*q)(uint64_t), int (*F)(uint64_t)) {
    for (int w = 1; w <= N; w++) {
        uint64_t x = (w == 64) ? ~0ULL : ((1ULL << w) - 1ULL);
        if (q(x) == 0 && F(x) == 0) return w;
    }
    return -1;
}

static int cube_fail(int N, int (*q)(uint64_t), int (*F)(uint64_t)) {
    uint64_t total = 1ULL << N;
    for (uint64_t x = 1; x < total; x++) {
        if (q(x) == 0 && F(x) == 0) return 1;
    }
    return 0;
}

/* ---------- F3 origin / representation degree on a point set ---------- */

static int origin_degree_points(int N, const uint64_t *V, int nV, int maxD) {
    uint8_t **basis = calloc((size_t)nV, sizeof(uint8_t *));
    int *piv = malloc(sizeof(int) * (size_t)nV);
    int rank = 0;
    uint8_t *col = malloc((size_t)nV);
    uint8_t *work = malloc((size_t)nV);
    uint8_t *target = malloc((size_t)nV);
    for (int i = 0; i < nV; i++) target[i] = (V[i] == 0) ? 1 : 0;
    int found = -1;
    int comb[20];
    for (int D = 0; D <= maxD; D++) {
        if (D == 0) {
            for (int i = 0; i < nV; i++) col[i] = 1;
            goto reduce;
        }
        for (int i = 0; i < D; i++) comb[i] = i;
        while (1) {
            uint64_t m = 0;
            for (int i = 0; i < D; i++) m |= 1ULL << comb[i];
            for (int i = 0; i < nV; i++) col[i] = ((V[i] & m) == m) ? 1 : 0;
        reduce:
            for (int b = 0; b < rank; b++) {
                uint8_t f = col[piv[b]];
                if (!f) continue;
                uint8_t *row = basis[b];
                for (int i = 0; i < nV; i++) {
                    int val = (int)col[i] - (int)f * (int)row[i];
                    val %= 3;
                    if (val < 0) val += 3;
                    col[i] = (uint8_t)val;
                }
            }
            int p = -1;
            for (int i = 0; i < nV; i++) if (col[i]) { p = i; break; }
            if (p >= 0) {
                uint8_t inv = (col[p] == 1) ? 1 : 2;
                uint8_t *row = malloc((size_t)nV);
                for (int i = 0; i < nV; i++) row[i] = (uint8_t)((col[i] * inv) % 3);
                for (int b = 0; b < rank; b++) {
                    uint8_t f = basis[b][p];
                    if (!f) continue;
                    for (int i = 0; i < nV; i++) {
                        int val = (int)basis[b][i] - (int)f * (int)row[i];
                        val %= 3;
                        if (val < 0) val += 3;
                        basis[b][i] = (uint8_t)val;
                    }
                }
                basis[rank] = row;
                piv[rank++] = p;
            }
            if (D == 0) break;
            if (!next_comb(comb, D, N)) break;
        }
        memcpy(work, target, (size_t)nV);
        for (int b = 0; b < rank; b++) {
            uint8_t f = work[piv[b]];
            if (!f) continue;
            uint8_t *row = basis[b];
            for (int i = 0; i < nV; i++) {
                int val = (int)work[i] - (int)f * (int)row[i];
                val %= 3;
                if (val < 0) val += 3;
                work[i] = (uint8_t)val;
            }
        }
        int in_span = 1;
        for (int i = 0; i < nV; i++) if (work[i]) { in_span = 0; break; }
        if (in_span) { found = D; break; }
    }
    for (int b = 0; b < rank; b++) free(basis[b]);
    free(basis); free(piv); free(col); free(work); free(target);
    return found;
}

/* Representation degree of an arbitrary F3 table on V. */
static int repr_degree_points(int N, const uint64_t *V, int nV, const uint8_t *vals, int maxD) {
    uint8_t **basis = calloc((size_t)nV, sizeof(uint8_t *));
    int *piv = malloc(sizeof(int) * (size_t)nV);
    int rank = 0;
    uint8_t *col = malloc((size_t)nV);
    uint8_t *work = malloc((size_t)nV);
    int found = -1;
    int comb[20];
    for (int D = 0; D <= maxD; D++) {
        if (D == 0) {
            for (int i = 0; i < nV; i++) col[i] = 1;
            goto reduce;
        }
        for (int i = 0; i < D; i++) comb[i] = i;
        while (1) {
            uint64_t m = 0;
            for (int i = 0; i < D; i++) m |= 1ULL << comb[i];
            for (int i = 0; i < nV; i++) col[i] = ((V[i] & m) == m) ? 1 : 0;
        reduce:
            for (int b = 0; b < rank; b++) {
                uint8_t f = col[piv[b]];
                if (!f) continue;
                uint8_t *row = basis[b];
                for (int i = 0; i < nV; i++) {
                    int val = (int)col[i] - (int)f * (int)row[i];
                    val %= 3;
                    if (val < 0) val += 3;
                    col[i] = (uint8_t)val;
                }
            }
            int p = -1;
            for (int i = 0; i < nV; i++) if (col[i]) { p = i; break; }
            if (p >= 0) {
                uint8_t inv = (col[p] == 1) ? 1 : 2;
                uint8_t *row = malloc((size_t)nV);
                for (int i = 0; i < nV; i++) row[i] = (uint8_t)((col[i] * inv) % 3);
                for (int b = 0; b < rank; b++) {
                    uint8_t f = basis[b][p];
                    if (!f) continue;
                    for (int i = 0; i < nV; i++) {
                        int val = (int)basis[b][i] - (int)f * (int)row[i];
                        val %= 3;
                        if (val < 0) val += 3;
                        basis[b][i] = (uint8_t)val;
                    }
                }
                basis[rank] = row;
                piv[rank++] = p;
            }
            if (D == 0) break;
            if (!next_comb(comb, D, N)) break;
        }
        memcpy(work, vals, (size_t)nV);
        for (int b = 0; b < rank; b++) {
            uint8_t f = work[piv[b]];
            if (!f) continue;
            uint8_t *row = basis[b];
            for (int i = 0; i < nV; i++) {
                int val = (int)work[i] - (int)f * (int)row[i];
                val %= 3;
                if (val < 0) val += 3;
                work[i] = (uint8_t)val;
            }
        }
        int in_span = 1;
        for (int i = 0; i < nV; i++) if (work[i]) { in_span = 0; break; }
        if (in_span) { found = D; break; }
    }
    for (int b = 0; b < rank; b++) free(basis[b]);
    free(basis); free(piv); free(col); free(work);
    return found;
}

static int dim_of(int nV) {
    int d = 0, t = nV;
    while (t > 1) { t >>= 1; d++; }
    return d;
}

static int extract_basis(const uint64_t *V, int nV, uint64_t *B) {
    int nb = 0;
    for (int i = 0; i < nV; i++) {
        uint64_t x = V[i];
        for (int b = 0; b < nb; b++) {
            int piv = 63 - __builtin_clzll(B[b]);
            if ((x >> piv) & 1ULL) x ^= B[b];
        }
        if (x) B[nb++] = x;
    }
    return nb;
}

/* Intrinsic F3 degree after an F2 basis parametrization. */
static int intrinsic_degree(const uint64_t *V, int nV, int (*F)(uint64_t)) {
    uint64_t B[20];
    int m = extract_basis(V, nV, B);
    int n = 1 << m;
    uint8_t *vals = malloc((size_t)n);
    for (int mask = 0; mask < n; mask++) {
        uint64_t x = 0;
        for (int i = 0; i < m; i++) if ((mask >> i) & 1) x ^= B[i];
        vals[mask] = (uint8_t)P_of_F(F(x));
    }
    /* Mobius over F3 */
    for (int i = 0; i < m; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < n; mask++) {
            if (mask & bit) {
                int val = (int)vals[mask] - (int)vals[mask ^ bit];
                val %= 3;
                if (val < 0) val += 3;
                vals[mask] = (uint8_t)val;
            }
        }
    }
    int deg = -1;
    for (int mask = 0; mask < n; mask++) {
        if (vals[mask]) {
            int w = pc((uint64_t)mask);
            if (w > deg) deg = w;
        }
    }
    free(vals);
    return deg;
}

/* Greedy maximal subspace. If Zbit is non-NULL it is a zero indicator of length 2^N. */
static int greedy_subspace(int N, int (*q)(uint64_t), const uint8_t *Zbit,
                           const uint64_t *order, int norder,
                           uint64_t *V, int max_points) {
    int nV = 1;
    V[0] = 0;
    uint8_t *inV = NULL;
    uint64_t total = (N <= 27) ? (1ULL << N) : 0;
    if (N <= 27) {
        inV = calloc((size_t)total, 1);
        inV[0] = 1;
    }
    for (int t = 0; t < norder; t++) {
        uint64_t v = order[t];
        if (v == 0) continue;
        if (Zbit) {
            if (!Zbit[v]) continue;
        } else if (q(v)) continue;
        if (inV) {
            if (inV[v]) continue;
        } else {
            int in = 0;
            for (int i = 0; i < nV; i++) if (V[i] == v) { in = 1; break; }
            if (in) continue;
        }
        int ok = 1;
        for (int i = 0; i < nV; i++) {
            uint64_t w = V[i] ^ v;
            if (Zbit) {
                if (!Zbit[w]) { ok = 0; break; }
            } else if (q(w)) { ok = 0; break; }
        }
        if (!ok) continue;
        if (nV * 2 > max_points) break;
        for (int i = 0; i < nV; i++) {
            uint64_t w = V[i] ^ v;
            V[nV + i] = w;
            if (inV) inV[w] = 1;
        }
        nV *= 2;
    }
    free(inV);
    return nV;
}

static int separated_on_V(const uint64_t *V, int nV, int (*q)(uint64_t), int (*F)(uint64_t)) {
    for (int i = 0; i < nV; i++) {
        if (q(V[i])) return 0;
        int P = P_of_F(F(V[i]));
        if (V[i] == 0) {
            if (P != 1) return 0;
        } else if (P != 0) return 0;
    }
    return 1;
}

static void shuffle_u64(uint64_t *a, int n) {
    for (int i = n - 1; i > 0; i--) {
        int j = (int)(rnd() % (uint64_t)(i + 1));
        uint64_t tmp = a[i];
        a[i] = a[j];
        a[j] = tmp;
    }
}

/* Evaluate a random multilinear F2 polynomial given coefficient bits. */
static int eval_anf_bits(uint64_t x, const uint8_t *coeff, int ncoeff, const uint64_t *mons) {
    int v = 0;
    for (int i = 0; i < ncoeff; i++) {
        if (coeff[i] && ((x & mons[i]) == mons[i])) v ^= 1;
    }
    return v;
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    FILE *tsv = fopen("results.tsv", "w");
    if (!tsv) { perror("results.tsv"); return 1; }
    fprintf(tsv, "family\tN\td\tct_dim\textracted_dim\tintrinsic_deg\trepr_deg\torigin_deg\tdrop_vs_2d\tcount_lhs\tcount_rhs\tseparated\n");

    int fails = 0;

    /* Gate A */
    int lin5_fail = cube_fail(5, linear_q, linear_F) ? 1 : 0;
    int lin6_w = sym_fail_weight(6, linear_q, linear_F);
    printf("GATE_A linear5_fail=%d linear6_fail_weight=%d bound=%d\n", lin5_fail, lin6_w, 6 * 1 + 1);
    if (lin5_fail || lin6_w != 6 || 5 > 7) fails++;

    /* Gate B witnesses */
    int two_fail = cube_fail(10, two_q, two_F);
    int c27 = sym_fail_weight(27, cubic_q, cubic_F);
    int c28 = sym_fail_weight(28, cubic_q, cubic_F);
    int q36 = sym_fail_weight(36, quart_q, quart_F);
    int q37 = sym_fail_weight(37, quart_q, quart_F);
    printf("GATE_B two10_fail=%d cubic27_fail=%d cubic28_fail=%d quartic36_fail=%d quartic37_fail=%d\n",
           two_fail, c27, c28, q36, q37);
    if (two_fail || c27 != -1 || c28 != 28 || q36 != -1 || q37 != 37) fails++;

    /* Dead q-alone overlap constants, recorded and excluded. */
    printf("Q_ALONE_OVERLAP_EXCLUDED B1=4 B2=9.481481 B3=14.929920\n");

    /* Cohen-Tal floors */
    printf("CT lin d1 N5 m>=%d\n", cohen_tal_dim(5, 1));
    printf("CT two d2 N10 m>=%d\n", cohen_tal_dim(10, 2));
    printf("CT cub d3 N27 m>=%d\n", cohen_tal_dim(27, 3));
    printf("CT qua d4 N36 m>=%d\n", cohen_tal_dim(36, 4));

    /* ---- linear N=5: Z(q) is the even subspace ---- */
    {
        int N = 5, d = 1;
        uint64_t V[64];
        int nV = 0;
        for (uint64_t x = 0; x < (1u << N); x++) if (linear_q(x) == 0) V[nV++] = x;
        int dim = dim_of(nV);
        int ideg = intrinsic_degree(V, nV, linear_F);
        int odeg = origin_degree_points(N, V, nV, 4);
        uint8_t vals[64];
        for (int i = 0; i < nV; i++) vals[i] = (uint8_t)P_of_F(linear_F(V[i]));
        int rdeg = repr_degree_points(N, V, nV, vals, 4);
        int sep = separated_on_V(V, nV, linear_q, linear_F);
        long long lhs = 1LL << dim;
        long long rhs = binom_sum(N, odeg);
        printf("ROW linear N=5 dim=%d intrinsic=%d repr=%d origin=%d sep=%d count %lld<=%lld\n",
               dim, ideg, rdeg, odeg, sep, lhs, rhs);
        fprintf(tsv, "linear\t5\t1\t%d\t%d\t%d\t%d\t%d\t%d\t%lld\t%lld\t%d\n",
                cohen_tal_dim(5, 1), dim, ideg, rdeg, odeg, 2 * d - odeg, lhs, rhs, sep);
        if (!(dim == 4 && ideg == 4 && rdeg == 2 && odeg == 2 && sep && lhs <= rhs && dim >= cohen_tal_dim(5, 1))) fails++;
    }

    /* ---- two-block N=10 ---- */
    {
        int N = 10, d = 2;
        uint64_t zeros[1024];
        int nz = 0;
        for (uint64_t x = 0; x < (1u << N); x++) if (two_q(x) == 0) zeros[nz++] = x;
        uint64_t V[1024];
        int nV = greedy_subspace(N, two_q, NULL, zeros, nz, V, 1024);
        int dim = dim_of(nV);
        int ideg = intrinsic_degree(V, nV, two_F);
        int odeg = origin_degree_points(N, V, nV, 6);
        uint8_t *vals = malloc((size_t)nV);
        for (int i = 0; i < nV; i++) vals[i] = (uint8_t)P_of_F(two_F(V[i]));
        int rdeg = repr_degree_points(N, V, nV, vals, 6);
        free(vals);
        int sep = separated_on_V(V, nV, two_q, two_F);
        long long lhs = 1LL << dim;
        long long rhs = binom_sum(N, odeg);
        printf("ROW two-block N=10 |Z|=%d dim=%d intrinsic=%d repr=%d origin=%d sep=%d count %lld<=%lld\n",
               nz, dim, ideg, rdeg, odeg, sep, lhs, rhs);
        fprintf(tsv, "two-block\t10\t2\t%d\t%d\t%d\t%d\t%d\t%d\t%lld\t%lld\t%d\n",
                cohen_tal_dim(10, 2), dim, ideg, rdeg, odeg, 2 * d - odeg, lhs, rhs, sep);
        if (!(nz == 256 && dim == 8 && ideg == 8 && rdeg == 4 && odeg == 4 && sep && lhs <= rhs)) fails++;
    }

    /* ---- cubic shadows ---- */
    for (int N = 8; N <= 12; N += 2) {
        uint64_t total = 1ULL << N;
        uint8_t *Z = malloc((size_t)total);
        uint64_t *zeros = malloc(sizeof(uint64_t) * (size_t)total);
        int nz = 0;
        for (uint64_t x = 0; x < total; x++) {
            Z[x] = (cubic_q(x) == 0);
            if (Z[x]) zeros[nz++] = x;
        }
        int best_dim = 0, best_o = -1, best_i = -1, best_r = -1, best_sep = 0;
        uint64_t *V = malloc(sizeof(uint64_t) * (size_t)total);
        uint64_t *order = malloc(sizeof(uint64_t) * (size_t)nz);
        for (int trial = 0; trial < 12; trial++) {
            memcpy(order, zeros, sizeof(uint64_t) * (size_t)nz);
            if (trial) shuffle_u64(order, nz);
            int nV = greedy_subspace(N, cubic_q, Z, order, nz, V, (int)total);
            int dim = dim_of(nV);
            int odeg = origin_degree_points(N, V, nV, 6);
            if (dim > best_dim || (dim == best_dim && (best_o < 0 || odeg < best_o))) {
                best_dim = dim;
                best_o = odeg;
                best_i = intrinsic_degree(V, nV, cubic_F);
                uint8_t *vals = malloc((size_t)nV);
                for (int i = 0; i < nV; i++) vals[i] = (uint8_t)P_of_F(cubic_F(V[i]));
                best_r = repr_degree_points(N, V, nV, vals, 6);
                free(vals);
                best_sep = separated_on_V(V, nV, cubic_q, cubic_F);
            }
        }
        long long lhs = 1LL << best_dim;
        long long rhs = binom_sum(N, best_o);
        printf("ROW cubic-shadow N=%d |Z|=%d dim=%d intrinsic=%d repr=%d origin=%d sep=%d count %lld<=%lld\n",
               N, nz, best_dim, best_i, best_r, best_o, best_sep, lhs, rhs);
        fprintf(tsv, "cubic-shadow\t%d\t3\t%d\t%d\t%d\t%d\t%d\t%d\t%lld\t%lld\t%d\n",
                N, cohen_tal_dim(N, 3), best_dim, best_i, best_r, best_o, 6 - best_o, lhs, rhs, best_sep);
        if (!(best_dim >= cohen_tal_dim(N, 3) && best_sep && best_i == best_dim && best_r == best_o && lhs <= rhs)) fails++;
        free(Z); free(zeros); free(V); free(order);
    }

    /* ---- cubic N=27: several maximal subspaces, coupled degrees ---- */
    int cub_best_dim = 0;
    int cub_min_origin = 99, cub_max_origin = -1;
    int cub_nodrop = 0, cub_drop = 0;
    uint64_t nodrop_basis[16];
    int nodrop_nb = 0;
    uint64_t drop_basis[16];
    int drop_nb = 0;
    {
        int N = 27, d = 3;
        uint64_t total = 1ULL << N;
        uint8_t *Z = malloc((size_t)total);
        uint64_t *zeros = malloc(sizeof(uint64_t) * (size_t)total);
        int nz = 0;
        int common = 0;
        for (uint64_t x = 0; x < total; x++) {
            Z[x] = (cubic_q(x) == 0);
            if (Z[x]) {
                zeros[nz++] = x;
                if (x && cubic_F(x) == 0) common++;
            }
        }
        printf("CUBIC27 |Z|=%d common_nonzero=%d\n", nz, common);
        if (nz != 33550336 || common != 0) fails++;
        uint64_t *V = malloc(sizeof(uint64_t) * 8192);
        uint64_t *order = malloc(sizeof(uint64_t) * (size_t)nz);
        for (int trial = 0; trial < 4; trial++) {
            memcpy(order, zeros, sizeof(uint64_t) * (size_t)nz);
            if (trial) shuffle_u64(order, nz);
            int nV = greedy_subspace(N, cubic_q, Z, order, nz, V, 8192);
            int dim = dim_of(nV);
            int sep = separated_on_V(V, nV, cubic_q, cubic_F);
            int odeg = origin_degree_points(N, V, nV, 6);
            int ideg = intrinsic_degree(V, nV, cubic_F);
            /* On a separated zero subspace, P agrees with the origin indicator. */
            int rdeg = sep ? odeg : -1;
            long long lhs = 1LL << dim;
            long long rhs = binom_sum(N, odeg);
            printf("ROW cubic27 trial=%d dim=%d intrinsic=%d repr=%d origin=%d drop=%d sep=%d count %lld<=%lld\n",
                   trial, dim, ideg, rdeg, odeg, 2 * d - odeg, sep, lhs, rhs);
            fprintf(tsv, "cubic27-trial%d\t27\t3\t%d\t%d\t%d\t%d\t%d\t%d\t%lld\t%lld\t%d\n",
                    trial, cohen_tal_dim(27, 3), dim, ideg, rdeg, odeg, 2 * d - odeg, lhs, rhs, sep);
            if (!(dim >= cohen_tal_dim(N, 3) && sep && ideg == dim && rdeg == odeg && lhs <= rhs && odeg <= 2 * d)) fails++;
            if (dim > cub_best_dim) cub_best_dim = dim;
            if (odeg < cub_min_origin) cub_min_origin = odeg;
            if (odeg > cub_max_origin) cub_max_origin = odeg;
            if (odeg == 2 * d) {
                cub_nodrop++;
                if (nodrop_nb == 0) nodrop_nb = extract_basis(V, nV, nodrop_basis);
            } else {
                cub_drop++;
                if (drop_nb == 0) drop_nb = extract_basis(V, nV, drop_basis);
            }
        }
        free(Z); free(zeros); free(V); free(order);
    }
    printf("CUBIC27 summary best_dim=%d min_origin=%d max_origin=%d nodrop_trials=%d drop_trials=%d\n",
           cub_best_dim, cub_min_origin, cub_max_origin, cub_nodrop, cub_drop);
    printf("CUBIC27 nodrop_basis");
    for (int i = 0; i < nodrop_nb; i++) printf(" %llu", (unsigned long long)nodrop_basis[i]);
    printf("\nCUBIC27 drop_basis");
    for (int i = 0; i < drop_nb; i++) printf(" %llu", (unsigned long long)drop_basis[i]);
    printf("\n");
    if (!(cub_best_dim >= 5 && cub_max_origin == 6 && cub_nodrop >= 1)) fails++;

    /* Cohen-Tal floor at N=27 is dimension 5. Measure those slices. */
    if (nodrop_nb >= 5 && drop_nb >= 5) {
        uint64_t slice[32];
        for (int mask = 0; mask < 32; mask++) {
            uint64_t x = 0;
            for (int i = 0; i < 5; i++) if ((mask >> i) & 1) x ^= nodrop_basis[i];
            slice[mask] = x;
        }
        int o_no = origin_degree_points(27, slice, 32, 6);
        for (int mask = 0; mask < 32; mask++) {
            uint64_t x = 0;
            for (int i = 0; i < 5; i++) if ((mask >> i) & 1) x ^= drop_basis[i];
            slice[mask] = x;
        }
        int o_dr = origin_degree_points(27, slice, 32, 6);
        printf("CUBIC27 ct_slice nodrop_dim5_origin=%d drop_dim5_origin=%d floor=%d\n",
               o_no, o_dr, cohen_tal_dim(27, 3));
        fprintf(tsv, "cubic27-ct-slice\t27\t3\t5\t5\t5\t%d\t%d\t%d\t32\t%lld\t1\n",
                o_no, o_no, 6 - o_no, binom_sum(27, o_no));
        if (!(o_no >= 0 && o_dr >= 0 && o_no <= 6 && o_dr <= 6)) fails++;
    } else {
        fails++;
    }

    /* ---- quartic N=36 sampled maximal subspaces ---- */
    int qua_best_dim = 0;
    int qua_min_origin = 99, qua_max_origin = -1;
    uint64_t qua_basis[16];
    int qua_nb = 0;
    int qua_best_origin = -1;
    {
        int N = 36, d = 4;
        int cap = 250000;
        uint64_t *samp = malloc(sizeof(uint64_t) * (size_t)cap);
        int ns = 0;
        samp[ns++] = 0;
        int guard = 0;
        while (ns < cap && guard < cap * 30) {
            guard++;
            uint64_t x = rnd() & ((1ULL << N) - 1ULL);
            if (x && quart_q(x) == 0) samp[ns++] = x;
        }
        printf("QUARTIC36 samples=%d\n", ns);
        uint64_t *V = malloc(sizeof(uint64_t) * 2048);
        for (int trial = 0; trial < 8; trial++) {
            shuffle_u64(samp, ns);
            int nV = greedy_subspace(N, quart_q, NULL, samp, ns, V, 2048);
            int dim = dim_of(nV);
            int sep = separated_on_V(V, nV, quart_q, quart_F);
            int odeg = origin_degree_points(N, V, nV, 8);
            int ideg = intrinsic_degree(V, nV, quart_F);
            int rdeg = sep ? odeg : -1;
            long long lhs = 1LL << dim;
            long long rhs = binom_sum(N, odeg);
            printf("ROW quartic36 trial=%d dim=%d intrinsic=%d repr=%d origin=%d drop=%d sep=%d count %lld<=%lld\n",
                   trial, dim, ideg, rdeg, odeg, 2 * d - odeg, sep, lhs, rhs);
            fprintf(tsv, "quartic36-trial%d\t36\t4\t%d\t%d\t%d\t%d\t%d\t%d\t%lld\t%lld\t%d\n",
                    trial, cohen_tal_dim(36, 4), dim, ideg, rdeg, odeg, 2 * d - odeg, lhs, rhs, sep);
            if (!(dim >= cohen_tal_dim(N, 4) && sep && ideg == dim && rdeg == odeg && lhs <= rhs && odeg <= 2 * d)) fails++;
            if (odeg < qua_min_origin) qua_min_origin = odeg;
            if (odeg > qua_max_origin) qua_max_origin = odeg;
            if (qua_nb == 0 || dim > qua_best_dim || (dim == qua_best_dim && odeg > qua_best_origin)) {
                qua_best_origin = odeg;
                qua_nb = extract_basis(V, nV, qua_basis);
            }
            if (dim > qua_best_dim) qua_best_dim = dim;
        }
        free(samp); free(V);
    }
    printf("QUARTIC36 summary best_dim=%d min_origin=%d max_origin=%d\n",
           qua_best_dim, qua_min_origin, qua_max_origin);
    printf("QUARTIC36 basis");
    for (int i = 0; i < qua_nb; i++) printf(" %llu", (unsigned long long)qua_basis[i]);
    printf("\n");
    if (!(qua_best_dim >= cohen_tal_dim(36, 4))) fails++;

    /* ---- Gate C: random cubics, scored by coupled origin degree on extracted V ---- */
    int random_rows = 0;
    int random_coupled = 0;
    {
        int Ns[3] = {8, 10, 12};
        for (int ni = 0; ni < 3; ni++) {
            int N = Ns[ni];
            /* monomials of degree 1..3 */
            uint64_t mons[512];
            int nm = 0;
            for (uint64_t m = 1; m < (1ULL << N); m++) if (pc(m) <= 3) mons[nm++] = m;
            for (int s = 0; s < 6; s++) {
                uint8_t coeff[512];
                int any = 0;
                for (int i = 0; i < nm; i++) {
                    coeff[i] = (uint8_t)(rnd() & 1ULL);
                    any |= coeff[i];
                }
                if (!any) coeff[0] = 1;
                uint64_t total = 1ULL << N;
                uint8_t *Z = malloc((size_t)total);
                uint64_t *zeros = malloc(sizeof(uint64_t) * (size_t)total);
                int nz = 0;
                for (uint64_t x = 0; x < total; x++) {
                    int qv = eval_anf_bits(x, coeff, nm, mons);
                    Z[x] = (qv == 0);
                    if (Z[x]) zeros[nz++] = x;
                }
                uint64_t *V = malloc(sizeof(uint64_t) * (size_t)total);
                uint64_t *order = malloc(sizeof(uint64_t) * (size_t)nz);
                int best_dim = 0, best_o = 99;
                for (int trial = 0; trial < 6; trial++) {
                    memcpy(order, zeros, sizeof(uint64_t) * (size_t)nz);
                    if (trial) shuffle_u64(order, nz);
                    int nV = greedy_subspace(N, NULL, Z, order, nz, V, (int)total);
                    int dim = dim_of(nV);
                    int odeg = origin_degree_points(N, V, nV, 6);
                    if (dim > best_dim || (dim == best_dim && odeg < best_o)) {
                        best_dim = dim;
                        best_o = odeg;
                    }
                }
                long long lhs = 1LL << best_dim;
                long long rhs = binom_sum(N, best_o);
                printf("ROW random-cubic N=%d sample=%d |Z|=%d dim=%d origin=%d count %lld<=%lld\n",
                       N, s, nz, best_dim, best_o, lhs, rhs);
                fprintf(tsv, "random-cubic\t%d\t3\t%d\t%d\t\t\t%d\t\t%lld\t%lld\t\n",
                        N, cohen_tal_dim(N, 3), best_dim, best_o, lhs, rhs);
                random_rows++;
                /* Coupled score: origin degree of the extracted subspace, not a q-overlap. */
                if (best_o >= 0 && lhs <= rhs) random_coupled++;
                if (!(best_dim >= 1 && best_o >= 0)) fails++;
                free(Z); free(zeros); free(V); free(order);
            }
        }
    }
    printf("GATE_C random_rows=%d coupled_ok=%d\n", random_rows, random_coupled);
    if (random_rows != 18 || random_coupled != 18) fails++;

    /* ---- Birch-style coupled scan: random subspaces, degree of P, intersection with Z(q) ---- */
    {
        int N = 10;
        int low_deg_full_zero = 0;
        int trials = 30;
        for (int t = 0; t < trials; t++) {
            int m = 3;
            uint64_t B[3];
            /* random independent basis */
            int nb = 0;
            int guard = 0;
            while (nb < m && guard < 1000) {
                guard++;
                uint64_t v = rnd() & ((1ULL << N) - 1ULL);
                uint64_t x = v;
                for (int b = 0; b < nb; b++) {
                    int piv = 63 - __builtin_clzll(B[b]);
                    if ((x >> piv) & 1ULL) x ^= B[b];
                }
                if (x) B[nb++] = x;
            }
            uint64_t V[8];
            int nV = 1 << m;
            int inZ = 0;
            uint8_t vals[8];
            for (int mask = 0; mask < nV; mask++) {
                uint64_t x = 0;
                for (int i = 0; i < m; i++) if ((mask >> i) & 1) x ^= B[i];
                V[mask] = x;
                if (cubic_q(x) == 0) inZ++;
                vals[mask] = (uint8_t)P_of_F(cubic_F(x));
            }
            int rdeg = repr_degree_points(N, V, nV, vals, 6);
            if (rdeg <= 2 && inZ == nV) low_deg_full_zero++;
            printf("BIRCH trial=%d dim=%d repr_P=%d |V cap Z|=%d\n", t, m, rdeg, inZ);
        }
        printf("BIRCH low_degree_and_full_zero=%d of %d\n", low_deg_full_zero, trials);
        /* A Birch subspace of P need not lie in Z(q); the coupled condition is the intersection. */
    }

    /* ---- affine zero flats on the linear witness and cubic shadow ---- */
    {
        /* For N=5, even translates of the even subspace leave Z; max affine dim equals 4. */
        int N = 5;
        int best = 0;
        for (uint64_t a = 0; a < (1u << N); a++) {
            if (linear_q(a)) continue;
            /* directions v with a and a^v zeros, greedy */
            uint64_t V[32];
            int nV = 1;
            V[0] = 0;
            for (uint64_t v = 1; v < (1u << N); v++) {
                int ok = 1;
                for (int i = 0; i < nV; i++) {
                    if (linear_q(a ^ V[i] ^ v)) { ok = 0; break; }
                }
                if (!ok) continue;
                int in = 0;
                for (int i = 0; i < nV; i++) if (V[i] == v) { in = 1; break; }
                if (in) continue;
                for (int i = 0; i < nV; i++) V[nV + i] = V[i] ^ v;
                nV *= 2;
            }
            int dim = dim_of(nV);
            if (dim > best) best = dim;
        }
        printf("AFFINE linear5 max_dim=%d\n", best);
        if (best != 4) fails++;
    }

    /* Asymptotic readout: measured coupled degrees do not force alpha<2. */
    printf("ASYMPTOTIC alpha_lt_2=0 omega_log=0\n");
    printf("ENGINE_FAILS %d\n", fails);
    fclose(tsv);
    return fails ? 1 : 0;
}
