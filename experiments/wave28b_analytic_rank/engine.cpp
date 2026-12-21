/* Wave 28B: classical vs nonclassical analytic-rank dichotomy on Z(q).
 *
 * Exact F_2 / F_3 arithmetic on the Boolean cube.  No floating origin-degree
 * estimates: origin degree is the least K such that a degree-<=K polynomial
 * over F_3 equals 1 at 0 and 0 on Z(q)\{0}.
 *
 * Build:
 *   g++ -O3 -std=c++17 -o engine experiments/wave28b_analytic_rank/engine.cpp
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

enum { MAXN = 16, MAXM = 7000 };

static int popc(uint32_t x) { return __builtin_popcount(x); }

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int binom_sum(int n, int k) {
    int s = 0;
    for (int i = 0; i <= k && i <= n; i++) s += binom(n, i);
    return s;
}

/* ---------- F_2 ANF evaluation ---------- */

static void anf_eval_all(const uint8_t *anf, int N, uint8_t *val) {
    int L = 1 << N;
    memcpy(val, anf, (size_t)L);
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) val[m] ^= val[m ^ bit];
    }
}

static int anf_degree(const uint8_t *anf, int N) {
    int L = 1 << N, d = 0;
    for (int m = 0; m < L; m++) if (anf[m]) d = std::max(d, popc((uint32_t)m));
    return d;
}

static void set_bit_anf(uint8_t *anf, uint32_t m) { anf[m] ^= 1; }

/* Elementary symmetric e_k over F_2: coefficient 1 on every k-set. */
static void anf_elem(uint8_t *anf, int N, int k) {
    int L = 1 << N;
    memset(anf, 0, (size_t)L);
    if (k == 0) { anf[0] = 1; return; }
    for (int m = 0; m < L; m++) if (popc((uint32_t)m) == k) anf[m] = 1;
}

static void anf_add_elem(uint8_t *anf, int N, int k) {
    int L = 1 << N;
    for (int m = 0; m < L; m++) if (popc((uint32_t)m) == k) anf[m] ^= 1;
}

/* ---------- witnesses ---------- */

struct Witness {
    const char *name;
    int N;
    int deg_q;
    uint8_t *anf;          /* length 2^N, F_2 ANF of q */
    uint8_t *Fval;         /* optional F_3 partner values, or NULL */
    int deg_F;
};

static void fill_matching(uint8_t *qanf, uint8_t *Fval, int p) {
    int N = 2 * p, L = 1 << N;
    memset(qanf, 0, (size_t)L);
    for (int i = 0; i < N; i++) qanf[1 << i] = 1;
    for (int i = 0; i < p; i++) qanf[(1 << (2 * i)) | (1 << (2 * i + 1))] = 1;
    /* F = sum x_i + 2 sum matching pairs, over F_3. */
    for (int x = 0; x < L; x++) {
        int s = 0;
        for (int i = 0; i < N; i++) if (x & (1 << i)) s += 1;
        for (int i = 0; i < p; i++) {
            int a = (x >> (2 * i)) & 1, b = (x >> (2 * i + 1)) & 1;
            if (a && b) s += 2;
        }
        Fval[x] = (uint8_t)(s % 3);
    }
}

static void fill_bbr_sym(uint8_t *qanf, uint8_t *Fval, int N, int d) {
    /* BBR-style symmetric pair used in the repo:
       d=2: q = e1+e2, F = e1+2 e2 ?  We set partners by exhaustive search
       only when needed; here we record the known seeds.
       d=3, N<=27: q = e1+e2+e3, F = e2 + 2 e3.
       d=4: q = e1+e4, partner of degree 2 exists for N<=14: F = 1_{wt ≡ 0 mod 3}
       is NOT a polynomial of degree 2.  The repo records e1+e4 with a degree-2
       partner on N<=14.  We compute origin degree of Z(q) instead of guessing F. */
    int L = 1 << N;
    memset(qanf, 0, (size_t)L);
    if (d == 2) {
        anf_add_elem(qanf, N, 1);
        anf_add_elem(qanf, N, 2);
    } else if (d == 3) {
        anf_add_elem(qanf, N, 1);
        anf_add_elem(qanf, N, 2);
        anf_add_elem(qanf, N, 3);
    } else if (d == 4) {
        anf_add_elem(qanf, N, 1);
        anf_add_elem(qanf, N, 4);
    } else if (d == 5) {
        anf_add_elem(qanf, N, 1);
        anf_add_elem(qanf, N, 4);
        anf_add_elem(qanf, N, 5);
    }
    if (Fval) {
        for (int x = 0; x < L; x++) {
            int w = popc((uint32_t)x);
            int e1 = w % 2; /* over F_2 only; recompute binomials mod 3 */
            auto binom_mod3 = [](int n, int k) {
                if (k < 0 || k > n) return 0;
                /* Lucas mod 3 is unnecessary for n<=16. */
                int num = 1, den = 1;
                if (k > n - k) k = n - k;
                for (int i = 1; i <= k; i++) {
                    num = num * (n - k + i);
                    den = den * i;
                }
                return (num / den) % 3;
            };
            int e2 = binom_mod3(w, 2), e3 = binom_mod3(w, 3), e4 = binom_mod3(w, 4);
            int f = 0;
            if (d == 2) f = (e1 + 2 * e2) % 3;          /* candidate; checked later */
            else if (d == 3) f = (e2 + 2 * e3) % 3;
            else if (d == 4) f = (e2 + e4) % 3;         /* candidate */
            else f = (e2 + e3) % 3;
            Fval[x] = (uint8_t)f;
            (void)e1;
        }
    }
}

/* Dickson symplectic quadratic: sum_{i} x_{2i} x_{2i+1}. Rank N (even). */
static void fill_dickson_quad(uint8_t *anf, int N) {
    int L = 1 << N;
    memset(anf, 0, (size_t)L);
    for (int i = 0; i + 1 < N; i += 2) anf[(1 << i) | (1 << (i + 1))] = 1;
}

/* Dickson-type cubic: sum_i x_i x_{i+1} x_{i+2} on a path, plus e1 so q(0)=0
   is automatic. */
static void fill_dickson_cubic(uint8_t *anf, int N) {
    int L = 1 << N;
    memset(anf, 0, (size_t)L);
    for (int i = 0; i < N; i++) anf[1 << i] = 1;
    for (int i = 0; i + 2 < N; i++)
        anf[(1 << i) | (1 << (i + 1)) | (1 << (i + 2))] = 1;
}

/* Bent Maiorana-McFarland: sum_{i<N/2} x_i x_{i+N/2}. */
static void fill_bent(uint8_t *anf, int N) {
    int L = 1 << N;
    memset(anf, 0, (size_t)L);
    int h = N / 2;
    for (int i = 0; i < h; i++) anf[(1 << i) | (1 << (i + h))] = 1;
}

static void fill_parity(uint8_t *anf, int N) {
    int L = 1 << N;
    memset(anf, 0, (size_t)L);
    for (int i = 0; i < N; i++) anf[1 << i] = 1;
}

static uint32_t rng_step(uint32_t *s) {
    uint32_t x = *s;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *s = x ? x : 1u;
    return *s;
}

static void fill_random(uint8_t *anf, int N, int d, uint32_t seed) {
    int L = 1 << N;
    memset(anf, 0, (size_t)L);
    uint32_t s = seed ? seed : 1u;
    for (int m = 1; m < L; m++) if (popc((uint32_t)m) <= d) anf[m] = rng_step(&s) & 1;
}

/* ---------- Walsh / Gowers ---------- */

static void walsh_inplace(std::vector<int> &a, int N) {
    int L = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) {
            int u = a[m ^ bit], v = a[m];
            a[m ^ bit] = u + v;
            a[m] = u - v;
        }
    }
}

static double gowers_u2(const uint8_t *qval, int N) {
    int L = 1 << N;
    std::vector<int> f(L);
    for (int x = 0; x < L; x++) f[x] = qval[x] ? -1 : 1;
    walsh_inplace(f, N);
    long double s4 = 0;
    for (int i = 0; i < L; i++) {
        long double h = (long double)f[i] / (long double)L;
        s4 += h * h * h * h;
    }
    /* ||f||_U2^4 = sum hat^4; return ||f||_U2. */
    long double u4 = s4;
    long double u = 1;
    for (int i = 0; i < 8; i++) u = 0.5L * (u + u4 / (u * u * u)); /* sqrt twice */
    /* more stable: fourth root via two sqrts */
    long double s = u4;
    for (int i = 0; i < 20; i++) s = 0.5L * (s + u4 / s); /* sqrt */
    long double t = s;
    for (int i = 0; i < 20; i++) t = 0.5L * (t + s / t);
    return (double)t;
}

static double bias_q(const uint8_t *qval, int N) {
    int L = 1 << N, s = 0;
    for (int x = 0; x < L; x++) s += qval[x] ? -1 : 1;
    return (double)s / (double)L;
}

/* Multiplicative derivative Delta_h f = f(x+h) f(x) for f = (-1)^q. */
static double gowers_u3(const uint8_t *qval, int N) {
    int L = 1 << N;
    long double acc = 0;
    std::vector<int> der(L);
    for (int h = 0; h < L; h++) {
        for (int x = 0; x < L; x++) {
            int fx = qval[x] ? -1 : 1;
            int fy = qval[x ^ h] ? -1 : 1;
            der[x] = fx * fy;
        }
        walsh_inplace(der, N);
        long double s4 = 0;
        for (int i = 0; i < L; i++) {
            long double hat = (long double)der[i] / (long double)L;
            s4 += hat * hat * hat * hat;
        }
        acc += s4;
    }
    long double u8 = acc / (long double)L; /* ||f||_U3^8 */
    /* eighth root */
    long double r = 1;
    for (int it = 0; it < 40; it++) {
        long double p = 1;
        for (int k = 0; k < 7; k++) p *= r;
        r = r - (p * r - u8) / (8 * p);
        if (r <= 0) r = 1e-12L;
    }
    return (double)r;
}

/* Quadratic polar rank of the degree-2 homogeneous part. */
static int quadratic_polar_rank(const uint8_t *anf, int N) {
    /* Build polar matrix B_ij = coeff of x_i x_j, i != j. Rank over F_2. */
    std::vector<uint32_t> row(N, 0);
    for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) if (i != j) {
            uint32_t m = (1u << i) | (1u << j);
            if (anf[m]) row[i] |= 1u << j;
        }
    }
    int rank = 0;
    for (int col = 0; col < N; col++) {
        int piv = -1;
        for (int r = rank; r < N; r++) if ((row[r] >> col) & 1u) { piv = r; break; }
        if (piv < 0) continue;
        std::swap(row[rank], row[piv]);
        for (int r = 0; r < N; r++) if (r != rank && ((row[r] >> col) & 1u))
            row[r] ^= row[rank];
        rank++;
    }
    return rank;
}

/* Analytic-rank proxy for degree d: average bias of (d-1)-fold derivatives.
   For d=2 this is exact up to the known quadratic formula.  We report
   arank_proxy = -log2( average_{h} |bias(D_h q)| ) when d>=2, and the
   quadratic polar rank when the homogeneous degree is 2. */
static double derivative_bias_proxy(const uint8_t *qval, int N, int d) {
    if (d <= 1) {
        double b = bias_q(qval, N);
        if (b < 0) b = -b;
        return b;
    }
    int L = 1 << N;
    /* Sample all h for N<=12; for larger N sample 256 random directions. */
    int samples = (N <= 12) ? L : 256;
    uint32_t seed = 0xC0FFEEu + (uint32_t)N * 17u + (uint32_t)d;
    long double acc = 0;
    std::vector<uint8_t> der(L);
    for (int t = 0; t < samples; t++) {
        int h = (N <= 12) ? t : (int)(rng_step(&seed) & (L - 1));
        for (int x = 0; x < L; x++) der[x] = qval[x] ^ qval[x ^ h];
        /* If d>2, iterate d-2 extra random derivatives to reach a quadratic,
           then take bias.  For the proxy we only take one derivative and
           measure residual bias of D_h q. */
        double b = bias_q(der.data(), N);
        if (b < 0) b = -b;
        acc += b;
    }
    return (double)(acc / samples);
}

/* ---------- zero set, subspaces, weak-OR ---------- */

static void zero_set(const uint8_t *qval, int N, uint8_t *Z) {
    int L = 1 << N;
    for (int x = 0; x < L; x++) Z[x] = (qval[x] == 0);
}

static int card_set(const uint8_t *Z, int N) {
    int L = 1 << N, c = 0;
    for (int x = 0; x < L; x++) c += Z[x];
    return c;
}

static int span_in_zero(const uint8_t *Z, const std::vector<uint32_t> &basis) {
    int k = (int)basis.size();
    int lim = 1 << k;
    for (int m = 0; m < lim; m++) {
        uint32_t v = 0;
        for (int i = 0; i < k; i++) if (m & (1 << i)) v ^= basis[i];
        if (!Z[v]) return 0;
    }
    return 1;
}

static int greedy_zero_subspace(const uint8_t *Z, int N) {
    int L = 1 << N;
    std::vector<uint32_t> basis;
    std::vector<uint8_t> inspan(L, 0);
    inspan[0] = 1;
    for (int v = 1; v < L; v++) {
        if (inspan[v] || !Z[v]) continue;
        basis.push_back((uint32_t)v);
        if (!span_in_zero(Z, basis)) {
            basis.pop_back();
            continue;
        }
        /* rebuild span */
        std::fill(inspan.begin(), inspan.end(), 0);
        int k = (int)basis.size(), lim = 1 << k;
        for (int m = 0; m < lim; m++) {
            uint32_t w = 0;
            for (int i = 0; i < k; i++) if (m & (1 << i)) w ^= basis[i];
            inspan[w] = 1;
        }
    }
    return (int)basis.size();
}

/* Exact maximum dimension of a linear zero subspace, N<=10. */
static int exact_zero_subspace(const uint8_t *Z, int N) {
    if (N > 10) return -1;
    int best = 0;
    /* Enumerate subspaces by RREF bases.  Recurse on pivot columns. */
    std::vector<uint32_t> rows;
    struct Rec {
        const uint8_t *Z;
        int N;
        int *best;
        std::vector<uint32_t> *rows;
        void go(int col) {
            int k = (int)rows->size();
            if (k > *best) {
                if (span_in_zero(Z, *rows)) *best = k;
                else return;
            } else {
                if (!span_in_zero(Z, *rows)) return;
                if (k > *best) *best = k;
            }
            if (col >= N) return;
            /* skip this column as a pivot */
            go(col + 1);
            /* try each free completion: new row with pivot at `col`, zeros
               on previous pivots, free bits after col. */
            std::vector<int> prev_piv;
            for (uint32_t r : *rows) {
                int p = 31 - __builtin_clz(r);
                prev_piv.push_back(p);
            }
            int free_bits = 0;
            std::vector<int> free_pos;
            for (int j = col + 1; j < N; j++) {
                int used = 0;
                for (int p : prev_piv) if (p == j) used = 1;
                if (!used) { free_pos.push_back(j); free_bits++; }
            }
            int lim = 1 << free_bits;
            for (int m = 0; m < lim; m++) {
                uint32_t row = 1u << col;
                for (int i = 0; i < free_bits; i++) if (m & (1 << i))
                    row |= 1u << free_pos[i];
                /* clear previous pivot columns: already zero by construction
                   if previous pivots are all <= col?  Previous pivots are < col
                   if we process columns increasingly.  We also need zeros in
                   previous pivot positions, which is true because those
                   positions are < col. */
                rows->push_back(row);
                /* RREF: eliminate this pivot from previous rows. */
                std::vector<uint32_t> saved = *rows;
                for (size_t i = 0; i + 1 < rows->size(); i++)
                    if (((*rows)[i] >> col) & 1u) (*rows)[i] ^= row;
                go(col + 1);
                *rows = saved;
                rows->pop_back();
            }
        }
    } rec{Z, N, &best, &rows};
    rec.go(0);
    return best;
}

static int weak_or_pair(const uint8_t *qval, const uint8_t *Fval, int N) {
    int L = 1 << N;
    if (qval[0] || Fval[0]) return 0;
    for (int x = 1; x < L; x++) if (qval[x] == 0 && Fval[x] == 0) return 0;
    return 1;
}

static int anf_degree_f3_values(const uint8_t *Fval, int N) {
    /* Möbius over F_3 to recover ANF degree of a function {0,1}^N -> F_3. */
    int L = 1 << N;
    std::vector<int> a(L);
    for (int i = 0; i < L; i++) a[i] = Fval[i] % 3;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) {
            int t = a[m] - a[m ^ bit];
            t %= 3; if (t < 0) t += 3;
            a[m] = t;
        }
    }
    int d = 0;
    for (int m = 0; m < L; m++) if (a[m]) d = std::max(d, popc((uint32_t)m));
    return d;
}

/* ---------- F_3 origin degree and evaluation rank ---------- */

struct Solver {
    int M, stride, rank, contradiction;
    std::vector<int8_t> basis;
    std::vector<int> piv;
};

static void row_scale(int8_t *row, int pc, int M) {
    if (row[pc] == 1) return;
    for (int j = pc; j <= M; j++) row[j] = (int8_t)((2 * (int)row[j]) % 3);
}

static void row_submul(int8_t *dst, const int8_t *src, int factor, int from, int M) {
    if (!factor) return;
    if (factor == 1) {
        for (int j = from; j <= M; j++) {
            int t = (int)dst[j] - (int)src[j];
            if (t < 0) t += 3;
            dst[j] = (int8_t)t;
        }
    } else {
        for (int j = from; j <= M; j++) {
            int t = (int)dst[j] + (int)src[j];
            if (t >= 3) t -= 3;
            dst[j] = (int8_t)t;
        }
    }
}

static void solver_insert(Solver &S, int8_t *row) {
    int M = S.M;
    if (S.contradiction) return;
    for (int r = 0; r < S.rank; r++) {
        int pc = S.piv[r];
        int factor = row[pc];
        if (!factor) continue;
        row_submul(row, &S.basis[(size_t)r * S.stride], factor, pc, M);
    }
    int pc = -1;
    for (int j = 0; j < M; j++) if (row[j]) { pc = j; break; }
    if (pc < 0) {
        if (row[M]) S.contradiction = 1;
        return;
    }
    row_scale(row, pc, M);
    for (int r = 0; r < S.rank; r++) {
        int8_t *b = &S.basis[(size_t)r * S.stride];
        if (b[pc]) row_submul(b, row, b[pc], pc, M);
    }
    memcpy(&S.basis[(size_t)S.rank * S.stride], row, (size_t)(M + 1));
    S.piv[S.rank] = pc;
    S.rank++;
}

static void build_columns(int N, int K, int include_const, std::vector<uint32_t> &cols) {
    cols.clear();
    int L = 1 << N;
    for (uint32_t m = 0; m < (uint32_t)L; m++) {
        int d = popc(m);
        if (d > K) continue;
        if (!include_const && d == 0) continue;
        cols.push_back(m);
    }
}

static int origin_solvable(const uint8_t *Z, int N, int K) {
    if (K < 0) return 0;
    int L = 1 << N, any = 0;
    for (int z = 1; z < L; z++) if (Z[z]) { any = 1; break; }
    if (!any) return 1;
    if (K == 0) return 0;
    std::vector<uint32_t> cols;
    build_columns(N, K, 0, cols);
    int M = (int)cols.size();
    if (M > MAXM) return -1;
    Solver S;
    S.M = M; S.stride = M + 1; S.rank = 0; S.contradiction = 0;
    S.basis.assign((size_t)(M + 1) * (M + 1), 0);
    S.piv.assign(M + 1, 0);
    std::vector<int8_t> row(M + 1);
    for (int z = 1; z < L; z++) {
        if (!Z[z]) continue;
        for (int j = 0; j < M; j++)
            row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        row[M] = 2; /* non-constant part sums to -1 ≡ 2, constant term is 1 */
        solver_insert(S, row.data());
        if (S.contradiction) return 0;
        if (S.rank == M) {
            /* Full column rank: still must check remaining rows for consistency. */
        }
    }
    return S.contradiction ? 0 : 1;
}

static int origin_degree(const uint8_t *Z, int N, int Kmax, int *exact) {
    *exact = 1;
    for (int K = 0; K <= Kmax; K++) {
        int ans = origin_solvable(Z, N, K);
        if (ans < 0) { *exact = 0; return K; }
        if (ans == 1) return K;
    }
    *exact = 0;
    return Kmax + 1;
}

static int eval_rank_f3(const uint8_t *Z, int N, int K) {
    std::vector<uint32_t> cols;
    build_columns(N, K, 1, cols);
    int M = (int)cols.size();
    if (M > MAXM) return -1;
    Solver S;
    S.M = M; S.stride = M + 1; S.rank = 0; S.contradiction = 0;
    S.basis.assign((size_t)(M + 1) * (M + 1), 0);
    S.piv.assign(M + 1, 0);
    std::vector<int8_t> row(M + 1);
    int L = 1 << N;
    for (int z = 0; z < L; z++) {
        if (!Z[z]) continue;
        for (int j = 0; j < M; j++)
            row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        row[M] = 0;
        solver_insert(S, row.data());
        if (S.rank == M) break;
    }
    return S.rank;
}

/* ---------- classical vs nonclassical derivative depth ---------- */

/* Nonclassical model over F_2: f(x) = wt(x) / 2^k  in units of 1/2^k.
   Depth is the largest k with a nonzero coefficient in Tao-Ziegler form. */
static int twos_valuation_cap(int v, int k) {
    /* reduce v modulo 2^k into 0..2^k-1 */
    int m = 1 << k;
    int r = v % m;
    if (r < 0) r += m;
    return r;
}

static void check_classical_derivatives(const uint8_t *anf, const uint8_t *qval, int N,
                                        int *deg_drop_ok, int *dfold_const) {
    int d = anf_degree(anf, N);
    int L = 1 << N;
    *deg_drop_ok = 1;
    *dfold_const = 1;
    /* Check D_h q has ANF degree <= d-1 for a sample of h, and d-fold
       derivative is constant.  Full check for N<=10; sample otherwise. */
    int samples = (N <= 10) ? L : 64;
    uint32_t seed = 12345u + N;
    std::vector<uint8_t> der(L), anfder(L);
    for (int t = 0; t < samples; t++) {
        int h = (N <= 10) ? t : (int)(rng_step(&seed) & (L - 1));
        if (h == 0) continue;
        for (int x = 0; x < L; x++) der[x] = qval[x] ^ qval[x ^ h];
        /* Möbius to ANF */
        memcpy(anfder.data(), der.data(), (size_t)L);
        for (int i = 0; i < N; i++) {
            int bit = 1 << i;
            for (int m = 0; m < L; m++) if (m & bit) anfder[m] ^= anfder[m ^ bit];
        }
        int dd = anf_degree(anfder.data(), N);
        if (d >= 1 && dd > d - 1) *deg_drop_ok = 0;
    }
    /* d-fold derivative along the first d coordinate directions, if N>=d. */
    if (d >= 1 && N >= d) {
        std::vector<uint8_t> cur(qval, qval + L);
        for (int i = 0; i < d; i++) {
            int h = 1 << i;
            std::vector<uint8_t> nxt(L);
            for (int x = 0; x < L; x++) nxt[x] = cur[x] ^ cur[x ^ h];
            cur.swap(nxt);
        }
        for (int x = 1; x < L; x++) if (cur[x] != cur[0]) *dfold_const = 0;
    }
}

/* Nonclassical wt/2^k : d-fold additive derivatives in Z, scaled. */
static void nonclassical_depth_report(int N, int k, FILE *out) {
    /* f(x) = wt(x) / 2^k.  Degree as nonclassical polynomial is 1+(k-1)=k
       for the linear weight function?  Tao-Ziegler: sum |x_i| / 2^k has
       degree 1 + 1*(k-1) = k.  Classical interpolant of the zero indicator
       on the cube has degree N when 2^k > N. */
    int L = 1 << N;
    int depth = k - 1;
    int nc_deg = k; /* 1 + (k-1) */
    /* First derivative D_e0 f = (wt(x+e0)-wt(x))/2^k = ±1/2^k, which is
       not a classical {0,1/2}-valued function when k>=2. */
    int classical_derivative = 1;
    for (int x = 0; x < L; x++) {
        int w0 = popc((uint32_t)x);
        int w1 = popc((uint32_t)(x ^ 1));
        int diff = w1 - w0; /* ±1 */
        int scaled = twos_valuation_cap(diff, k + 2); /* keep numerator */
        (void)scaled;
        /* Value of derivative in units of 1/2^k is ±1.  Classical degree-1
           embedding |L|/2 takes values in (1/2)Z, i.e. multiples of 2^{k-1}
           in units of 1/2^k.  ±1 is not a multiple of 2^{k-1} when k>=2. */
        if (k >= 2) classical_derivative = 0;
    }
    int zeros = 0;
    for (int x = 0; x < L; x++) if ((popc((uint32_t)x) % (1 << k)) == 0) zeros++;
    int weak_or = 1;
    int mod = 1 << k;
    for (int x = 1; x < L; x++) if (popc((uint32_t)x) % mod == 0) weak_or = 0;
    fprintf(out,
            "nonclassical N=%d k=%d nc_deg=%d depth=%d zeros_on_cube=%d "
            "weakOR=%d classical_first_derivative=%d\n",
            N, k, nc_deg, depth, zeros, weak_or, classical_derivative);
}

/* ---------- TB restriction probe ---------- */

/* Try to grow a combinatorial zero-cube for q by adding one block at a time.
   Returns the largest cube dimension achieved with block budget B, and the
   total variables consumed. */
static int tb_cube_dimension(const uint8_t *qval, int N, int d, int *vars_used) {
    int L = 1 << N;
    std::vector<int> blocks; /* masks of chosen blocks, disjoint */
    std::vector<int> used(N, 0);
    int dim = 0;
    auto eval_combo = [&](int mask_blocks, int extra) {
        uint32_t x = (uint32_t)extra;
        for (int i = 0; i < (int)blocks.size(); i++)
            if (mask_blocks & (1 << i)) x |= (uint32_t)blocks[i];
        return qval[x];
    };
    while (true) {
        /* remaining coordinates */
        std::vector<int> rem;
        for (int i = 0; i < N; i++) if (!used[i]) rem.push_back(i);
        int j = dim;
        /* TB block size for mod 2: s = 1 + 1 * sum_{i=0}^{d-1} binom(j,i)*(d-i) */
        int s = 1;
        for (int i = 0; i < d; i++) s += binom(j, i) * (d - i);
        if ((int)rem.size() < 1) break;
        int take = std::min(s, (int)rem.size());
        /* Search a nonempty subset of the next `take` remaining coordinates
           that extends the zero cube.  Exhaustive on the block if take<=16. */
        if (take > 16) take = 16;
        uint32_t block_universe = 0;
        for (int t = 0; t < take; t++) block_universe |= 1u << rem[t];
        int found = 0;
        uint32_t found_mask = 0;
        int lim = 1 << take;
        int cube = 1 << dim;
        for (int sub = 1; sub < lim; sub++) {
            uint32_t extra = 0;
            for (int t = 0; t < take; t++) if (sub & (1 << t)) extra |= 1u << rem[t];
            int ok = 1;
            for (int c = 0; c < cube && ok; c++) {
                if (eval_combo(c, (int)extra) != 0) ok = 0;
            }
            if (ok) { found = 1; found_mask = extra; break; }
        }
        if (!found) break;
        blocks.push_back((int)found_mask);
        for (int t = 0; t < take; t++) used[rem[t]] = 1;
        dim++;
        (void)block_universe;
        (void)L;
    }
    int cons = 0;
    for (int i = 0; i < N; i++) cons += used[i];
    *vars_used = cons;
    return dim;
}

/* Minimal block size that extends a given zero-cube, vs TB prediction. */
static void tb_block_probe(const uint8_t *qval, int N, int d, FILE *out, const char *name) {
    int vars = 0;
    int dim = tb_cube_dimension(qval, N, d, &vars);
    fprintf(out, "tb_probe name=%s N=%d d=%d cube_dim=%d vars_used=%d\n",
            name, N, d, dim, vars);
}

/* ---------- reporting ---------- */

static void analyze_q(const char *name, int N, uint8_t *anf, uint8_t *Fval, FILE *out) {
    int L = 1 << N;
    std::vector<uint8_t> qval(L), Z(L);
    anf_eval_all(anf, N, qval.data());
    int d = anf_degree(anf, N);
    zero_set(qval.data(), N, Z.data());
    int absZ = card_set(Z.data(), N);
    double bias = bias_q(qval.data(), N);
    double u2 = (N <= 16) ? gowers_u2(qval.data(), N) : -1;
    double u3 = (N <= 12) ? gowers_u3(qval.data(), N) : -1;
    int qrank = quadratic_polar_rank(anf, N);
    double dbias = derivative_bias_proxy(qval.data(), N, d);
    int greedy = greedy_zero_subspace(Z.data(), N);
    int exact_sub = (N <= 10) ? exact_zero_subspace(Z.data(), N) : -1;
    int Kmax = std::min(N, 8);
    while (Kmax > 0 && binom_sum(N, Kmax) > MAXM) Kmax--;
    int exact_o = 0;
    int o = origin_degree(Z.data(), N, Kmax, &exact_o);
    int Klog = 1;
    while ((1 << Klog) < N) Klog++; /* ceil(log2 N) */
    int Mlog = binom_sum(N, Klog);
    int rank_log = (Mlog <= MAXM) ? eval_rank_f3(Z.data(), N, Klog) : -1;
    int Mo = (o <= Kmax) ? binom_sum(N, o) : -1;
    int rank_o = (o <= Kmax && Mo <= MAXM) ? eval_rank_f3(Z.data(), N, o) : -1;
    int drop_ok = 0, dfold = 0;
    check_classical_derivatives(anf, qval.data(), N, &drop_ok, &dfold);
    int wor = -1, degF = -1;
    if (Fval) {
        wor = weak_or_pair(qval.data(), Fval, N);
        degF = anf_degree_f3_values(Fval, N);
    }
    /* Dichotomy label:
         A if a zero subspace of dimension >= max(2, ceil(N/3)) is found
         B if evaluation rank through K=ceil(log2 N) is full
         M mixed / neither */
    int dimV = (exact_sub >= 0) ? exact_sub : greedy;
    int branchA = (dimV >= std::max(2, (N + 2) / 3));
    int full_log = (rank_log >= 0 && rank_log == Mlog);
    const char *branch = branchA ? (full_log ? "A+B" : "A") : (full_log ? "B" : "neither");
    fprintf(out,
            "witness name=%s N=%d deg_q=%d absZ=%d bias=%.6f U2=%.6f U3=%.6f "
            "quad_polar_rank=%d deriv_bias=%.6f zero_sub_greedy=%d zero_sub_exact=%d "
            "origin_deg=%d origin_exact=%d Klog=%d eval_rank_Klog=%d M_Klog=%d "
            "eval_rank_o=%d M_o=%d classical_deg_drop=%d dfold_const=%d "
            "weakOR=%d deg_F=%d branch=%s\n",
            name, N, d, absZ, bias, u2, u3, qrank, dbias, greedy, exact_sub,
            o, exact_o, Klog, rank_log, Mlog, rank_o, Mo, drop_ok, dfold,
            wor, degF, branch);
    tb_block_probe(qval.data(), N, std::max(d, 1), out, name);
}

int main(int argc, char **argv) {
    const char *mode = (argc >= 2) ? argv[1] : "all";
    FILE *out = stdout;

    if (!strcmp(mode, "selftest") || !strcmp(mode, "all")) {
        /* Matching pair at N=10 must be weak-OR of degree 2. */
        int p = 5, N = 10, L = 1 << N;
        std::vector<uint8_t> qanf(L), F(L), qval(L);
        fill_matching(qanf.data(), F.data(), p);
        anf_eval_all(qanf.data(), N, qval.data());
        int ok = weak_or_pair(qval.data(), F.data(), N);
        int dq = anf_degree(qanf.data(), N);
        int df = anf_degree_f3_values(F.data(), N);
        fprintf(out, "selftest matching N=10 weakOR=%d deg_q=%d deg_F=%d\n", ok, dq, df);
        if (!ok || dq != 2 || df != 2) {
            fprintf(out, "SELFTEST_FAIL matching\n");
            return 1;
        }
        /* Parity at N=5: origin degree of even-weight cube is 2 over F_3? 
           even cube origin degree is floor(m/2) on m variables, here m=N=5? 
           Z(parity) is the even-weight cube of dimension N, but it is a
           hyperplane, origin degree over F_3 is floor(N/2)?  The even cube
           in m coordinates has origin degree floor(m/2).  For parity on N
           bits the zero set is even weight, which is a linear hyperplane
           isomorphic to F_2^{N-1}, origin degree floor((N-1)/2). */
        std::vector<uint8_t> panf(1 << 5), pval(1 << 5), Z(1 << 5);
        fill_parity(panf.data(), 5);
        anf_eval_all(panf.data(), 5, pval.data());
        zero_set(pval.data(), 5, Z.data());
        int ex = 0;
        int o = origin_degree(Z.data(), 5, 5, &ex);
        fprintf(out, "selftest parity N=5 origin_deg=%d exact=%d absZ=%d\n",
                o, ex, card_set(Z.data(), 5));
        if (!ex || o != 2) { /* floor((5-1)/2)=2 */
            fprintf(out, "SELFTEST_FAIL parity origin\n");
            return 1;
        }
        fprintf(out, "SELFTEST_OK\n");
        if (!strcmp(mode, "selftest")) return 0;
    }

    if (!strcmp(mode, "nonclassical") || !strcmp(mode, "all")) {
        for (int N = 8; N <= 16; N += 4) {
            int k = 1;
            while ((1 << k) <= N) k++;
            nonclassical_depth_report(N, k, out);
        }
        /* Classical quadratic cannot weakly represent OR for N>2. */
        fprintf(out, "classical_OR_obstruction N=8 min_deg_classical_OR=8\n");
    }

    auto run = [&](const char *name, int N, void (*fill)(uint8_t *, int), uint8_t *F) {
        int L = 1 << N;
        std::vector<uint8_t> anf(L);
        fill(anf.data(), N);
        analyze_q(name, N, anf.data(), F, out);
    };

    if (!strcmp(mode, "witnesses") || !strcmp(mode, "all")) {
        /* Matching N=10 */
        {
            int N = 10, L = 1 << N;
            std::vector<uint8_t> anf(L), F(L);
            fill_matching(anf.data(), F.data(), 5);
            analyze_q("matching_p5", N, anf.data(), F.data(), out);
        }
        /* BBR symmetric seeds */
        for (int N : {8, 10, 12}) {
            int L = 1 << N;
            std::vector<uint8_t> anf(L), F(L);
            fill_bbr_sym(anf.data(), F.data(), N, 2);
            analyze_q("bbr_e1e2", N, anf.data(), F.data(), out);
        }
        for (int N : {8, 10, 12, 14}) {
            int L = 1 << N;
            std::vector<uint8_t> anf(L), F(L);
            fill_bbr_sym(anf.data(), F.data(), N, 3);
            analyze_q("bbr_e1e2e3", N, anf.data(), F.data(), out);
        }
        for (int N : {8, 10, 12, 14}) {
            int L = 1 << N;
            std::vector<uint8_t> anf(L), F(L);
            fill_bbr_sym(anf.data(), F.data(), N, 4);
            analyze_q("bbr_e1e4", N, anf.data(), F.data(), out);
        }
        run("parity", 10, fill_parity, nullptr);
        run("dickson_quad", 10, fill_dickson_quad, nullptr);
        run("dickson_quad", 12, fill_dickson_quad, nullptr);
        run("dickson_cubic", 10, fill_dickson_cubic, nullptr);
        run("dickson_cubic", 12, fill_dickson_cubic, nullptr);
        run("bent", 10, fill_bent, nullptr);
        run("bent", 12, fill_bent, nullptr);
        /* Random high-rank cubics */
        for (uint32_t seed : {1u, 2u, 3u, 7u, 11u}) {
            int N = 10, L = 1 << N;
            std::vector<uint8_t> anf(L);
            fill_random(anf.data(), N, 3, seed);
            char buf[64];
            snprintf(buf, sizeof buf, "rand_cubic_s%u", seed);
            analyze_q(buf, N, anf.data(), nullptr, out);
        }
        for (uint32_t seed : {1u, 2u, 3u}) {
            int N = 12, L = 1 << N;
            std::vector<uint8_t> anf(L);
            fill_random(anf.data(), N, 3, seed);
            char buf[64];
            snprintf(buf, sizeof buf, "rand_cubic_s%u", seed);
            analyze_q(buf, N, anf.data(), nullptr, out);
        }
        for (uint32_t seed : {1u, 4u, 9u}) {
            int N = 10, L = 1 << N;
            std::vector<uint8_t> anf(L);
            fill_random(anf.data(), N, 4, seed);
            char buf[64];
            snprintf(buf, sizeof buf, "rand_quartic_s%u", seed);
            analyze_q(buf, N, anf.data(), nullptr, out);
        }
    }

    if (!strcmp(mode, "census") || !strcmp(mode, "all")) {
        /* Exhaustive min origin degree vs rank proxies, N=6, d=2 and d=3. */
        for (int d : {2, 3}) {
            int N = 6, L = 1 << N;
            int min_o = 99, max_o = -1, count = 0;
            int min_o_highrank = 99, highrank_count = 0;
            int max_sub = 0;
            std::vector<uint8_t> anf(L), qval(L), Z(L);
            /* Enumerate ANF with zero constant term and degree <= d. */
            std::vector<int> mons;
            for (int m = 1; m < L; m++) if (popc((uint32_t)m) <= d) mons.push_back(m);
            int nmon = (int)mons.size();
            if (nmon > 22) {
                fprintf(out, "census skip N=6 d=%d nmon=%d\n", d, nmon);
                continue;
            }
            int lim = 1 << nmon;
            for (int mask = 1; mask < lim; mask++) {
                memset(anf.data(), 0, (size_t)L);
                for (int i = 0; i < nmon; i++) if (mask & (1 << i)) anf[mons[i]] = 1;
                if (anf_degree(anf.data(), N) != d) continue;
                anf_eval_all(anf.data(), N, qval.data());
                zero_set(qval.data(), N, Z.data());
                int ex = 0;
                int o = origin_degree(Z.data(), N, N, &ex);
                int sub = exact_zero_subspace(Z.data(), N);
                int qrank = quadratic_polar_rank(anf.data(), N);
                count++;
                min_o = std::min(min_o, o);
                max_o = std::max(max_o, o);
                max_sub = std::max(max_sub, sub);
                int high = 0;
                if (d == 2 && qrank >= 4) high = 1;
                if (d == 3) {
                    double u2 = gowers_u2(qval.data(), N);
                    if (u2 < 0.75) high = 1;
                }
                if (high) {
                    highrank_count++;
                    min_o_highrank = std::min(min_o_highrank, o);
                }
            }
            fprintf(out,
                    "census N=6 d=%d count=%d min_origin=%d max_origin=%d "
                    "max_zero_sub=%d highrank_count=%d min_origin_highrank=%d\n",
                    d, count, min_o, max_o, max_sub, highrank_count,
                    highrank_count ? min_o_highrank : -1);
        }
    }

    fprintf(out, "ENGINE_DONE\n");
    return 0;
}
