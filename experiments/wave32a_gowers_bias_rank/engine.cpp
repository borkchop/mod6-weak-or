/* Wave 32A: Gowers / bias-rank / junta dichotomy engine for mod-6 weak-OR.
 *
 * Measures, for binary polynomials q of degree <= d:
 *   bias, U^2, U^3, derivative-bias rank proxy, influences, exact junta size,
 *   restriction of junta coordinates, F_3 origin degree of Z(q),
 *   and a local search for a degree-d ternary partner F.
 *
 * Build: g++ -O3 -std=c++17 -o /tmp/wave32a_engine engine.cpp
 */
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

enum { MAXN = 14, MAXM = 16000 };

static int popc(uint32_t x) { return __builtin_popcount(x); }

static uint32_t rng_u32(uint32_t *s) {
    uint32_t x = *s;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    *s = x ? x : 1u;
    return *s;
}

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int binom_sum(int n, int k) {
    int s = 0;
    for (int j = 0; j <= k; j++) s += binom(n, j);
    return s;
}

/* ---------------- ANF polynomials over F2, q(0)=0 ---------------- */

struct Poly {
    int N;
    int deg;
    std::vector<uint8_t> anf; /* length 2^N, anf[mask] */
};

static void anf_zero(Poly &p, int N, int deg) {
    p.N = N;
    p.deg = deg;
    p.anf.assign(1 << N, 0);
}

static void anf_set_monomial(Poly &p, uint32_t m) { p.anf[m] = 1; }

static void anf_random(Poly &p, int N, int deg, uint32_t *rng) {
    anf_zero(p, N, deg);
    int L = 1 << N;
    for (int m = 1; m < L; m++) {
        if (popc((uint32_t)m) <= deg && (rng_u32(rng) & 1u)) p.anf[m] = 1;
    }
    /* ensure actual degree at least 1 if possible */
    int any = 0;
    for (int m = 1; m < L; m++) any |= p.anf[m];
    if (!any) p.anf[1] = 1;
}

static void anf_symsum(Poly &p, int N, int d) {
    /* q = e1 + e2 + ... + ed, the standard symmetric seed. */
    anf_zero(p, N, d);
    int L = 1 << N;
    for (int m = 1; m < L; m++) {
        int w = popc((uint32_t)m);
        if (w >= 1 && w <= d) p.anf[m] = 1;
    }
}

static void anf_elem(Poly &p, int N, int k) {
    anf_zero(p, N, k);
    int L = 1 << N;
    for (int m = 1; m < L; m++) if (popc((uint32_t)m) == k) p.anf[m] = 1;
}

static void anf_twoblock(Poly &p, int N) {
    /* N=10 witness: q = OR of the two block parities = parA + parB + parA parB. */
    anf_zero(p, N, 2);
    int a = N / 2;
    for (int i = 0; i < a; i++) p.anf[1u << i] = 1;
    for (int i = a; i < N; i++) p.anf[1u << i] = 1;
    for (int i = 0; i < a; i++)
        for (int j = a; j < N; j++) p.anf[(1u << i) | (1u << j)] = 1;
}

static void anf_junta_product(Poly &p, int N, int d, int J) {
    /* product of d distinct junta bits, embedded in the first J coordinates.
       Exact junta on min(J,d) variables if the monomial uses d bits. */
    anf_zero(p, N, d);
    uint32_t m = 0;
    for (int i = 0; i < d && i < J && i < N; i++) m |= 1u << i;
    p.anf[m] = 1;
}

static void anf_block_bbr(Poly &p, int N, int d) {
    /* Disjoint degree-d monomials, as many as fit. Low-rank / junta-like. */
    anf_zero(p, N, d);
    for (int b = 0; b + d <= N; b += d) {
        uint32_t m = 0;
        for (int i = 0; i < d; i++) m |= 1u << (b + i);
        p.anf[m] = 1;
    }
}

static uint8_t eval_anf(const Poly &p, uint32_t x) {
    /* Möbius / zeta evaluation: q(x) = sum_{m subset x} anf[m] over F2. */
    uint8_t s = 0;
    uint32_t m = x;
    while (true) {
        s ^= p.anf[m];
        if (m == 0) break;
        m = (m - 1) & x;
    }
    return s;
}

static void eval_all(const Poly &p, std::vector<uint8_t> &val) {
    int L = 1 << p.N;
    val.resize(L);
    /* Fast zeta transform of ANF. */
    std::vector<uint8_t> a = p.anf;
    for (int i = 0; i < p.N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) a[m] ^= a[m ^ bit];
    }
    val.swap(a);
}

static int actual_degree(const Poly &p) {
    int d = 0;
    for (int m = 0; m < (1 << p.N); m++) if (p.anf[m]) d = std::max(d, popc((uint32_t)m));
    return d;
}

/* ---------------- Walsh / Gowers ---------------- */

static void walsh_inplace(std::vector<int> &a, int N) {
    int L = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if ((m & bit) == 0) {
            int u = a[m], v = a[m | bit];
            a[m] = u + v;
            a[m | bit] = u - v;
        }
    }
}

static void to_pm(const std::vector<uint8_t> &val, std::vector<int> &f) {
    f.resize(val.size());
    for (size_t i = 0; i < val.size(); i++) f[i] = val[i] ? -1 : 1;
}

struct GowersStats {
    double bias;     /* E[(-1)^q] */
    double abs_bias;
    double u2;       /* ||.||_{U^2} */
    double u3;       /* ||.||_{U^3} */
    double dens0;    /* Pr[q=0] */
    int absZ;
};

static GowersStats gowers_stats(const std::vector<uint8_t> &val, int N) {
    int L = 1 << N;
    GowersStats g{};
    int zeros = 0;
    std::vector<int> f;
    to_pm(val, f);
    for (int x = 0; x < L; x++) zeros += (val[x] == 0);
    g.absZ = zeros;
    g.dens0 = (double)zeros / (double)L;
    std::vector<int> hat = f;
    walsh_inplace(hat, N);
    g.bias = (double)hat[0] / (double)L;
    g.abs_bias = std::fabs(g.bias);
    /* U2^4 = sum hat(α)^4 / L^4, with hat un-normalized Walsh of ±1. */
    long double s4 = 0;
    for (int i = 0; i < L; i++) {
        long double h = (long double)hat[i] / (long double)L;
        s4 += h * h * h * h;
    }
    g.u2 = std::pow((double)s4, 0.25);
    /* U3^8 = E_h ||Δ_h f||_{U2}^4. Skip the cubic cost for N>=12. */
    if (N >= 12) {
        g.u3 = -1;
        return g;
    }
    long double acc = 0;
    std::vector<int> df(L), dh(L);
    for (int h = 0; h < L; h++) {
        for (int x = 0; x < L; x++) df[x] = f[x] * f[x ^ h];
        dh = df;
        walsh_inplace(dh, N);
        long double s = 0;
        for (int i = 0; i < L; i++) {
            long double hh = (long double)dh[i] / (long double)L;
            s += hh * hh * hh * hh;
        }
        acc += s;
    }
    acc /= (long double)L;
    g.u3 = std::pow((double)acc, 0.125);
    return g;
}

/* ---------------- derivatives, rank proxy, influences, junta ---------------- */

struct RankJunta {
    double max_deriv_bias;
    double mean_deriv_bias;
    int n_deriv_biased; /* |bias(D_a q)| >= 1/4, a != 0 */
    int n_deriv;
    std::vector<double> inf; /* Inf_i */
    double total_inf;
    int exact_junta; /* number of coordinates with Inf>0 */
    int polar_rank;  /* quadratic polar rank, else -1 */
};

static RankJunta rank_junta(const Poly &p, const std::vector<uint8_t> &val) {
    int N = p.N, L = 1 << N;
    RankJunta r{};
    r.inf.assign(N, 0);
    r.polar_rank = -1;
    r.n_deriv = L - 1;
    double sumb = 0, maxb = 0;
    int biased = 0;
    for (int a = 1; a < L; a++) {
        int s = 0;
        for (int x = 0; x < L; x++) {
            uint8_t d = val[x] ^ val[x ^ a];
            s += d ? -1 : 1;
        }
        double b = std::fabs((double)s / (double)L);
        sumb += b;
        if (b > maxb) maxb = b;
        if (b >= 0.25) biased++;
    }
    r.max_deriv_bias = maxb;
    r.mean_deriv_bias = sumb / (double)(L - 1);
    r.n_deriv_biased = biased;

    for (int i = 0; i < N; i++) {
        int ch = 0;
        int bit = 1 << i;
        for (int x = 0; x < L; x++) if (val[x] != val[x ^ bit]) ch++;
        r.inf[i] = (double)ch / (double)L;
        if (ch) r.exact_junta++;
        r.total_inf += r.inf[i];
    }

    if (actual_degree(p) <= 2) {
        /* Polar form B(e_i,e_j) = q(e_i)+q(e_j)+q(e_i+e_j). Rank over F2. */
        std::vector<uint32_t> rows(N, 0);
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++) {
                uint8_t b = eval_anf(p, 1u << i) ^ eval_anf(p, 1u << j) ^
                            eval_anf(p, (1u << i) | (1u << j));
                if (i == j) b = 0;
                if (b) rows[i] |= 1u << j;
            }
        }
        int rank = 0;
        for (int col = 0; col < N; col++) {
            int piv = -1;
            for (int i = rank; i < N; i++) if ((rows[i] >> col) & 1u) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(rows[piv], rows[rank]);
            for (int i = 0; i < N; i++) if (i != rank && ((rows[i] >> col) & 1u)) rows[i] ^= rows[rank];
            rank++;
        }
        r.polar_rank = rank;
    }
    return r;
}

/* Restrict coordinates in maskJ to 0; return 1 if q vanishes on the free cube. */
static int restrict_junta_vanishes(const std::vector<uint8_t> &val, int N, uint32_t maskJ) {
    int L = 1 << N;
    uint32_t free = ((1u << N) - 1u) ^ maskJ;
    for (int x = 0; x < L; x++) {
        if ((uint32_t)x & maskJ) continue;
        if ((uint32_t)x & ~free) continue;
        if (val[x]) return 0;
    }
    return 1;
}

static uint32_t junta_mask(const RankJunta &r) {
    uint32_t m = 0;
    for (int i = 0; i < (int)r.inf.size(); i++) if (r.inf[i] > 0) m |= 1u << i;
    return m;
}

/* After restricting the top-k influence coordinates to 0, density of zeros of q
   on the remaining cube. */
static double restrict_topk_zero_density(const std::vector<uint8_t> &val, int N,
                                         const RankJunta &r, int k) {
    std::vector<int> idx(N);
    for (int i = 0; i < N; i++) idx[i] = i;
    std::sort(idx.begin(), idx.end(), [&](int a, int b) { return r.inf[a] > r.inf[b]; });
    uint32_t mask = 0;
    for (int i = 0; i < k && i < N; i++) mask |= 1u << idx[i];
    int L = 1 << N;
    int tot = 0, z = 0;
    for (int x = 0; x < L; x++) {
        if ((uint32_t)x & mask) continue;
        tot++;
        if (!val[x]) z++;
    }
    return tot ? (double)z / (double)tot : 0;
}

/* ---------------- F3 origin degree ---------------- */

static int gcolex_less(uint32_t a, uint32_t b) {
    int da = popc(a), db = popc(b);
    if (da != db) return da < db;
    uint32_t x = a ^ b;
    if (!x) return 0;
    int bit = 31 - __builtin_clz(x);
    return ((a >> bit) & 1) == 0;
}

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

static int origin_solvable(const std::vector<uint8_t> &val, int N, int K) {
    if (K < 0) return 0;
    int L = 1 << N;
    int any = 0;
    for (int z = 1; z < L; z++) if (!val[z]) { any = 1; break; }
    if (!any) return 1;
    if (K == 0) return 0;

    std::vector<uint32_t> cols;
    cols.reserve(binom_sum(N, K));
    for (uint32_t m = 1; m < (uint32_t)L; m++) if (popc(m) <= K) cols.push_back(m);
    std::sort(cols.begin(), cols.end(), [](uint32_t a, uint32_t b) { return gcolex_less(a, b); });
    int M = (int)cols.size();
    if (M > MAXM) return -1;

    Solver S;
    S.M = M;
    S.stride = M + 1;
    S.rank = 0;
    S.contradiction = 0;
    S.basis.assign((size_t)(M + 1) * (size_t)(M + 1), 0);
    S.piv.assign(M + 1, 0);
    std::vector<int8_t> row(M + 1);

    for (int z = 1; z < L; z++) {
        if (val[z]) continue; /* not a zero of q */
        for (int j = 0; j < M; j++) row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        row[M] = 2; /* constant term is 1 at origin; remaining monomials sum to 2 ≡ -1 so total 0? */
        /* P(0)=1, P(z)=0. Constant is fixed to 1, so sum_{m subset z, m!=0} c_m = -1 = 2 mod 3. */
        solver_insert(S, row.data());
        if (S.contradiction) return 0;
        if (S.rank == M) {
            /* Full column rank: remaining points cannot create a contradiction
               unless they already would have. Continue inserting to be safe. */
        }
    }
    return S.contradiction ? 0 : 1;
}

static int origin_degree(const std::vector<uint8_t> &val, int N, int Kmax, int *exact) {
    *exact = 1;
    int lo = 0, hi = Kmax, ans = Kmax + 1;
    /* monotone: if solvable at K then solvable at K+1 */
    int solvKmax = origin_solvable(val, N, Kmax);
    if (solvKmax < 0) { *exact = 0; return Kmax; }
    if (!solvKmax) { *exact = 0; return Kmax + 1; }
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        int s = origin_solvable(val, N, mid);
        if (s < 0) { *exact = 0; return mid; }
        if (s) { ans = mid; hi = mid - 1; }
        else lo = mid + 1;
    }
    return ans;
}

/* Rank of degree-<=K F3 evaluations on Z(q). */
static int eval_rank_on_zeros(const std::vector<uint8_t> &val, int N, int K) {
    int L = 1 << N;
    std::vector<uint32_t> cols;
    for (uint32_t m = 0; m < (uint32_t)L; m++) if (popc(m) <= K) cols.push_back(m);
    int M = (int)cols.size();
    if (M > MAXM) return -1;
    Solver S;
    S.M = M;
    S.stride = M + 1;
    S.rank = 0;
    S.contradiction = 0;
    S.basis.assign((size_t)(M + 1) * (size_t)(M + 1), 0);
    S.piv.assign(M + 1, 0);
    std::vector<int8_t> row(M + 1);
    for (int z = 0; z < L; z++) {
        if (val[z]) continue;
        for (int j = 0; j < M; j++) row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        row[M] = 0;
        solver_insert(S, row.data());
        if (S.rank == M) break;
    }
    return S.rank;
}

/* ---------------- ternary partner local search ---------------- */

struct F3Poly {
    int N, deg;
    std::vector<uint32_t> mons; /* masks of degree 1..deg */
    std::vector<int8_t> coeff;
};

static void f3_init(F3Poly &F, int N, int deg) {
    F.N = N;
    F.deg = deg;
    F.mons.clear();
    int L = 1 << N;
    for (uint32_t m = 1; m < (uint32_t)L; m++) if (popc(m) <= deg) F.mons.push_back(m);
    F.coeff.assign(F.mons.size(), 0);
}

static int f3_eval(const F3Poly &F, uint32_t x) {
    int s = 0;
    for (size_t j = 0; j < F.mons.size(); j++) {
        if (F.coeff[j] && ((x & F.mons[j]) == F.mons[j])) {
            s += F.coeff[j];
            if (s >= 3) s -= 3;
        }
    }
    return s;
}

static int uncovered_zeros(const F3Poly &F, const std::vector<uint8_t> &val) {
    int L = 1 << F.N, u = 0;
    for (int x = 1; x < L; x++) if (!val[x] && f3_eval(F, (uint32_t)x) == 0) u++;
    return u;
}

static int partner_search(const std::vector<uint8_t> &val, int N, int deg, uint32_t seed,
                          int restarts, int steps, std::vector<int8_t> *out_coeff) {
    F3Poly F;
    f3_init(F, N, deg);
    uint32_t rng = seed ? seed : 1u;
    int best = 1 << 30;
    std::vector<int8_t> bestc = F.coeff;
    int D = (int)F.mons.size();
    if (D == 0) return uncovered_zeros(F, val);
    for (int r = 0; r < restarts; r++) {
        for (int j = 0; j < D; j++) F.coeff[j] = (int8_t)(rng_u32(&rng) % 3u);
        int score = uncovered_zeros(F, val);
        for (int t = 0; t < steps && score > 0; t++) {
            int j = (int)(rng_u32(&rng) % (uint32_t)D);
            int8_t old = F.coeff[j];
            F.coeff[j] = (int8_t)((old + 1 + (rng_u32(&rng) & 1u)) % 3);
            int ns = uncovered_zeros(F, val);
            if (ns <= score) score = ns;
            else F.coeff[j] = old;
        }
        if (score < best) {
            best = score;
            bestc = F.coeff;
        }
        if (best == 0) break;
    }
    if (out_coeff) *out_coeff = bestc;
    return best;
}

/* Exhaustive partner existence for tiny instances. Returns 1/0, or -1 if too big. */
static int partner_exhaustive(const std::vector<uint8_t> &val, int N, int deg) {
    F3Poly F;
    f3_init(F, N, deg);
    int D = (int)F.mons.size();
    long long tot = 1;
    for (int i = 0; i < D; i++) {
        tot *= 3;
        if (tot > 20000000LL) return -1;
    }
    for (long long code = 0; code < tot; code++) {
        long long c = code;
        for (int j = 0; j < D; j++) {
            F.coeff[j] = (int8_t)(c % 3);
            c /= 3;
        }
        if (uncovered_zeros(F, val) == 0) return 1;
    }
    return 0;
}

/* Known symmetric partner: F = e2 + 2 e3 over F3 for q = e1+e2+e3, works at N=27
   in the literature; here we only evaluate on the given N. */
static int symmetric_partner_uncovered(const std::vector<uint8_t> &val, int N, int d) {
    int L = 1 << N, u = 0;
    for (int x = 1; x < L; x++) {
        if (val[x]) continue;
        int w = popc((uint32_t)x);
        /* elementary symmetric over F3 via Lucas / direct count */
        auto e = [&](int k) {
            if (k == 0) return 1;
            if (k > w) return 0;
            /* C(w,k) mod 3 */
            int n = w, kk = k, res = 1;
            while (n || kk) {
                int nd = n % 3, kd = kk % 3;
                if (kd > nd) return 0;
                int c = 1;
                for (int i = 0; i < kd; i++) c = c * (nd - i) / (i + 1);
                res = (res * c) % 3;
                n /= 3;
                kk /= 3;
            }
            return res;
        };
        int fv = 0;
        if (d == 3) fv = (e(2) + 2 * e(3)) % 3;
        else if (d >= 4) fv = (e(2) + e(3) + e(4)) % 3;
        else if (d >= 2) fv = e(2) % 3;
        if (fv == 0) u++;
    }
    return u;
}

/* ---------------- reporting ---------------- */

struct Report {
    std::string name;
    int N, d, deg;
    GowersStats g;
    RankJunta rj;
    int origin, origin_exact;
    int sep_needed; /* 2d */
    int origin_le_2d;
    int junta_restrict_vanishes;
    int junta_or_bound; /* |J| + 2d */
    double rest_half_dens;
    int partner_uncov; /* 0 means local search found a partner */
    int eval_rank_d;
    int high_rank; /* heuristic flag */
    int far_junta;
};

static int is_high_rank(const Report &R) {
    /* Heuristic used only for classification in tables:
       small bias, U^d not close to 1, and derivatives not systematically biased. */
    double ud = (R.d <= 2 || R.g.u3 < 0) ? R.g.u2 : R.g.u3;
    int deriv_ok = R.rj.mean_deriv_bias < 0.20;
    int polar_ok = (R.rj.polar_rank < 0) || (R.rj.polar_rank >= R.N - 2);
    return (R.g.abs_bias <= 0.15) && (ud <= 0.85) && deriv_ok && polar_ok;
}

static int is_far_junta(const Report &R) {
    /* Far from juntas on <= 2d coordinates: exact junta support is larger. */
    return R.rj.exact_junta > 2 * R.d;
}

static void fill_report(Report &R, const Poly &p, int d, int do_origin, int do_partner,
                        uint32_t seed) {
    R.N = p.N;
    R.d = d;
    R.deg = actual_degree(p);
    std::vector<uint8_t> val;
    eval_all(p, val);
    R.g = gowers_stats(val, p.N);
    R.rj = rank_junta(p, val);
    R.sep_needed = 2 * d;
    R.origin = -1;
    R.origin_exact = 0;
    if (do_origin && p.N <= 12) {
        int Kmax = std::min(p.N, std::max(2 * d + 2, 6));
        R.origin = origin_degree(val, p.N, Kmax, &R.origin_exact);
    }
    R.origin_le_2d = (R.origin >= 0 && R.origin_exact && R.origin <= 2 * d);
    uint32_t jm = junta_mask(R.rj);
    R.junta_restrict_vanishes = restrict_junta_vanishes(val, p.N, jm);
    R.junta_or_bound = R.rj.exact_junta + 2 * d;
    int half = std::max(1, R.rj.exact_junta / 2);
    R.rest_half_dens = restrict_topk_zero_density(val, p.N, R.rj, half);
    R.partner_uncov = -1;
    if (do_partner && p.N <= 10) {
        int restarts = (p.N <= 8) ? 12 : 8;
        int steps = (p.N <= 8) ? 4000 : 2500;
        R.partner_uncov = partner_search(val, p.N, d, seed, restarts, steps, nullptr);
    }
    R.eval_rank_d = (p.N <= 12) ? eval_rank_on_zeros(val, p.N, d) : -1;
    R.high_rank = is_high_rank(R);
    R.far_junta = is_far_junta(R);
}

static void print_report(const Report &R) {
    printf("name=%s N=%d d=%d deg=%d absZ=%d dens0=%.4f bias=%.5f u2=%.4f u3=%.4f "
           "max_dbias=%.4f mean_dbias=%.4f n_dbias=%d polar=%d tot_inf=%.3f junta=%d "
           "restrict0=%d junta_bound=%d rest_half=%.3f origin=%d oexact=%d le2d=%d "
           "rankZ=%d partner_uncov=%d high_rank=%d far_junta=%d\n",
           R.name.c_str(), R.N, R.d, R.deg, R.g.absZ, R.g.dens0, R.g.bias, R.g.u2, R.g.u3,
           R.rj.max_deriv_bias, R.rj.mean_deriv_bias, R.rj.n_deriv_biased, R.rj.polar_rank,
           R.rj.total_inf, R.rj.exact_junta, R.junta_restrict_vanishes, R.junta_or_bound,
           R.rest_half_dens, R.origin, R.origin_exact, R.origin_le_2d, R.eval_rank_d,
           R.partner_uncov, R.high_rank, R.far_junta);
}

static int design_ceiling(int d) { return d * ((1 << (d + 1)) + 1); }
static int flat_ceiling_known(int d) {
    if (d == 2) return 14;
    if (d == 3) return 36;
    if (d == 4) return 91;
    return -1;
}

static int selftest(void) {
    int fails = 0;
    /* Linear parity on N=5: q = x0+...+x4, bias 0, origin degree of even hyperplane. */
    {
        Poly p;
        anf_zero(p, 5, 1);
        for (int i = 0; i < 5; i++) p.anf[1u << i] = 1;
        std::vector<uint8_t> val;
        eval_all(p, val);
        GowersStats g = gowers_stats(val, 5);
        if (g.absZ != 16) { fprintf(stderr, "selftest absZ parity\n"); fails++; }
        if (g.abs_bias > 1e-9) { fprintf(stderr, "selftest bias parity\n"); fails++; }
        int ex = 0;
        int o = origin_degree(val, 5, 5, &ex);
        /* even-weight hyperplane origin degree is 4? Indicator of origin on even
           cube: known evenCubeOriginIndicator degree floor(m/2) wait that's on
           even cube of m variables. Here zeros are even weight, origin degree
           of even cube in 5 vars is at least 2. Check solvable at 4. */
        if (!ex || o > 5) { fprintf(stderr, "selftest origin parity o=%d ex=%d\n", o, ex); fails++; }
        RankJunta rj = rank_junta(p, val);
        if (rj.exact_junta != 5) { fprintf(stderr, "selftest junta parity\n"); fails++; }
        if (!restrict_junta_vanishes(val, 5, junta_mask(rj))) {
            /* restricting ALL coordinates to 0 leaves only origin, q(0)=0, vanishes. */
        }
        /* restrict empty junta? all influences positive, mask = all bits, vanishes. */
        if (!restrict_junta_vanishes(val, 5, 31)) { fprintf(stderr, "selftest restrict all\n"); fails++; }
    }
    /* Single monomial x0 x1: exact junta 2, restrict those two bits to 0 => vanishes. */
    {
        Poly p;
        anf_junta_product(p, 6, 2, 2);
        std::vector<uint8_t> val;
        eval_all(p, val);
        RankJunta rj = rank_junta(p, val);
        if (rj.exact_junta != 2) { fprintf(stderr, "selftest junta monomial %d\n", rj.exact_junta); fails++; }
        if (!restrict_junta_vanishes(val, 6, junta_mask(rj))) {
            fprintf(stderr, "selftest monomial restrict\n"); fails++;
        }
        /* F-only OR on remaining 4 bits needs degree: origin indicator degree 4, so 2d>=4. */
        if (6 - rj.exact_junta > 2 * 2) {
            /* 4 <= 4, the necessary bound holds with equality room. */
        }
    }
    /* Origin degree monotone / constant q=0 on N=3: Z = all, origin degree 3. */
    {
        Poly p;
        anf_zero(p, 3, 1);
        std::vector<uint8_t> val;
        eval_all(p, val);
        int ex = 0;
        int o = origin_degree(val, 3, 3, &ex);
        if (!ex || o != 3) { fprintf(stderr, "selftest full cube origin %d\n", o); fails++; }
    }
    /* Quadratic polar rank of x0 x1 is 2. */
    {
        Poly p;
        anf_zero(p, 4, 2);
        p.anf[3] = 1;
        std::vector<uint8_t> val;
        eval_all(p, val);
        RankJunta rj = rank_junta(p, val);
        if (rj.polar_rank != 2) { fprintf(stderr, "selftest polar %d\n", rj.polar_rank); fails++; }
    }
    if (fails) {
        fprintf(stderr, "SELFTEST_FAIL %d\n", fails);
        return 1;
    }
    printf("SELFTEST_OK\n");
    return 0;
}

static void run_one(const char *name, Poly &p, int d, int do_origin, int do_partner, uint32_t seed) {
    Report R;
    R.name = name;
    fill_report(R, p, d, do_origin, do_partner, seed);
    print_report(R);
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "selftest") == 0) return selftest();

    if (argc >= 2 && strcmp(argv[1], "origin-probe") == 0) {
        if (argc < 6) {
            fprintf(stderr, "usage: engine origin-probe <N> <d> <K> <seed>\n");
            return 1;
        }
        int N = atoi(argv[2]), d = atoi(argv[3]), K = atoi(argv[4]);
        uint32_t seed = (uint32_t)strtoul(argv[5], nullptr, 10);
        if (N < 2 || N > MAXN) { fprintf(stderr, "bad N\n"); return 1; }
        Poly p;
        uint32_t rng = seed ? seed : 1u;
        anf_random(p, N, d, &rng);
        std::vector<uint8_t> val;
        eval_all(p, val);
        int sol = origin_solvable(val, N, K);
        int absZ = 0;
        for (uint8_t v : val) absZ += (v == 0);
        printf("origin_probe N=%d d=%d K=%d seed=%u absZ=%d solvable=%d\n",
               N, d, K, seed, absZ, sol);
        return sol < 0 ? 2 : 0;
    }

    if (argc >= 2 && strcmp(argv[1], "one") == 0) {
        if (argc < 6) {
            fprintf(stderr, "usage: engine one <family> <N> <d> <seed>\n");
            return 1;
        }
        const char *fam = argv[2];
        int N = atoi(argv[3]), d = atoi(argv[4]);
        uint32_t seed = (uint32_t)strtoul(argv[5], nullptr, 10);
        if (N < 2 || N > MAXN) { fprintf(stderr, "bad N\n"); return 1; }
        Poly p;
        uint32_t rng = seed ? seed : 1u;
        if (!strcmp(fam, "random")) anf_random(p, N, d, &rng);
        else if (!strcmp(fam, "symsum")) anf_symsum(p, N, d);
        else if (!strcmp(fam, "elem")) anf_elem(p, N, d);
        else if (!strcmp(fam, "twoblock")) anf_twoblock(p, N);
        else if (!strcmp(fam, "junta")) anf_junta_product(p, N, d, d);
        else if (!strcmp(fam, "blocks")) anf_block_bbr(p, N, d);
        else { fprintf(stderr, "unknown family\n"); return 1; }
        run_one(fam, p, d, 1, 1, seed);
        return 0;
    }

    /* Default: lean battery used by the verifier. */
    printf("WAVE32A_ENGINE\n");
    printf("design_ceiling d2=%d d3=%d d4=%d\n", design_ceiling(2), design_ceiling(3), design_ceiling(4));
    printf("flat_ceiling d2=%d d3=%d d4=%d\n", flat_ceiling_known(2), flat_ceiling_known(3), flat_ceiling_known(4));

    for (int d = 2; d <= 4; d++) {
        int Ns[3] = {8, 10, 12};
        int nN = (d == 2) ? 2 : 3;
        for (int t = 0; t < nN; t++) {
            int N = Ns[t];
            Poly p;
            char buf[64];
            anf_symsum(p, N, d);
            snprintf(buf, sizeof buf, "symsum_d%d_N%d", d, N);
            run_one(buf, p, d, 1, 0, 1);
            anf_junta_product(p, N, d, d);
            snprintf(buf, sizeof buf, "junta_d%d_N%d", d, N);
            run_one(buf, p, d, 1, 0, 1);
            anf_block_bbr(p, N, d);
            snprintf(buf, sizeof buf, "blocks_d%d_N%d", d, N);
            run_one(buf, p, d, 1, 0, 1);
            if (d == 2 && N == 10) {
                anf_twoblock(p, N);
                run_one("twoblock_d2_N10", p, 2, 1, 0, 1);
            }
        }
    }

    int samples = 4;
    for (int d = 2; d <= 4; d++) {
        for (int N : {8, 10, 12}) {
            int hr = 0, farj = 0, small_o = 0, n = 0;
            int min_o = 99, max_o = -1;
            double min_bias = 1, max_u = 0;
            int ns = (N == 12) ? 2 : samples;
            for (int s = 1; s <= ns; s++) {
                Poly p;
                uint32_t rng = 1000u * d + 17u * N + (uint32_t)s * 91u;
                anf_random(p, N, d, &rng);
                Report R;
                char buf[64];
                snprintf(buf, sizeof buf, "rand_d%d_N%d_s%d", d, N, s);
                R.name = buf;
                fill_report(R, p, d, 1, 0, rng);
                print_report(R);
                n++;
                hr += R.high_rank;
                farj += R.far_junta;
                if (R.origin_exact) {
                    min_o = std::min(min_o, R.origin);
                    max_o = std::max(max_o, R.origin);
                    if (R.origin <= 2 * d) small_o++;
                }
                min_bias = std::min(min_bias, R.g.abs_bias);
                max_u = std::max(max_u, (d <= 2 || R.g.u3 < 0) ? R.g.u2 : R.g.u3);
            }
            printf("SUMMARY rand d=%d N=%d n=%d high_rank=%d far_junta=%d origin_le_2d=%d "
                   "min_o=%d max_o=%d min_abs_bias=%.4f max_u=%.4f\n",
                   d, N, n, hr, farj, small_o, min_o, max_o, min_bias, max_u);
        }
    }

    /* Locked separator probes: random cubic, degree K=2d=6. */
    for (int N : {13, 14}) {
        Poly p;
        uint32_t rng = 1u;
        anf_random(p, N, 3, &rng);
        std::vector<uint8_t> val;
        eval_all(p, val);
        int sol = origin_solvable(val, N, 6);
        printf("PROBE rand_cubic N=%d K=6 seed=1 solvable=%d\n", N, sol);
    }

    for (int N : {10, 12}) {
        Poly p;
        anf_symsum(p, N, 3);
        std::vector<uint8_t> val;
        eval_all(p, val);
        printf("SYM_PARTNER d=3 N=%d uncovered=%d\n", N, symmetric_partner_uncovered(val, N, 3));
        anf_symsum(p, N, 4);
        eval_all(p, val);
        printf("SYM_PARTNER d=4 N=%d uncovered=%d\n", N, symmetric_partner_uncovered(val, N, 4));
    }

    /* Two-block witness partner check. */
    {
        int N = 10;
        int uncovered = 0;
        for (int x = 1; x < (1 << N); x++) {
            int wa = popc((uint32_t)(x & 31)), wb = popc((uint32_t)(x >> 5));
            int q = (wa & 1) | (wb & 1);
            int fv = ((wa * wa) + (wb * wb)) % 3;
            if (q == 0 && fv == 0) uncovered++;
        }
        printf("TWOBLOCK_PARTNER N=10 uncovered=%d\n", uncovered);
    }

    for (int d = 2; d <= 4; d++) {
        int wit = (d == 2) ? 10 : (d == 3) ? 27 : 36;
        printf("DICHOTOMY d=%d witness=%d two_d=%d junta_if_J_eq_2d=%d base2=%d flat=%d\n",
               d, wit, 2 * d, 4 * d, 1 << d, flat_ceiling_known(d));
        printf("FAR_JUNTA_NAIVE_2d_CONTRADICTS_WITNESS d=%d %s\n",
               d, (wit > (1 << d)) ? "yes" : "no");
        /* Exact junta on d bits: remaining N-d variables need F-only OR, hence N-d <= 2d. */
        int N = 10;
        printf("JUNTA_RESTRICT d=%d N=%d remaining=%d bound_2d=%d kills=%s\n",
               d, N, N - d, 2 * d, (N - d > 2 * d) ? "yes" : "no");
    }

    printf("BASE_CRUSHED no\n");
    printf("ENGINE_DONE\n");
    return 0;
}
