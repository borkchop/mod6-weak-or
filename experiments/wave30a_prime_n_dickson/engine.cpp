// Wave 30A: prime-N Dickson / linearized / trace-sum weak-OR search.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 engine.cpp -o engine
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <immintrin.h>
#include <numeric>
#include <random>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using u32 = uint32_t;
using u8 = uint8_t;

static double now_sec() {
    using clock = std::chrono::steady_clock;
    static const auto t0 = clock::now();
    return std::chrono::duration<double>(clock::now() - t0).count();
}

static int g_deadline_ms = 170000;
static bool timed_out() { return now_sec() * 1000.0 > g_deadline_ms; }

// -------------------- GF(2^n) --------------------
struct GF {
    int n = 0;
    u64 poly = 0;          // irreducible, bit n set
    u64 mask = 0;
    u64 bas[64]{};         // normal basis alpha^{2^i}
    u64 trace_mask = 0;    // Tr(z) = parity(z & trace_mask) in polynomial basis
    u64 prim = 0;          // primitive element
    bool have_normal = false;
    std::vector<u32> exp_tbl, log_tbl;
    bool have_log = false;

    u64 mul_slow(u64 a, u64 b) const {
        u64 r = 0;
        a &= mask;
        b &= mask;
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            bool hi = (a >> (n - 1)) & 1;
            a = (a << 1) & mask;
            if (hi) a ^= (poly & mask);
        }
        return r;
    }

    static void clmul128(u64 a, u64 b, u64 &lo, u64 &hi) {
        __m128i r = _mm_clmulepi64_si128(_mm_set_epi64x(0, (long long)a),
                                        _mm_set_epi64x(0, (long long)b), 0);
        lo = (u64)_mm_cvtsi128_si64(r);
        hi = (u64)_mm_extract_epi64(r, 1);
    }

    u64 mul(u64 a, u64 b) const {
        u64 lo, hi;
        clmul128(a & mask, b & mask, lo, hi);
        u64 tail = poly & mask; // x^n == tail
        if (n <= 32) {
            u64 p = lo; // product degree < 64
            // Fold high part: bits n.. : multiply by tail.
            for (int it = 0; it < 3; ++it) {
                u64 h = p >> n;
                if (!h) break;
                u64 tlo, thi;
                clmul128(h, tail, tlo, thi);
                p = (p & mask) ^ tlo;
                // thi should be 0 for n<=32 after a couple folds
                if (thi) p ^= thi << (64 - n); // defensive; rare
            }
            return p & mask;
        }
        // n > 32: fold 128-bit product.
        // First fold bits 64.. using x^64 = x^{64-n} * tail.
        if (hi) {
            u64 tlo, thi;
            clmul128(hi, tail, tlo, thi);
            int sh = 64 - n;
            lo ^= tlo << sh;
            hi = (tlo >> (64 - sh)) ^ (thi << sh);
            // fold remaining hi bits (degree 64+)
            if (hi) {
                clmul128(hi, tail, tlo, thi);
                lo ^= tlo << sh;
                hi = (tlo >> (64 - sh)) ^ (thi << sh);
            }
        }
        for (int it = 0; it < 3; ++it) {
            u64 h = lo >> n;
            if (!h && hi == 0) break;
            // also bits in hi already folded; handle leftover degree >= n in lo
            u64 tlo, thi;
            clmul128(h, tail, tlo, thi);
            lo = (lo & mask) ^ tlo;
            if (thi) lo ^= thi; // shouldn't happen often
            (void)hi;
        }
        return lo & mask;
    }

    u64 sqr(u64 a) const { return mul(a, a); }

    u64 pow(u64 a, u64 e) const {
        u64 r = 1;
        while (e) {
            if (e & 1) r = mul(r, a);
            a = mul(a, a);
            e >>= 1;
        }
        return r;
    }

    u64 powu(u64 a, u64 e) const {
        if (have_log) {
            if (a == 0) return e == 0 ? 1 : 0;
            u64 lg = log_tbl[a];
            u64 mod = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
            u64 t = (lg * (e % mod)) % mod;
            return exp_tbl[t];
        }
        return pow(a, e);
    }

    int trace_slow(u64 a) const {
        u64 t = 0, x = a;
        for (int i = 0; i < n; ++i) {
            t ^= x;
            x = sqr(x);
        }
        return (int)(t & 1);
    }

    int trace(u64 a) const {
        return __builtin_parityll(a & trace_mask);
    }

    u64 inv_row[64]{};  // rows of inverse normal-basis matrix

    // Polynomial-basis integer is the Boolean index. Degree is unchanged by
    // the linear normal/polynomial change of coordinates.
    u64 from_bits(u64 bits) const { return bits & mask; }

    u64 to_normal_bits(u64 z) const {
        u64 bits = 0;
        z &= mask;
        for (int i = 0; i < n; ++i)
            if (__builtin_parityll(inv_row[i] & z)) bits |= 1ULL << i;
        return bits;
    }

    u64 dickson(u64 z, int m, u64 a) const {
        if (m <= 0) return 0;
        if (m == 1) return z;
        u64 dm2 = 0, dm1 = z;
        for (int k = 2; k <= m; ++k) {
            u64 cur = mul(z, dm1) ^ mul(a, dm2);
            dm2 = dm1;
            dm1 = cur;
        }
        return dm1;
    }

    u64 linearized(u64 z, u64 coeff_mask) const {
        // coeff_mask bit i => add z^{2^i}
        u64 r = 0, x = z;
        for (int i = 0; i < n; ++i) {
            if (coeff_mask & (1ULL << i)) r ^= x;
            x = sqr(x);
        }
        return r;
    }
};

static bool poly_irreducible(int n, u64 poly) {
    // Check x^{2^n} == x mod poly, and gcd(poly, x^{2^d}-x)==1 for d<=n/2.
    auto polymod = [&](u64 a, u64 b) {
        int db = 63 - __builtin_clzll(b);
        while (a && (63 - __builtin_clzll(a)) >= db) {
            int sh = (63 - __builtin_clzll(a)) - db;
            a ^= b << sh;
        }
        return a;
    };
    auto polygcd = [&](u64 a, u64 b) {
        while (b) {
            u64 r = polymod(a, b);
            a = b;
            b = r;
        }
        return a;
    };
    auto pmul = [&](u64 a, u64 b) {
        u64 r = 0;
        u64 mod = poly;
        u64 msk = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            bool hi = (a >> (n - 1)) & 1;
            a = (a << 1) & msk;
            if (hi) a ^= (mod & msk);
        }
        return r;
    };
    auto ppow = [&](u64 base, u64 e) {
        u64 r = 1;
        while (e) {
            if (e & 1) r = pmul(r, base);
            base = pmul(base, base);
            e >>= 1;
        }
        return r;
    };
    if (((poly >> n) & 1) == 0) return false;
    if ((poly & 1) == 0) return false;
    u64 x = 2;
    if (ppow(x, 1ULL << n) != x) return false;
    for (int d = 1; d <= n / 2; ++d) {
        u64 xd = ppow(x, 1ULL << d);
        if (polygcd(poly, xd ^ x) != 1) return false;
    }
    return true;
}

static u64 find_irreducible(int n) {
    for (int k = 1; k < n; ++k) {
        u64 p = (1ULL << n) | (1ULL << k) | 1ULL;
        if (poly_irreducible(n, p)) return p;
    }
    for (int a = 1; a < n; ++a)
        for (int b = 1; b < a; ++b)
            for (int c = 1; c < b; ++c) {
                u64 p = (1ULL << n) | (1ULL << a) | (1ULL << b) | (1ULL << c) | 1ULL;
                if (poly_irreducible(n, p)) return p;
            }
    std::fprintf(stderr, "no irreducible for n=%d\n", n);
    std::exit(1);
}

static std::vector<u64> factor_u64(u64 x) {
    std::vector<u64> f;
    if (x == ((1ULL << 59) - 1)) return {179951ULL, 3203431780337ULL};
    if (x == ((1ULL << 61) - 1)) return {2305843009213693951ULL};
    for (u64 p = 2; p * p <= x && p < 10000000ULL; ++p) {
        if (x % p == 0) {
            f.push_back(p);
            while (x % p == 0) x /= p;
        }
    }
    if (x > 1) f.push_back(x);
    return f;
}

static bool find_normal_basis(GF &F) {
    std::mt19937_64 rng(0xC0FFEEULL + F.n);
    for (int trial = 0; trial < 4000; ++trial) {
        u64 alpha = (trial == 0) ? 2 : (rng() & F.mask);
        if (alpha == 0) continue;
        u64 b[64];
        u64 x = alpha;
        for (int i = 0; i < F.n; ++i) {
            b[i] = x;
            x = F.sqr(x);
        }
        // Gaussian elimination over F2
        u64 rows[64];
        for (int i = 0; i < F.n; ++i) rows[i] = b[i];
        int rank = 0;
        for (int col = 0; col < F.n; ++col) {
            int piv = -1;
            for (int r = rank; r < F.n; ++r)
                if ((rows[r] >> col) & 1) {
                    piv = r;
                    break;
                }
            if (piv < 0) continue;
            std::swap(rows[rank], rows[piv]);
            for (int r = 0; r < F.n; ++r)
                if (r != rank && ((rows[r] >> col) & 1)) rows[r] ^= rows[rank];
            ++rank;
        }
        if (rank == F.n) {
            for (int i = 0; i < F.n; ++i) F.bas[i] = b[i];
            // Columns of B are normal-basis vectors in polynomial coordinates.
            // Solve B x = z over F2. Row r of B has bit i set iff bas[i] has bit r.
            u64 Brow[64], Inv[64];
            for (int r = 0; r < F.n; ++r) {
                u64 row = 0;
                for (int i = 0; i < F.n; ++i)
                    if ((b[i] >> r) & 1) row |= 1ULL << i;
                Brow[r] = row;
                Inv[r] = 1ULL << r;
            }
            bool ok = true;
            for (int col = 0; col < F.n; ++col) {
                int piv = -1;
                for (int r = col; r < F.n; ++r)
                    if ((Brow[r] >> col) & 1) {
                        piv = r;
                        break;
                    }
                if (piv < 0) {
                    ok = false;
                    break;
                }
                std::swap(Brow[col], Brow[piv]);
                std::swap(Inv[col], Inv[piv]);
                for (int r = 0; r < F.n; ++r)
                    if (r != col && ((Brow[r] >> col) & 1)) {
                        Brow[r] ^= Brow[col];
                        Inv[r] ^= Inv[col];
                    }
            }
            if (!ok) continue;
            // x_col = Inv[col] · z, because Inv = B^{-1} with rows Inv[col].
            for (int i = 0; i < F.n; ++i) F.inv_row[i] = Inv[i];
            F.have_normal = true;
            return true;
        }
    }
    return false;
}

static void maybe_build_log(GF &F) {
    if (F.n > 29) return;
    u64 order = (1ULL << F.n) - 1;
    auto primes = factor_u64(order);
    u64 g = 0;
    for (u64 cand = 2; cand < (1ULL << F.n); ++cand) {
        bool ok = true;
        for (u64 p : primes) {
            if (F.pow(cand, order / p) == 1) {
                ok = false;
                break;
            }
        }
        if (ok) {
            g = cand;
            break;
        }
    }
    if (!g) return;
    size_t M = 1ULL << F.n;
    try {
        F.exp_tbl.assign(order, 0);
        F.log_tbl.assign(M, 0);
    } catch (...) {
        F.exp_tbl.clear();
        F.log_tbl.clear();
        return;
    }
    u64 x = 1;
    for (u64 i = 0; i < order; ++i) {
        F.exp_tbl[i] = (u32)x;
        F.log_tbl[x] = (u32)i;
        x = F.mul(x, g);
    }
    F.have_log = true;
}

static GF make_field(int n, bool want_log) {
    GF F;
    F.n = n;
    F.poly = find_irreducible(n);
    F.mask = (1ULL << n) - 1;
    if (!find_normal_basis(F)) {
        std::fprintf(stderr, "no normal basis n=%d\n", n);
        std::exit(1);
    }
    F.trace_mask = 0;
    for (int i = 0; i < n; ++i) {
        if (F.trace_slow(1ULL << i)) F.trace_mask |= 1ULL << i;
    }
    if (want_log) maybe_build_log(F);
    // Primitive element for multiplicative walks.
    {
        u64 order = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        auto primes = factor_u64(order);
        for (u64 cand = 2; cand < (1ULL << n); ++cand) {
            bool ok = true;
            for (u64 p : primes) {
                if (F.pow(cand, order / p) == 1) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                F.prim = cand;
                break;
            }
        }
    }
    return F;
}

// -------------------- Boolean ANF / Walsh --------------------
static int mobius_degree(std::vector<u8> &tt, int n, int *const_term = nullptr) {
    u64 N = 1ULL << n;
    for (int i = 0; i < n; ++i) {
        u64 bit = 1ULL << i;
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (u64 mask = 0; mask < N; ++mask) {
            if (mask & bit) tt[mask] ^= tt[mask ^ bit];
        }
    }
    int deg = 0;
    for (u64 mask = 0; mask < N; ++mask)
        if (tt[mask]) deg = std::max(deg, __builtin_popcountll(mask));
    if (const_term) *const_term = tt[0];
    return deg;
}

static int anf_degree_of_truth(const std::vector<u8> &q, int n, int *q0 = nullptr) {
    std::vector<u8> tt = q;
    int c0 = 0;
    int deg = mobius_degree(tt, n, &c0);
    if (q0) *q0 = q[0];
    (void)c0;
    return deg;
}

static long walsh0(const std::vector<u8> &q) {
    long s = 0;
    for (u8 v : q) s += v ? -1 : 1;
    return s;
}

// -------------------- F3 linear algebra --------------------
static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

// Solve A x = b over F3. A is rows x cols, row-major. Returns false if inconsistent.
static bool solve_f3(std::vector<int> A, std::vector<int> b, int rows, int cols,
                     std::vector<int> &x) {
    std::vector<int> where(cols, -1);
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i)
            if (A[i * cols + c] % 3) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = 0; j < cols; ++j) std::swap(A[r * cols + j], A[piv * cols + j]);
            std::swap(b[r], b[piv]);
        }
        int inv = (A[r * cols + c] % 3 == 1) ? 1 : 2; // 2*2=1 mod 3
        for (int j = 0; j < cols; ++j) A[r * cols + j] = mod3(A[r * cols + j] * inv);
        b[r] = mod3(b[r] * inv);
        for (int i = 0; i < rows; ++i) {
            if (i == r) continue;
            int f = A[i * cols + c] % 3;
            if (!f) continue;
            for (int j = 0; j < cols; ++j)
                A[i * cols + j] = mod3(A[i * cols + j] - f * A[r * cols + j]);
            b[i] = mod3(b[i] - f * b[r]);
        }
        where[c] = r;
        ++r;
    }
    for (int i = r; i < rows; ++i)
        if (b[i] % 3) return false;
    x.assign(cols, 0);
    for (int c = 0; c < cols; ++c)
        if (where[c] >= 0) x[c] = b[where[c]] % 3;
    return true;
}

// -------------------- monomial orbits --------------------
static u64 rotl_n(u64 x, int n, int s) {
    s %= n;
    if (!s) return x & ((n == 64) ? ~0ULL : ((1ULL << n) - 1));
    u64 m = (1ULL << n) - 1;
    x &= m;
    return ((x << s) | (x >> (n - s))) & m;
}

static u64 canon_mask(u64 x, int n) {
    u64 best = x, y = x;
    for (int s = 1; s < n; ++s) {
        y = rotl_n(y, n, 1);
        if (y < best) best = y;
    }
    return best;
}

struct Mono {
    u64 mask;
    int deg;
};

static std::vector<Mono> degree_monomials(int n, int d, bool cyclic) {
    std::vector<Mono> out;
    u64 Nmask = (1ULL << n) - 1;
    // iterate combinations
    std::vector<int> idx(d);
    auto rec = [&](auto &&self, int start, int left, u64 mask) -> void {
        if (left == 0) {
            if (mask == 0) return;
            if (cyclic) {
                if (canon_mask(mask, n) != mask) return;
            }
            out.push_back({mask, __builtin_popcountll(mask)});
            return;
        }
        for (int i = start; i <= n - left; ++i) self(self, i + 1, left - 1, mask | (1ULL << i));
    };
    for (int k = 1; k <= d; ++k) rec(rec, 0, k, 0);
    (void)Nmask;
    return out;
}

static int eval_f3_on_bits(const std::vector<Mono> &monos, const std::vector<int> &coeff,
                           u64 bits) {
    int s = 0;
    for (size_t i = 0; i < monos.size(); ++i) {
        if ((bits & monos[i].mask) == monos[i].mask) s += coeff[i];
    }
    return mod3(s);
}

// Expand cyclic coefficients to all monomials.
static void expand_cyclic(int n, const std::vector<Mono> &orbit_monos,
                          const std::vector<int> &oc, std::vector<Mono> &all,
                          std::vector<int> &ac) {
    all.clear();
    ac.clear();
    std::unordered_map<u64, int> seen;
    for (size_t i = 0; i < orbit_monos.size(); ++i) {
        u64 m = orbit_monos[i].mask;
        for (int s = 0; s < n; ++s) {
            u64 r = rotl_n(m, n, s);
            if (seen.count(r)) continue;
            seen[r] = 1;
            all.push_back({r, orbit_monos[i].deg});
            ac.push_back(oc[i]);
        }
    }
}

// -------------------- candidate q --------------------
enum class Fam { TraceSum, Dickson, Linearized, Mixed };

struct Cand {
    Fam fam;
    std::string desc;
    int deg = 0;
    u64 zeros = 0;
    int q0 = 0;
};

using QFun = u64; // unused

struct SearchState {
    GF F;
    int d = 3;
    int n = 0;
    long tested = 0;
    long skipped_deg = 0;
    long skipped_q0 = 0;
    long partner_fail = 0;
    long best_bad = -1;
    std::string best_desc;
    bool capture = false;
    std::string capture_desc;
    std::vector<int> capture_F;
    std::vector<Mono> capture_monos;
    bool capture_cyclic = false;
};

static void fill_truth_trace_sum(const GF &F, const std::vector<std::pair<u64, u64>> &terms,
                                 std::vector<u8> &tt) {
    int n = F.n;
    u64 N = 1ULL << n;
    tt.assign(N, 0);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (u64 z = 0; z < N; ++z) {
        u64 s = 0;
        if (z) {
            for (auto [a, k] : terms) s ^= F.mul(a, F.powu(z, k));
        }
        tt[z] = (u8)F.trace(s);
    }
}

static void fill_truth_dickson(const GF &F, int m, u64 a, std::vector<u8> &tt) {
    int n = F.n;
    u64 N = 1ULL << n;
    tt.assign(N, 0);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (u64 bits = 0; bits < N; ++bits) {
        u64 z = F.from_bits(bits);
        tt[bits] = (u8)F.trace(F.dickson(z, m, a));
    }
}

static std::vector<u64> to_normal_list(const GF &F, const std::vector<u64> &poly_bits) {
    std::vector<u64> out(poly_bits.size());
    for (size_t i = 0; i < poly_bits.size(); ++i) out[i] = F.to_normal_bits(poly_bits[i]);
    return out;
}

static void fill_truth_linprod(const GF &F, const std::vector<u64> &Lmasks, std::vector<u8> &tt) {
    int n = F.n;
    u64 N = 1ULL << n;
    tt.assign(N, 0);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (u64 bits = 0; bits < N; ++bits) {
        u64 z = F.from_bits(bits);
        u64 p = 1;
        for (u64 m : Lmasks) p = F.mul(p, F.linearized(z, m));
        tt[bits] = (u8)F.trace(p);
    }
}

static u64 count_zeros(const std::vector<u8> &tt) {
    u64 z = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : z) schedule(static)
#endif
    for (size_t i = 0; i < tt.size(); ++i) z += (tt[i] == 0);
    return z;
}

static void collect_zeros(const std::vector<u8> &tt, std::vector<u64> &zeros, u64 cap) {
    zeros.clear();
    for (u64 i = 1; i < tt.size(); ++i) {
        if (tt[i] == 0) {
            zeros.push_back(i);
            if (zeros.size() >= cap) break;
        }
    }
}

// Symmetric F: F = sum_{k=1}^d c_k e_k, evaluation depends on weight.
static bool try_symmetric_partner(int n, int d, const std::vector<u8> &q, long &bad_out,
                                  std::vector<int> &best_c) {
    int total = 1;
    for (int i = 0; i < d; ++i) total *= 3;
    long best_bad = -1;
    std::vector<int> best(d + 1, 0);
    std::vector<std::vector<int>> C(n + 1, std::vector<int>(d + 1, 0));
    for (int w = 0; w <= n; ++w) {
        C[w][0] = 1;
        for (int k = 1; k <= d; ++k) {
            int a = (w ? C[w - 1][k] : 0);
            int b = (w && k ? C[w - 1][k - 1] : 0);
            C[w][k] = mod3(a + b);
        }
    }
    std::vector<long> zweight(n + 1, 0);
    u64 N = 1ULL << n;
#ifdef _OPENMP
#pragma omp parallel
    {
        std::vector<long> local(n + 1, 0);
#pragma omp for schedule(static)
        for (u64 bits = 1; bits < N; ++bits) {
            if (q[bits] == 0) local[__builtin_popcountll(bits)]++;
        }
#pragma omp critical
        {
            for (int w = 0; w <= n; ++w) zweight[w] += local[w];
        }
    }
#else
    for (u64 bits = 1; bits < N; ++bits)
        if (q[bits] == 0) zweight[__builtin_popcountll(bits)]++;
#endif
    for (int code = 0; code < total; ++code) {
        int c[16] = {0};
        int x = code;
        for (int k = 1; k <= d; ++k) {
            c[k] = x % 3;
            x /= 3;
        }
        auto Feval_w = [&](int w) {
            int s = 0;
            for (int k = 1; k <= d; ++k) s += c[k] * C[w][k];
            return mod3(s);
        };
        long bad = 0;
        for (int w = 1; w <= n; ++w)
            if (Feval_w(w) == 0) bad += zweight[w];
        if (best_bad < 0 || bad < best_bad) {
            best_bad = bad;
            for (int k = 1; k <= d; ++k) best[k] = c[k];
        }
        if (bad == 0) {
            bad_out = 0;
            best_c = best;
            return true;
        }
    }
    bad_out = best_bad;
    best_c = best;
    return false;
}

static bool interpolate_partner(const std::vector<Mono> &monos, const std::vector<u64> &zeros,
                                int target, std::vector<int> &coeff) {
    int cols = (int)monos.size();
    int rows = (int)zeros.size();
    if (cols == 0) return false;
    // If too many rows, subsample independent rows then verify later.
    int use = rows;
    const int ROWCAP = std::max(cols * 3, cols + 8);
    if (use > ROWCAP) use = ROWCAP;
    std::vector<int> A(use * cols), b(use, target);
    for (int i = 0; i < use; ++i) {
        u64 bits = zeros[i];
        for (int j = 0; j < cols; ++j)
            A[i * cols + j] = ((bits & monos[j].mask) == monos[j].mask) ? 1 : 0;
    }
    if (!solve_f3(A, b, use, cols, coeff)) return false;
    for (u64 bits : zeros) {
        if (eval_f3_on_bits(monos, coeff, bits) == 0) return false;
    }
    return true;
}

// MiniSat CEGAR for F3 partner. cyclic_mode uses orbit monomials.
static bool minisat_cegar(int n, int d, const std::vector<u8> *full_q,
                          const std::vector<u64> &zero_sample, bool cyclic, double time_budget,
                          std::vector<Mono> &monos_out, std::vector<int> &coeff_out, long &bad_full,
                          const GF *Fptr) {
    auto monos = degree_monomials(n, d, cyclic);
    int K = (int)monos.size();
    if (K == 0 || K > 2200) return false;
    std::vector<u64> active = zero_sample;
    if (active.size() > 250) active.resize(250);
    double t0 = now_sec();
    std::mt19937_64 rng(12345 + n * 17 + d);

    auto write_and_solve = [&](const std::vector<u64> &pts, std::vector<int> &sol) -> int {
        // vars: for each coeff i, bits lo=2*i+1, hi=2*i+2. value = lo + 2*hi, forbid lo&hi.
        // Automaton states for each constraint.
        std::string path_in = "/tmp/wave30a_cegar.cnf";
        std::string path_out = "/tmp/wave30a_cegar.out";
        std::vector<std::string> clauses;
        auto add = [&](const std::string &s) { clauses.push_back(s); };
        int next_var = 2 * K + 1;
        for (int i = 0; i < K; ++i) {
            int lo = 2 * i + 1, hi = 2 * i + 2;
            add(std::to_string(-lo) + " " + std::to_string(-hi) + " 0");
        }
        for (u64 bits : pts) {
            // present monomials
            std::vector<int> present;
            for (int j = 0; j < K; ++j)
                if ((bits & monos[j].mask) == monos[j].mask) present.push_back(j);
            // state vars s0,s1,s2 after processing prefix; start at 0.
            int prev0 = next_var++, prev1 = next_var++, prev2 = next_var++;
            // prev = state 0
            add(std::to_string(prev0) + " 0");
            add(std::to_string(-prev1) + " 0");
            add(std::to_string(-prev2) + " 0");
            for (int idx : present) {
                int lo = 2 * idx + 1, hi = 2 * idx + 2;
                int cur0 = next_var++, cur1 = next_var++, cur2 = next_var++;
                // one-hot current
                add(std::to_string(cur0) + " " + std::to_string(cur1) + " " + std::to_string(cur2) +
                    " 0");
                add(std::to_string(-cur0) + " " + std::to_string(-cur1) + " 0");
                add(std::to_string(-cur0) + " " + std::to_string(-cur2) + " 0");
                add(std::to_string(-cur1) + " " + std::to_string(-cur2) + " 0");
                // transitions: value v in {0,1,2}
                // v=0: ~lo & ~hi ; v=1: lo; v=2: hi
                // If prev=s and v=0, cur=s
                // Encode: cur_t <=> OR of possibilities
                // Use implications from (prev, v) to cur.
                auto imply_state = [&](int prev, int v, int cur) {
                    // prev & v -> cur
                    std::string cl = std::to_string(-prev);
                    if (v == 0) {
                        // ~lo ~hi: prev & ~lo & ~hi -> cur  i.e. ~prev | lo | hi | cur
                        add(std::to_string(-prev) + " " + std::to_string(lo) + " " +
                            std::to_string(hi) + " " + std::to_string(cur) + " 0");
                    } else if (v == 1) {
                        add(std::to_string(-prev) + " " + std::to_string(-lo) + " " +
                            std::to_string(cur) + " 0");
                    } else {
                        add(std::to_string(-prev) + " " + std::to_string(-hi) + " " +
                            std::to_string(cur) + " 0");
                    }
                    (void)cl;
                };
                // prev0
                imply_state(prev0, 0, cur0);
                imply_state(prev0, 1, cur1);
                imply_state(prev0, 2, cur2);
                imply_state(prev1, 0, cur1);
                imply_state(prev1, 1, cur2);
                imply_state(prev1, 2, cur0);
                imply_state(prev2, 0, cur2);
                imply_state(prev2, 1, cur0);
                imply_state(prev2, 2, cur1);
                prev0 = cur0;
                prev1 = cur1;
                prev2 = cur2;
            }
            // forbid final state 0
            add(std::to_string(-prev0) + " 0");
        }
        std::ofstream out(path_in);
        out << "p cnf " << (next_var - 1) << " " << clauses.size() << "\n";
        for (auto &c : clauses) out << c << "\n";
        out.close();
        std::string cmd = "timeout -k 1 3 minisat -verb=0 " + path_in + " " + path_out +
                          " >/tmp/wave30a_cegar.log 2>&1";
        int rc = std::system(cmd.c_str());
        // minisat: 10 SAT, 20 UNSAT
        int code = WEXITSTATUS(rc);
        if (code == 20) return 20;
        if (code != 10) return code;
        std::ifstream in(path_out);
        std::string tok;
        in >> tok; // SAT
        sol.assign(K, 0);
        int v;
        while (in >> v) {
            if (v == 0) break;
            int id = std::abs(v);
            if (id >= 1 && id <= 2 * K) {
                int i = (id - 1) / 2;
                int which = (id - 1) % 2; // 0 lo, 1 hi
                if (v > 0) {
                    if (which == 0) sol[i] |= 1;
                    else sol[i] |= 2;
                }
            }
        }
        for (int i = 0; i < K; ++i)
            if (sol[i] == 3) sol[i] = 0;
        return 10;
    };

    std::vector<int> sol;
    for (int iter = 0; iter < 12; ++iter) {
        if (now_sec() - t0 > time_budget || timed_out()) return false;
        int st = write_and_solve(active, sol);
        if (st == 20) return false; // UNSAT
        if (st != 10) return false;
        // scan for bad zeros
        std::vector<u64> newbad;
        long bad = 0;
        if (full_q) {
            u64 N = full_q->size();
            std::vector<Mono> eval_m = monos;
            std::vector<int> eval_c = sol;
            if (cyclic) expand_cyclic(n, monos, sol, eval_m, eval_c);
            for (u64 bits = 1; bits < N; ++bits) {
                if ((*full_q)[bits] == 0) {
                    u64 ev = bits;
                    if (cyclic && Fptr) ev = Fptr->to_normal_bits(bits);
                    if (eval_f3_on_bits(eval_m, eval_c, ev) == 0) {
                        ++bad;
                        if (newbad.size() < 200) newbad.push_back(cyclic && Fptr ? ev : bits);
                    }
                }
            }
        } else if (Fptr) {
            // necklace scan for large n: evaluate q on the fly not stored
            // handled outside
            bad = -1;
        }
        bad_full = bad;
        if (bad == 0) {
            monos_out = monos;
            coeff_out = sol;
            return true;
        }
        // add new bad points
        std::unordered_set<u64> have(active.begin(), active.end());
        int added = 0;
        for (u64 b : newbad) {
            if (!have.count(b)) {
                active.push_back(b);
                have.insert(b);
                ++added;
            }
        }
        if (!added) {
            // maybe sample more random zeros from full_q
            if (full_q) {
                u64 N = full_q->size();
                for (int t = 0; t < 2000 && added < 400; ++t) {
                    u64 bits = 1 + (rng() % (N - 1));
                    if ((*full_q)[bits] == 0) {
                        u64 key = (cyclic && Fptr) ? Fptr->to_normal_bits(bits) : bits;
                        if (!have.count(key)) {
                            active.push_back(key);
                            have.insert(key);
                            ++added;
                        }
                    }
                }
            }
            if (!added) break;
        }
    }
    return false;
}

static bool search_partner(SearchState &S, const std::vector<u8> &q, const std::string &desc) {
    int n = S.n, d = S.d;
    std::vector<u64> zeros;
    collect_zeros(q, zeros, 1 << 20);
    u64 zcount = count_zeros(q);
    double tp = now_sec();
    // 1) symmetric
    long bad_sym = -1;
    std::vector<int> symc;
    if (try_symmetric_partner(n, d, q, bad_sym, symc)) {
        S.capture = true;
        S.capture_desc = desc + " | symmetric F";
        S.capture_cyclic = false;
        std::printf("CAPTURE symmetric %s\n", S.capture_desc.c_str());
        return true;
    }
    // 2) cyclic interpolation F==1 or 2
    auto cyclic_m = degree_monomials(n, d, true);
    std::vector<u64> zcyc = to_normal_list(S.F, zeros);
    if (zcyc.size() > 200000) zcyc.resize(200000);
    std::vector<int> coeff;
    for (int tgt : {1, 2}) {
        if (interpolate_partner(cyclic_m, zcyc, tgt, coeff)) {
            std::vector<Mono> all;
            std::vector<int> ac;
            expand_cyclic(n, cyclic_m, coeff, all, ac);
            long bad = 0;
            u64 N = q.size();
            for (u64 bits = 1; bits < N; ++bits)
                if (q[bits] == 0 && eval_f3_on_bits(all, ac, S.F.to_normal_bits(bits)) == 0) ++bad;
            if (bad == 0) {
                S.capture = true;
                S.capture_desc = desc + " | cyclic interpolate";
                S.capture_F = coeff;
                S.capture_monos = cyclic_m;
                S.capture_cyclic = true;
                std::printf("CAPTURE cyclic-interp %s\n", desc.c_str());
                return true;
            }
        }
    }
    // 3) unrestricted interpolate if K small enough
    auto all_m = degree_monomials(n, d, false);
    if ((int)all_m.size() <= 900 && zeros.size() <= 200000) {
        for (int tgt : {1, 2}) {
            if (interpolate_partner(all_m, zeros, tgt, coeff)) {
                long bad = 0;
                u64 N = q.size();
                for (u64 bits = 1; bits < N; ++bits)
                    if (q[bits] == 0 && eval_f3_on_bits(all_m, coeff, bits) == 0) ++bad;
                if (bad == 0) {
                    S.capture = true;
                    S.capture_desc = desc + " | unrestricted interpolate";
                    S.capture_F = coeff;
                    S.capture_monos = all_m;
                    S.capture_cyclic = false;
                    std::printf("CAPTURE unrestricted-interp %s\n", desc.c_str());
                    return true;
                }
            }
        }
    }
    // 4) cyclic MiniSat CEGAR
    if (!timed_out() && (int)cyclic_m.size() <= 400) {
        std::vector<Mono> mo;
        std::vector<int> co;
        long bad = -1;
        if (minisat_cegar(n, d, &q, to_normal_list(S.F, zeros), true, 4.0, mo, co, bad, &S.F)) {
            S.capture = true;
            S.capture_desc = desc + " | cyclic CEGAR";
            S.capture_F = co;
            S.capture_monos = mo;
            S.capture_cyclic = true;
            std::printf("CAPTURE cyclic-CEGAR %s\n", desc.c_str());
            return true;
        }
        if (bad >= 0 && (S.best_bad < 0 || bad < S.best_bad)) {
            S.best_bad = bad;
            S.best_desc = desc;
        }
    }
    if (bad_sym >= 0 && (S.best_bad < 0 || bad_sym < S.best_bad)) {
        S.best_bad = bad_sym;
        S.best_desc = desc + " | best symmetric";
    }
    S.partner_fail++;
    std::printf("  partner fail zeros=%llu bad_sym=%ld dt=%.2f\n", (unsigned long long)zcount,
                bad_sym, now_sec() - tp);
    return false;
}

static bool consider_q(SearchState &S, std::vector<u8> &tt, const std::string &desc,
                       int known_deg = -1) {
    if (timed_out() || S.capture) return S.capture;
    int q0 = tt[0];
    if (q0 != 0) {
        S.skipped_q0++;
        return false;
    }
    int c0 = 0;
    int deg = known_deg >= 0 ? known_deg : anf_degree_of_truth(tt, S.n, &c0);
    if (known_deg >= 0) {
        // Confirm the function is not identically zero.
        bool nonzero = false;
        for (u8 v : tt)
            if (v) {
                nonzero = true;
                break;
            }
        if (!nonzero) deg = 0;
    }
    if (deg > S.d || deg == 0) {
        S.skipped_deg++;
        return false;
    }
    // Linear q cannot beat N <= 4d+1.
    if (deg == 1 && S.n > 4 * S.d + 1) {
        S.skipped_deg++;
        std::printf("SKIP linear N=%d d=%d %s\n", S.n, S.d, desc.c_str());
        return false;
    }
    S.tested++;
    u64 z = count_zeros(tt);
    long w0 = walsh0(tt);
    std::printf("Q d<=%d N=%d deg=%d zeros=%llu walsh0=%ld t=%.2f %s\n", S.d, S.n, deg,
                (unsigned long long)z, w0, now_sec(), desc.c_str());
    std::fflush(stdout);
    return search_partner(S, tt, desc);
}

static std::vector<u64> weight_exponents(int n, int d) {
    std::vector<u64> ks;
    u64 mod = (1ULL << n) - 1;
    // orbit representatives with wt<=d
    std::unordered_set<u64> seen;
    auto orbit_min = [&](u64 k) {
        u64 m = k, x = k;
        for (int i = 1; i < n; ++i) {
            x = (x * 2) % mod;
            if (x < m) m = x;
        }
        return m;
    };
    for (u64 k = 1; k < mod; ++k) {
        if (__builtin_popcountll(k) > d) continue;
        u64 r = orbit_min(k);
        if (seen.insert(r).second) ks.push_back(r);
    }
    std::sort(ks.begin(), ks.end());
    return ks;
}

static int selftest() {
    int fails = 0;
    // Field + degree of Tr(z^k) on n=7
    GF F = make_field(7, false);
    std::printf("selftest n=7 poly=0x%llx log=%d\n", (unsigned long long)F.poly, (int)F.have_log);
    for (int i = 0; i < 2000; ++i) {
        u64 a = (u64)(i * 1103515245u + 12345u) & F.mask;
        u64 b = (u64)(i * 214013u + 2531011u) & F.mask;
        if (F.mul(a, b) != F.mul_slow(a, b)) {
            std::printf("FAIL mul mismatch\n");
            ++fails;
            break;
        }
        if (F.trace(a) != F.trace_slow(a)) {
            std::printf("FAIL trace mismatch\n");
            ++fails;
            break;
        }
    }
    {
        GF H = make_field(29, false);
        for (int i = 0; i < 500; ++i) {
            u64 a = (u64)(i * 998244353u + 7u) & H.mask;
            u64 b = (u64)(i * 1000003u + 91u) & H.mask;
            if (H.mul(a, b) != H.mul_slow(a, b)) {
                std::printf("FAIL mul n=29 mismatch\n");
                ++fails;
                break;
            }
        }
        std::printf("  n=29 poly=0x%llx mul check done\n", (unsigned long long)H.poly);
    }
    {
        GF H = make_field(37, false);
        for (int i = 0; i < 400; ++i) {
            u64 a = (u64)(i * 998244353u + 7u) & H.mask;
            u64 b = (u64)(i * 1000003u + 91u) & H.mask;
            if (H.mul(a, b) != H.mul_slow(a, b)) {
                std::printf("FAIL mul n=37 mismatch a=%llx b=%llx fast=%llx slow=%llx\n",
                            (unsigned long long)a, (unsigned long long)b,
                            (unsigned long long)H.mul(a, b), (unsigned long long)H.mul_slow(a, b));
                ++fails;
                break;
            }
        }
        std::printf("  n=37 poly=0x%llx mul check done\n", (unsigned long long)H.poly);
    }
    for (u64 k : {1ULL, 3ULL, 7ULL, 11ULL}) {
        std::vector<std::pair<u64, u64>> terms = {{1, k}};
        std::vector<u8> tt;
        fill_truth_trace_sum(F, terms, tt);
        int deg = anf_degree_of_truth(tt, 7);
        int wt = __builtin_popcountll(k);
        std::printf("  Tr(z^%llu) deg=%d wt=%d q0=%d zeros=%llu\n", (unsigned long long)k, deg, wt,
                    tt[0], (unsigned long long)count_zeros(tt));
        if (tt[0] != 0) {
            std::printf("  FAIL q0\n");
            ++fails;
        }
        if (deg != wt) {
            std::printf("  FAIL degree\n");
            ++fails;
        }
    }
    // Dickson D_3(z,0)=z^3, Tr should match Tr(z^3)
    {
        std::vector<u8> a, b;
        fill_truth_dickson(F, 3, 0, a);
        fill_truth_trace_sum(F, {{1, 3}}, b);
        if (a != b) {
            std::printf("FAIL Dickson D3 vs z^3\n");
            ++fails;
        } else
            std::printf("  Dickson D3(z,0) matches Tr(z^3)\n");
    }
    // BBR sanity d=3 N=7? skip. Check n=5 Tr(z^3) quadratic.
    {
        GF G = make_field(5, false);
        std::vector<u8> tt;
        fill_truth_trace_sum(G, {{1, 3}}, tt);
        int deg = anf_degree_of_truth(tt, 5);
    std::printf("  n=5 Tr(z^3) deg=%d\n", deg);
    if (deg != 2) ++fails;
    }
    {
        GF G = make_field(7, false);
        int badc = 0;
        for (u64 nb = 0; nb < 128; ++nb) {
            u64 z = 0;
            for (int i = 0; i < 7; ++i)
                if (nb & (1ULL << i)) z ^= G.bas[i];
            if (G.to_normal_bits(z) != nb) ++badc;
        }
        std::printf("  normal conversion mismatches=%d\n", badc);
        if (badc) ++fails;
    }
    // Symmetric weak-OR at d=3 N=7? not required.
    std::printf(fails ? "SELFTEST_FAIL %d\n" : "SELFTEST_OK\n", fails);
    return fails ? 1 : 0;
}

static void run_search(int n, int d) {
    std::printf("SEARCH N=%d d=%d start t=%.2f\n", n, d, now_sec());
    bool want_log = false; // on-the-fly powers after fast reduction
    GF F = make_field(n, want_log);
    std::printf("field poly=0x%llx normal=1 log=%d t=%.2f\n", (unsigned long long)F.poly,
                (int)F.have_log, now_sec());
    SearchState S;
    S.F = F;
    S.n = n;
    S.d = d;

    if (n > 31) {
        std::printf("N=%d > 31: full-cube Möbius not allocated; sampling mode only, no capture claim\n",
                    n);
        // Evaluate a limited family on random points to measure bias; cannot certify.
        std::mt19937_64 rng(7 + n);
        auto ks = weight_exponents(n, d);
        std::printf("orbit monomials wt<=d: %zu\n", ks.size());
        int samples = 1 << 20;
        int checked = 0;
        for (u64 k : ks) {
            if (timed_out()) break;
            int zeros = 0, q0 = F.trace(0);
            (void)q0;
            for (int i = 0; i < samples; ++i) {
                u64 bits = rng() & F.mask;
                u64 z = F.from_bits(bits);
                int v = F.trace(z == 0 ? 0 : F.pow(z, k));
                zeros += (v == 0);
            }
            std::printf("sample Tr(z^%llu) zeros~%d/%d\n", (unsigned long long)k, zeros, samples);
            ++checked;
        }
        // Dickson samples
        for (int m = 1; m <= 2 * d + 3 && !timed_out(); ++m) {
            for (u64 a : {0ULL, 1ULL, 2ULL, 3ULL}) {
                int zeros = 0;
                int q0 = F.trace(F.dickson(0, m, a));
                for (int i = 0; i < samples; ++i) {
                    u64 bits = rng() & F.mask;
                    u64 z = F.from_bits(bits);
                    zeros += (F.trace(F.dickson(z, m, a)) == 0);
                }
                std::printf("sample Dickson D_%d(.,%llu) q0=%d zeros~%d/%d\n", m,
                            (unsigned long long)a, q0, zeros, samples);
                ++checked;
            }
        }
        std::printf("COVERAGE_LARGE_N checked=%d NO_FULL_CUBE\n", checked);
        std::printf("NO_CAPTURE\n");
        return;
    }

    std::vector<u8> tt;
    auto ks = weight_exponents(n, d);
    std::printf("trace orbit reps wt<=%d: %zu\n", d, ks.size());

    // Single monomial traces, coeff 1
    for (u64 k : ks) {
        if (timed_out() || S.capture) break;
        double tfill = now_sec();
        fill_truth_trace_sum(F, {{1, k}}, tt);
        std::printf("filled Tr(z^%llu) in %.2fs\n", (unsigned long long)k, now_sec() - tfill);
        consider_q(S, tt, "Tr(z^" + std::to_string(k) + ")", __builtin_popcountll(k));
    }

    // Two-term F2 sums
    int pair_budget = (n <= 29) ? 400 : 80;
    int pairs = 0;
    for (size_t i = 0; i < ks.size() && pairs < pair_budget; ++i) {
        for (size_t j = i + 1; j < ks.size() && pairs < pair_budget; ++j) {
            if (timed_out() || S.capture) break;
            fill_truth_trace_sum(F, {{1, ks[i]}, {1, ks[j]}}, tt);
            consider_q(S, tt, "Tr(z^" + std::to_string(ks[i]) + "+z^" + std::to_string(ks[j]) + ")",
                       S.d);
            ++pairs;
        }
    }

    // Three-term sparse
    int trip_budget = (n <= 29) ? 120 : 30;
    int trips = 0;
    std::mt19937_64 rng(99 + n);
    while (trips < trip_budget && !timed_out() && !S.capture && ks.size() >= 3) {
        u64 a = ks[rng() % ks.size()];
        u64 b = ks[rng() % ks.size()];
        u64 c = ks[rng() % ks.size()];
        if (a == b || a == c || b == c) continue;
        fill_truth_trace_sum(F, {{1, a}, {1, b}, {1, c}}, tt);
        consider_q(S, tt, "Tr(z^" + std::to_string(a) + "+z^" + std::to_string(b) + "+z^" +
                               std::to_string(c) + ")",
                   S.d);
        ++trips;
    }

    // General coefficients for a few two-term traces
    int coeff_budget = (n <= 29) ? 80 : 20;
    int cc = 0;
    std::vector<u64> acoeff = {1, 2, 3, F.pow(2, 3), F.from_bits(7), F.bas[0] ^ F.bas[1]};
    for (u64 k1 : ks) {
        for (u64 k2 : ks) {
            if (k2 <= k1) continue;
            for (u64 a2 : acoeff) {
                if (cc >= coeff_budget || timed_out() || S.capture) break;
                fill_truth_trace_sum(F, {{1, k1}, {a2, k2}}, tt);
                consider_q(S, tt, "Tr(z^" + std::to_string(k1) + "+a*z^" + std::to_string(k2) + ")",
                           S.d);
                ++cc;
            }
        }
        if (cc >= coeff_budget) break;
    }

    // Dickson
    int mmax = std::min(48, (1 << std::min(n, 6)));
    std::vector<u64> da = {0, 1, 2, 3, F.mask, F.bas[0], F.bas[1] ^ 1};
    for (int m = 1; m <= mmax && !timed_out() && !S.capture; ++m) {
        for (u64 a : da) {
            fill_truth_dickson(F, m, a, tt);
            consider_q(S, tt, "Tr(D_" + std::to_string(m) + "(z," + std::to_string(a) + "))");
        }
    }

    // Linearized products of d factors, sparse masks
    std::vector<u64> masks;
    masks.push_back(1); // identity
    for (int i = 0; i < n; ++i) masks.push_back(1ULL << i);
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) masks.push_back((1ULL << i) | (1ULL << j));
    int lin_budget = (n <= 29) ? 150 : 40;
    int lin = 0;
    for (size_t i = 0; i < masks.size() && lin < lin_budget; ++i) {
        for (size_t j = i; j < masks.size() && lin < lin_budget; ++j) {
            if (d == 2) {
                fill_truth_linprod(F, {masks[i], masks[j]}, tt);
                consider_q(S, tt, "Tr(L*L)");
                ++lin;
            } else {
                for (size_t k = j; k < masks.size() && lin < lin_budget; ++k) {
                    if (d == 3) {
                        fill_truth_linprod(F, {masks[i], masks[j], masks[k]}, tt);
                        consider_q(S, tt, "Tr(L*L*L)");
                        ++lin;
                    } else {
                        // d>=4: product of d copies using first masks cyclically
                        std::vector<u64> Lm;
                        Lm.push_back(masks[i]);
                        Lm.push_back(masks[j]);
                        Lm.push_back(masks[k]);
                        while ((int)Lm.size() < d) Lm.push_back(masks[(i + Lm.size()) % masks.size()]);
                        fill_truth_linprod(F, Lm, tt);
                        consider_q(S, tt, "Tr(prod L)");
                        ++lin;
                    }
                    if (timed_out() || S.capture) break;
                }
            }
            if (timed_out() || S.capture) break;
        }
    }

    // Mixed: Tr(D_m + z^k)
    int mix = 0;
    for (int m = 3; m <= 15 && mix < 40 && !timed_out() && !S.capture; ++m) {
        for (u64 k : ks) {
            if (mix >= 40) break;
            // build truth as XOR of Dickson trace and monomial trace
            std::vector<u8> t1, t2;
            fill_truth_dickson(F, m, 1, t1);
            fill_truth_trace_sum(F, {{1, k}}, t2);
            for (size_t i = 0; i < t1.size(); ++i) t1[i] ^= t2[i];
            consider_q(S, t1, "Tr(D_" + std::to_string(m) + "+z^" + std::to_string(k) + ")");
            ++mix;
        }
    }

    std::printf("SUMMARY N=%d d=%d tested=%ld skip_deg=%ld skip_q0=%ld partner_fail=%ld best_bad=%ld best=%s t=%.2f\n",
                n, d, S.tested, S.skipped_deg, S.skipped_q0, S.partner_fail, S.best_bad,
                S.best_desc.c_str(), now_sec());
    if (S.capture) {
        std::printf("CAPTURE_DESC %s\n", S.capture_desc.c_str());
        // dump witness
        std::ofstream w("/tmp/wave30a_capture.txt");
        w << S.capture_desc << "\nN " << n << " d " << d << "\n";
        w.close();
    } else {
        std::printf("NO_CAPTURE\n");
    }
}

int main(int argc, char **argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    std::string mode = "search";
    int n = 29, d = 3;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--selftest") mode = "selftest";
        else if (a == "--n" && i + 1 < argc) n = std::atoi(argv[++i]);
        else if (a == "--d" && i + 1 < argc) d = std::atoi(argv[++i]);
        else if (a == "--deadline-ms" && i + 1 < argc) g_deadline_ms = std::atoi(argv[++i]);
    }
#ifdef _OPENMP
    std::printf("OpenMP threads=%d\n", omp_get_max_threads());
#endif
    if (mode == "selftest") return selftest();
    run_search(n, d);
    return 0;
}
