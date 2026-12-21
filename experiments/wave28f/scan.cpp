// Wave 28F: biased finite-field traces/norms for mod-6 weak-OR.
// Compile: g++ -O3 -std=c++17 -fopenmp -mpclmul -o /tmp/wave28f_scan scan.cpp
#include <algorithm>
#include <chrono>
#include <numeric>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <wmmintrin.h>
#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using u32 = uint32_t;

static int g_m = 0;
static u64 g_poly = 0;   // irreducible, bit m set
static u64 g_mask = 0;
static u64 g_gen = 2;    // multiplicative generator, filled later

static inline void clmul128(u64 a, u64 b, u64 &lo, u64 &hi) {
    __m128i r = _mm_clmulepi64_si128(_mm_set_epi64x(0, (long long)a),
                                    _mm_set_epi64x(0, (long long)b), 0);
    alignas(16) u64 tmp[2];
    _mm_store_si128((__m128i *)tmp, r);
    lo = tmp[0];
    hi = tmp[1];
}

static u64 gf_mul_slow(u64 a, u64 b) {
    u64 r = 0;
    while (b) {
        if (b & 1) r ^= a;
        b >>= 1;
        a <<= 1;
        if (a & (1ULL << g_m)) a ^= g_poly;
    }
    return r & g_mask;
}

static inline __attribute__((always_inline)) u64 gf_mul(u64 a, u64 b) {
    u64 lo, hi;
    clmul128(a, b, lo, hi);
    if (g_m <= 32) {
        u64 p = lo;  // product fits in 64 bits
        while (p >> g_m) {
            int k = 63 - __builtin_clzll(p);
            p ^= g_poly << (k - g_m);
        }
        return p & g_mask;
    }
    unsigned __int128 p = ((unsigned __int128)hi << 64) | lo;
    unsigned __int128 mod = g_poly;
    while ((p >> g_m) != 0) {
        int k = 0;
        unsigned __int128 t = p;
        while (t >> 1) {
            t >>= 1;
            ++k;
        }
        p ^= mod << (k - g_m);
    }
    return (u64)p & g_mask;
}

static u64 gf_sqr(u64 a) { return gf_mul(a, a); }

static u64 gf_pow(u64 a, u64 e) {
    u64 r = 1;
    while (e) {
        if (e & 1) r = gf_mul(r, a);
        a = gf_sqr(a);
        e >>= 1;
    }
    return r;
}

static u64 g_trmask = 0;  // bit i set iff Tr(x^i) = 1

static void build_trace_mask() {
    g_trmask = 0;
    for (int i = 0; i < g_m; ++i) {
        u64 a = 1ULL << i;
        u64 t = 0, x = a;
        for (int k = 0; k < g_m; ++k) {
            t ^= x;
            x = gf_sqr(x);
        }
        if (t & 1) g_trmask |= 1ULL << i;
    }
}

static int gf_trace(u64 a) {
    return __builtin_parityll(a & g_trmask);
}

static bool rabin_irreducible(int m, u64 poly) {
    // poly has bit m set, constant term 1.
    g_m = m;
    g_poly = poly;
    g_mask = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
    // Check x^{2^m} == x and x^{2^{m/p}} != x for prime p|m, on a few elements,
    // plus Fermat on random elements.
    auto frob_pow = [&](u64 a, int k) {
        u64 x = a;
        for (int i = 0; i < k; ++i) x = gf_sqr(x);
        return x;
    };
    // Distinct-degree / Rabin: gcd(x^{2^{m/p}} - x, poly) = 1 and x^{2^m} ≡ x.
    // Evaluate on the polynomial basis element 2 (i.e. field element x).
    u64 alpha = 2 & g_mask;
    if (frob_pow(alpha, m) != alpha) return false;
    int mm = m;
    for (int p = 2; p * p <= mm; ++p) {
        if (mm % p) continue;
        while (mm % p == 0) mm /= p;
        if (frob_pow(alpha, m / p) == alpha) return false;
    }
    if (mm > 1 && mm != m) {
        if (frob_pow(alpha, m / mm) == alpha) return false;
    } else if (mm == m && m > 1) {
        // m prime: only need x^{2^m}==x and x^2 != x, already partly done
        if (frob_pow(alpha, 1) == alpha && m > 1) {
            // alpha^2 == alpha would mean alpha in F2; alpha=2 is not in F2 for m>1
        }
    }
        // Extra: a few random Fermat checks
    u64 a = 3;
    for (int t = 0; t < 8; ++t) {
        a = (a * 0x9e3779b97f4a7c15ULL + 1) & g_mask;
        if (!a) a = 1;
        if (gf_pow(a, (g_mask)) != 1) return false;  // a^{2^m-1} == 1
        if (frob_pow(a, m) != a) return false;
    }
    // Multiplication vs slow reference
    for (int t = 1; t < 40; ++t) {
        u64 x = (u64)(t * 19 + 7) & g_mask;
        u64 y = (u64)(t * 23 + 11) & g_mask;
        if (gf_mul(x, y) != gf_mul_slow(x, y)) return false;
    }
    return true;
}

static u64 find_irreducible(int m) {
    // Search trinomials / pentanomials x^m + x^k + 1, then denser.
    for (int k = 1; k < m; ++k) {
        u64 poly = (1ULL << m) | (1ULL << k) | 1ULL;
        if (rabin_irreducible(m, poly)) return poly;
    }
    for (int a = 1; a < m; ++a)
        for (int b = 1; b < a; ++b)
            for (int c = 1; c < b; ++c) {
                u64 poly = (1ULL << m) | (1ULL << a) | (1ULL << b) | (1ULL << c) | 1ULL;
                if (rabin_irreducible(m, poly)) return poly;
            }
    std::fprintf(stderr, "no irreducible for m=%d\n", m);
    std::exit(1);
}

static u64 find_generator() {
    // Find g with g^{(2^m-1)/p} != 1 for prime p | 2^m-1. Factor small.
    u64 order = g_mask;  // 2^m-1
    std::vector<u64> primes;
    u64 t = order;
    for (u64 p = 2; p * p <= t; ++p) {
        if (t % p == 0) {
            primes.push_back(p);
            while (t % p == 0) t /= p;
        }
    }
    if (t > 1) primes.push_back(t);
    for (u64 g = 2; g < 1 + (1ULL << std::min(g_m, 16)); ++g) {
        bool ok = true;
        for (u64 p : primes) {
            if (gf_pow(g, order / p) == 1) {
                ok = false;
                break;
            }
        }
        if (ok) return g;
    }
    return 2;
}

static void set_field(int m) {
    g_m = m;
    g_mask = (1ULL << m) - 1;
    g_poly = find_irreducible(m);
    g_gen = find_generator();
    build_trace_mask();
}

static int wt_u64(u64 x) { return __builtin_popcountll(x); }

struct Term {
    u64 coeff;
    int exp;
};

static u64 eval_poly_field(u64 z, const std::vector<Term> &terms) {
    u64 s = 0;
    for (const auto &t : terms) {
        if (!t.coeff) continue;
        u64 p = (t.exp == 0) ? 1 : gf_pow(z, (u64)t.exp);
        s ^= gf_mul(t.coeff, p);
    }
    return s;
}

static int eval_tr_poly(u64 z, const std::vector<Term> &terms) {
    return gf_trace(eval_poly_field(z, terms));
}

// Relative norm N_{F_{2^m}/F_{2^r}}(z) = z^{(2^m-1)/(2^r-1)} for z!=0.
static u64 rel_norm(u64 z, int r) {
    if (!z) return 0;
    u64 num = g_mask;
    u64 den = (1ULL << r) - 1;
    return gf_pow(z, num / den);
}

struct ScanStats {
    u64 zeros = 0;       // |Z(q)| including origin
    u64 zeros_nz = 0;    // |Z(q) \ {0}|
    int q0 = 0;
    int ones = 0;
    std::array<u64, 64> zhist{};  // zeros by Hamming weight
};

static ScanStats scan_trace_poly(const std::vector<Term> &terms, int nbits, int nthreads) {
    ScanStats st;
    st.q0 = eval_tr_poly(0, terms);
    if (st.q0 == 0) {
        st.zeros = 1;
        st.zhist[0] = 1;
    } else {
        st.ones = 1;
    }
    const u64 order = g_mask;  // 2^m - 1
    std::vector<u64> step(terms.size());
    for (size_t i = 0; i < terms.size(); ++i)
        step[i] = gf_pow(g_gen, (u64)terms[i].exp % order);
    std::vector<ScanStats> local(nthreads);
#ifdef _OPENMP
#pragma omp parallel num_threads(nthreads)
#endif
    {
#ifdef _OPENMP
        int tid = omp_get_thread_num();
#else
        int tid = 0;
#endif
        ScanStats &L = local[tid];
        u64 start = (order * (u64)tid) / (u64)nthreads;
        u64 end = (order * (u64)(tid + 1)) / (u64)nthreads;
        u64 z = gf_pow(g_gen, start);
        std::vector<u64> pw(terms.size());
        for (size_t i = 0; i < terms.size(); ++i)
            pw[i] = gf_pow(z, (u64)terms[i].exp);
        for (u64 t = start; t < end; ++t) {
            u64 s = 0;
            for (size_t i = 0; i < terms.size(); ++i)
                s ^= gf_mul(terms[i].coeff, pw[i]);
            int v = gf_trace(s);
            if (v == 0) {
                L.zeros++;
                L.zeros_nz++;
                int w = wt_u64(z);
                if (w < 64) L.zhist[w]++;
            } else {
                L.ones++;
            }
            z = gf_mul(z, g_gen);
            for (size_t i = 0; i < terms.size(); ++i)
                pw[i] = gf_mul(pw[i], step[i]);
        }
    }
    for (int t = 0; t < nthreads; ++t) {
        st.zeros += local[t].zeros;
        st.zeros_nz += local[t].zeros_nz;
        st.ones += local[t].ones;
        for (int w = 0; w < 64; ++w) st.zhist[w] += local[t].zhist[w];
    }
    (void)nbits;
    return st;
}

static int cyclo_min_weight(int e, int m) {
    u64 mod = (1ULL << m) - 1;
    u64 x = (u64)e % mod;
    int best = 64;
    for (int i = 0; i < m; ++i) {
        best = std::min(best, wt_u64(x));
        x = (x << 1) % mod;
        if (!x) break;
    }
    return best;
}

static bool cyclo_leader(int e, int m) {
    u64 mod = (1ULL << m) - 1;
    u64 x = (u64)e % mod;
    u64 y = x;
    for (int i = 0; i < m; ++i) {
        if (y < x) return false;
        y = (y << 1) % mod;
    }
    return true;
}

// Boolean degree via Möbius, n <= 28. Truth table packed bits.
static int boolean_degree_trace(const std::vector<Term> &terms, int n) {
    const u64 N = 1ULL << n;
    std::vector<uint8_t> a(N);
    a[0] = (uint8_t)eval_tr_poly(0, terms);
    {
        u64 z = 1;
        std::vector<u64> pw(terms.size(), 1);
        std::vector<u64> step(terms.size());
        for (size_t i = 0; i < terms.size(); ++i)
            step[i] = gf_pow(g_gen, (u64)terms[i].exp);
        for (u64 t = 0; t < g_mask; ++t) {
            u64 s = 0;
            for (size_t i = 0; i < terms.size(); ++i)
                s ^= gf_mul(terms[i].coeff, pw[i]);
            a[z] = (uint8_t)gf_trace(s);
            z = gf_mul(z, g_gen);
            for (size_t i = 0; i < terms.size(); ++i)
                pw[i] = gf_mul(pw[i], step[i]);
        }
    }
    for (int b = 1; b < (int)N; b <<= 1) {
        for (u64 x = 0; x < N; ++x)
            if (x & (u64)b) a[x] ^= a[x ^ (u64)b];
    }
    int deg = 0;
    for (u64 s = 0; s < N; ++s)
        if (a[s]) deg = std::max(deg, wt_u64(s));
    return deg;
}

// F3 binomials
static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}
static int binom3(int n, int k) {
    if (k < 0 || k > n) return 0;
    // Lucas
    int r = 1;
    while (k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = 1;
        if (ki == 1) c = ni;
        if (ki == 2) c = (ni == 2) ? 1 : 0;
        r = mod3(r * c);
        n /= 3;
        k /= 3;
    }
    return r;
}

static int eval_sym_F(int w, const int *coef, int d) {
    int s = 0;
    for (int k = 1; k <= d; ++k) s = mod3(s + coef[k] * binom3(w, k));
    return s;
}

// Does some symmetric F of degree <= d cover the zero-weight histogram?
// Returns 1 if found, writes coefficients.
static int find_symmetric_F(const ScanStats &st, int n, int d, int *out_coef) {
    int ncoef = 1;
    for (int i = 0; i < d; ++i) ncoef *= 3;
    for (int code = 0; code < ncoef; ++code) {
        int coef[8] = {0};
        int t = code;
        for (int k = 1; k <= d; ++k) {
            coef[k] = t % 3;
            t /= 3;
        }
        bool ok = true;
        for (int w = 1; w <= n; ++w) {
            if (st.zhist[w] && eval_sym_F(w, coef, d) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) {
            for (int k = 0; k <= d; ++k) out_coef[k] = coef[k];
            return 1;
        }
    }
    return 0;
}

static void print_hist(const ScanStats &st, int n) {
    std::printf("  zhist:");
    for (int w = 0; w <= n; ++w)
        if (st.zhist[w]) std::printf(" %d:%llu", w, (unsigned long long)st.zhist[w]);
    std::printf("\n");
}

static std::string terms_str(const std::vector<Term> &terms) {
    std::string s;
    char buf[128];
    for (size_t i = 0; i < terms.size(); ++i) {
        std::snprintf(buf, sizeof(buf), "%s%llx*z^%d", i ? "+" : "",
                      (unsigned long long)terms[i].coeff, terms[i].exp);
        s += buf;
    }
    return s;
}

static int self_test() {
    int fails = 0;
    for (int m : {5, 8, 13, 16}) {
        set_field(m);
        for (int i = 0; i < 200; ++i) {
            u64 a = (u64)(i * 17 + 3) & g_mask;
            u64 b = (u64)(i * 29 + 5) & g_mask;
            if (gf_mul(a, b) != gf_mul_slow(a, b)) {
                std::fprintf(stderr, "mul mismatch m=%d a=%llx b=%llx fast=%llx slow=%llx\n",
                             m, (unsigned long long)a, (unsigned long long)b,
                             (unsigned long long)gf_mul(a, b),
                             (unsigned long long)gf_mul_slow(a, b));
                ++fails;
                break;
            }
        }
        // Tr(z^7) at m=8 should match known balanced cubic if 7 permutes.
        if (m == 8) {
            std::vector<Term> t = {{1, 7}};
            auto st = scan_trace_poly(t, 8, 1);
            int deg = boolean_degree_trace(t, 8);
            std::printf("SELF m=8 Tr(z^7) zeros=%llu deg=%d poly=%llx gen=%llx\n",
                        (unsigned long long)st.zeros, deg,
                        (unsigned long long)g_poly, (unsigned long long)g_gen);
            if (deg != 3) ++fails;
        }
    }
    // Symmetric N=27 control histogram for e1+e2+e3: zeros when wt % 4 == 0.
    {
        ScanStats st;
        int n = 27;
        for (u32 x = 0; x < (1u << n); ++x) {
            int w = __builtin_popcount(x);
            int q = (w % 4 == 0) ? 0 : 1;
            // e1+e2+e3 over F2 is 0 iff wt ≡ 0 mod 4? 
            // C(w,1)+C(w,2)+C(w,3) mod 2.
            int qq = ((binom3(w,1) ? 0 : 0), 0);
            (void)qq;
            int e = 0;
            // compute over F2
            auto bin2 = [](int n, int k) {
                // Lucas mod 2: k subset of n bits
                return ((n & k) == k) ? 1 : 0;
            };
            e = bin2(w, 1) ^ bin2(w, 2) ^ bin2(w, 3);
            q = e;  // 0 means zero of q? wait e1+e2+e3 value
            if (q == 0) {
                st.zeros++;
                if (x) st.zeros_nz++;
                st.zhist[w]++;
            }
        }
        int coef[8] = {0};
        int found = find_symmetric_F(st, 27, 3, coef);
        std::printf("SELF e123 N=27 zeros=%llu found_symF=%d coef=%d,%d,%d\n",
                    (unsigned long long)st.zeros, found, coef[1], coef[2], coef[3]);
        if (!found) ++fails;
        // N=28 should fail
        ScanStats st28;
        for (u32 x = 0; x < (1u << 28); ++x) {
            int w = __builtin_popcount(x);
            auto bin2 = [](int n, int k) { return ((n & k) == k) ? 1 : 0; };
            int q = bin2(w, 1) ^ bin2(w, 2) ^ bin2(w, 3);
            if (q == 0) {
                st28.zeros++;
                if (x) st28.zeros_nz++;
                st28.zhist[w]++;
            }
        }
        int found28 = find_symmetric_F(st28, 28, 3, coef);
        std::printf("SELF e123 N=28 zeros=%llu found_symF=%d (expect 0)\n",
                    (unsigned long long)st28.zeros, found28);
        if (found28) ++fails;
    }
    std::printf("SELF fails=%d\n", fails);
    return fails;
}

struct Cand {
    std::string name;
    std::vector<Term> terms;
    int n;
    int dmax;
};

static void add_monomial_family(std::vector<Cand> &out, int n, int dmax,
                                const std::vector<int> &exps,
                                const std::vector<u64> &coeffs) {
    for (int e : exps) {
        for (u64 a : coeffs) {
            Cand c;
            c.n = n;
            c.dmax = dmax;
            c.terms = {{a, e}};
            char buf[128];
            std::snprintf(buf, sizeof(buf), "Tr(%llx*z^%d)", (unsigned long long)a, e);
            c.name = buf;
            out.push_back(c);
        }
    }
}

int main(int argc, char **argv) {
    std::string mode = (argc > 1) ? argv[1] : "self";
    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    if (mode == "self") return self_test() ? 1 : 0;

    if (mode == "scan") {
        int n = std::atoi(argv[2]);
        int dmax = std::atoi(argv[3]);
        int do_deg = (n <= 28);
        set_field(n);
        std::printf("FIELD m=%d poly=0x%llx gen=0x%llx threads=%d\n", n,
                    (unsigned long long)g_poly, (unsigned long long)g_gen, nthreads);
        std::fflush(stdout);

        std::vector<int> exps;
        // Cyclotomic leaders whose coset has algebraic degree <= dmax.
        u64 elim = std::min<u64>(g_mask, 1ULL << std::min(n, 16));
        for (int e = 1; e < (int)elim; ++e) {
            if (!cyclo_leader(e, n)) continue;
            int mw = cyclo_min_weight(e, n);
            if (mw >= 1 && mw <= dmax) exps.push_back(e);
        }
        for (int k = 1; k < n; ++k) {
            long long kas = (1LL << (2 * k)) - (1LL << k) + 1;
            long long wel = (1LL << k) + 3;
            long long gold = (1LL << k) + 1;
            auto push_e = [&](long long e) {
                if (e <= 0) return;
                int ee = (int)((u64)e % g_mask);
                if (ee && cyclo_min_weight(ee, n) <= dmax) exps.push_back(ee);
            };
            push_e(kas);
            push_e(wel);
            push_e(gold);
        }
        std::sort(exps.begin(), exps.end());
        exps.erase(std::unique(exps.begin(), exps.end()), exps.end());

        std::vector<u64> coeffs = {1};
        u64 pwr = 1;
        for (int i = 0; i < 8; ++i) {
            pwr = gf_mul(pwr, g_gen);
            coeffs.push_back(pwr);
        }
        std::sort(coeffs.begin(), coeffs.end());
        coeffs.erase(std::unique(coeffs.begin(), coeffs.end()), coeffs.end());

        std::vector<Cand> cands;
        // Monomials: all leaders with coeff 1; extra coeffs only for non-permuting exponents.
        for (int e : exps) {
            Cand c;
            c.n = n;
            c.dmax = dmax;
            c.terms = {{1, e}};
            c.name = "Tr(z^" + std::to_string(e) + ")";
            cands.push_back(c);
            u64 gcd_e = std::gcd((u64)e, g_mask);
            if (gcd_e > 1) {
                for (u64 a : coeffs) {
                    if (a == 1) continue;
                    Cand c2;
                    c2.n = n;
                    c2.dmax = dmax;
                    c2.terms = {{a, e}};
                    char buf[128];
                    std::snprintf(buf, sizeof(buf), "Tr(%llx*z^%d)",
                                  (unsigned long long)a, e);
                    c2.name = buf;
                    cands.push_back(c2);
                }
            }
        }

        std::vector<int> cubelike;
        for (int e : exps)
            if (cyclo_min_weight(e, n) == dmax) cubelike.push_back(e);
        int added = 0;
        for (size_t i = 0; i < cubelike.size() && added < 60; ++i) {
            for (size_t j = i; j < cubelike.size() && added < 60; ++j) {
                Cand c;
                c.n = n;
                c.dmax = dmax;
                c.terms = {{1, cubelike[i]}, {1, cubelike[j]}};
                c.name = "Tr(z^" + std::to_string(cubelike[i]) + "+z^" +
                         std::to_string(cubelike[j]) + ")";
                cands.push_back(c);
                ++added;
            }
        }
        for (int e : cubelike) {
            if (added > 90) break;
            Cand c;
            c.n = n;
            c.dmax = dmax;
            c.terms = {{1, e}, {1, 3}, {1, 1}};
            c.name = "Tr(z^" + std::to_string(e) + "+z^3+z)";
            cands.push_back(c);
            c.terms = {{1, e}, {1, 5}};
            c.name = "Tr(z^" + std::to_string(e) + "+z^5)";
            cands.push_back(c);
            added += 2;
        }

        std::printf("CANDS %zu leaders=%zu\n", cands.size(), exps.size());
        std::fflush(stdout);
        int n_deg_ok = 0, n_sym = 0, n_biased = 0;
        u64 best_sparse = ~0ULL;
        std::string best_name;
        for (size_t i = 0; i < cands.size(); ++i) {
            auto &c = cands[i];
            auto t0 = std::chrono::steady_clock::now();
            auto st = scan_trace_poly(c.terms, n, nthreads);
            int deg = -1;
            u64 balanced = 1ULL << (n - 1);
            bool maybe = (st.q0 == 0) && (st.zeros != balanced);
            if (c.terms.size() == 1)
                deg = cyclo_min_weight(c.terms[0].exp, n);
            else if (do_deg && maybe)
                deg = boolean_degree_trace(c.terms, n);
            int coef[8] = {0};
            int sym = 0;
            if (st.q0 == 0 && (deg < 0 || (deg <= dmax && deg >= 1))) {
                if (deg < 0 || deg <= dmax) {
                    if (do_deg) {
                        if (deg <= dmax && deg >= 1) {
                            ++n_deg_ok;
                            sym = find_symmetric_F(st, n, dmax, coef);
                        }
                    } else {
                        sym = find_symmetric_F(st, n, dmax, coef);
                    }
                }
            }
            long long bias = (long long)st.zeros - (long long)balanced;
            if (st.zeros != balanced) ++n_biased;
            if (st.q0 == 0 && st.zeros_nz < best_sparse && (deg < 0 || deg <= dmax)) {
                best_sparse = st.zeros_nz;
                best_name = c.name;
            }
            bool interesting = (st.zeros != balanced) || sym || (deg >= 0 && deg <= dmax && st.zeros_nz < balanced);
            if (interesting || i < 8 || c.name.find("z^7") != std::string::npos) {
                std::printf("ROW %s deg=%d q0=%d zeros=%llu zeros_nz=%llu bias=%lld ones=%d symF=%d",
                            c.name.c_str(), deg, st.q0,
                            (unsigned long long)st.zeros,
                            (unsigned long long)st.zeros_nz, bias, st.ones, sym);
                if (sym) std::printf(" Fcoef=%d,%d,%d,%d", coef[1], coef[2], coef[3], coef[4]);
                auto t1 = std::chrono::steady_clock::now();
                double sec = std::chrono::duration<double>(t1 - t0).count();
                std::printf(" t=%.3f\n", sec);
                if (sym) {
                    print_hist(st, n);
                    ++n_sym;
                }
                std::fflush(stdout);
            }
            if ((i + 1) % 20 == 0) {
                std::fprintf(stderr, "progress %zu/%zu deg_ok=%d biased=%d sym=%d\n",
                             i + 1, cands.size(), n_deg_ok, n_biased, n_sym);
            }
        }
        std::printf("SUMMARY n=%d dmax=%d cands=%zu deg_ok=%d biased=%d sym_hits=%d best_sparse_nz=%llu best=%s\n",
                    n, dmax, cands.size(), n_deg_ok, n_biased, n_sym,
                    (unsigned long long)best_sparse, best_name.c_str());
        return 0;
    }

    if (mode == "norm") {
        int n = std::atoi(argv[2]);
        int dmax = std::atoi(argv[3]);
        set_field(n);
        std::printf("FIELD m=%d poly=0x%llx\n", n, (unsigned long long)g_poly);
        int nthreads_local = nthreads;
        for (int r = 1; r <= n / 2; ++r) {
            if (n % r) continue;
            // q(z) = Tr_{F2}( N_{F_{2^n}/F_{2^r}}(z) )
            // also Tr(c * N(z)) for a few c in the subfield, approximated by c=1,g,...
            u64 cs[3] = {1ULL, g_gen, gf_mul(g_gen, g_gen)};
            for (u64 c : cs) {
                ScanStats st;
                const u64 NN = 1ULL << n;
                std::vector<ScanStats> local(nthreads_local);
#ifdef _OPENMP
#pragma omp parallel num_threads(nthreads_local)
#endif
                {
#ifdef _OPENMP
                    int tid = omp_get_thread_num();
#else
                    int tid = 0;
#endif
                    ScanStats &L = local[tid];
                    u64 start = (NN * (u64)tid) / (u64)nthreads_local;
                    u64 end = (NN * (u64)(tid + 1)) / (u64)nthreads_local;
                    for (u64 x = start; x < end; ++x) {
                        u64 nz = rel_norm(x, r);
                        int v = gf_trace(gf_mul(c, nz));
                        if (v == 0) {
                            L.zeros++;
                            if (x) L.zeros_nz++;
                            L.zhist[wt_u64(x)]++;
                        } else L.ones++;
                    }
                }
                for (int t = 0; t < nthreads_local; ++t) {
                    st.zeros += local[t].zeros;
                    st.zeros_nz += local[t].zeros_nz;
                    st.ones += local[t].ones;
                    for (int w = 0; w < 64; ++w) st.zhist[w] += local[t].zhist[w];
                }
                st.q0 = 0;  // N(0)=0, Tr(0)=0
                int deg = -1;
                if (n <= 16) {
                    // small degree check
                    std::vector<uint8_t> a(NN);
                    for (u64 x = 0; x < NN; ++x) {
                        u64 nz = rel_norm(x, r);
                        a[x] = (uint8_t)gf_trace(gf_mul(c, nz));
                    }
                    for (int b = 1; b < (int)NN; b <<= 1)
                        for (u64 x = 0; x < NN; ++x)
                            if (x & (u64)b) a[x] ^= a[x ^ (u64)b];
                    deg = 0;
                    for (u64 s = 0; s < NN; ++s)
                        if (a[s]) deg = std::max(deg, wt_u64(s));
                }
                int coef[8] = {0};
                int sym = find_symmetric_F(st, n, dmax, coef);
                std::printf("NORM n=%d r=%d c=%llx deg=%d zeros=%llu zeros_nz=%llu ones=%d symF=%d\n",
                            n, r, (unsigned long long)c, deg,
                            (unsigned long long)st.zeros,
                            (unsigned long long)st.zeros_nz, st.ones, sym);
                if (sym) print_hist(st, n);
            }
        }
        return 0;
    }

    std::fprintf(stderr, "usage: %s self|scan n d|norm n d\n", argv[0]);
    return 1;
}
