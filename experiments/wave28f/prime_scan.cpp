// Prime-length finite-field traces for mod-6 weak-OR.
// Compile: g++ -O3 -march=native -std=c++17 -fopenmp -mpclmul -o /tmp/wave28f_prime prime_scan.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <vector>
#include <wmmintrin.h>
#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using u128 = unsigned __int128;

static int M = 0;
static u64 POLY = 0, MASK = 0, GEN = 2, TRMASK = 0;

static inline void clmul128(u64 a, u64 b, u64 &lo, u64 &hi) {
    __m128i r = _mm_clmulepi64_si128(_mm_set_epi64x(0, (long long)a),
                                    _mm_set_epi64x(0, (long long)b), 0);
    alignas(16) u64 tmp[2];
    _mm_store_si128((__m128i *)tmp, r);
    lo = tmp[0];
    hi = tmp[1];
}

static u64 mul_slow(u64 a, u64 b) {
    u64 r = 0;
    while (b) {
        if (b & 1) r ^= a;
        b >>= 1;
        a <<= 1;
        if (a & (1ULL << M)) a ^= POLY;
    }
    return r & MASK;
}

static inline __attribute__((always_inline)) u64 gf_mul(u64 a, u64 b) {
    u64 lo, hi;
    clmul128(a, b, lo, hi);
    u128 p = ((u128)hi << 64) | lo;
    while ((p >> M) != 0) {
        int k = 0;
        if (hi) k = 127 - __builtin_clzll(hi);
        else k = 63 - __builtin_clzll(lo);
        p ^= (u128)POLY << (k - M);
        lo = (u64)p;
        hi = (u64)(p >> 64);
    }
    return (u64)p & MASK;
}

static inline u64 gf_sqr(u64 a) { return gf_mul(a, a); }

static u64 gf_pow(u64 a, u64 e) {
    u64 r = 1;
    while (e) {
        if (e & 1) r = gf_mul(r, a);
        a = gf_sqr(a);
        e >>= 1;
    }
    return r;
}

static int wt(u64 x) { return __builtin_popcountll(x); }
static inline int gf_tr(u64 a) { return __builtin_parityll(a & TRMASK); }

static bool irreducible(int m, u64 poly) {
    M = m;
    MASK = (1ULL << m) - 1;
    POLY = poly;
    auto frob = [&](u64 a, int k) {
        u64 x = a;
        for (int i = 0; i < k; ++i) x = gf_sqr(x);
        return x;
    };
    u64 alpha = 2;
    if (frob(alpha, m) != alpha) return false;
    // m prime: x^{2^m}=x and x^2 != x
    if (frob(alpha, 1) == alpha) return false;
    for (int t = 1; t < 12; ++t) {
        u64 a = (u64)(t * 37 + 5) & MASK;
        if (!a) a = 1;
        if (gf_pow(a, MASK) != 1) return false;
        if (mul_slow(a, 3) != gf_mul(a, 3) && m < 32) return false;
        if (gf_mul(a, t + 1) != mul_slow(a, (t + 1) & MASK)) return false;
    }
    return true;
}

static void set_field(int m) {
    M = m;
    MASK = (1ULL << m) - 1;
    POLY = 0;
    for (int k = 1; k < m; ++k) {
        u64 poly = (1ULL << m) | (1ULL << k) | 1ULL;
        if (irreducible(m, poly)) {
            POLY = poly;
            break;
        }
    }
    if (!POLY) {
        for (int a = 1; a < m && !POLY; ++a)
            for (int b = 1; b < a && !POLY; ++b)
                for (int c = 1; c < b && !POLY; ++c) {
                    u64 poly = (1ULL << m) | (1ULL << a) | (1ULL << b) | (1ULL << c) | 1ULL;
                    if (irreducible(m, poly)) POLY = poly;
                }
    }
    if (!POLY) {
        std::fprintf(stderr, "no irreducible m=%d\n", m);
        std::exit(1);
    }
    // generator
    u64 order = MASK;
    std::vector<u64> primes;
    u64 t = order;
    for (u64 p = 2; p * p <= t; ++p) {
        if (t % p == 0) {
            primes.push_back(p);
            while (t % p == 0) t /= p;
        }
    }
    if (t > 1) primes.push_back(t);
    GEN = 2;
    for (u64 g = 2; g < 10000; ++g) {
        bool ok = true;
        for (u64 p : primes)
            if (gf_pow(g, order / p) == 1) {
                ok = false;
                break;
            }
        if (ok) {
            GEN = g;
            break;
        }
    }
    TRMASK = 0;
    for (int i = 0; i < m; ++i) {
        u64 x = 1ULL << i, s = 0;
        for (int k = 0; k < m; ++k) {
            s ^= x;
            x = gf_sqr(x);
        }
        if (s & 1) TRMASK |= 1ULL << i;
    }
}

static int cyclo_min_wt(u64 e) {
    u64 mod = MASK, x = e % mod, best = 64;
    for (int i = 0; i < M; ++i) {
        best = std::min<u64>(best, wt(x));
        x = (x << 1) % mod;
    }
    return (int)best;
}

static bool cyclo_leader(u64 e) {
    u64 mod = MASK, x = e % mod, y = x;
    for (int i = 0; i < M; ++i) {
        if (y < x) return false;
        y = (y << 1) % mod;
    }
    return true;
}

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}
static int binom3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    while (k) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = (ki == 0) ? 1 : (ki == 1 ? ni : (ni == 2));
        r = mod3(r * c);
        n /= 3;
        k /= 3;
    }
    return r;
}

struct Hist {
    u64 zeros = 0, zeros_nz = 0, ones = 0;
    u64 zhist[68]{};
    int q0 = 0;
};

static Hist scan_mono(u64 coeff, u64 expn, int nthreads) {
    Hist H;
    H.q0 = 0;
    H.zeros = 1;
    H.zhist[0] = 1;
    u64 order = MASK;
    u64 step = gf_pow(GEN, expn % order);
    int T = nthreads;
    std::vector<Hist> loc(T);
#ifdef _OPENMP
#pragma omp parallel num_threads(T)
#endif
    {
#ifdef _OPENMP
        int tid = omp_get_thread_num();
#else
        int tid = 0;
#endif
        Hist &L = loc[tid];
        u64 start = order * (u64)tid / (u64)T;
        u64 end = order * (u64)(tid + 1) / (u64)T;
        u64 z = gf_pow(GEN, start);
        u64 p = gf_pow(z, expn);
        for (u64 i = start; i < end; ++i) {
            int v = gf_tr(gf_mul(coeff, p));
            if (!v) {
                L.zeros++;
                L.zeros_nz++;
                L.zhist[wt(z)]++;
            } else
                L.ones++;
            z = gf_mul(z, GEN);
            p = gf_mul(p, step);
        }
    }
    for (int t = 0; t < T; ++t) {
        H.zeros += loc[t].zeros;
        H.zeros_nz += loc[t].zeros_nz;
        H.ones += loc[t].ones;
        for (int w = 0; w <= M; ++w) H.zhist[w] += loc[t].zhist[w];
    }
    return H;
}

static Hist scan_sum(const std::vector<u64> &coeff, const std::vector<u64> &expn, int nthreads) {
    Hist H;
    H.q0 = 0;
    H.zeros = 1;
    H.zhist[0] = 1;
    u64 order = MASK;
    int R = (int)expn.size();
    std::vector<u64> step(R);
    for (int i = 0; i < R; ++i) step[i] = gf_pow(GEN, expn[i] % order);
    int T = nthreads;
    std::vector<Hist> loc(T);
#ifdef _OPENMP
#pragma omp parallel num_threads(T)
#endif
    {
#ifdef _OPENMP
        int tid = omp_get_thread_num();
#else
        int tid = 0;
#endif
        Hist &L = loc[tid];
        u64 start = order * (u64)tid / (u64)T;
        u64 end = order * (u64)(tid + 1) / (u64)T;
        u64 z = gf_pow(GEN, start);
        std::vector<u64> p(R);
        for (int i = 0; i < R; ++i) p[i] = gf_pow(z, expn[i]);
        for (u64 k = start; k < end; ++k) {
            u64 s = 0;
            for (int i = 0; i < R; ++i) s ^= gf_mul(coeff[i], p[i]);
            int v = gf_tr(s);
            if (!v) {
                L.zeros++;
                L.zeros_nz++;
                L.zhist[wt(z)]++;
            } else
                L.ones++;
            z = gf_mul(z, GEN);
            for (int i = 0; i < R; ++i) p[i] = gf_mul(p[i], step[i]);
        }
    }
    for (int t = 0; t < T; ++t) {
        H.zeros += loc[t].zeros;
        H.zeros_nz += loc[t].zeros_nz;
        H.ones += loc[t].ones;
        for (int w = 0; w <= M; ++w) H.zhist[w] += loc[t].zhist[w];
    }
    return H;
}

static int find_symF(const Hist &H, int d, int *coef) {
    int ncoef = 1;
    for (int i = 0; i < d; ++i) ncoef *= 3;
    for (int code = 0; code < ncoef; ++code) {
        int c[8]{};
        int t = code;
        for (int k = 1; k <= d; ++k) {
            c[k] = t % 3;
            t /= 3;
        }
        bool ok = true;
        for (int w = 1; w <= M; ++w)
            if (H.zhist[w]) {
                int s = 0;
                for (int k = 1; k <= d; ++k) s = mod3(s + c[k] * binom3(w, k));
                if (!s) {
                    ok = false;
                    break;
                }
            }
        if (ok) {
            for (int k = 0; k <= d; ++k) coef[k] = c[k];
            return 1;
        }
    }
    return 0;
}

static void report(const char *name, int deg, const Hist &H, int d) {
    int coef[8]{};
    int sym = find_symF(H, d, coef);
    u64 bal = 1ULL << (M - 1);
    std::printf("ROW %s deg=%d zeros=%llu zeros_nz=%llu bias=%lld ones=%llu symF=%d",
                name, deg, (unsigned long long)H.zeros, (unsigned long long)H.zeros_nz,
                (long long)H.zeros - (long long)bal, (unsigned long long)H.ones, sym);
    if (sym) std::printf(" F=%d,%d,%d,%d,%d,%d", coef[1], coef[2], coef[3], coef[4], coef[5], coef[6]);
    std::printf("\n  zhist");
    for (int w = 0; w <= M; ++w)
        if (H.zhist[w]) std::printf(" %d:%llu", w, (unsigned long long)H.zhist[w]);
    std::printf("\n");
    std::fflush(stdout);
}

int main(int argc, char **argv) {
    std::string mode = argc > 1 ? argv[1] : "info";
    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif

    if (mode == "info") {
        for (int m : {37, 59, 67}) {
            set_field(m);
            std::printf("FIELD m=%d poly=0x%llx gen=%llu trmask=0x%llx\n", m,
                        (unsigned long long)POLY, (unsigned long long)GEN,
                        (unsigned long long)TRMASK);
            // non-permutation exponents with low cyclotomic weight
            u64 order = MASK;
            std::vector<u64> fac;
            u64 t = order;
            for (u64 p = 2; p * p <= t; ++p) {
                if (t % p == 0) {
                    fac.push_back(p);
                    while (t % p == 0) t /= p;
                }
            }
            if (t > 1) fac.push_back(t);
            std::printf("  factors");
            for (u64 p : fac) std::printf(" %llu", (unsigned long long)p);
            std::printf("\n");
            int shown = 0;
            for (u64 p : fac) {
                // scan multiples of p for low min-weight
                for (u64 k = 1; k <= 4000 && shown < 30; ++k) {
                    u64 e = (p * k) % order;
                    if (!e) continue;
                    int mw = cyclo_min_wt(e);
                    if (mw <= (m == 37 ? 4 : m == 59 ? 5 : 6) && cyclo_leader(e)) {
                        std::printf("  LOWDEG multiple e=%llu minwt=%d gcd=%llu\n",
                                    (unsigned long long)e, mw,
                                    (unsigned long long)std::gcd(e, order));
                        ++shown;
                    }
                }
            }
            // degree of Tr(z^15) etc
            u64 showe[] = {7, 11, 13, 15, 23, 27, 29, 31, 39, 43, 47, 51, 53, 55, 57, 59, 61, 63};
            for (u64 e : showe) {
                if (e >= order) continue;
                std::printf("  Tr(z^%llu) minwt=%d gcd=%llu leader=%d\n",
                            (unsigned long long)e, cyclo_min_wt(e),
                            (unsigned long long)std::gcd(e, order), (int)cyclo_leader(e));
            }
        }
        return 0;
    }

    if (mode == "scan37") {
        int d = 4;
        set_field(37);
        std::printf("FIELD m=37 poly=0x%llx gen=%llu threads=%d\n",
                    (unsigned long long)POLY, (unsigned long long)GEN, nthreads);
        std::fflush(stdout);
        // Core target and nearby degree-4 monomials / Gold-Kasami-Welch with minwt<=4
        std::vector<u64> exps;
        for (u64 e = 1; e < (1ULL << 16); ++e) {
            if (!cyclo_leader(e)) continue;
            int mw = cyclo_min_wt(e);
            if (mw >= 1 && mw <= 4) exps.push_back(e);
        }
        std::printf("LEADERS %zu\n", exps.size());
        std::fflush(stdout);
        // Always scan Tr(z^15) first
        {
            auto t0 = std::chrono::steady_clock::now();
            Hist H = scan_mono(1, 15, nthreads);
            auto t1 = std::chrono::steady_clock::now();
            report("Tr(z^15)", cyclo_min_wt(15), H, d);
            std::printf("  time %.3f\n", std::chrono::duration<double>(t1 - t0).count());
        }
        int scanned = 0;
        u64 best = ~0ULL;
        std::string bestn;
        for (u64 e : exps) {
            if (e == 15) continue;
            if (cyclo_min_wt(e) < 4) continue;  // lower degree, still record later if needed
            auto t0 = std::chrono::steady_clock::now();
            Hist H = scan_mono(1, e, nthreads);
            auto t1 = std::chrono::steady_clock::now();
            char name[64];
            std::snprintf(name, sizeof(name), "Tr(z^%llu)", (unsigned long long)e);
            report(name, 4, H, d);
            std::printf("  time %.3f\n", std::chrono::duration<double>(t1 - t0).count());
            if (H.zeros_nz < best) {
                best = H.zeros_nz;
                bestn = name;
            }
            if (++scanned >= 8) break;  // time cap: a few full monomials
        }
        // Biased sums of two degree-4 terms, including Tr(z^15 + z^e)
        std::vector<u64> d4;
        for (u64 e : exps)
            if (cyclo_min_wt(e) == 4) d4.push_back(e);
        int sums = 0;
        for (u64 e : d4) {
            if (e == 15) continue;
            auto t0 = std::chrono::steady_clock::now();
            Hist H = scan_sum({1, 1}, {15, e}, nthreads);
            auto t1 = std::chrono::steady_clock::now();
            char name[80];
            std::snprintf(name, sizeof(name), "Tr(z^15+z^%llu)", (unsigned long long)e);
            report(name, -1, H, d);
            std::printf("  time %.3f\n", std::chrono::duration<double>(t1 - t0).count());
            if (H.zeros_nz < best) {
                best = H.zeros_nz;
                bestn = name;
            }
            if (++sums >= 6) break;
        }
        // Extra biased forms: Tr(z^15+z^7), Tr(z^15+z), Tr(a z^15) already balanced if perm
        for (auto terms : {std::pair<u64, u64>{15, 7}, {15, 11}, {15, 1}, {15, 3}}) {
            Hist H = scan_sum({1, 1}, {terms.first, terms.second}, nthreads);
            char name[80];
            std::snprintf(name, sizeof(name), "Tr(z^%llu+z^%llu)",
                          (unsigned long long)terms.first, (unsigned long long)terms.second);
            report(name, -1, H, d);
        }
        std::printf("SUMMARY best_nz=%llu best=%s\n", (unsigned long long)best, bestn.c_str());
        return 0;
    }

    if (mode == "sample") {
        // Monte Carlo zero-rate for N=59/67, cannot enumerate the cube.
        int m = std::atoi(argv[2]);
        u64 expn = std::strtoull(argv[3], nullptr, 10);
        u64 samples = std::strtoull(argv[4], nullptr, 10);
        set_field(m);
        std::printf("FIELD m=%d poly=0x%llx gen=%llu exp=%llu minwt=%d gcd=%llu\n", m,
                    (unsigned long long)POLY, (unsigned long long)GEN,
                    (unsigned long long)expn, cyclo_min_wt(expn),
                    (unsigned long long)std::gcd(expn, MASK));
        u64 zeros = 0;
        u64 z = 1, p = gf_pow(z, expn), step = gf_pow(GEN, expn);
        // deterministic walk on a prefix of the multiplicative cycle, plus origin
        zeros = 1;
        u64 take = std::min(samples, MASK);
        for (u64 i = 0; i < take; ++i) {
            if (!gf_tr(p)) zeros++;
            z = gf_mul(z, GEN);
            p = gf_mul(p, step);
        }
        std::printf("SAMPLE n=%llu zeros_incl_origin=%llu rate=%.6f balanced_rate=0.5\n",
                    (unsigned long long)take, (unsigned long long)zeros,
                    (double)zeros / (double)(take + 1));
        return 0;
    }

    std::fprintf(stderr, "usage: info | scan37 | sample m exp samples\n");
    return 1;
}
