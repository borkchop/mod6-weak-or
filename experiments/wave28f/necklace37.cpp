// Frobenius-necklace scan of prime-length trace forms.
// Normal basis: Tr(z^e) and Hamming weight are cyclic-shift invariant.
// Compile: g++ -O3 -march=native -std=c++17 -fopenmp -mpclmul -o /tmp/wave28f_neck necklace37.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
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
static u64 POLY = 0, MASK = 0, TRMASK = 0;
static u64 BASIS[67];
static u64 NTAB[16][16];

static void build_ntab() {
    for (int blk = 0; blk < 16; ++blk)
        for (int v = 0; v < 16; ++v) {
            u64 z = 0;
            for (int b = 0; b < 4; ++b)
                if ((v >> b) & 1) {
                    int i = blk * 4 + b;
                    if (i < M) z ^= BASIS[i];
                }
            NTAB[blk][v] = z;
        }
}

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
static inline u64 gf_mul_generic(u64 a, u64 b) {
    u64 lo, hi;
    clmul128(a, b, lo, hi);
    u128 p = ((u128)hi << 64) | lo;
    while ((p >> M) != 0) {
        int k = hi ? (127 - __builtin_clzll(hi)) : (63 - __builtin_clzll(lo));
        p ^= (u128)POLY << (k - M);
        lo = (u64)p;
        hi = (u64)(p >> 64);
    }
    return (u64)p & MASK;
}

// Fast reduction for the certified modulus x^37 + x^6 + x^4 + x + 1.
static inline u64 gf_mul_m37(u64 a, u64 b) {
    u64 lo, hi;
    clmul128(a, b, lo, hi);
    u64 t = (hi << (64 - 37)) | (lo >> 37);  // bits 37..73, 37 bits
    u64 res = (lo & MASK) ^ t ^ (t << 1) ^ (t << 4) ^ (t << 6);
    u64 t2 = res >> 37;
    res = (res & MASK) ^ t2 ^ (t2 << 1) ^ (t2 << 4) ^ (t2 << 6);
    t2 = res >> 37;
    res = (res & MASK) ^ t2 ^ (t2 << 1) ^ (t2 << 4) ^ (t2 << 6);
    return res & MASK;
}

static inline u64 gf_mul(u64 a, u64 b) {
    if (M == 37) return gf_mul_m37(a, b);
    return gf_mul_generic(a, b);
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
static inline int gf_tr_slow(u64 a) {
    u64 t = 0, x = a;
    for (int i = 0; i < M; ++i) {
        t ^= x;
        x = gf_sqr(x);
    }
    return (int)(t & 1);
}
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
    if (frob(2, m) != 2) return false;
    if (frob(3, m) != 3) return false;
    if (frob(2, 1) == 2) return false;
    for (int t = 1; t < 16; ++t) {
        u64 a = (u64)(t * 41 + 7) & MASK;
        if (!a) a = 1;
        if (gf_pow(a, MASK) != 1) return false;
        if (gf_mul(a, (u64)t + 3) != mul_slow(a, ((u64)t + 3) & MASK)) return false;
    }
    return true;
}

static int rank_basis(const u64 *v, int m) {
    u64 a[67];
    for (int i = 0; i < m; ++i) a[i] = v[i];
    int r = 0;
    for (int col = m - 1; col >= 0; --col) {
        int piv = -1;
        for (int i = r; i < m; ++i)
            if ((a[i] >> col) & 1) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        std::swap(a[r], a[piv]);
        for (int i = 0; i < m; ++i)
            if (i != r && ((a[i] >> col) & 1)) a[i] ^= a[r];
        ++r;
    }
    return r;
}

static void set_field(int m) {
    M = m;
    MASK = (1ULL << m) - 1;
    POLY = 0;
    if (m == 11) POLY = 0x805ULL;
    else if (m == 37) POLY = 0x2000000053ULL;          // x^37+x^6+x^4+x+1
    else if (m == 59) POLY = 0x800000000000095ULL;     // x^59+x^7+x^4+x^2+1
    else if (m == 67) POLY = 0x80000000000000027ULL;   // x^67+x^5+x^2+x+1
    else {
        std::fprintf(stderr, "no certified poly m=%d\n", m);
        std::exit(1);
    }
    M = m;
    MASK = (1ULL << m) - 1;
    if (!irreducible(m, POLY)) {
        std::fprintf(stderr, "certified poly failed arithmetic check m=%d\n", m);
        std::exit(1);
    }
    // Field axiom: Frobenius^{m} fixes every tested element, in particular 2.
    {
        u64 x = 2;
        for (int i = 0; i < m; ++i) x = gf_sqr(x);
        if (x != 2) {
            std::fprintf(stderr, "Frobenius check failed m=%d\n", m);
            std::exit(1);
        }
    }
    TRMASK = 0;
    for (int i = 0; i < m; ++i) {
        if (gf_tr_slow(1ULL << i)) TRMASK |= 1ULL << i;
    }
    // Normal element: conjugates form a basis.
    u64 beta = 0;
    for (u64 cand = 2; cand < MASK; ++cand) {
        u64 v[67];
        u64 x = cand;
        for (int i = 0; i < m; ++i) {
            v[i] = x;
            x = gf_sqr(x);
        }
        if (rank_basis(v, m) == m) {
            beta = cand;
            for (int i = 0; i < m; ++i) BASIS[i] = v[i];
            break;
        }
    }
    if (!beta) {
        std::fprintf(stderr, "no normal basis m=%d\n", m);
        std::exit(1);
    }
    build_ntab();
    std::printf("FIELD m=%d poly=0x%llx beta=0x%llx trmask=0x%llx\n", m,
                (unsigned long long)POLY, (unsigned long long)beta,
                (unsigned long long)TRMASK);
    std::fflush(stdout);
}

static inline u64 from_normal(u64 bits) {
    u64 z = 0;
    for (int blk = 0; blk < 16; ++blk) {
        z ^= NTAB[blk][bits & 15];
        bits >>= 4;
        if (!bits) break;
    }
    return z;
}

static inline u64 gf_pow_u(u64 z, u64 e) {
    // addition-chain friendly for the exponents we scan
    if (e == 1) return z;
    if (e == 3) return gf_mul(gf_sqr(z), z);
    if (e == 7) {
        u64 z2 = gf_sqr(z), z4 = gf_sqr(z2);
        return gf_mul(z4, gf_mul(z2, z));
    }
    if (e == 15) {
        u64 z2 = gf_sqr(z), z4 = gf_sqr(z2), z8 = gf_sqr(z4);
        return gf_mul(z8, gf_mul(z4, gf_mul(z2, z)));
    }
    return gf_pow(z, e);
}

static int cyclo_min_wt(u64 e) {
    u64 mod = MASK, x = e % mod, best = 64;
    for (int i = 0; i < M; ++i) {
        best = std::min<u64>(best, (u64)wt(x));
        x = (x << 1) % mod;
    }
    return (int)best;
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
        int c = ki == 1 ? ni : (ki == 2 ? (ni == 2) : 1);
        r = mod3(r * c);
        n /= 3;
        k /= 3;
    }
    return r;
}

struct Hist {
    u64 zeros = 0, zeros_nz = 0, ones = 0, neck = 0;
    u64 zhist[68]{};
};

// Evaluate q on one normal-basis word.
static inline int eval_q(u64 bits, const u64 *coeff, const u64 *expn, int R) {
    u64 z = from_normal(bits);
    u64 s = 0;
    for (int i = 0; i < R; ++i) s ^= gf_mul(coeff[i], gf_pow_u(z, expn[i]));
    return gf_tr(s);
}

static int orbit_size(u64 bits) {
    if (bits == 0 || bits == MASK) return 1;
    return M;  // prime length
}

// FKM necklace generation, serial, callback on each necklace bits.
template <class F>
static void gen_necklaces(int n, F &&cb) {
    // Recursive FKM, binary alphabet. a[1..n] is the word.
    int a[68];
    a[0] = 0;
    auto rec = [&](auto &&self, int t, int p) -> void {
        if (t > n) {
            if (n % p == 0) {
                u64 bits = 0;
                for (int i = 1; i <= n; ++i)
                    if (a[i]) bits |= 1ULL << (i - 1);
                cb(bits);
            }
            return;
        }
        a[t] = a[t - p];
        self(self, t + 1, p);
        for (int j = a[t - p] + 1; j <= 1; ++j) {
            a[t] = j;
            self(self, t + 1, t);
        }
    };
    rec(rec, 1, 1);
}

static void accum_bits(Hist &H, u64 bits, const u64 *coeff, const u64 *expn, int R) {
    int os = orbit_size(bits);
    int v = eval_q(bits, coeff, expn, R);
    int w = wt(bits);
    if (!v) {
        H.zeros += os;
        if (bits) H.zeros_nz += os;
        H.zhist[w] += os;
    } else
        H.ones += os;
}

static void merge_hist(Hist &H, const Hist &L) {
    H.zeros += L.zeros;
    H.zeros_nz += L.zeros_nz;
    H.ones += L.ones;
    for (int w = 0; w <= M; ++w) H.zhist[w] += L.zhist[w];
}

static Hist scan_neck(const std::vector<u64> &coeff, const std::vector<u64> &expn) {
    Hist H;
    int R = (int)expn.size();
    const int CHUNK = 1 << 16;
    std::vector<u64> buf;
    buf.reserve(CHUNK);
    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    std::vector<Hist> loc(nthreads);
    std::fprintf(stderr, "scan threads %d\n", nthreads);
    auto flush = [&]() {
        if (buf.empty()) return;
#ifdef _OPENMP
#pragma omp parallel num_threads(nthreads)
#endif
        {
#ifdef _OPENMP
            int tid = omp_get_thread_num();
#else
            int tid = 0;
#endif
            Hist &L = loc[tid];
            for (int i = tid; i < (int)buf.size(); i += nthreads)
                accum_bits(L, buf[i], coeff.data(), expn.data(), R);
        }
        buf.clear();
    };
    gen_necklaces(M, [&](u64 bits) {
        H.neck++;
        if (H.neck == 1 || (H.neck % 5000000ULL) == 0)
            std::fprintf(stderr, "generated %llu\n", (unsigned long long)H.neck);
        buf.push_back(bits);
        if ((int)buf.size() == CHUNK) flush();
    });
    flush();
    for (int t = 0; t < nthreads; ++t) merge_hist(H, loc[t]);
    return H;
}

static Hist scan_brute(const std::vector<u64> &coeff, const std::vector<u64> &expn) {
    Hist H;
    int R = (int)expn.size();
    u64 N = 1ULL << M;
    for (u64 bits = 0; bits < N; ++bits) {
        int v = eval_q(bits, coeff.data(), expn.data(), R);
        int w = wt(bits);
        if (!v) {
            H.zeros++;
            if (bits) H.zeros_nz++;
            H.zhist[w]++;
        } else
            H.ones++;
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
    std::printf("ROW %s deg=%d neck=%llu zeros=%llu zeros_nz=%llu bias=%lld ones=%llu symF=%d",
                name, deg, (unsigned long long)H.neck, (unsigned long long)H.zeros,
                (unsigned long long)H.zeros_nz, (long long)H.zeros - (long long)bal,
                (unsigned long long)H.ones, sym);
    if (sym) std::printf(" F=%d,%d,%d,%d,%d,%d", coef[1], coef[2], coef[3], coef[4], coef[5], coef[6]);
    std::printf("\n  zhist");
    for (int w = 0; w <= M; ++w)
        if (H.zhist[w]) std::printf(" %d:%llu", w, (unsigned long long)H.zhist[w]);
    std::printf("\n");
    std::fflush(stdout);
}

static bool hist_eq(const Hist &A, const Hist &B) {
    if (A.zeros != B.zeros || A.ones != B.ones) return false;
    for (int w = 0; w <= M; ++w)
        if (A.zhist[w] != B.zhist[w]) return false;
    return true;
}

int main(int argc, char **argv) {
    std::string mode = argc > 1 ? argv[1] : "self";
    if (mode == "self") {
        set_field(11);
        // brute vs necklace for Tr(z^7) and Tr(z^15)
        for (u64 e : {7ULL, 15ULL, 3ULL}) {
            Hist A = scan_brute({1}, {e});
            Hist B = scan_neck({1}, {e});
            std::printf("SELF e=%llu brute_z=%llu neck_z=%llu neck=%llu match=%d minwt=%d\n",
                        (unsigned long long)e, (unsigned long long)A.zeros,
                        (unsigned long long)B.zeros, (unsigned long long)B.neck,
                        (int)hist_eq(A, B), cyclo_min_wt(e));
            if (!hist_eq(A, B)) return 1;
        }
        Hist A = scan_brute({1, 1}, {7, 3});
        Hist B = scan_neck({1, 1}, {7, 3});
        std::printf("SELF sum match=%d zeros=%llu\n", (int)hist_eq(A, B),
                    (unsigned long long)A.zeros);
        return hist_eq(A, B) ? 0 : 1;
    }
    if (mode == "scan37") {
        set_field(37);
        int d = 4;
        auto run = [&](const char *name, std::vector<u64> c, std::vector<u64> e, int deg) {
            auto t0 = std::chrono::steady_clock::now();
            Hist H = scan_neck(c, e);
            auto t1 = std::chrono::steady_clock::now();
            report(name, deg, H, d);
            std::printf("  time %.3f\n", std::chrono::duration<double>(t1 - t0).count());
            std::fflush(stdout);
        };
        run("Tr(z^15)", {1}, {15}, cyclo_min_wt(15));
        // biased degree-4 monomials: cyclotomic leaders with gcd>1 and minwt 4
        u64 biased[] = {5129, 32781, 163905, 1048769, 3146753, 4259969};
        for (u64 e : biased) {
            char name[64];
            std::snprintf(name, sizeof(name), "Tr(z^%llu)", (unsigned long long)e);
            run(name, {1}, {e}, cyclo_min_wt(e));
        }
        // a few degree-4 permutation monomials
        u64 d4[] = {23, 27, 29, 39, 43};
        for (u64 e : d4) {
            char name[64];
            std::snprintf(name, sizeof(name), "Tr(z^%llu)", (unsigned long long)e);
            run(name, {1}, {e}, cyclo_min_wt(e));
        }
        // biased sums
        run("Tr(z^15+z^7)", {1, 1}, {15, 7}, -1);
        run("Tr(z^15+z^5129)", {1, 1}, {15, 5129}, -1);
        run("Tr(z^5129+z^32781)", {1, 1}, {5129, 32781}, -1);
        run("Tr(z^15+z^3+z)", {1, 1, 1}, {15, 3, 1}, -1);
        return 0;
    }
    std::fprintf(stderr, "usage: self | scan37\n");
    return 1;
}
