// Quick mathematical probes for Wave 27B nested gadgets and traces.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

using u64 = uint64_t;

static int C2[64][64];
static int C3[64][64];

static void init_binom() {
    for (int n = 0; n < 64; ++n) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k <= n; ++k) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
        for (int k = n + 1; k < 64; ++k) C2[n][k] = C3[n][k] = 0;
    }
}

static int wt(u64 x) { return __builtin_popcountll(x); }

static int eval_sym2(const int* a, int d, int w) {
    int s = 0;
    for (int k = 1; k <= d && k <= w; ++k) s ^= a[k] & C2[w][k];
    return s;
}
static int eval_sym3(const int* b, int d, int w) {
    int s = 0;
    for (int k = 1; k <= d && k <= w; ++k) s += b[k] * C3[w][k];
    return s % 3;
}

static int max_sym_N(int d, int* best_a, int* best_b) {
    int maxN = 0;
    int A = 1 << d;          // a[1..d] bits, a[0] unused
    int B = 1;
    for (int i = 0; i < d; ++i) B *= 3;
    std::vector<int> a(d + 1), b(d + 1);
    for (int am = 1; am < A; ++am) {
        for (int k = 1; k <= d; ++k) a[k] = (am >> (k - 1)) & 1;
        for (int bm = 1; bm < B; ++bm) {
            int t = bm;
            bool nz = false;
            for (int k = 1; k <= d; ++k) {
                b[k] = t % 3;
                t /= 3;
                if (b[k]) nz = true;
            }
            if (!nz) continue;
            int N = 0;
            for (int w = 1; w <= 80; ++w) {
                int q = eval_sym2(a.data(), d, w);
                int f = eval_sym3(b.data(), d, w);
                if (q == 0 && f == 0) break;
                N = w;
            }
            if (N > maxN) {
                maxN = N;
                for (int k = 1; k <= d; ++k) {
                    best_a[k] = a[k];
                    best_b[k] = b[k];
                }
            }
        }
    }
    return maxN;
}

// Origin isolation: exists F of deg<=d, F(0)=0, F!=0 on all nonzero m-bit strings.
static bool origin_isolate_sym(int m, int d) {
    int B = 1;
    for (int i = 0; i < d; ++i) B *= 3;
    std::vector<int> b(d + 1);
    for (int bm = 1; bm < B; ++bm) {
        int t = bm;
        for (int k = 1; k <= d; ++k) {
            b[k] = t % 3;
            t /= 3;
        }
        bool ok = true;
        for (int w = 1; w <= m; ++w) {
            if (eval_sym3(b.data(), d, w) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}

// Evaluate a random multilinear F3 poly of degree <=d given packed coeffs on combinations.
// For small m we store coeff by mask.
static int eval_anf3(const std::vector<int>& coeff, int m, u64 x) {
    int s = 0;
    u64 lim = 1ULL << m;
    for (u64 mask = 1; mask < lim; ++mask) {
        if ((mask & x) == mask) s += coeff[mask];
    }
    return s % 3;
}

static bool origin_isolate_search(int m, int d, int trials, std::mt19937_64& rng) {
    if (origin_isolate_sym(m, d)) return true;
    u64 lim = 1ULL << m;
    std::vector<int> coeff(lim, 0);
    std::vector<u64> masks;
    for (u64 mask = 1; mask < lim; ++mask) {
        if (wt(mask) <= d) masks.push_back(mask);
    }
    std::uniform_int_distribution<int> c3(0, 2);
    for (int t = 0; t < trials; ++t) {
        for (u64 mask : masks) coeff[mask] = c3(rng);
        bool ok = true;
        for (u64 x = 1; x < lim; ++x) {
            if (eval_anf3(coeff, m, x) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    // hill climb from symmetric-like start
    for (u64 mask : masks) coeff[mask] = (wt(mask) == 1) ? 1 : 0;
    auto badcount = [&]() {
        int bad = 0;
        for (u64 x = 1; x < lim; ++x)
            if (eval_anf3(coeff, m, x) == 0) ++bad;
        return bad;
    };
    int bad = badcount();
    std::uniform_int_distribution<int> pick(0, (int)masks.size() - 1);
    for (int t = 0; t < trials * 20 && bad > 0; ++t) {
        u64 mask = masks[pick(rng)];
        int old = coeff[mask];
        coeff[mask] = c3(rng);
        int nb = badcount();
        if (nb <= bad) bad = nb;
        else coeff[mask] = old;
    }
    return bad == 0;
}

// GF(2^n) with poly as bitmask including x^n term.
struct GF2 {
    int n;
    u64 mod;  // irreducible, bit n set
    u64 mask;
    u64 mul(u64 a, u64 b) const {
        u64 r = 0;
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            a <<= 1;
            if (a & (1ULL << n)) a ^= mod;
        }
        return r & mask;
    }
    u64 sqr(u64 a) const { return mul(a, a); }
    u64 pow(u64 a, u64 e) const {
        u64 r = 1;
        while (e) {
            if (e & 1) r = mul(r, a);
            a = sqr(a);
            e >>= 1;
        }
        return r;
    }
    int trace(u64 a) const {
        u64 t = 0, x = a;
        for (int i = 0; i < n; ++i) {
            t ^= x;
            x = sqr(x);
        }
        return (int)(t & 1);
    }
};

static bool is_irreducible_or_primitive_check(const GF2& F) {
    // Check that x is a field: every nonzero has inverse via Fermat if we also
    // verify a generator. Cheap: check gcd with x^{2^n}-x factors? Simpler:
    // count that pow(a, 2^n-1)==1 for all a, only feasible for small n.
    // For n=28/37, test random elements and that poly has no root in small sense.
    // Use Ben-Or / distinct-degree: compute x^{2^n} mod poly == x, and for
    // prime divisors p of n, gcd(x^{2^{n/p}} - x, poly)==1.
    auto poly_mod = [&](u64 a) {
        // a is a polynomial bitmask degree < 2n roughly; reduce
        for (int k = 63; k >= F.n; --k) {
            if (a & (1ULL << k)) a ^= F.mod << (k - F.n);
        }
        return a;
    };
    (void)poly_mod;
    // Frobenius: start from x, square n times, should return to x if irreducible
    // and the period divides... actually for irreducibility, x^{2^n} ≡ x mod f
    // is necessary but not sufficient. Use:
    // f irreducible iff x^{2^n} = x mod f and gcd(x^{2^{n/p}}-x, f)=1 for primes p|n.
    auto gcd_poly = [&](u64 a, u64 b) {
        auto deg = [](u64 p) { return p ? 63 - __builtin_clzll(p) : -1; };
        while (b) {
            int db = deg(b);
            while (deg(a) >= db) {
                a ^= b << (deg(a) - db);
            }
            std::swap(a, b);
        }
        return a;
    };
    auto powmod_x = [&](int e2) {
        // compute x^{2^{e2}} mod f by repeated squaring of the polynomial x
        u64 r = 2;  // polynomial x
        for (int i = 0; i < e2; ++i) {
            // square r
            u64 sq = 0;
            for (int b = 0; b <= F.n; ++b)
                if (r & (1ULL << b)) sq ^= 1ULL << (2 * b);
            // reduce sq mod f
            for (int k = 2 * F.n; k >= F.n; --k)
                if (sq & (1ULL << k)) sq ^= F.mod << (k - F.n);
            r = sq;
        }
        return r;
    };
    u64 xn = powmod_x(F.n);  // x^{2^n}
    if (xn != 2) return false;  // must equal x
    int n = F.n;
    for (int p = 2; p * p <= n; ++p) {
        if (n % p == 0) {
            while (n % p == 0) n /= p;
            u64 g = gcd_poly(F.mod, powmod_x(F.n / p) ^ 2);
            if (g != 1) return false;
        }
    }
    if (n > 1) {
        u64 g = gcd_poly(F.mod, powmod_x(F.n / n) ^ 2);
        if (g != 1) return false;
    }
    return true;
}

static int anf_degree_trace(const GF2& F, int expn) {
    int n = F.n;
    if (n > 16) return -1;
    u64 N = 1ULL << n;
    std::vector<int> v(N);
    for (u64 z = 0; z < N; ++z) v[z] = F.trace(F.pow(z, expn));
    for (int i = 0; i < n; ++i) {
        u64 bit = 1ULL << i;
        for (u64 x = 0; x < N; ++x)
            if (x & bit) v[x] ^= v[x ^ bit];
    }
    int deg = 0;
    for (u64 mask = 0; mask < N; ++mask)
        if (v[mask]) deg = std::max(deg, wt(mask));
    return deg;
}

// Search for a coordinate zero cube through origin of dimension k.
static int max_zero_cube_trace(const GF2& F, const std::vector<int>& exps,
                               const std::vector<u64>& coeffs, int maxk,
                               int trials, std::mt19937_64& rng) {
    int n = F.n;
    auto q_of = [&](u64 z) {
        int s = 0;
        for (size_t i = 0; i < exps.size(); ++i) {
            u64 t = F.mul(coeffs[i], F.pow(z, exps[i]));
            s ^= F.trace(t);
        }
        return s;
    };
    int best = 0;
    // greedy: try random coordinate sets
    std::vector<int> idx(n);
    for (int i = 0; i < n; ++i) idx[i] = i;
    for (int t = 0; t < trials; ++t) {
        std::shuffle(idx.begin(), idx.end(), rng);
        int k = 0;
        u64 basis_span_ok = 1;
        (void)basis_span_ok;
        std::vector<int> chosen;
        for (int i = 0; i < n && (int)chosen.size() < maxk; ++i) {
            chosen.push_back(idx[i]);
            int kk = (int)chosen.size();
            bool ok = true;
            u64 lim = 1ULL << kk;
            for (u64 m = 1; m < lim; ++m) {
                u64 z = 0;
                for (int b = 0; b < kk; ++b)
                    if (m & (1ULL << b)) z |= 1ULL << chosen[b];
                if (q_of(z) != 0) {
                    ok = false;
                    break;
                }
            }
            if (!ok) chosen.pop_back();
            else k = kk;
        }
        best = std::max(best, k);
        if (best >= maxk) break;
    }
    // also deterministic prefix
    {
        std::vector<int> chosen;
        for (int i = 0; i < n && (int)chosen.size() < maxk; ++i) {
            chosen.push_back(i);
            int kk = (int)chosen.size();
            bool ok = true;
            for (u64 m = 1; m < (1ULL << kk); ++m) {
                u64 z = 0;
                for (int b = 0; b < kk; ++b)
                    if (m & (1ULL << b)) z |= 1ULL << chosen[b];
                if (q_of(z) != 0) {
                    ok = false;
                    break;
                }
            }
            if (!ok) chosen.pop_back();
        }
        best = std::max(best, (int)chosen.size());
    }
    return best;
}

int main() {
    init_binom();
    std::mt19937_64 rng(20261221);

    int a3[8] = {}, b3[8] = {}, a4[8] = {}, b4[8] = {};
    int N3 = max_sym_N(3, a3, b3);
    int N4 = max_sym_N(4, a4, b4);
    std::printf("SYM d=3 maxN=%d a=", N3);
    for (int k = 1; k <= 3; ++k) std::printf("%d", a3[k]);
    std::printf(" b=");
    for (int k = 1; k <= 3; ++k) std::printf("%d", b3[k]);
    std::printf("\nSYM d=4 maxN=%d a=", N4);
    for (int k = 1; k <= 4; ++k) std::printf("%d", a4[k]);
    std::printf(" b=");
    for (int k = 1; k <= 4; ++k) std::printf("%d", b4[k]);
    std::printf("\n");

    for (int d = 3; d <= 4; ++d) {
        for (int m = 1; m <= 2 * d + 2; ++m) {
            bool sym = origin_isolate_sym(m, d);
            bool any = origin_isolate_search(m, d, m <= 8 ? 400 : 80, rng);
            std::printf("ISOLATE d=%d m=%d cap=%d sym=%d found=%d\n", d, m, 2 * d,
                        (int)sym, (int)any);
        }
    }

    // simple gadget obstruction: F = F1(x) + y0 * F2(x), m=1, inner N=27
    // At x=0,y=1: q=0, F=F2(0)=0.
    std::printf("SIMPLE_GADGET_M1_BAD_AT_ORIGIN_SLICE q=0 F=0\n");

    GF2 F8{8, 0x11B, 0xFF};
    std::printf("IRRED8 %d deg Tr(z^7)=%d deg Tr(z^15)=%d\n",
                (int)is_irreducible_or_primitive_check(F8),
                anf_degree_trace(F8, 7), anf_degree_trace(F8, 15));

    GF2 F28{28, (1ULL << 28) | (1ULL << 3) | 1ULL, (1ULL << 28) - 1};
    GF2 F37{37, (1ULL << 37) | 0b111111ULL, (1ULL << 37) - 1};  // x^37+x^5+...+1 = bits 0..5 and 37
    // Wait: x^37 + x^5+x^4+x^3+x^2+x+1 = bit 37 and bits 0..5. Yes 0b111111.
    std::printf("IRRED28 %d IRRED37 %d\n",
                (int)is_irreducible_or_primitive_check(F28),
                (int)is_irreducible_or_primitive_check(F37));

    // zero cubes
    {
        std::vector<int> exps = {7};
        std::vector<u64> cs = {1};
        int k = max_zero_cube_trace(F28, exps, cs, 12, 40, rng);
        std::printf("ZEROCUBE Tr(z^7) N=28 dim>=%d (need >6 to kill d=3)\n", k);
    }
    {
        std::vector<int> exps = {15};
        std::vector<u64> cs = {1};
        int k = max_zero_cube_trace(F37, exps, cs, 14, 20, rng);
        std::printf("ZEROCUBE Tr(z^15) N=37 dim>=%d (need >8 to kill d=4)\n", k);
    }
    {
        std::vector<int> exps = {7};
        std::vector<u64> cs = {1};
        int k = max_zero_cube_trace(F8, exps, cs, 8, 20, rng);
        std::printf("ZEROCUBE Tr(z^7) N=8 dim>=%d\n", k);
    }

    // one-bit nested extension of symmetric d=3 N=27, F3=0, l any singleton
    // q = q1(x) + x_i * y, F = F1(x) + y
    {
        int n = 27;
        int bad = 0;
        u64 first = 0;
        // y bit is bit 27
        for (u64 x = 0; x < (1ULL << n); ++x) {
            for (int y = 0; y <= 1; ++y) {
                if (x == 0 && y == 0) continue;
                int q1 = (wt(x) % 4 == 0) ? 0 : 1;
                int f1 = eval_sym3(b3, 3, wt(x));
                int ell = (int)(x & 1);  // l = x_0
                int q = q1 ^ (ell & y);
                int f = (f1 + y) % 3;  // F2 = y, l'=0
                if (q == 0 && f == 0) {
                    if (!bad) first = x | ((u64)y << 27);
                    ++bad;
                    if (bad > 1000000) goto done1;
                }
            }
        }
    done1:
        std::printf("NEST1 d=3 N=28 l=x0 q2=y F2=y bad=%d first=%llu\n", bad,
                    (unsigned long long)first);
    }
    return 0;
}
