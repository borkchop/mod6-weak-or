// Follow-up probes: F3^37 model, m=8 isolation, larger zero cubes, nested scan.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <random>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static int C2[64][64], C3[64][64];
static void init_binom() {
    for (int n = 0; n < 64; ++n) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k <= n; ++k) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
    }
}
static int wt(u64 x) { return __builtin_popcountll(x); }
static int eval_sym3(const int* b, int d, int w) {
    int s = 0;
    for (int k = 1; k <= d && k <= w; ++k) s += b[k] * C3[w][k];
    return s % 3;
}

struct GF2 {
    int n;
    u64 mod, mask;
    u64 mul(u64 a, u64 b) const {
        u64 r = 0;
        while (b) {
            if (b & 1) r ^= a;
            b >>= 1;
            bool hi = (n < 64) && (a & (1ULL << (n - 1)));
            a = (a << 1) & mask;
            if (hi) a ^= (mod & mask);
        }
        return r;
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

static int deg_u128(u128 p) {
    if (!p) return -1;
    int d = 0;
    while (p >> (d + 1)) ++d;
    return d;
}
static u128 reduce_u128(u128 a, u64 mod, int n) {
    while (deg_u128(a) >= n) {
        int sh = deg_u128(a) - n;
        a ^= (u128)mod << sh;
    }
    return a;
}
static u128 gcd_u128(u128 a, u128 b) {
    while (b) {
        while (deg_u128(a) >= deg_u128(b) && a) {
            a ^= b << (deg_u128(a) - deg_u128(b));
        }
        std::swap(a, b);
    }
    return a;
}
static bool irreducible(u64 mod, int n) {
    auto powmod_x = [&](int e2) {
        u128 r = 2;
        for (int i = 0; i < e2; ++i) {
            u128 sq = 0;
            for (int b = 0; b <= n; ++b)
                if (r & ((u128)1 << b)) sq ^= (u128)1 << (2 * b);
            r = reduce_u128(sq, mod, n);
        }
        return r;
    };
    if (powmod_x(n) != 2) return false;
    int m = n;
    for (int p = 2; p * p <= m; ++p) {
        if (m % p == 0) {
            while (m % p == 0) m /= p;
            if (gcd_u128(mod, powmod_x(n / p) ^ 2) != 1) return false;
        }
    }
    if (m > 1) {
        if (gcd_u128(mod, powmod_x(n / m) ^ 2) != 1) return false;
    }
    return true;
}

static int q_trace(const GF2& F, u64 z, int expn) {
    return F.trace(F.pow(z, expn));
}

static int max_zero_cube(const GF2& F, int expn, int target, int trials,
                         std::mt19937_64& rng) {
    int n = F.n;
    int best = 0;
    std::vector<int> idx(n);
    for (int i = 0; i < n; ++i) idx[i] = i;
    auto cube_ok = [&](const std::vector<int>& ch) {
        int kk = (int)ch.size();
        for (u64 m = 1; m < (1ULL << kk); ++m) {
            u64 z = 0;
            for (int b = 0; b < kk; ++b)
                if (m & (1ULL << b)) z |= 1ULL << ch[b];
            if (q_trace(F, z, expn) != 0) return false;
        }
        return true;
    };
    for (int t = 0; t < trials; ++t) {
        std::shuffle(idx.begin(), idx.end(), rng);
        std::vector<int> chosen;
        for (int i = 0; i < n; ++i) {
            chosen.push_back(idx[i]);
            if (!cube_ok(chosen)) chosen.pop_back();
            if ((int)chosen.size() >= target) break;
        }
        best = std::max(best, (int)chosen.size());
        if (best >= target) return best;
    }
    return best;
}

static bool isolate_hill(int m, int d, int rounds, std::mt19937_64& rng) {
    u64 lim = 1ULL << m;
    std::vector<u64> masks;
    for (u64 mask = 1; mask < lim; ++mask)
        if (wt(mask) <= d) masks.push_back(mask);
    std::vector<int> coeff(lim, 0);
    auto eval = [&](u64 x) {
        int s = 0;
        for (u64 mask : masks)
            if ((mask & x) == mask) s += coeff[mask];
        return s % 3;
    };
    auto bad = [&]() {
        int c = 0;
        for (u64 x = 1; x < lim; ++x)
            if (eval(x) == 0) ++c;
        return c;
    };
    std::uniform_int_distribution<int> c3(0, 2);
    std::uniform_int_distribution<int> pick(0, (int)masks.size() - 1);
    int best = 1 << 30;
    for (int r = 0; r < rounds; ++r) {
        for (u64 mask : masks) coeff[mask] = c3(rng);
        int b = bad();
        for (int t = 0; t < 4000 && b; ++t) {
            u64 mask = masks[pick(rng)];
            int old = coeff[mask];
            coeff[mask] = (old + 1 + (c3(rng) % 2)) % 3;
            int nb = bad();
            if (nb <= b) b = nb;
            else coeff[mask] = old;
        }
        best = std::min(best, b);
        if (b == 0) return true;
    }
    std::printf("  isolate hill d=%d m=%d best_bad=%d\n", d, m, best);
    return false;
}

int main() {
    init_binom();
    std::mt19937_64 rng(7);

    u64 p28 = (1ULL << 28) | (1ULL << 3) | 1;
    u64 p37a = (1ULL << 37) | 0x3FULL;          // x^37+x^5+...+1
    u64 p37b = (1ULL << 37) | (1ULL << 5) | 1;  // x^37+x^5+1
    u64 p37c = (1ULL << 37) | (1ULL << 12) | (1ULL << 10) | (1ULL << 2) | 1;
    std::printf("IRRED28 %d p37a %d p37b %d p37c %d\n", (int)irreducible(p28, 28),
                (int)irreducible(p37a, 37), (int)irreducible(p37b, 37),
                (int)irreducible(p37c, 37));

    std::printf("isolate d=4 m=8 found=%d\n", (int)isolate_hill(8, 4, 30, rng));
    std::printf("isolate d=3 m=6 found=%d\n", (int)isolate_hill(6, 3, 5, rng));
    std::printf("isolate d=2 m=4 found=%d\n", (int)isolate_hill(4, 2, 10, rng));

    GF2 F28{28, p28, (1ULL << 28) - 1};
    int k7 = max_zero_cube(F28, 7, 10, 200, rng);
    int k11 = max_zero_cube(F28, 11, 10, 80, rng);
    int k13 = max_zero_cube(F28, 13, 10, 80, rng);
    std::printf("ZEROCUBE N=28 Tr7>=%d Tr11>=%d Tr13>=%d\n", k7, k11, k13);

    u64 p37 = irreducible(p37a, 37) ? p37a : (irreducible(p37b, 37) ? p37b : p37c);
    GF2 F37{37, p37, (1ULL << 37) - 1};
    std::printf("USING p37=%llx\n", (unsigned long long)p37);
    // degree check via random ANF not possible at 37; check a few restrictions
    int k15 = max_zero_cube(F37, 15, 12, 40, rng);
    int k31 = max_zero_cube(F37, 31, 12, 20, rng);  // 31=11111 weight 5, not deg 4
    std::printf("ZEROCUBE N=37 Tr15>=%d\n", k15);

    // nested 1-bit scan: inner 27, l over weight, F3 symmetric quadratic
    int b3[4] = {0, 0, 2, 1};
    int minbad = 1 << 30;
    int best_li = -1, best_c = -1, best_f3a = -1, best_f3b = -1, best_lp = -1;
    u64 nmask = (1ULL << 27) - 1;
    for (int li = 0; li < 28; ++li) {  // 0..26 singleton, 27 = all-ones
        u64 lmask = (li < 27) ? (1ULL << li) : nmask;
        for (int c = 1; c <= 2; ++c) {
            for (int f3a = 0; f3a < 3; ++f3a)
                for (int f3b = 0; f3b < 3; ++f3b)
                    for (int lp = 0; lp <= 1; ++lp) {
                        int bad = 0;
                        for (u64 x = 0; x <= nmask; ++x) {
                            for (int y = 0; y <= 1; ++y) {
                                if (!x && !y) continue;
                                int wx = wt(x);
                                int q1 = 0;
                                // e1+e2+e3 vanishes iff wt%4==0
                                q1 = (wx % 4 == 0) ? 0 : 1;
                                int ell = __builtin_parityll(x & lmask);
                                int q = q1 ^ (ell & y);  // q2=y
                                int f1 = eval_sym3(b3, 3, wx);
                                int C2w = (wx >= 2) ? C3[wx][2] : 0;
                                int f3 = (f3a * (wx % 3) + f3b * C2w) % 3;
                                int f = (f1 + c * y + (lp & y) * f3) % 3;
                                if (q == 0 && f == 0) {
                                    ++bad;
                                    if (bad >= minbad) goto nextcand;
                                }
                            }
                        }
                    nextcand:
                        if (bad < minbad) {
                            minbad = bad;
                            best_li = li;
                            best_c = c;
                            best_f3a = f3a;
                            best_f3b = f3b;
                            best_lp = lp;
                            std::printf("  nest update bad=%d li=%d c=%d f3=%d,%d lp=%d\n",
                                        bad, li, c, f3a, f3b, lp);
                        }
                    }
        }
    }
    std::printf("NEST1_SCAN minbad=%d li=%d c=%d f3a=%d f3b=%d lp=%d\n", minbad,
                best_li, best_c, best_f3a, best_f3b, best_lp);
    return 0;
}
