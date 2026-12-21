// Scan trace-form q for an origin-degree kill: o(Z(q)) > 2d.
// A kill means no degree-d F3 partner can exist.
#include "fastgf.hpp"

static bool separator_exists(const std::vector<uint8_t>& q, int r, int K) {
    int N = 1 << r;
    std::vector<int> masks;
    for (int m = 0; m < N; ++m)
        if (__builtin_popcount((unsigned)m) <= K) masks.push_back(m);
    std::vector<int> pts;
    pts.push_back(0);
    for (int x = 1; x < N; ++x)
        if (!q[x]) pts.push_back(x);
    int rows = (int)pts.size(), cols = (int)masks.size();
    std::vector<uint8_t> A((size_t)rows * (cols + 1), 0);
    auto at = [&](int i, int j) -> uint8_t& { return A[(size_t)i * (cols + 1) + j]; };
    for (int i = 0; i < rows; ++i) {
        int p = pts[i];
        for (int j = 0; j < cols; ++j)
            at(i, j) = ((masks[j] & p) == masks[j]) ? 1 : 0;
        at(i, cols) = (p == 0) ? 1 : 0;
    }
    int rnk = 0;
    for (int c = 0; c < cols && rnk < rows; ++c) {
        int piv = -1;
        for (int i = rnk; i < rows; ++i)
            if (at(i, c)) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        if (piv != rnk)
            for (int j = c; j <= cols; ++j) std::swap(at(rnk, j), at(piv, j));
        if (at(rnk, c) != 1) {
            int inv = at(rnk, c) == 1 ? 1 : 2;
            for (int j = c; j <= cols; ++j) at(rnk, j) = (uint8_t)((at(rnk, j) * inv) % 3);
        }
        for (int i = 0; i < rows; ++i)
            if (i != rnk && at(i, c)) {
                int f = at(i, c);
                for (int j = c; j <= cols; ++j) {
                    int v = ((int)at(i, j) - f * (int)at(rnk, j)) % 3;
                    if (v < 0) v += 3;
                    at(i, j) = (uint8_t)v;
                }
            }
        ++rnk;
    }
    for (int i = 0; i < rows; ++i) {
        bool z = true;
        for (int c = 0; c < cols; ++c)
            if (at(i, c)) {
                z = false;
                break;
            }
        if (z && at(i, cols)) return false;
    }
    return true;
}

static u64 field_poly(int n) {
    switch (n) {
        case 28: return (1ULL << 28) | 9ULL;
        case 29: return (1ULL << 29) | 5ULL;          // x^29+x^2+1
        case 30: return (1ULL << 30) | (1ULL << 6) | (1ULL << 4) | 3ULL;
        case 31: return (1ULL << 31) | 9ULL;
        case 32: return (1ULL << 32) | (1ULL << 7) | (1ULL << 5) | (1ULL << 3) | 7ULL;
        case 37: return (1ULL << 37) | 0x3FULL;
        case 38: return (1ULL << 38) | (1ULL << 6) | (1ULL << 5) | 3ULL;
        case 39: return (1ULL << 39) | (1ULL << 4) | 1ULL;
        case 40: return (1ULL << 40) | (1ULL << 5) | (1ULL << 4) | (1ULL << 3) | 1ULL;
        default: return 0;
    }
}

static int eval_q(const FastGF& F, u64 z, const int* expn, const u64* coeff, int t,
                  u64 tau) {
    int s = 0;
    for (int i = 0; i < t; ++i) {
        if (!coeff[i]) continue;
        u64 p = 1, b = z;
        int e = expn[i];
        while (e) {
            if (e & 1) p = F.mul(p, b);
            b = F.sqr(b);
            e >>= 1;
        }
        s ^= __builtin_parityll(F.mul(coeff[i], p) & tau);
    }
    return s;
}

static u64 trace_mask(const FastGF& F) {
    u64 tau = 0;
    for (int i = 0; i < F.n; ++i)
        if (F.trace(1ULL << i)) tau |= 1ULL << i;
    return tau;
}

static bool restrict_kill(const FastGF& F, u64 tau, const int* expn, const u64* coeff,
                          int t, int r, int need_sep, const std::vector<int>& idx) {
    std::vector<uint8_t> q(1 << r);
    for (int x = 0; x < (1 << r); ++x) {
        u64 z = 0;
        for (int b = 0; b < r; ++b)
            if (x & (1 << b)) z |= 1ULL << idx[b];
        q[x] = (uint8_t)eval_q(F, z, expn, coeff, t, tau);
    }
    return !separator_exists(q, r, need_sep);
}

int main() {
    init_binom();
    double t0 = now_sec();
    // Verify known irreducibles we rely on.
    int ns[] = {28, 29, 30, 31, 32, 37};
    for (int n : ns) {
        u64 p = field_poly(n);
        int ok = p && irreducible(p, n);
        std::printf("IRRED n=%d ok=%d poly=%llx\n", n, ok, (unsigned long long)p);
        if (!ok) return 1;
    }

    struct Fam {
        const char* name;
        int n, d, r, need_sep;
        int expn[4];
        u64 coeff[4];
        int t;
    };
    std::vector<Fam> fams;
    auto add = [&](const char* name, int n, int d, int r, int need, int e0,
                   u64 c0 = 1) {
        Fam f{};
        f.name = name;
        f.n = n;
        f.d = d;
        f.r = r;
        f.need_sep = need;
        f.expn[0] = e0;
        f.coeff[0] = c0;
        f.t = 1;
        fams.push_back(f);
    };
    add("Tr7", 28, 3, 13, 6, 7);
    add("Tr11", 28, 3, 13, 6, 11);
    add("Tr13", 28, 3, 13, 6, 13);
    add("Tr7", 29, 3, 13, 6, 7);
    add("Tr7", 32, 3, 13, 6, 7);
    add("Tr15", 37, 4, 13, 8, 15);
    add("Tr15", 37, 4, 14, 8, 15);
    add("Tr23", 37, 4, 13, 8, 23);  // 23=10111 weight 4
    add("Tr27", 37, 4, 13, 8, 27);  // 27=11011 weight 4
    add("Tr29", 37, 4, 13, 8, 29);  // 29=11101 weight 4

    // combinations at N=28
    {
        Fam f{};
        f.name = "Tr7+Tr3+Tr1";
        f.n = 28;
        f.d = 3;
        f.r = 13;
        f.need_sep = 6;
        f.t = 3;
        f.expn[0] = 7;
        f.coeff[0] = 1;
        f.expn[1] = 3;
        f.coeff[1] = 1;
        f.expn[2] = 1;
        f.coeff[2] = 1;
        fams.push_back(f);
    }
    {
        Fam f{};
        f.name = "Tr7+Tr1";
        f.n = 28;
        f.d = 3;
        f.r = 13;
        f.need_sep = 6;
        f.t = 2;
        f.expn[0] = 7;
        f.coeff[0] = 1;
        f.expn[1] = 1;
        f.coeff[1] = 1;
        fams.push_back(f);
    }
    {
        Fam f{};
        f.name = "Tr15+Tr7";
        f.n = 37;
        f.d = 4;
        f.r = 13;
        f.need_sep = 8;
        f.t = 2;
        f.expn[0] = 15;
        f.coeff[0] = 1;
        f.expn[1] = 7;
        f.coeff[1] = 1;
        fams.push_back(f);
    }

    std::mt19937_64 rng(99);
    int kills = 0, checked = 0;
    for (auto& f : fams) {
        if (now_sec() - t0 > 160) break;
        FastGF F;
        F.init(f.n, field_poly(f.n));
        u64 tau = trace_mask(F);
        bool killed = false;
        int trials = (f.r >= 14) ? 2 : 6;
        for (int t = 0; t < trials && !killed; ++t) {
            std::vector<int> idx(f.n);
            for (int i = 0; i < f.n; ++i) idx[i] = i;
            if (t) std::shuffle(idx.begin(), idx.end(), rng);
            if (f.r > f.n) continue;
            killed = restrict_kill(F, tau, f.expn, f.coeff, f.t, f.r, f.need_sep, idx);
            if (killed) {
                std::printf("KILL %s n=%d d=%d r=%d trial=%d o>%d\n", f.name, f.n, f.d,
                            f.r, t, f.need_sep);
            }
        }
        if (!killed)
            std::printf("OPEN %s n=%d d=%d r=%d no restriction kill in %d trials\n",
                        f.name, f.n, f.d, f.r, trials);
        checked++;
        kills += killed;
        std::fflush(stdout);
    }
    std::printf("TRACE_ORIGIN checked=%d kills=%d elapsed=%.2f\n", checked, kills,
                now_sec() - t0);
    return 0;
}
