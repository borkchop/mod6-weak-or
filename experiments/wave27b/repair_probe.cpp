// Inspect the best d=3 N=28 nested 2-block candidate and try F3 repair.
#include "common.hpp"

static int C_ok = 0;

int main() {
    init_binom();
    // Reconstruct the scan quickly: d=3 N=28 n=27 m=1, find min weight-bad
    int seed_a[8] = {0, 1, 1, 1};
    int seed_b[8] = {0, 0, 2, 1};
    int best = 1 << 30;
    int bq2[8] = {}, bF2[8] = {}, bF3[8] = {};
    int bl = 0, blp = 0;
    int isolF2[2][8] = {};
    int nisol = 0;
    for (int bm = 1; bm < 27; ++bm) {
        int b[8] = {};
        int t = bm;
        for (int k = 1; k <= 3; ++k) {
            b[k] = t % 3;
            t /= 3;
        }
        bool ok = true;
        for (int w = 1; w <= 1; ++w)
            if (eval_sym3(b, 3, w) == 0) ok = false;
        if (ok && nisol < 2) {
            for (int k = 1; k <= 3; ++k) isolF2[nisol][k] = b[k];
            ++nisol;
        }
    }
    std::printf("nisol_m1=%d\n", nisol);
    for (int lkind : {0, 1})
        for (int lp : {0, 1})
            for (int qm = 0; qm < 4; ++qm)
                for (int ii = 0; ii < nisol; ++ii)
                    for (int f3a = 0; f3a < 3; ++f3a)
                        for (int f3b = 0; f3b < 3; ++f3b) {
                            int q2[8] = {0, qm & 1, (qm >> 1) & 1, 0};
                            int F3[8] = {0, f3a, f3b, 0};
                            int F3deg = lp ? 2 : 0;
                            if (!lp && (f3a || f3b)) continue;
                            int bad = 0;
                            for (int wx = 0; wx <= 27; ++wx)
                                for (int wy = 0; wy <= 1; ++wy) {
                                    if (!wx && !wy) continue;
                                    int q1 = eval_sym2(seed_a, 3, wx);
                                    int q2v = eval_sym2(q2, 2, wy);
                                    int ell = lkind ? (wx & 1) : 0;
                                    int q = q1 ^ (ell & q2v);
                                    int f1 = eval_sym3(seed_b, 3, wx);
                                    int f2 = eval_sym3(isolF2[ii], 3, wy);
                                    int f3 = eval_sym3(F3, F3deg, wx);
                                    int f = (f1 + f2 + (lp ? (wy & 1) : 0) * f3) % 3;
                                    if (q == 0 && f == 0) {
                                        // multiplicity
                                        auto bin = [](int N, int k) {
                                            long long r = 1;
                                            for (int i = 1; i <= k; ++i)
                                                r = r * (N - k + i) / i;
                                            return r;
                                        };
                                        bad += (int)(bin(27, wx) * bin(1, wy));
                                    }
                                }
                            if (bad < best) {
                                best = bad;
                                bl = lkind;
                                blp = lp;
                                for (int k = 0; k < 8; ++k) {
                                    bq2[k] = q2[k];
                                    bF2[k] = isolF2[ii][k];
                                    bF3[k] = F3[k];
                                }
                            }
                        }
    std::printf("BEST bad=%d l=%d lp=%d q2=%d%d F2=%d%d%d F3=%d%d\n", best, bl, blp,
                bq2[1], bq2[2], bF2[1], bF2[2], bF2[3], bF3[1], bF3[2]);

    // Count |S| = {x : q(x,1)=0} and current bad x
    int nS = 0, nbad = 0;
    std::vector<uint32_t> badx;
    for (uint32_t x = 0; x < (1u << 27); ++x) {
        int wx = __builtin_popcount(x);
        int q1 = eval_sym2(seed_a, 3, wx);
        int q2v = eval_sym2(bq2, 2, 1);
        int ell = bl ? (wx & 1) : 0;
        int q = q1 ^ (ell & q2v);
        if (q != 0) continue;
        ++nS;
        int f1 = eval_sym3(seed_b, 3, wx);
        int f2 = eval_sym3(bF2, 3, 1);
        int f3 = eval_sym3(bF3, 2, wx);
        int f = (f1 + f2 + (blp ? 1 : 0) * f3) % 3;
        if (f == 0) {
            ++nbad;
            if (badx.size() < 8) badx.push_back(x);
        }
    }
    std::printf("SLICE y=1 |S|=%d bad=%d examples=", nS, nbad);
    for (auto x : badx) std::printf("%u ", x);
    std::printf("\n");

    // Hill-climb unrestricted degree-2 F3 on 27 bits, only y=1 matters when lp=1
    // monomials: 27 linear + 351 quadratic = 378
    const int n = 27;
    std::vector<int> coeff(1 + n + n * (n - 1) / 2, 0);
    auto idx_pair = [&](int i, int j) {
        if (i > j) std::swap(i, j);
        return n + (j * (j - 1) / 2) + i;  // wait, better map
    };
    (void)idx_pair;
    // simpler: store lin[27], quad[27][27]
    std::vector<int> lin(n, 0), quad(n * n, 0);
    auto evalF3 = [&](uint32_t x) {
        int s = 0;
        for (int i = 0; i < n; ++i)
            if ((x >> i) & 1) {
                s += lin[i];
                for (int j = i + 1; j < n; ++j)
                    if ((x >> j) & 1) s += quad[i * n + j];
            }
        s %= 3;
        if (s < 0) s += 3;
        return s;
    };
    auto badcount = [&]() {
        int bad = 0;
        for (uint32_t x = 0; x < (1u << 27); ++x) {
            int wx = __builtin_popcount(x);
            int q1 = eval_sym2(seed_a, 3, wx);
            int q2v = eval_sym2(bq2, 2, 1);
            int ell = bl ? (wx & 1) : 0;
            int q = q1 ^ (ell & q2v);
            if (q != 0) continue;
            int f1 = eval_sym3(seed_b, 3, wx);
            int f2 = eval_sym3(bF2, 3, 1);
            int f = (f1 + f2 + evalF3(x)) % 3;
            if (f == 0) ++bad;
        }
        return bad;
    };
    // seed with the symmetric F3
    for (int i = 0; i < n; ++i) lin[i] = bF3[1];
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) quad[i * n + j] = bF3[2];
    int cur = badcount();
    std::printf("REPAIR start bad=%d\n", cur);
    std::mt19937 rng(1);
    double t0 = now_sec();
    int steps = 0;
    while (now_sec() - t0 < 50.0 && cur > 0) {
        int typ = rng() % 2;
        int i = rng() % n, j = rng() % n;
        int old, *slot;
        if (typ == 0 || i == j) {
            slot = &lin[i];
        } else {
            if (i > j) std::swap(i, j);
            slot = &quad[i * n + j];
        }
        old = *slot;
        *slot = (old + 1 + (rng() % 2)) % 3;
        int nb = badcount();
        ++steps;
        if (nb <= cur) {
            if (nb < cur) std::printf("REPAIR bad=%d steps=%d\n", nb, steps);
            cur = nb;
        } else {
            *slot = old;
        }
    }
    std::printf("REPAIR end bad=%d steps=%d elapsed=%.2f\n", cur, steps,
                now_sec() - t0);
    if (cur == 0) std::printf("CAPTURE_CANDIDATE repair d=3 N=28\n");
    return 0;
}
