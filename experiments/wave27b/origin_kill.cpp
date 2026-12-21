// Origin-degree kill test for trace cubics/quartics via coordinate restrictions.
// If a restriction has origin degree > 2d, no degree-d F3 partner exists.
#include "common.hpp"

static bool separator_exists(const std::vector<uint8_t>& q, int r, int K) {
    int N = 1 << r;
    std::vector<int> masks;
    masks.reserve(N);
    for (int m = 0; m < N; ++m)
        if (__builtin_popcount((unsigned)m) <= K) masks.push_back(m);
    std::vector<int> pts;
    pts.push_back(0);
    for (int x = 1; x < N; ++x)
        if (!q[x]) pts.push_back(x);
    int rows = (int)pts.size();
    int cols = (int)masks.size();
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
            int inv = (at(rnk, c) == 1) ? 1 : 2;
            for (int j = c; j <= cols; ++j) at(rnk, j) = (uint8_t)((at(rnk, j) * inv) % 3);
        }
        for (int i = 0; i < rows; ++i)
            if (i != rnk && at(i, c)) {
                int f = at(i, c);
                for (int j = c; j <= cols; ++j) {
                    int v = (int)at(i, j) - f * (int)at(rnk, j);
                    v %= 3;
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

static int origin_degree_at_least(const std::vector<uint8_t>& q, int r, int max_sep) {
    // Return max_sep+1 if no separator of degree <= max_sep exists, else a value <= max_sep.
    if (!separator_exists(q, r, max_sep)) return max_sep + 1;
    return max_sep;  // only a non-kill certificate of this restriction
}

int main(int argc, char** argv) {
    int mode = argc > 1 ? atoi(argv[1]) : 28;
    int r = argc > 2 ? atoi(argv[2]) : 11;
    int trials = argc > 3 ? atoi(argv[3]) : 24;
    GF2 F;
    int expn, need_sep;
    if (mode == 28) {
        F = GF2{28, (1ULL << 28) | 9ULL, (1ULL << 28) - 1};
        expn = 7;
        need_sep = 6;  // kill d=3 if o >= 7
    } else {
        F = GF2{37, (1ULL << 37) | 0x3FULL, (1ULL << 37) - 1};
        expn = 15;
        need_sep = 8;  // kill d=4 if o >= 9
    }
    if (r > F.n) r = F.n;
    std::mt19937_64 rng(20261221);
    int best = 0;
    double t0 = now_sec();
    for (int t = 0; t < trials; ++t) {
        std::vector<int> idx(F.n);
        for (int i = 0; i < F.n; ++i) idx[i] = i;
        if (t) std::shuffle(idx.begin(), idx.end(), rng);
        std::vector<uint8_t> q(1 << r);
        int zeros = 0;
        for (int x = 0; x < (1 << r); ++x) {
            u64 z = 0;
            for (int b = 0; b < r; ++b)
                if (x & (1 << b)) z |= 1ULL << idx[b];
            q[x] = (uint8_t)F.trace_pow(z, expn);
            zeros += q[x] == 0;
        }
        int o = origin_degree_at_least(q, r, need_sep);
        if (o > best) best = o;
        std::printf("trial=%d r=%d zeros=%d sep_deg_le_%d=%s elapsed=%.2f\n", t, r,
                    zeros, need_sep, o > need_sep ? "NO" : "YES", now_sec() - t0);
        std::fflush(stdout);
        if (o > need_sep) {
            std::printf("KILL mode=%d origin_degree>=%d need>%d\n", mode, o, need_sep);
            return 0;
        }
        if (now_sec() - t0 > 80) break;
    }
    std::printf("NO_RESTRICT_KILL mode=%d best_o_flag=%d need_sep=%d\n", mode, best,
                need_sep);
    return 0;
}
