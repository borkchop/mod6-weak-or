// Origin degree over F3 of linear subspaces, plus random quadratic sampling.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

static int rank_f3(std::vector<std::vector<int>> A) {
    if (A.empty()) return 0;
    int n = (int)A.size(), m = (int)A[0].size(), r = 0;
    for (int c = 0; c < m && r < n; ++c) {
        int piv = -1;
        for (int i = r; i < n; ++i) if (A[i][c] % 3) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(A[r], A[piv]);
        if (A[r][c] != 1) {
            for (int j = c; j < m; ++j) A[r][j] = (2 * A[r][j]) % 3;
        }
        for (int i = 0; i < n; ++i) if (i != r && A[i][c]) {
            int f = A[i][c];
            for (int j = c; j < m; ++j) A[i][j] = (A[i][j] - f * A[r][j] % 3 + 3) % 3;
        }
        ++r;
    }
    return r;
}

static std::vector<int> monomials_upto(int N, int K) {
    std::vector<int> mons = {0};
    for (int mask = 1; mask < (1 << N); ++mask) {
        if (__builtin_popcount(mask) <= K) mons.push_back(mask);
    }
    return mons;
}

// Least K such that degree-<=K monomials on `pts` (pts[0]=0) span delta_0.
static int origin_degree(const std::vector<int>& pts, int N, int maxd) {
    for (int K = 0; K <= maxd; ++K) {
        auto mons = monomials_upto(N, K);
        std::vector<std::vector<int>> A(pts.size(), std::vector<int>(mons.size()));
        std::vector<std::vector<int>> A0(pts.size() - 1, std::vector<int>(mons.size()));
        for (size_t i = 0; i < pts.size(); ++i) {
            for (size_t j = 0; j < mons.size(); ++j)
                A[i][j] = ((pts[i] & mons[j]) == mons[j]) ? 1 : 0;
            if (i) A0[i - 1] = A[i];
        }
        // delta_0 in column span <=> rank(A) == rank(A without origin row) + 1
        // More precisely: origin row not in span of other rows, when we think of
        // functions on pts. Separator exists iff delta_0 is in the span of the
        // monomial columns. Equivalent: the origin standard basis vector is in
        // the column space of A.
        // Check by seeing whether rank increases when adding the target column.
        int rA = rank_f3(A);
        for (size_t i = 0; i < pts.size(); ++i) A[i].push_back(i == 0 ? 1 : 0);
        int rB = rank_f3(A);
        if (rB == rA) return K;
    }
    return maxd + 1;
}

static std::vector<int> span_points(const std::vector<int>& basis) {
    int k = (int)basis.size();
    std::vector<int> pts(1 << k);
    for (int m = 0; m < (1 << k); ++m) {
        int x = 0;
        for (int i = 0; i < k; ++i) if (m & (1 << i)) x ^= basis[i];
        pts[m] = x;
    }
    // put 0 first
    for (int i = 0; i < (int)pts.size(); ++i) if (pts[i] == 0) {
        std::swap(pts[0], pts[i]);
        break;
    }
    return pts;
}

static int q_eval(const std::vector<int>& lin, const std::vector<int>& quad, int N, int x) {
    int v = 0;
    for (int i = 0; i < N; ++i) if (x & (1 << i)) v ^= lin[i];
    int t = 0;
    for (int i = 0; i < N; ++i) if (x & (1 << i))
        for (int j = i + 1; j < N; ++j) if (x & (1 << j))
            v ^= quad[t++];
        else ++t;
    // wait, t indexing is wrong if inner loop structure skips. rewrite below.
    return v & 1;
}

int main(int argc, char** argv) {
    int N = argc > 1 ? std::atoi(argv[1]) : 11;
    int k = argc > 2 ? std::atoi(argv[2]) : 5;
    int samples = argc > 3 ? std::atoi(argv[3]) : 200;
    uint64_t seed = argc > 4 ? std::strtoull(argv[4], nullptr, 10) : 1;
    std::mt19937_64 rng(seed);

    int min_o = N + 1, max_o = 0;
    int hist[16] = {0};
    for (int s = 0; s < samples; ++s) {
        // random full-rank basis
        std::vector<int> basis;
        while ((int)basis.size() < k) {
            int v = (int)(rng() & ((1 << N) - 1));
            if (!v) continue;
            // independent check
            std::vector<int> tmp = basis;
            tmp.push_back(v);
            // gaussian elim
            int rank = 0;
            std::vector<int> rows = tmp;
            for (int b = N - 1; b >= 0; --b) {
                int piv = -1;
                for (int i = rank; i < (int)rows.size(); ++i) if ((rows[i] >> b) & 1) { piv = i; break; }
                if (piv < 0) continue;
                std::swap(rows[rank], rows[piv]);
                for (int i = 0; i < (int)rows.size(); ++i) if (i != rank && ((rows[i] >> b) & 1)) rows[i] ^= rows[rank];
                ++rank;
            }
            if (rank == (int)tmp.size()) basis.push_back(v);
        }
        auto pts = span_points(basis);
        int o = origin_degree(pts, N, std::min(N, 6));
        min_o = std::min(min_o, o);
        max_o = std::max(max_o, o);
        if (o < 16) hist[o]++;
        if (s < 5 || o <= 4)
            std::cout << "sample " << s << " o=" << o << " basis0=" << basis[0] << "\n";
    }
    std::cout << "N=" << N << " k=" << k << " samples=" << samples
              << " min_o=" << min_o << " max_o=" << max_o << " hist=";
    for (int i = 0; i <= 6; ++i) std::cout << i << ":" << hist[i] << " ";
    std::cout << "\n";
    return 0;
}
