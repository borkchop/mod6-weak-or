// Sample binary quadratics and compute F3 origin degree of Z(q).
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
        if (A[r][c] != 1)
            for (int j = c; j < m; ++j) A[r][j] = (2 * A[r][j]) % 3;
        for (int i = 0; i < n; ++i) if (i != r && A[i][c]) {
            int f = A[i][c];
            for (int j = c; j < m; ++j) A[i][j] = (A[i][j] - f * A[r][j] % 3 + 3) % 3;
        }
        ++r;
    }
    return r;
}

static std::vector<int> monomials_upto(int N, int K) {
    std::vector<int> mons;
    for (int mask = 0; mask < (1 << N); ++mask)
        if (__builtin_popcount(mask) <= K) mons.push_back(mask);
    return mons;
}

static int origin_degree(const std::vector<int>& pts, int N, int maxd) {
    for (int K = 0; K <= maxd; ++K) {
        auto mons = monomials_upto(N, K);
        std::vector<std::vector<int>> A(pts.size(), std::vector<int>(mons.size() + 1));
        for (size_t i = 0; i < pts.size(); ++i) {
            for (size_t j = 0; j < mons.size(); ++j)
                A[i][j] = ((pts[i] & mons[j]) == mons[j]) ? 1 : 0;
            A[i][mons.size()] = (i == 0 ? 1 : 0);
        }
        // separator exists iff target column is in span of monomial columns
        std::vector<std::vector<int>> B(pts.size(), std::vector<int>(mons.size()));
        for (size_t i = 0; i < pts.size(); ++i)
            for (size_t j = 0; j < mons.size(); ++j) B[i][j] = A[i][j];
        int rB = rank_f3(B);
        int rA = rank_f3(A);
        if (rA == rB) return K;
    }
    return maxd + 1;
}

static int eval_q(int N, const std::vector<int>& lin, const std::vector<std::vector<int>>& A, int x) {
    int v = 0;
    for (int i = 0; i < N; ++i) if ((x >> i) & 1) v ^= lin[i];
    for (int i = 0; i < N; ++i) if ((x >> i) & 1)
        for (int j = i + 1; j < N; ++j) if ((x >> j) & 1) v ^= A[i][j];
    return v;
}

static std::vector<int> zeros_of(int N, const std::vector<int>& lin, const std::vector<std::vector<int>>& A) {
    std::vector<int> Z;
    Z.push_back(0);
    for (int x = 1; x < (1 << N); ++x)
        if (eval_q(N, lin, A, x) == 0) Z.push_back(x);
    return Z;
}

int main(int argc, char** argv) {
    int N = argc > 1 ? std::atoi(argv[1]) : 11;
    int samples = argc > 2 ? std::atoi(argv[2]) : 30;
    uint64_t seed = argc > 3 ? std::strtoull(argv[3], nullptr, 10) : 1;
    int maxd = 5;
    std::mt19937_64 rng(seed);
    int hist[8] = {0};
    int min_o = 99, max_o = 0;
    int n_le4 = 0;

    auto run_one = [&](const std::vector<int>& lin, const std::vector<std::vector<int>>& A, const char* tag) {
        auto Z = zeros_of(N, lin, A);
        int o = origin_degree(Z, N, maxd);
        min_o = std::min(min_o, o);
        max_o = std::max(max_o, o);
        if (o < 8) hist[o]++;
        if (o <= 4) {
            ++n_le4;
            std::cout << "LOW " << tag << " o=" << o << " |Z|=" << Z.size() << "\n";
        }
        return o;
    };

    // e2
    {
        std::vector<int> lin(N, 0);
        std::vector<std::vector<int>> A(N, std::vector<int>(N, 0));
        for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j) A[i][j] = A[j][i] = 1;
        int o = run_one(lin, A, "e2");
        std::cout << "e2 o=" << o << "\n";
    }
    // bent matching if even
    if (N % 2 == 0) {
        std::vector<int> lin(N, 0);
        std::vector<std::vector<int>> A(N, std::vector<int>(N, 0));
        for (int i = 0; i < N; i += 2) A[i][i + 1] = A[i + 1][i] = 1;
        int o = run_one(lin, A, "matching");
        std::cout << "matching o=" << o << "\n";
    }

    for (int s = 0; s < samples; ++s) {
        std::vector<int> lin(N);
        std::vector<std::vector<int>> A(N, std::vector<int>(N, 0));
        for (int i = 0; i < N; ++i) lin[i] = rng() & 1;
        for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j) {
            int bit = rng() & 1;
            A[i][j] = A[j][i] = bit;
        }
        run_one(lin, A, "rand");
    }
    std::cout << "N=" << N << " samples=" << samples << " min_o=" << min_o
              << " max_o=" << max_o << " n_le4=" << n_le4 << " hist=";
    for (int i = 0; i <= 6; ++i) std::cout << i << ":" << hist[i] << " ";
    std::cout << "\n";
    return 0;
}
