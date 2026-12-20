// Hillclimb binary quadratics toward low F3 origin degree of Z(q).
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

static bool has_separator(const std::vector<int>& pts, int N, int K) {
    auto mons = monomials_upto(N, K);
    std::vector<std::vector<int>> B(pts.size(), std::vector<int>(mons.size()));
    std::vector<std::vector<int>> A(pts.size(), std::vector<int>(mons.size() + 1));
    for (size_t i = 0; i < pts.size(); ++i) {
        for (size_t j = 0; j < mons.size(); ++j) {
            int v = ((pts[i] & mons[j]) == mons[j]) ? 1 : 0;
            B[i][j] = v;
            A[i][j] = v;
        }
        A[i][mons.size()] = (i == 0 ? 1 : 0);
    }
    return rank_f3(A) == rank_f3(B);
}

static int origin_degree_cap(const std::vector<int>& pts, int N, int cap) {
    for (int K = 0; K <= cap; ++K) if (has_separator(pts, N, K)) return K;
    return cap + 1;
}

struct Quad {
    int N;
    std::vector<int> lin;
    std::vector<std::vector<int>> A;
};

static int eval_q(const Quad& q, int x) {
    int v = 0;
    for (int i = 0; i < q.N; ++i) if ((x >> i) & 1) v ^= q.lin[i];
    for (int i = 0; i < q.N; ++i) if ((x >> i) & 1)
        for (int j = i + 1; j < q.N; ++j) if ((x >> j) & 1) v ^= q.A[i][j];
    return v;
}

static std::vector<int> zeros_of(const Quad& q) {
    std::vector<int> Z{0};
    for (int x = 1; x < (1 << q.N); ++x) if (eval_q(q, x) == 0) Z.push_back(x);
    return Z;
}

int main(int argc, char** argv) {
    int N = argc > 1 ? std::atoi(argv[1]) : 11;
    int steps = argc > 2 ? std::atoi(argv[2]) : 80;
    uint64_t seed = argc > 3 ? std::strtoull(argv[3], nullptr, 10) : 1;
    std::mt19937_64 rng(seed);
    Quad q{N, std::vector<int>(N, 0), std::vector<std::vector<int>>(N, std::vector<int>(N, 0))};
    // start from e2
    for (int i = 0; i < N; ++i) for (int j = i + 1; j < N; ++j) q.A[i][j] = q.A[j][i] = 1;
    auto Z = zeros_of(q);
    int best = origin_degree_cap(Z, N, 5);
    int cur = best;
    std::cout << "start e2 o=" << cur << " |Z|=" << Z.size() << "\n";
    int n_le4 = (cur <= 4);
    for (int s = 0; s < steps; ++s) {
        Quad r = q;
        if (rng() & 1) {
            int i = rng() % N;
            r.lin[i] ^= 1;
        } else {
            int i = rng() % N, j = rng() % N;
            if (i == j) { --s; continue; }
            if (i > j) std::swap(i, j);
            r.A[i][j] ^= 1;
            r.A[j][i] ^= 1;
        }
        auto Zr = zeros_of(r);
        int o = origin_degree_cap(Zr, N, 5);
        if (o < cur || (o == cur && (rng() % 5 == 0)) || (o == cur + 1 && (rng() % 17 == 0))) {
            q = r;
            cur = o;
            Z = Zr;
        }
        if (cur < best) {
            best = cur;
            std::cout << "step " << s << " best_o=" << best << " |Z|=" << Z.size() << "\n";
        }
        if (cur <= 4) ++n_le4;
    }
    std::cout << "N=" << N << " best_o=" << best << " hits_le4=" << n_le4 << "\n";
    return best <= 4 ? 0 : 1;
}
