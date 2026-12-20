// Minimize length among complete row orbits. No assumptions on input rank:
// avoiding weight zero on nonzero messages already forces full rank.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using i64 = std::int64_t;
using Row = std::array<i64, 5>;
i64 choose(int n, int j) {
    if (j < 0 || j > n)
        return 0;
    i64 v = 1;
    for (int i = 1; i <= j; ++i)
        v = v * (n + 1 - i) / i;
    return v;
}

struct Search {
    int M;
    i64 best = std::numeric_limits<i64>::max(), tests = 0;
    Row mult{}, answer{}, lengths{};
    int split = 0;
    std::vector<Row> weights;
    void visit(int j, i64 cost, int a) {
        if (cost >= best)
            return;
        if (j < 0) {
            ++tests;
            for (auto &v : weights) {
                i64 t = 0;
                for (int i = 0; i < 5; ++i)
                    t += mult[i] * v[i];
                if (t % M == 0)
                    return;
            }
            best = cost;
            answer = mult;
            split = a;
            return;
        }
        for (int i = 0; i < (lengths[j] ? M : 1); ++i) {
            mult[j] = i;
            visit(j - 1, cost + i * lengths[j], a);
        }
        mult[j] = 0;
    }
    void run(int n, int w) {
        if (w == 0) { // Two blocks of singletons and edges.
            for (int a = 1; a <= n / 2; ++a) {
                int b = n - a;
                weights.clear();
                lengths = {a, b, choose(a, 2), choose(b, 2), a * b};
                for (int i = 0; i <= a; ++i)
                    for (int k = 0; k <= b; ++k)
                        if (i + k)
                            weights.push_back(
                                {i, k, i * (a - i), k * (b - k), i * (b - k) + k * (a - i)});
                visit(4, 0, a);
            }
        } else { // Full symmetric group. Prioritize the forced 2-power slices.
            int p = M & -M;
            for (int j = 1; j <= w; ++j)
                lengths[j - 1] = choose(n, j);
            for (int first : {1, 0})
                for (int t = 1; t <= n; ++t) {
                    if ((t % p == 0) != first)
                        continue;
                    Row v{};
                    for (int j = 1; j <= w; ++j)
                        for (int i = 1; i <= j; i += 2)
                            v[j - 1] += choose(t, i) * choose(n - t, j - i);
                    weights.push_back(v);
                }
            visit(w - 1, 0, 0);
        }
        std::cout << M << " " << n << " " << w << " " << tests << " ";
        if (best == std::numeric_limits<i64>::max())
            std::cout << "none";
        else {
            std::cout << best << " " << split;
            for (auto x : answer)
                std::cout << " " << x;
        }
        std::cout << "\n";
    }
};

int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    int M = std::stoi(argv[1]), n = std::stoi(argv[2]), w = std::stoi(argv[3]);
    if (M < 2 || M > 48 || n < 1 || n > 200 || w < 0 || w > 5)
        return 2;
    Search search;
    search.M = M;
    search.run(n, w);
}
