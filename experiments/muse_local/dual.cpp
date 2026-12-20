// Read n s max_width followed by s rows as lists: size index ... (zero-based).
// Emit the exact dual histogram. Python performs the big integer transform.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>

using Mask = __uint128_t;

int main() {
    int n, s, width;
    if (!(std::cin >> n >> s >> width) || n < 1 || s < n || s > 128 || s - n > 28 || width < 1)
        return 2;
    std::vector<Mask> pivot(n), comb(n), dual;
    for (int j = 0; j < s; ++j) {
        int w;
        if (!(std::cin >> w) || w < 0 || w > width)
            return 2;
        Mask x = 0, y = Mask(1) << j;
        for (int k = 0; k < w; ++k) {
            int i;
            if (!(std::cin >> i) || i < 0 || i >= n || (x >> i & 1))
                return 2;
            x |= Mask(1) << i;
        }
        // A dependency in the original rows is a word of ker G^t.
        for (int i = 0; i < n; ++i)
            if (x >> i & 1) {
                if (!pivot[i]) {
                    pivot[i] = x;
                    comb[i] = y;
                    break;
                }
                x ^= pivot[i];
                y ^= comb[i];
            }
        if (!x)
            dual.push_back(y);
    }
    if (int(dual.size()) != s - n) {
        std::cerr << "rank deficient\n";
        return 1;
    }
    const unsigned end = 1u << dual.size();
    const unsigned threads =
        std::min({8u, end, std::max(1u, std::thread::hardware_concurrency())});
    std::vector<std::vector<uint64_t>> hist(threads, std::vector<uint64_t>(s + 1));
    std::vector<std::thread> jobs;
    for (unsigned t = 0; t < threads; ++t)
        jobs.emplace_back([&, t] {
            unsigned start = end * t / threads, limit = end * (t + 1) / threads;
            Mask v = 0;
            for (unsigned m = start ^ (start >> 1); m; m &= m - 1)
                v ^= dual[__builtin_ctz(m)];
            auto &b = hist[t];
            for (unsigned j = start; j < limit; ++j) {
                ++b[__builtin_popcountll(uint64_t(v)) +
                    __builtin_popcountll(uint64_t(v >> 64))];
                if (j + 1 < limit)
                    v ^= dual[__builtin_ctz(j + 1)];
            }
        });
    for (auto &job : jobs)
        job.join();
    for (int i = 0; i <= s; ++i) {
        uint64_t z = 0;
        for (auto &b : hist)
            z += b[i];
        std::cout << z << " ";
    }
    std::cout << "\n";
}
