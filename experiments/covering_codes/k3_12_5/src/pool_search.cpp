// Select M words from a candidate pool by greedy coverage then restricted SA.
#include "k3_common.hpp"
#include <chrono>
#include <cstdio>
#include <random>

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 6) {
        std::fprintf(stderr, "usage: pool_search pool.txt M seconds seed out\n");
        return 2;
    }
    auto pool = load_code(argv[1]);
    int M = std::atoi(argv[2]);
    double seconds = std::atof(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string out = argv[5];
    std::mt19937_64 rng(seed);

    std::vector<uint8_t> cov(SPACE, 0);
    int uncovered = SPACE;
    auto add = [&](uint32_t c) {
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            if (!v) --uncovered;
            if (v < 255) ++v;
        }
    };
    auto rem = [&](uint32_t c) {
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            --v;
            if (!v) ++uncovered;
        }
    };
    auto gain = [&](uint32_t c) {
        int g = 0;
        for (int k = 0; k < BALL_VOL; ++k) g += cov[ball_point(c, k)] == 0;
        return g;
    };

    std::vector<char> used(pool.size(), 0);
    std::vector<int> chosen;
    while ((int)chosen.size() < M) {
        int best = -1, bg = -1;
        for (int i = 0; i < (int)pool.size(); ++i) if (!used[i]) {
            int g = gain(pool[i]);
            if (g > bg) { bg = g; best = i; }
        }
        if (best < 0) break;
        used[best] = 1;
        chosen.push_back(best);
        add(pool[best]);
    }
    int best_unc = uncovered;
    auto best_chosen = chosen;
    std::printf("pool Mpool=%zu M=%d greedy_unc=%d\n", pool.size(), M, uncovered);
    std::fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    double T = 6.0;
    long long steps = 0;
    while (elapsed() < seconds && best_unc > 0) {
        ++steps;
        int a = (int)(rng() % chosen.size());
        int b = (int)(rng() % pool.size());
        if (used[b]) continue;
        int old = chosen[a];
        int before = uncovered;
        rem(pool[old]);
        add(pool[b]);
        int after = uncovered;
        bool accept = after <= before ||
            std::uniform_real_distribution<double>(0, 1)(rng) < std::exp(-(after - before) / T);
        if (accept) {
            used[old] = 0; used[b] = 1; chosen[a] = b;
            if (after < best_unc) {
                best_unc = after;
                best_chosen = chosen;
                std::printf("pool improve unc=%d t=%.2fs\n", best_unc, elapsed());
                std::fflush(stdout);
            }
        } else {
            rem(pool[b]);
            add(pool[old]);
        }
        if ((steps & 2047) == 0) { T *= 0.997; if (T < 0.1) T = 3.0; }
    }
    std::vector<uint32_t> code;
    for (int i : best_chosen) code.push_back(pool[i]);
    save_code(out, code);
    std::printf("pool end best=%d\n", best_unc);
    return best_unc == 0 ? 0 : 1;
}
