// Classic covering-code SA: pick a hole, move a codeword into its ball.
#include "k3_common.hpp"
#include <chrono>
#include <cmath>
#include <cstdio>
#include <random>

struct Cov {
    std::vector<uint8_t> cov;
    std::vector<uint32_t> code;
    std::vector<int> holes, hole_pos;
    int uncovered = SPACE;
    Cov() : cov(SPACE, 0), hole_pos(SPACE, -1) {
        for (int i = 0; i < SPACE; ++i) { holes.push_back(i); hole_pos[i] = i; }
    }
    void add_hole(int x) { hole_pos[x] = (int)holes.size(); holes.push_back(x); }
    void del_hole(int x) {
        int p = hole_pos[x], y = holes.back();
        holes[p] = y; hole_pos[y] = p; holes.pop_back(); hole_pos[x] = -1;
    }
    void add(uint32_t c) {
        code.push_back(c);
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(c, k);
            uint8_t& v = cov[x];
            if (!v) { --uncovered; del_hole((int)x); }
            if (v < 255) ++v;
        }
    }
    void replace_at(int idx, uint32_t neu) {
        uint32_t old = code[idx];
        if (old == neu) return;
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(old, k);
            uint8_t& v = cov[x];
            --v;
            if (!v) { ++uncovered; add_hole((int)x); }
        }
        code[idx] = neu;
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(neu, k);
            uint8_t& v = cov[x];
            if (!v) { --uncovered; del_hole((int)x); }
            if (v < 255) ++v;
        }
    }
    bool contains(uint32_t c) const {
        for (auto w : code) if (w == c) return true;
        return false;
    }
};

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 5) {
        std::fprintf(stderr, "usage: classic_sa M seconds seed out [code.txt]\n");
        return 2;
    }
    int M = std::atoi(argv[1]);
    double seconds = std::atof(argv[2]);
    uint64_t seed = std::strtoull(argv[3], nullptr, 10);
    std::string out = argv[4];
    std::mt19937_64 rng(seed);
    Cov C;
    if (argc >= 6) {
        auto s = load_code(argv[5]);
        for (auto w : s) if ((int)C.code.size() < M && !C.contains(w)) C.add(w);
    }
    while ((int)C.code.size() < M) {
        uint32_t w = C.holes.empty() ? (uint32_t)(rng() % SPACE)
                                     : (uint32_t)C.holes[rng() % C.holes.size()];
        if (!C.holes.empty()) w = ball_point(w, (int)(rng() % BALL_VOL));
        if (!C.contains(w)) C.add(w);
    }
    int best = C.uncovered;
    auto best_code = C.code;
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    std::printf("classic start M=%d unc=%d\n", M, C.uncovered);
    std::fflush(stdout);
    double T = (argc >= 7) ? std::atof(argv[6]) : 8.0;
    long long steps = 0, acc = 0;
    double last = 0;
    while (elapsed() < seconds && best > 0) {
        ++steps;
        if (C.holes.empty()) break;
        uint32_t hole = (uint32_t)C.holes[rng() % C.holes.size()];
        int idx = (int)(rng() % C.code.size());
        uint32_t neu = ball_point(hole, (int)(rng() % BALL_VOL));
        if (C.contains(neu)) continue;
        uint32_t old = C.code[idx];
        int before = C.uncovered;
        C.replace_at(idx, neu);
        int after = C.uncovered;
        int delta = after - before;
        bool accept = delta <= 0 ||
            std::uniform_real_distribution<double>(0, 1)(rng) < std::exp(-delta / T);
        if (accept) {
            ++acc;
            if (after < best) {
                best = after;
                best_code = C.code;
                std::printf("classic improve unc=%d t=%.2fs steps=%lld\n", best, elapsed(), steps);
                std::fflush(stdout);
                if (best == 0) {
                    save_code(out, C.code);
                    std::printf("FOUND M=%d\n", M);
                    return 0;
                }
            }
        } else {
            C.replace_at(idx, old);
        }
        if ((steps & 4095) == 0) {
            T *= 0.9993;
            if (T < 0.15) T = 4.0;
            // occasional restart from best
            if (C.uncovered > best + 30) {
                while (!C.code.empty()) {
                    // rebuild
                    break;
                }
                Cov R;
                for (auto w : best_code) R.add(w);
                C = std::move(R);
            }
        }
        if (elapsed() - last > 5) {
            std::printf("classic heartbeat unc=%d best=%d steps=%lld acc=%lld t=%.1fs\n",
                        C.uncovered, best, steps, acc, elapsed());
            std::fflush(stdout);
            last = elapsed();
        }
    }
    save_code(out + ".best", best_code);
    std::printf("classic end best=%d steps=%lld\n", best, steps);
    return best == 0 ? 0 : 1;
}
