// Fast ruin-and-recreate LNS for M-word ternary covers of radius 5.
#include "k3_common.hpp"
#include <chrono>
#include <cstdio>
#include <random>

struct Cov {
    std::vector<uint8_t> cov;
    std::vector<uint32_t> code;
    int uncovered = SPACE;
    Cov() : cov(SPACE, 0) {}
    void add(uint32_t c) {
        code.push_back(c);
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            if (!v) --uncovered;
            if (v < 255) ++v;
        }
    }
    void remove_at(int idx) {
        uint32_t c = code[idx];
        code[idx] = code.back();
        code.pop_back();
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            --v;
            if (!v) ++uncovered;
        }
    }
    bool contains(uint32_t c) const {
        for (auto w : code) if (w == c) return true;
        return false;
    }
    int private_of(int idx) const {
        int p = 0;
        for (int k = 0; k < BALL_VOL; ++k) p += cov[ball_point(code[idx], k)] == 1;
        return p;
    }
    int gain(uint32_t c) const {
        int g = 0;
        for (int k = 0; k < BALL_VOL; ++k) g += cov[ball_point(c, k)] == 0;
        return g;
    }
};

static uint32_t best_patch_word(const Cov& C, std::mt19937_64& rng) {
    std::vector<uint32_t> holes;
    holes.reserve(C.uncovered);
    for (int x = 0; x < SPACE; ++x) if (!C.cov[x]) holes.push_back((uint32_t)x);
    uint32_t best = holes.empty() ? 0 : holes[0];
    int bg = -1;
    int hs = std::min(24, (int)holes.size());
    for (int h = 0; h < hs; ++h) {
        uint32_t hole = holes[rng() % holes.size()];
        int g = C.gain(hole);
        if (g > bg && !C.contains(hole)) { bg = g; best = hole; }
        for (int t = 0; t < 30; ++t) {
            uint32_t cand = ball_point(hole, (int)(rng() % BALL_VOL));
            if (C.contains(cand)) continue;
            g = C.gain(cand);
            if (g > bg) { bg = g; best = cand; }
        }
    }
    return best;
}

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 6) {
        std::fprintf(stderr, "usage: lns code.txt targetM seconds seed out [ruin]\n");
        return 2;
    }
    auto seed_code = load_code(argv[1]);
    int target = std::atoi(argv[2]);
    double seconds = std::atof(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string out = argv[5];
    int ruin = argc >= 7 ? std::atoi(argv[6]) : 4;
    std::mt19937_64 rng(seed);

    Cov C;
    for (auto w : seed_code) if (!C.contains(w)) C.add(w);
    while ((int)C.code.size() > target) {
        int worst = 0, wp = 1e9;
        for (int i = 0; i < (int)C.code.size(); ++i) {
            int p = C.private_of(i);
            if (p < wp) { wp = p; worst = i; }
        }
        C.remove_at(worst);
    }
    int best = C.uncovered;
    auto best_code = C.code;
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    std::printf("lns start M=%zu unc=%d target=%d ruin=%d\n", C.code.size(), C.uncovered, target, ruin);
    std::fflush(stdout);
    int it = 0;
    while (elapsed() < seconds && best > 0) {
        ++it;
        auto snap = C.code;
        int r = std::min(ruin, (int)C.code.size());
        // remove r low-private words, with noise
        for (int k = 0; k < r; ++k) {
            int idx = (int)(rng() % C.code.size());
            int besti = idx, bp = C.private_of(idx);
            for (int t = 0; t < 5; ++t) {
                int j = (int)(rng() % C.code.size());
                int p = C.private_of(j);
                if (p < bp) { bp = p; besti = j; }
            }
            C.remove_at(besti);
        }
        while ((int)C.code.size() < target) {
            uint32_t w = best_patch_word(C, rng);
            if (C.contains(w)) {
                do { w = (uint32_t)(rng() % SPACE); } while (C.contains(w));
            }
            C.add(w);
        }
        if (C.uncovered <= best) {
            if (C.uncovered < best) {
                best = C.uncovered;
                best_code = C.code;
                std::printf("lns improve unc=%d it=%d t=%.2fs\n", best, it, elapsed());
                std::fflush(stdout);
                if (best == 0) {
                    save_code(out, C.code);
                    std::printf("FOUND M=%d\n", target);
                    return 0;
                }
            } else {
                best_code = C.code;  // plateau move
            }
        } else {
            while (!C.code.empty()) C.remove_at((int)C.code.size() - 1);
            for (auto w : best_code) C.add(w);
        }
        if (it % 2 == 0) {
            std::printf("lns heartbeat best=%d unc=%d it=%d t=%.1fs\n", best, C.uncovered, it, elapsed());
            std::fflush(stdout);
        }
        (void)snap;
    }
    save_code(out + ".best", best_code);
    std::printf("lns end best=%d\n", best);
    return best == 0 ? 0 : 1;
}
