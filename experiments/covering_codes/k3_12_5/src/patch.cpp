// Greedy free-word patch of a near covering, then optional restricted SA.
#include "k3_common.hpp"
#include <cstdio>
#include <random>

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 4) {
        std::fprintf(stderr, "usage: patch skeleton.txt targetM out [seconds]\n");
        return 2;
    }
    auto code = load_code(argv[1]);
    int target = std::atoi(argv[2]);
    std::string out = argv[3];
    double seconds = argc >= 5 ? std::atof(argv[4]) : 0;
    std::vector<uint8_t> cov(SPACE, 0);
    int uncovered = SPACE;
    auto add = [&](uint32_t c) {
        code.push_back(c);
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            if (!v) --uncovered;
            if (v < 255) ++v;
        }
    };
    // rebuild unique
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    auto base = code;
    code.clear();
    for (auto c : base) add(c);
    std::printf("patch start M=%zu uncovered=%d target=%d\n", code.size(), uncovered, target);

    std::mt19937_64 rng(1);
    while ((int)code.size() < target && uncovered > 0) {
        uint32_t best = 0;
        int bg = -1;
        // sample holes
        std::vector<uint32_t> holes;
        for (int x = 0; x < SPACE; ++x) if (!cov[x]) holes.push_back((uint32_t)x);
        int hs = std::min(30, (int)holes.size());
        for (int h = 0; h < hs; ++h) {
            uint32_t hole = holes[rng() % holes.size()];
            if (bg < 0 || true) {
                int g = 0;
                for (uint32_t z : holes) g += hamming(z, hole) <= R_COVER;
                if (g > bg) { bg = g; best = hole; }
            }
            for (int t = 0; t < 40; ++t) {
                uint32_t cand = ball_point(hole, (int)(rng() % BALL_VOL));
                int g = 0;
                for (uint32_t z : holes) g += hamming(z, cand) <= R_COVER;
                if (g > bg) { bg = g; best = cand; }
            }
        }
        bool dup = false;
        for (auto w : code) if (w == best) dup = true;
        if (dup) {
            best = holes[0];
        }
        add(best);
        std::printf("patch M=%zu uncovered=%d gain=%d\n", code.size(), uncovered, bg);
        std::fflush(stdout);
    }
    save_code(out, code);
    std::printf("patch end M=%zu uncovered=%d\n", code.size(), uncovered);
    (void)seconds;
    return uncovered == 0 && (int)code.size() <= target ? 0 : 1;
}
