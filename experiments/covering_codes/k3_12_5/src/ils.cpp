// Iterated local search: downhill classic moves, then kick several words.
#include "k3_common.hpp"
#include <chrono>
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
    int private_of(int idx) const {
        int p = 0;
        for (int k = 0; k < BALL_VOL; ++k) p += cov[ball_point(code[idx], k)] == 1;
        return p;
    }
};

static void downhill(Cov& C, std::mt19937_64& rng, int steps) {
    for (int s = 0; s < steps && C.uncovered; ++s) {
        if (C.holes.empty()) return;
        uint32_t hole = (uint32_t)C.holes[rng() % C.holes.size()];
        int idx = (int)(rng() % C.code.size());
        // prefer low private
        for (int t = 0; t < 3; ++t) {
            int j = (int)(rng() % C.code.size());
            if (C.private_of(j) < C.private_of(idx)) idx = j;
        }
        uint32_t neu = ball_point(hole, (int)(rng() % BALL_VOL));
        if (C.contains(neu)) continue;
        uint32_t old = C.code[idx];
        int before = C.uncovered;
        C.replace_at(idx, neu);
        if (C.uncovered > before) C.replace_at(idx, old);
    }
}

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 6) {
        std::fprintf(stderr, "usage: ils code.txt M seconds seed out\n");
        return 2;
    }
    auto seed_code = load_code(argv[1]);
    int M = std::atoi(argv[2]);
    double seconds = std::atof(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string out = argv[5];
    std::mt19937_64 rng(seed);
    Cov C;
    for (auto w : seed_code) if ((int)C.code.size() < M && !C.contains(w)) C.add(w);
    while ((int)C.code.size() < M) {
        uint32_t w = (uint32_t)(rng() % SPACE);
        if (!C.contains(w)) C.add(w);
    }
    int best = C.uncovered;
    auto best_code = C.code;
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    std::printf("ils start M=%d unc=%d\n", M, C.uncovered);
    int kicks = 0;
    while (elapsed() < seconds && best > 0) {
        downhill(C, rng, 4000);
        if (C.uncovered < best) {
            best = C.uncovered;
            best_code = C.code;
            std::printf("ils improve unc=%d kicks=%d t=%.2fs\n", best, kicks, elapsed());
            std::fflush(stdout);
            if (!best) {
                save_code(out, C.code);
                std::printf("FOUND\n");
                return 0;
            }
        }
        // kick
        ++kicks;
        int nk = 3 + (int)(rng() % 6);
        for (int k = 0; k < nk && !C.holes.empty(); ++k) {
            int idx = (int)(rng() % C.code.size());
            uint32_t hole = (uint32_t)C.holes[rng() % C.holes.size()];
            uint32_t neu = ball_point(hole, (int)(rng() % BALL_VOL));
            if (!C.contains(neu)) C.replace_at(idx, neu);
        }
        if (C.uncovered > best + 400) {
            Cov R;
            for (auto w : best_code) R.add(w);
            C = std::move(R);
        }
        if (kicks % 20 == 0) {
            std::printf("ils heartbeat best=%d unc=%d kicks=%d t=%.1fs\n", best, C.uncovered, kicks, elapsed());
            std::fflush(stdout);
        }
    }
    save_code(out + ".best", best_code);
    std::printf("ils end best=%d\n", best);
    return best == 0 ? 0 : 1;
}
