// Focused repair of a near covering: exhaustive sampled 1-swaps and 2-swaps
// around the current holes. Used after dropping words from the 54-code.

#include "k3_common.hpp"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <random>
#include <unordered_set>

static double now_sec() {
    using Clock = std::chrono::steady_clock;
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

struct Cov {
    std::vector<uint8_t> cov;
    std::vector<uint32_t> code;
    std::vector<int> holes;
    std::vector<int> hole_pos;
    int uncovered = SPACE;
    Cov() : cov(SPACE, 0), hole_pos(SPACE, -1) {
        for (int i = 0; i < SPACE; ++i) {
            holes.push_back(i);
            hole_pos[i] = i;
        }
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
            if (v == 0) { --uncovered; del_hole((int)x); }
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
            if (v == 0) { ++uncovered; add_hole((int)x); }
        }
        code[idx] = neu;
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(neu, k);
            uint8_t& v = cov[x];
            if (v == 0) { --uncovered; del_hole((int)x); }
            if (v < 255) ++v;
        }
    }
    bool contains(uint32_t c) const {
        for (auto w : code) if (w == c) return true;
        return false;
    }
    int private_of(int idx) const {
        int p = 0;
        uint32_t c = code[idx];
        for (int k = 0; k < BALL_VOL; ++k) p += cov[ball_point(c, k)] == 1;
        return p;
    }
};

static int delta_replace(const Cov& C, int idx, uint32_t neu) {
    uint32_t old = C.code[idx];
    if (old == neu) return 0;
    int delta = 0;
    for (int k = 0; k < BALL_VOL; ++k) {
        uint32_t x = ball_point(old, k);
        if (C.cov[x] == 1 && hamming(x, neu) > R_COVER) ++delta;
    }
    for (int k = 0; k < BALL_VOL; ++k) {
        uint32_t x = ball_point(neu, k);
        if (C.cov[x] == 0 && hamming(x, old) > R_COVER) --delta;
    }
    return delta;
}

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 5) {
        std::fprintf(stderr, "usage: repair code.txt seconds seed out\n");
        return 2;
    }
    auto code = load_code(argv[1]);
    double seconds = std::atof(argv[2]);
    uint64_t seed = std::strtoull(argv[3], nullptr, 10);
    std::string out = argv[4];
    std::mt19937_64 rng(seed);
    Cov C;
    for (auto w : code) if (!C.contains(w)) C.add(w);
    int best = C.uncovered;
    auto best_code = C.code;
    double t0 = now_sec();
    std::printf("repair start M=%zu uncovered=%d\n", C.code.size(), C.uncovered);
    std::fflush(stdout);

    long long evals = 0;
    int rounds = 0;
    while (now_sec() < t0 + seconds && best > 0) {
        ++rounds;
        int improved = 0;
        // 1-swap: for sampled holes, try moving a low-private word onto a
        // centre in the hole ball.
        std::vector<int> order(C.code.size());
        for (int i = 0; i < (int)order.size(); ++i) order[i] = i;
        std::sort(order.begin(), order.end(), [&](int a, int b) {
            return C.private_of(a) < C.private_of(b);
        });
        int word_lim = std::min(12, (int)order.size());
        auto holes_snap = C.holes;
        std::shuffle(holes_snap.begin(), holes_snap.end(), rng);
        int hole_lim = std::min(40, (int)holes_snap.size());
        for (int hi = 0; hi < hole_lim && best > 0; ++hi) {
            uint32_t hole = (uint32_t)holes_snap[hi];
            for (int wi = 0; wi < word_lim; ++wi) {
                int idx = order[wi];
                // sample centres in the hole ball
                for (int t = 0; t < 60; ++t) {
                    uint32_t neu = (t == 0) ? hole : ball_point(hole, (int)(rng() % BALL_VOL));
                    if (C.contains(neu)) continue;
                    int d = delta_replace(C, idx, neu);
                    ++evals;
                    if (d < 0) {
                        C.replace_at(idx, neu);
                        if (C.uncovered < best) {
                            best = C.uncovered;
                            best_code = C.code;
                            std::printf("repair improve uncovered=%d t=%.2fs evals=%lld\n",
                                        best, now_sec() - t0, evals);
                            std::fflush(stdout);
                            if (best == 0) {
                                save_code(out, C.code);
                                std::printf("FOUND M=%zu\n", C.code.size());
                                return 0;
                            }
                        }
                        improved = 1;
                        goto next_round;
                    }
                }
            }
        }
        next_round:
        if (!improved) {
            // random kick from best
            while (!C.code.empty()) {
                // remove last by replacing with dummy then... use replace? 
                // Cov has no remove; rebuild.
                break;
            }
            Cov R;
            for (auto w : best_code) R.add(w);
            C = std::move(R);
            int kicks = 1 + (int)(rng() % 3);
            for (int k = 0; k < kicks && !C.holes.empty(); ++k) {
                int idx = (int)(rng() % C.code.size());
                uint32_t hole = (uint32_t)C.holes[rng() % C.holes.size()];
                uint32_t neu = ball_point(hole, (int)(rng() % BALL_VOL));
                if (!C.contains(neu)) C.replace_at(idx, neu);
            }
        }
        if (rounds % 5 == 0) {
            std::printf("repair heartbeat best=%d unc=%d rounds=%d evals=%lld t=%.1fs\n",
                        best, C.uncovered, rounds, evals, now_sec() - t0);
            std::fflush(stdout);
        }
    }
    save_code(std::string(out) + ".best", best_code);
    std::printf("repair end best=%d\n", best);
    return best == 0 ? 0 : 1;
}
