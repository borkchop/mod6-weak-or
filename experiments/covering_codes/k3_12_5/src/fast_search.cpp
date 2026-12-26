// Fast unrestricted / orbit / seeded search for a ternary covering code
// of length 12 and radius 5. Uses in-place replace + undo, LAHC, and
// hole-focused relocation. Independent of verify_bfs.cpp and verify.py.

#include "k3_common.hpp"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <random>
#include <unordered_set>

using Clock = std::chrono::steady_clock;
static double now_sec() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

struct FastCover {
    std::vector<uint8_t> cov;
    std::vector<uint32_t> code;
    std::vector<int> holes;
    std::vector<int> hole_pos;
    int uncovered = SPACE;

    FastCover() : cov(SPACE, 0), hole_pos(SPACE, -1) {
        holes.reserve(SPACE);
        for (int i = 0; i < SPACE; ++i) {
            holes.push_back(i);
            hole_pos[i] = i;
        }
    }

    void add_hole(int x) {
        hole_pos[x] = (int)holes.size();
        holes.push_back(x);
    }
    void del_hole(int x) {
        int p = hole_pos[x];
        int y = holes.back();
        holes[p] = y;
        hole_pos[y] = p;
        holes.pop_back();
        hole_pos[x] = -1;
    }

    void add(uint32_t c) {
        code.push_back(c);
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(c, k);
            uint8_t& v = cov[x];
            if (v == 0) {
                --uncovered;
                del_hole((int)x);
            }
            if (v < 255) ++v;
        }
    }

    void remove_at(int idx) {
        uint32_t c = code[idx];
        code[idx] = code.back();
        code.pop_back();
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(c, k);
            uint8_t& v = cov[x];
            --v;
            if (v == 0) {
                ++uncovered;
                add_hole((int)x);
            }
        }
    }

    void replace_at(int idx, uint32_t neu) {
        uint32_t old = code[idx];
        if (old == neu) return;
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(old, k);
            uint8_t& v = cov[x];
            --v;
            if (v == 0) {
                ++uncovered;
                add_hole((int)x);
            }
        }
        code[idx] = neu;
        for (int k = 0; k < BALL_VOL; ++k) {
            uint32_t x = ball_point(neu, k);
            uint8_t& v = cov[x];
            if (v == 0) {
                --uncovered;
                del_hole((int)x);
            }
            if (v < 255) ++v;
        }
    }

    int find(uint32_t c) const {
        for (int i = 0; i < (int)code.size(); ++i) if (code[i] == c) return i;
        return -1;
    }
    bool contains(uint32_t c) const { return find(c) >= 0; }

    int private_of_idx(int idx) const {
        uint32_t c = code[idx];
        int p = 0;
        for (int k = 0; k < BALL_VOL; ++k) p += cov[ball_point(c, k)] == 1;
        return p;
    }

    int gain_if_added(uint32_t c) const {
        int g = 0;
        if (uncovered <= 12000) {
            for (int h : holes) g += hamming((uint32_t)h, c) <= R_COVER;
            return g;
        }
        for (int k = 0; k < BALL_VOL; ++k) g += cov[ball_point(c, k)] == 0;
        return g;
    }

    uint32_t random_hole(std::mt19937_64& rng) const {
        if (holes.empty()) return 0;
        return (uint32_t)holes[rng() % holes.size()];
    }
};

static uint32_t rand_word(std::mt19937_64& rng) {
    return (uint32_t)(rng() % SPACE);
}

static uint32_t flip_coords(uint32_t w, int nflips, std::mt19937_64& rng) {
    uint8_t d[N];
    for (int i = 0; i < N; ++i) d[i] = DIG[w][i];
    for (int t = 0; t < nflips; ++t) {
        int p = (int)(rng() % N);
        d[p] = MOD3[d[p] + 1 + (int)(rng() % 2)];
    }
    return pack_digits(d);
}

static std::vector<uint32_t> known54() {
    std::vector<std::string> seeds = {"001122220000", "100221020000"};
    std::vector<std::string> gens = {"200121112100", "111101021010", "021112122001"};
    std::vector<uint32_t> G;
    for (auto& g : gens) G.push_back(parse_word(g));
    std::vector<uint32_t> code;
    for (auto& s : seeds) {
        uint32_t seed = parse_word(s);
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                for (int c = 0; c < 3; ++c) {
                    uint32_t w = seed;
                    w = add_words(w, scale_word(G[0], a));
                    w = add_words(w, scale_word(G[1], b));
                    w = add_words(w, scale_word(G[2], c));
                    code.push_back(w);
                }
    }
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return code;
}

static std::vector<uint32_t> one_coset27() {
    auto all = known54();
    // First 27 in the expansion order are the first seed's coset; rebuild.
    std::vector<std::string> gens = {"200121112100", "111101021010", "021112122001"};
    std::vector<uint32_t> G;
    for (auto& g : gens) G.push_back(parse_word(g));
    uint32_t seed = parse_word("001122220000");
    std::vector<uint32_t> code;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c) {
                uint32_t w = seed;
                w = add_words(w, scale_word(G[0], a));
                w = add_words(w, scale_word(G[1], b));
                w = add_words(w, scale_word(G[2], c));
                code.push_back(w);
            }
    (void)all;
    return code;
}

static std::vector<uint32_t> golay_words() {
    uint8_t G[6][12] = {
        {1,0,0,0,0,0, 0,1,1,1,1,1},
        {0,1,0,0,0,0, 1,0,1,2,2,1},
        {0,0,1,0,0,0, 1,1,0,1,2,2},
        {0,0,0,1,0,0, 1,2,1,0,1,2},
        {0,0,0,0,1,0, 1,2,2,1,0,1},
        {0,0,0,0,0,1, 1,1,2,2,1,0},
    };
    std::vector<uint32_t> words;
    for (int mask = 0; mask < 729; ++mask) {
        int t = mask;
        uint8_t d[N] = {0};
        for (int r = 0; r < 6; ++r) {
            int c = t % 3; t /= 3;
            if (!c) continue;
            for (int i = 0; i < N; ++i) d[i] = MOD3[d[i] + (G[r][i] * c) % 3];
        }
        words.push_back(pack_digits(d));
    }
    return words;
}

static void greedy_fill(FastCover& C, int M, std::mt19937_64& rng) {
    while ((int)C.code.size() < M) {
        uint32_t best = rand_word(rng);
        int bestg = -1;
        if (!C.holes.empty()) {
            // Sample candidate centres from balls around several holes.
            int trials = 0;
            int hole_samples = std::min(8, (int)C.holes.size());
            for (int h = 0; h < hole_samples; ++h) {
                uint32_t hole = C.random_hole(rng);
                for (int t = 0; t < 24; ++t) {
                    uint32_t cand = ball_point(hole, (int)(rng() % BALL_VOL));
                    if (C.contains(cand)) continue;
                    int g = C.gain_if_added(cand);
                    if (g > bestg) { bestg = g; best = cand; }
                    ++trials;
                }
                if (!C.contains(hole)) {
                    int g = C.gain_if_added(hole);
                    if (g > bestg) { bestg = g; best = hole; }
                }
            }
        }
        for (int s = 0; s < 40; ++s) {
            uint32_t cand = rand_word(rng);
            if (C.contains(cand)) continue;
            int g = C.gain_if_added(cand);
            if (g > bestg) { bestg = g; best = cand; }
        }
        if (C.contains(best)) {
            do { best = rand_word(rng); } while (C.contains(best));
        }
        C.add(best);
    }
}

static int pick_low_private(FastCover& C, std::mt19937_64& rng) {
    int M = (int)C.code.size();
    int best = (int)(rng() % M);
    int bp = C.private_of_idx(best);
    for (int t = 0; t < 6; ++t) {
        int i = (int)(rng() % M);
        int p = C.private_of_idx(i);
        if (p < bp) { bp = p; best = i; }
    }
    return best;
}

static uint32_t best_center_for_holes(FastCover& C, std::mt19937_64& rng, int samples) {
    uint32_t best = C.random_hole(rng);
    int bestg = C.gain_if_added(best);
    int hs = std::min(4, (int)C.holes.size());
    for (int h = 0; h < hs; ++h) {
        uint32_t hole = C.random_hole(rng);
        if (!C.contains(hole)) {
            int g = C.gain_if_added(hole);
            if (g > bestg) { bestg = g; best = hole; }
        }
        for (int t = 0; t < samples; ++t) {
            uint32_t cand = ball_point(hole, (int)(rng() % BALL_VOL));
            if (C.contains(cand)) continue;
            int g = C.gain_if_added(cand);
            if (g > bestg) { bestg = g; best = cand; }
        }
    }
    return best;
}

static int search(int M, uint64_t seed, double seconds, const std::string& out,
                  const std::string& seed_kind, bool orbit_mode,
                  const std::vector<uint32_t>& extra_seed) {
    std::mt19937_64 rng(seed);
    FastCover C;
    auto add_unique = [&](uint32_t w) {
        if ((int)C.code.size() >= M) return;
        if (!C.contains(w)) C.add(w);
        if (orbit_mode) {
            uint32_t nw = neg_word(w);
            if (nw != w && !C.contains(nw) && (int)C.code.size() < M) C.add(nw);
        }
    };

    if (!extra_seed.empty()) {
        for (auto w : extra_seed) add_unique(w);
    } else if (seed_kind == "drop" || seed_kind == "repair") {
        auto base = known54();
        // Keep the M words with largest private coverage in the 54-code.
        FastCover tmp;
        for (auto w : base) tmp.add(w);
        std::vector<std::pair<int, uint32_t>> rank;
        for (int i = 0; i < (int)tmp.code.size(); ++i)
            rank.push_back({tmp.private_of_idx(i), tmp.code[i]});
        std::shuffle(rank.begin(), rank.end(), rng);
        std::stable_sort(rank.begin(), rank.end(),
                         [](auto& a, auto& b) { return a.first > b.first; });
        for (int i = 0; i < M && i < (int)rank.size(); ++i) add_unique(rank[i].second);
    } else if (seed_kind == "coset") {
        for (auto w : one_coset27()) add_unique(w);
    } else if (seed_kind == "golay") {
        auto G = golay_words();
        std::shuffle(G.begin(), G.end(), rng);
        for (auto w : G) {
            if ((int)C.code.size() >= M) break;
            add_unique(w);
        }
    } else if (seed_kind == "known54") {
        for (auto w : known54()) add_unique(w);
    }

    greedy_fill(C, M, rng);
    while ((int)C.code.size() > M) C.remove_at((int)C.code.size() - 1);

    int best = C.uncovered;
    auto best_code = C.code;
    double t0 = now_sec();
    std::printf("start kind=%s orbit=%d M=%d uncovered=%d\n",
                seed_kind.c_str(), (int)orbit_mode, M, C.uncovered);
    std::fflush(stdout);

    const int L = 64;
    std::vector<int> hist(L, C.uncovered);
    long long steps = 0, acc = 0;
    double last_log = t0;
    bool tight = seed_kind == "repair" || seed_kind == "drop";
    double T = tight ? 3.0 : 18.0;
    int stall = 0;
    int accept_cap = tight ? 8 : 80;

    auto consider_best = [&]() {
        if (C.uncovered < best) {
            best = C.uncovered;
            best_code = C.code;
            stall = 0;
            std::printf("improve M=%d uncovered=%d t=%.2fs steps=%lld\n",
                        M, best, now_sec() - t0, steps);
            std::fflush(stdout);
            if (best == 0) {
                save_code(out, C.code);
                std::printf("FOUND M=%d uncovered=0 wrote %s\n", M, out.c_str());
                std::fflush(stdout);
            }
        }
    };
    consider_best();

    while (now_sec() < t0 + seconds && best > 0) {
        ++steps;
        int v = (int)(steps % L);
        int idx;
        uint32_t neu;
        int move = (int)(rng() % 10);
        if (move < 5 && !C.holes.empty()) {
            idx = pick_low_private(C, rng);
            uint32_t hole = C.random_hole(rng);
            neu = ball_point(hole, (int)(rng() % BALL_VOL));
        } else if (move < 7 && !C.holes.empty()) {
            idx = pick_low_private(C, rng);
            neu = best_center_for_holes(C, rng, 8);
        } else if (move < 9) {
            idx = (int)(rng() % C.code.size());
            neu = flip_coords(C.code[idx], 1 + (int)(rng() % 3), rng);
        } else {
            idx = (int)(rng() % C.code.size());
            neu = rand_word(rng);
        }
        if (C.contains(neu) || neu == C.code[idx]) continue;

        if (orbit_mode) {
            // Replace a {c,2c} pair when present.
            uint32_t old = C.code[idx];
            uint32_t old2 = neg_word(old);
            int idx2 = C.find(old2);
            auto snap = C.code;
            int before = C.uncovered;
            C.replace_at(idx, neu);
            uint32_t neu2 = neg_word(neu);
            if (idx2 >= 0 && old2 != old) {
                // idx2 may have changed if we used swap-remove; replace_at keeps indices.
                idx2 = C.find(old2);
                if (idx2 >= 0 && neu2 != neu && !C.contains(neu2)) C.replace_at(idx2, neu2);
            } else if (neu2 != neu && !C.contains(neu2) && (int)C.code.size() < M) {
                C.add(neu2);
            }
            int after = C.uncovered;
            bool accept = after <= before || after <= hist[v] ||
                (after <= best + accept_cap &&
                 std::uniform_real_distribution<double>(0, 1)(rng) < std::exp(-(after - before) / T));
            if (accept) {
                ++acc;
                hist[v] = after;
                consider_best();
            } else {
                // restore
                FastCover R;
                // cheap restore: rebuild from snap
                // Use replace back by reconstructing coverage from snap words.
                // FastCover has no clear(); rebuild manually.
                while (!C.code.empty()) C.remove_at((int)C.code.size() - 1);
                for (auto w : snap) C.add(w);
            }
            (void)before;
        } else {
            uint32_t old = C.code[idx];
            int before = C.uncovered;
            C.replace_at(idx, neu);
            int after = C.uncovered;
            int delta = after - before;
            bool accept = delta <= 0 || after <= hist[v] ||
                (after <= best + accept_cap &&
                 std::uniform_real_distribution<double>(0, 1)(rng) < std::exp(-delta / std::max(T, 1e-6)));
            if (accept) {
                ++acc;
                hist[v] = after;
                consider_best();
            } else {
                C.replace_at(idx, old);
            }
        }

        if ((steps & 1023) == 0) {
            T *= 0.999;
            if (T < 0.2) T = 12.0;
            ++stall;
        }
        if (stall > 40) {
            // Return to the best code, then kick a few words.
            while (!C.code.empty()) C.remove_at((int)C.code.size() - 1);
            for (auto w : best_code) C.add(w);
            int kicks = tight ? 1 + (int)(rng() % 2) : 2 + (int)(rng() % 4);
            for (int k = 0; k < kicks && !C.holes.empty(); ++k) {
                int i = pick_low_private(C, rng);
                uint32_t neu2 = best_center_for_holes(C, rng, 10);
                if (!C.contains(neu2)) C.replace_at(i, neu2);
            }
            stall = 0;
            T = tight ? 4.0 : 16.0;
            std::fill(hist.begin(), hist.end(), C.uncovered);
            consider_best();
        }
        if (now_sec() - last_log > 5.0) {
            std::printf("heartbeat M=%d unc=%d best=%d steps=%lld acc=%lld t=%.1fs\n",
                        M, C.uncovered, best, steps, acc, now_sec() - t0);
            std::fflush(stdout);
            last_log = now_sec();
        }
    }

    save_code(out + ".best", best_code);
    std::printf("end M=%d best=%d steps=%lld t=%.2fs\n", M, best, steps, now_sec() - t0);
    if (best == 0) {
        save_code(out, best_code);
        return 0;
    }
    return best;
}

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 7) {
        std::cerr << "usage: fast_search M seed seconds out seed_kind orbit[0|1] [code.txt]\n"
                  << "seed_kind: random|drop|coset|golay|known54|file\n";
        return 2;
    }
    int M = std::atoi(argv[1]);
    uint64_t seed = std::strtoull(argv[2], nullptr, 10);
    double seconds = std::atof(argv[3]);
    std::string out = argv[4];
    std::string kind = argv[5];
    bool orbit = std::atoi(argv[6]) != 0;
    std::vector<uint32_t> extra;
    if (kind == "file") {
        if (argc < 8) return 2;
        extra = load_code(argv[7]);
    }
    int best = search(M, seed, seconds, out, kind, orbit, extra);
    return best == 0 ? 0 : 1;
}
