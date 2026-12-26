// Structural seeds for M=51: 17 Z3-orbits, and 12 repetition cosets + 3 patches.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 -o struct_seed struct_seed.cpp
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int Q = 4, NCOORD = 10, RADIUS = 5, SPACE = 1 << 20;
static inline int get_sym(int x, int i) { return (x >> (2 * i)) & 3; }
static inline int set_sym(int x, int i, int a) {
    return (x & ~(3 << (2 * i))) | (a << (2 * i));
}
static std::string word_to_str(int x) {
    std::string s(NCOORD, '0');
    for (int i = 0; i < NCOORD; ++i) s[i] = char('0' + get_sym(x, i));
    return s;
}
static int str_to_word(const std::string& s) {
    int x = 0;
    for (int i = 0; i < NCOORD; ++i) x = set_sym(x, i, s[i] - '0');
    return x;
}
template <typename Fn>
static void walk_ball(int center, int R, Fn&& fn) {
    fn(center);
    struct Rec {
        int center; Fn& fn;
        void go(int start, int left, int cur) {
            if (left == 0) return;
            for (int i = start; i < NCOORD; ++i) {
                int orig = get_sym(center, i);
                for (int a = 0; a < Q; ++a) if (a != orig) {
                    int nxt = set_sym(cur, i, a);
                    fn(nxt);
                    go(i + 1, left - 1, nxt);
                }
            }
        }
    } rec{center, fn};
    rec.go(0, R, center);
}
static void save_code(const std::string& path, std::vector<int> code) {
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    std::ofstream out(path);
    for (int c : code) out << word_to_str(c) << "\n";
}

// Symbol 3-cycle 1->2->3->1, 0 fixed.
static int cycle_sym(int a) { return a == 0 ? 0 : (a % 3) + 1; }
static int cycle_word(int x) {
    int y = 0;
    for (int i = 0; i < NCOORD; ++i) y = set_sym(y, i, cycle_sym(get_sym(x, i)));
    return y;
}
// Coordinate rotation.
static int rot_word(int x) {
    int y = 0;
    for (int i = 0; i < NCOORD; ++i) y = set_sym(y, (i + 1) % NCOORD, get_sym(x, i));
    return y;
}

static int uncovered_of(const std::vector<int>& code) {
    std::vector<uint8_t> cov(SPACE, 0);
    for (int c : code) walk_ball(c, RADIUS, [&](int y) { cov[y] = 1; });
    int u = 0; for (int i = 0; i < SPACE; ++i) u += !cov[i];
    return u;
}

static std::vector<int> expand_z3_symbol(const std::vector<int>& reps) {
    std::unordered_set<int> s;
    for (int r : reps) {
        int x = r;
        for (int t = 0; t < 3; ++t) { s.insert(x); x = cycle_word(x); }
    }
    return std::vector<int>(s.begin(), s.end());
}
static std::vector<int> expand_z3_coord(const std::vector<int>& reps) {
    // use order-... 10 is not divisible by 3. Use a 3-cycle on first 3 coordinates.
    auto cyc = [](int x) {
        int a = get_sym(x, 0), b = get_sym(x, 1), c = get_sym(x, 2);
        x = set_sym(x, 0, c); x = set_sym(x, 1, a); x = set_sym(x, 2, b);
        return x;
    };
    std::unordered_set<int> s;
    for (int r : reps) {
        int x = r;
        for (int t = 0; t < 3; ++t) { s.insert(x); x = cyc(x); }
    }
    return std::vector<int>(s.begin(), s.end());
}

static const int REP[4] = {0x00000, 0x55555, 0xAAAAA, 0xFFFFF};
static int coset_id(int x) {
    int best = x;
    for (int r : REP) best = std::min(best, x ^ r);
    return best;
}
static std::vector<int> expand_cosets(const std::vector<int>& leaders, const std::vector<int>& patches) {
    std::unordered_set<int> s;
    for (int L : leaders) for (int r : REP) s.insert(L ^ r);
    for (int p : patches) s.insert(p);
    return std::vector<int>(s.begin(), s.end());
}

static int search_z3(int steps, uint64_t seed, bool coord, const std::string& out) {
    std::mt19937 rng(seed);
    std::vector<int> reps;
    std::unordered_set<int> seen;
    while ((int)reps.size() < 17) {
        int r = rng() % SPACE;
        auto code = coord ? expand_z3_coord({r}) : expand_z3_symbol({r});
        if ((int)code.size() != 3) continue;  // need full orbit
        int key = *std::min_element(code.begin(), code.end());
        if (seen.insert(key).second) reps.push_back(r);
    }
    auto code = coord ? expand_z3_coord(reps) : expand_z3_symbol(reps);
    int best = uncovered_of(code);
    auto best_code = code;
    std::cout << "z3 start holes=" << best << " M=" << code.size() << " coord=" << coord << "\n";
    for (int step = 1; step <= steps; ++step) {
        int i = rng() % 17;
        int old = reps[i];
        int nw = rng() % SPACE;
        // mutate one symbol often
        if (rng() % 2) {
            nw = old;
            int p = rng() % NCOORD;
            nw = set_sym(nw, p, rng() % Q);
        }
        reps[i] = nw;
        auto cur = coord ? expand_z3_coord(reps) : expand_z3_symbol(reps);
        if ((int)cur.size() != 51) { reps[i] = old; continue; }
        int u = uncovered_of(cur);
        double T = 8.0 * (1.0 - double(step) / steps) + 0.05;
        bool accept = u <= best || (rng() % 1000) < int(1000 * std::exp(-(u - best) / T));
        // actually compare to current, not best
        static thread_local int cur_u = -1;
        if (cur_u < 0) cur_u = best;
        accept = u <= cur_u || ((rng() % 10000) < int(10000 * std::exp(-(u - cur_u) / std::max(T, 0.05))));
        if (accept) {
            code = cur; cur_u = u;
            if (u < best) {
                best = u; best_code = code;
                std::cout << "z3 best holes=" << best << " step=" << step << "\n";
                save_code(out, best_code);
                if (best == 0) return 0;
            }
        } else reps[i] = old;
        if (step % 50 == 0) std::cout << "z3 step " << step << " cur=" << cur_u << " best=" << best << "\n";
    }
    save_code(out, best_code);
    std::cout << "Z3 DONE best=" << best << "\n";
    return best;
}

static int search_coset(int steps, uint64_t seed, const std::string& out) {
    std::mt19937 rng(seed);
    std::vector<int> leaders, patches;
    std::unordered_set<int> ids;
    while ((int)leaders.size() < 12) {
        int L = rng() % SPACE;
        if (ids.insert(coset_id(L)).second) leaders.push_back(L);
    }
    while ((int)patches.size() < 3) patches.push_back(rng() % SPACE);
    auto code = expand_cosets(leaders, patches);
    int best = uncovered_of(code);
    auto best_code = code;
    int cur_u = best;
    std::cout << "coset start holes=" << best << " M=" << code.size() << "\n";
    for (int step = 1; step <= steps; ++step) {
        bool patch = rng() % 3 == 0;
        int old, *slot;
        if (patch) { int i = rng() % 3; old = patches[i]; slot = &patches[i]; }
        else { int i = rng() % 12; old = leaders[i]; slot = &leaders[i]; }
        int nw = old;
        if (rng() % 2) {
            int p = rng() % NCOORD; nw = set_sym(nw, p, rng() % Q);
        } else nw = rng() % SPACE;
        *slot = nw;
        if (!patch) {
            // keep cosets distinct
            std::unordered_set<int> id2;
            bool ok = true;
            for (int L : leaders) if (!id2.insert(coset_id(L)).second) ok = false;
            if (!ok) { *slot = old; continue; }
        }
        auto cur = expand_cosets(leaders, patches);
        if ((int)cur.size() != 51) { *slot = old; continue; }
        int u = uncovered_of(cur);
        double T = 6.0 * (1.0 - double(step) / steps) + 0.05;
        bool accept = u <= cur_u || ((rng() % 10000) < int(10000 * std::exp(-(u - cur_u) / T)));
        if (accept) {
            code = cur; cur_u = u;
            if (u < best) {
                best = u; best_code = code;
                std::cout << "coset best holes=" << best << " step=" << step << " M=" << best_code.size() << "\n";
                save_code(out, best_code);
                if (best == 0) return 0;
            }
        } else *slot = old;
        if (step % 40 == 0) std::cout << "coset step " << step << " cur=" << cur_u << " best=" << best << "\n";
    }
    save_code(out, best_code);
    std::cout << "COSET DONE best=" << best << "\n";
    return best;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "usage: struct_seed <z3sym|z3coord|coset> <steps> <seed> <out>\n";
        return 2;
    }
    std::string mode = argv[1];
    int steps = std::atoi(argv[2]);
    uint64_t seed = std::strtoull(argv[3], nullptr, 10);
    std::string out = argv[4];
    if (mode == "z3sym") return search_z3(steps, seed, false, out) == 0 ? 0 : 1;
    if (mode == "z3coord") return search_z3(steps, seed, true, out) == 0 ? 0 : 1;
    if (mode == "coset") return search_coset(steps, seed, out) == 0 ? 0 : 1;
    return 2;
}
