// WalkSAT-style weighted search for K_4(10,5) at M=51.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 -o walksat walksat.cpp
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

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
static bool load_code(const std::string& path, std::vector<int>& code) {
    std::ifstream in(path);
    if (!in) return false;
    std::string tok; code.clear();
    while (in >> tok) if (tok.size() == NCOORD) code.push_back(str_to_word(tok));
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return !code.empty();
}
static void save_code(const std::string& path, std::vector<int> code) {
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    std::ofstream out(path);
    for (int c : code) out << word_to_str(c) << "\n";
}

struct State {
    std::vector<int> code;
    std::vector<uint8_t> cov;
    std::vector<int> holes, pos;
    std::vector<int> weight;
    int uncovered = 0;
    long long wcost = 0;
    State() : cov(SPACE, 0), pos(SPACE, -1), weight(SPACE, 1) {
        holes.reserve(SPACE);
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        uncovered = SPACE;
        wcost = SPACE;
    }
    void add_hole(int y) { pos[y] = (int)holes.size(); holes.push_back(y); }
    void del_hole(int y) {
        int p = pos[y], last = holes.back();
        holes[p] = last; pos[last] = p; holes.pop_back(); pos[y] = -1;
    }
    void add_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (cov[y] == 0) { del_hole(y); --uncovered; wcost -= weight[y]; }
            if (cov[y] < 255) ++cov[y];
        });
    }
    void remove_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) return;
            if (--cov[y] == 0) { add_hole(y); ++uncovered; wcost += weight[y]; }
        });
    }
    void rebuild(const std::vector<int>& cde) {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear(); std::fill(pos.begin(), pos.end(), -1);
        uncovered = 0; wcost = 0;
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        uncovered = SPACE; wcost = SPACE;  // weights start at 1
        // recompute wcost with current weights
        wcost = 0;
        for (int i = 0; i < SPACE; ++i) wcost += weight[i];
        for (int c : cde) add_word(c);
    }
    void bump_hole_weights() {
        for (int h : holes) {
            wcost += 1;  // weight increases by 1, and hole is uncovered
            weight[h] += 1;
        }
    }
    void decay_weights() {
        wcost = 0;
        for (int i = 0; i < SPACE; ++i) {
            if (weight[i] > 1) weight[i] = 1 + (weight[i] - 1) / 2;
            if (cov[i] == 0) wcost += weight[i];
        }
    }
    int gain_weight(int c) const {
        int g = 0;
        walk_ball(c, RADIUS, [&](int y) { if (cov[y] == 0) g += weight[y]; });
        return g;
    }
};

static int random_in_ball(int center, int R, std::mt19937& rng) {
    int idx[NCOORD]; std::iota(idx, idx + NCOORD, 0);
    int flips = rng() % (R + 1), x = center;
    for (int i = 0; i < flips; ++i) {
        int j = i + rng() % (NCOORD - i); std::swap(idx[i], idx[j]);
        int orig = get_sym(center, idx[i]);
        int a = rng() % (Q - 1); if (a >= orig) ++a;
        x = set_sym(x, idx[i], a);
    }
    return x;
}

static int best_by_weight(const State& S, const std::unordered_set<int>& used, std::mt19937& rng) {
    // Sample hole balls and keep the best weighted gain; also scan a few full votes if few holes.
    int best = -1, bestg = -1;
    int samples = 0;
    for (int h : S.holes) {
        // evaluate hole itself and random ball points
        auto consider = [&](int c) {
            if (used.count(c)) return;
            int g = S.gain_weight(c);
            if (g > bestg) { bestg = g; best = c; }
        };
        consider(h);
        for (int t = 0; t < 12; ++t) consider(random_in_ball(h, RADIUS, rng));
        if (++samples > 40) break;
    }
    if (best < 0) {
        do { best = rng() % SPACE; } while (used.count(best));
    }
    return best;
}

static int search_one(std::vector<int> code, int steps, std::mt19937& rng,
                      const std::string& out, int tid, std::atomic<int>* global_best) {
    std::cerr << "[t" << tid << "] enter search M=" << code.size() << std::endl;
    State S;
    S.rebuild(code);
    std::cerr << "[t" << tid << "] rebuilt holes=" << S.uncovered << std::endl;
    int best = S.uncovered;
    auto best_code = code;
    std::unordered_set<int> used(code.begin(), code.end());
    int M = (int)code.size();
    int stagnant = 0;
    auto record = [&]() {
        if (S.uncovered < best) {
            best = S.uncovered;
            best_code = code;
            stagnant = 0;
            if (!out.empty()) save_code(out, best_code);
#pragma omp critical
            {
                std::cout << "[t" << tid << "] BEST holes=" << best << "\n";
                std::cout.flush();
            }
            if (global_best) {
                int g = global_best->load();
                while (best < g && !global_best->compare_exchange_weak(g, best)) {}
            }
        }
    };
    record();

    std::vector<int> tabu(SPACE, 0);
    for (int step = 1; step <= steps; ++step) {
        if (S.uncovered == 0) { record(); return 0; }
        if (S.holes.empty()) { record(); return 0; }
        int hole = S.holes[rng() % S.holes.size()];

        int move = rng() % 10;
        if (move < 6) {
            // 1-word relocate toward a weighted hole
            int idx = rng() % M;
            // bias toward low unique / near hole
            for (int t = 0; t < 4; ++t) {
                int j = rng() % M;
                idx = j;
            }
            int old = code[idx];
            int nw = (rng() % 2) ? random_in_ball(hole, RADIUS, rng) : old;
            if (rng() % 3 == 0) {
                int p = rng() % NCOORD;
                nw = set_sym(old, p, get_sym(hole, p));
            }
            if (nw == old || used.count(nw) || tabu[nw] > step) continue;
            long long before = S.wcost;
            int before_u = S.uncovered;
            S.remove_word(old); used.erase(old);
            S.add_word(nw);
            long long after = S.wcost;
            bool accept = after <= before || S.uncovered < before_u;
            if (!accept) {
                double T = 1.5;
                std::uniform_real_distribution<double> U(0, 1);
                accept = U(rng) < std::exp(-(after - before) / (T * 20.0));
            }
            if (accept) {
                code[idx] = nw; used.insert(nw);
                tabu[old] = step + 8;
                if (S.uncovered >= best) ++stagnant; else record();
            } else {
                S.remove_word(nw); S.add_word(old); used.insert(old);
                ++stagnant;
            }
        } else if (move < 8) {
            // 2-word simultaneous move
            int i = rng() % M, j = rng() % M;
            if (i == j) continue;
            int a = code[i], b = code[j];
            S.remove_word(a); S.remove_word(b);
            used.erase(a); used.erase(b);
            int n1 = best_by_weight(S, used, rng);
            used.insert(n1); S.add_word(n1);
            int n2 = best_by_weight(S, used, rng);
            used.insert(n2); S.add_word(n2);
            code[i] = n1; code[j] = n2;
            if (S.uncovered > best + 8) {
                // revert if much worse
                S.remove_word(n1); S.remove_word(n2);
                used.erase(n1); used.erase(n2);
                code[i] = a; code[j] = b;
                used.insert(a); used.insert(b);
                S.add_word(a); S.add_word(b);
            } else {
                record();
            }
        } else {
            // ruin-and-recreate kick
            int k = 4 + (rng() % 5);
            std::vector<int> idx;
            while ((int)idx.size() < k) {
                int j = rng() % M;
                if (std::find(idx.begin(), idx.end(), j) == idx.end()) idx.push_back(j);
            }
            std::vector<int> olds;
            for (int j : idx) {
                olds.push_back(code[j]);
                S.remove_word(code[j]);
                used.erase(code[j]);
            }
            for (int t = 0; t < k; ++t) {
                int nw = best_by_weight(S, used, rng);
                code[idx[t]] = nw;
                used.insert(nw);
                S.add_word(nw);
            }
            if (S.uncovered <= best + 3) record();
            else {
                for (int t = 0; t < k; ++t) {
                    S.remove_word(code[idx[t]]);
                    used.erase(code[idx[t]]);
                }
                for (int t = 0; t < k; ++t) {
                    code[idx[t]] = olds[t];
                    used.insert(olds[t]);
                    S.add_word(olds[t]);
                }
            }
        }

        if (stagnant > 0 && stagnant % 40 == 0) S.bump_hole_weights();
        if (step % 400 == 0) S.decay_weights();
        if (step % 2000 == 0) {
#pragma omp critical
            {
                std::cout << "[t" << tid << "] step " << step << " holes=" << S.uncovered
                          << " best=" << best << " wcost=" << S.wcost << "\n";
                std::cout.flush();
            }
        }
        if (global_best && global_best->load() == 0) break;
    }
    if (!out.empty()) save_code(out, best_code);
    return best;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "usage: walksat <code> <steps> <restarts> <seed> <out>\n";
        return 2;
    }
    std::vector<int> warm;
    if (!load_code(argv[1], warm)) return 2;
    int steps = std::atoi(argv[2]);
    int restarts = std::atoi(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string out = argv[5];
    std::atomic<int> global_best{1 << 30};

#pragma omp parallel
    {
        int tid = 0, nth = 1;
#ifdef _OPENMP
        tid = omp_get_thread_num(); nth = omp_get_num_threads();
#endif
        std::mt19937 rng(seed + 0x9e3779b97f4a7c15ULL * (tid + 1));
        for (int r = tid; r < restarts && global_best.load() > 0; r += nth) {
            auto code = warm;
            // light perturbation on later restarts
            if (r > 0) {
                // Small local kick: flip one or two symbols of a few words.
                std::unordered_set<int> used(code.begin(), code.end());
                int kicks = 1 + (r % 3);
                for (int t = 0; t < kicks; ++t) {
                    int i = rng() % code.size();
                    used.erase(code[i]);
                    int nw = code[i];
                    int p = rng() % NCOORD;
                    nw = set_sym(nw, p, rng() % Q);
                    if (used.count(nw)) nw = code[i];
                    code[i] = nw; used.insert(nw);
                }
            }
            std::string tout = out + ".t" + std::to_string(tid);
            int best = search_one(code, steps, rng, tout, tid, &global_best);
            if (best == 0) {
                std::vector<int> solved; load_code(tout, solved); save_code(out, solved);
            } else if (best <= global_best.load()) {
                std::vector<int> partial; load_code(tout, partial); save_code(out, partial);
            }
#pragma omp critical
            {
                std::cout << "restart " << r << " best=" << best << " global=" << global_best.load() << "\n";
                std::cout.flush();
            }
        }
    }
    std::cout << "WALKSAT DONE best=" << global_best.load() << "\n";
    return global_best.load() == 0 ? 0 : 1;
}
