// Focused local search / ruin-and-recreate for K_4(10,5).
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 -o focus focus.cpp

#include <algorithm>
#include <atomic>
#include <chrono>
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

static constexpr int Q = 4;
static constexpr int NCOORD = 10;
static constexpr int RADIUS = 5;
static constexpr int SPACE = 1 << 20;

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
        int center;
        Fn& fn;
        void go(int start, int left, int cur) {
            if (left == 0) return;
            for (int i = start; i < NCOORD; ++i) {
                int orig = get_sym(center, i);
                for (int a = 0; a < Q; ++a) {
                    if (a == orig) continue;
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
    code.clear();
    std::string tok;
    while (in >> tok) {
        if (tok.size() == NCOORD) code.push_back(str_to_word(tok));
    }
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

struct Cov {
    std::vector<uint8_t> cov;
    std::vector<int> holes;
    std::vector<int> hole_pos;
    int uncovered = 0;
    Cov() : cov(SPACE, 0), hole_pos(SPACE, -1) {
        holes.reserve(SPACE);
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        uncovered = SPACE;
    }
    void add_hole(int y) {
        hole_pos[y] = (int)holes.size();
        holes.push_back(y);
    }
    void remove_hole(int y) {
        int p = hole_pos[y];
        int last = holes.back();
        holes[p] = last;
        hole_pos[last] = p;
        holes.pop_back();
        hole_pos[y] = -1;
    }
    void add_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            uint8_t& v = cov[y];
            if (v == 0) {
                remove_hole(y);
                --uncovered;
            }
            if (v < 255) ++v;
        });
    }
    void remove_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            uint8_t& v = cov[y];
            if (v == 0) return;
            --v;
            if (v == 0) {
                add_hole(y);
                ++uncovered;
            }
        });
    }
    void rebuild(const std::vector<int>& code) {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear();
        std::fill(hole_pos.begin(), hole_pos.end(), -1);
        uncovered = 0;
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        uncovered = SPACE;
        for (int c : code) add_word(c);
    }
    int gain_if_added(int c) const {
        int g = 0;
        walk_ball(c, RADIUS, [&](int y) {
            if (cov[y] == 0) ++g;
        });
        return g;
    }
    int unique_of(int c) const {
        int u = 0;
        walk_ball(c, RADIUS, [&](int y) {
            if (cov[y] == 1) ++u;
        });
        return u;
    }
};

static int random_in_ball(int center, int R, std::mt19937& rng) {
    int pos[NCOORD];
    std::iota(pos, pos + NCOORD, 0);
    int flips = rng() % (R + 1);
    int x = center;
    for (int i = 0; i < flips; ++i) {
        int j = i + rng() % (NCOORD - i);
        std::swap(pos[i], pos[j]);
        int orig = get_sym(center, pos[i]);
        int a = rng() % (Q - 1);
        if (a >= orig) ++a;
        x = set_sym(x, pos[i], a);
    }
    return x;
}

static std::vector<int> greedy_fill(int M, std::mt19937& rng) {
    Cov C;
    std::vector<int> code;
    std::unordered_set<int> used;
    while ((int)code.size() < M) {
        int hole = C.holes[rng() % C.holes.size()];
        int best = hole, bestg = C.gain_if_added(hole);
        for (int t = 0; t < 80; ++t) {
            int cand = random_in_ball(hole, RADIUS, rng);
            if (used.count(cand)) continue;
            int g = C.gain_if_added(cand);
            if (g > bestg) {
                bestg = g;
                best = cand;
            }
        }
        if (!used.insert(best).second) continue;
        code.push_back(best);
        C.add_word(best);
    }
    return code;
}

static int focused_search(std::vector<int> code, int steps, std::mt19937& rng,
                          const std::string& out_path, int thread_id) {
    Cov C;
    C.rebuild(code);
    int best = C.uncovered;
    auto best_code = code;
    std::unordered_set<int> used(code.begin(), code.end());
    int M = (int)code.size();
    int stagnant = 0;

    auto record = [&]() {
        if (C.uncovered < best) {
            best = C.uncovered;
            best_code = code;
            stagnant = 0;
            if (!out_path.empty()) save_code(out_path, best_code);
#pragma omp critical
            {
                std::cout << "[t" << thread_id << "] BEST unc=" << best << " M=" << M
                          << "\n";
                std::cout.flush();
            }
        }
    };
    record();

    for (int step = 1; step <= steps; ++step) {
        if (C.uncovered == 0) {
            record();
            return 0;
        }
        int hole = C.holes[rng() % C.holes.size()];

        // Choose a codeword: mostly low unique coverage, sometimes nearest to hole.
        int idx = rng() % M;
        int best_u = C.unique_of(code[idx]);
        for (int t = 0; t < 6; ++t) {
            int j = rng() % M;
            int u = C.unique_of(code[j]);
            if (u < best_u) {
                best_u = u;
                idx = j;
            }
        }
        int oldw = code[idx];
        C.remove_word(oldw);
        used.erase(oldw);

        int best_cand = oldw;
        int best_gain = C.gain_if_added(oldw);

        auto consider = [&](int cand) {
            if (cand == oldw || used.count(cand)) return;
            int g = C.gain_if_added(cand);
            if (g > best_gain) {
                best_gain = g;
                best_cand = cand;
            }
        };

        consider(hole);
        // Sample the hole ball.
        int samples = 120;
        for (int t = 0; t < samples; ++t) consider(random_in_ball(hole, RADIUS, rng));
        // 1- and 2-coordinate perturbations of the old word toward the hole.
        for (int i = 0; i < NCOORD; ++i) {
            consider(set_sym(oldw, i, get_sym(hole, i)));
            for (int a = 0; a < Q; ++a) consider(set_sym(oldw, i, a));
        }
        for (int t = 0; t < 40; ++t) {
            int i = rng() % NCOORD, j = rng() % NCOORD;
            int cand = set_sym(set_sym(oldw, i, rng() % Q), j, rng() % Q);
            consider(cand);
        }

        // Accept best candidate; with small probability accept a random hole-ball
        // point for diversification when stagnant.
        int chosen = best_cand;
        if (stagnant > 80 && (rng() % 5 == 0)) {
            int alt = random_in_ball(hole, RADIUS, rng);
            if (!used.count(alt)) chosen = alt;
        }
        if (chosen == oldw) {
            C.add_word(oldw);
            used.insert(oldw);
            ++stagnant;
        } else {
            code[idx] = chosen;
            C.add_word(chosen);
            used.insert(chosen);
            if (C.uncovered >= best) ++stagnant;
            record();
        }

        // Ruin and recreate when stuck.
        if (stagnant > 250) {
            int k = 2 + (rng() % 3);
            std::vector<int> removed;
            for (int t = 0; t < k; ++t) {
                int j = rng() % M;
                int tries = 0;
                while (std::find(removed.begin(), removed.end(), j) != removed.end() &&
                       tries++ < 20)
                    j = rng() % M;
                removed.push_back(j);
                C.remove_word(code[j]);
                used.erase(code[j]);
            }
            for (int j : removed) {
                int h = C.holes.empty() ? (rng() % SPACE) : C.holes[rng() % C.holes.size()];
                int bestc = h, bestg = -1;
                for (int t = 0; t < 100; ++t) {
                    int cand = (t == 0) ? h : random_in_ball(h, RADIUS, rng);
                    if (used.count(cand)) continue;
                    int g = C.gain_if_added(cand);
                    if (g > bestg) {
                        bestg = g;
                        bestc = cand;
                    }
                }
                if (used.count(bestc)) {
                    // fallback unique random
                    do {
                        bestc = rng() % SPACE;
                    } while (used.count(bestc));
                }
                code[j] = bestc;
                used.insert(bestc);
                C.add_word(bestc);
            }
            stagnant = 0;
            record();
        }

        if (step % 200 == 0) {
#pragma omp critical
            {
                std::cout << "[t" << thread_id << "] step " << step
                          << " unc=" << C.uncovered << " best=" << best << "\n";
                std::cout.flush();
            }
        }
    }
    if (!out_path.empty()) save_code(out_path, best_code);
    return best;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "usage: focus <M> <steps> <restarts> <seed> [warm.txt] [out.txt]\n";
        return 2;
    }
    int M = std::atoi(argv[1]);
    int steps = std::atoi(argv[2]);
    int restarts = std::atoi(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string warm = (argc >= 6) ? argv[5] : "";
    std::string out = (argc >= 7) ? argv[6] : "";
    if (warm == "-") warm.clear();

    std::vector<int> warm_code;
    if (!warm.empty()) load_code(warm, warm_code);

    std::atomic<int> global_best{SPACE};
    std::atomic<bool> found{false};

#pragma omp parallel
    {
        int tid = 0, nthreads = 1;
#ifdef _OPENMP
        tid = omp_get_thread_num();
        nthreads = omp_get_num_threads();
#endif
        std::mt19937 rng(seed + 0x9e3779b97f4a7c15ULL * (tid + 1));
        for (int r = tid; r < restarts && !found.load(); r += nthreads) {
            std::vector<int> code;
            if (!warm_code.empty() && (r % 2 == 0)) {
                code = warm_code;
                std::shuffle(code.begin(), code.end(), rng);
                if ((int)code.size() > M) code.resize(M);
                std::unordered_set<int> u(code.begin(), code.end());
                code.assign(u.begin(), u.end());
                while ((int)code.size() < M) {
                    int w = rng() % SPACE;
                    if (u.insert(w).second) code.push_back(w);
                }
            } else {
                code = greedy_fill(M, rng);
            }
            std::string thread_out;
            if (!out.empty()) thread_out = out + ".t" + std::to_string(tid);
            int best = focused_search(code, steps, rng, thread_out, tid);
            if (best < global_best.load()) global_best.store(best);
            if (best == 0) {
                found.store(true);
                if (!out.empty() && !thread_out.empty()) {
                    std::vector<int> solved;
                    load_code(thread_out, solved);
                    save_code(out, solved);
                }
            } else if (!out.empty() && !thread_out.empty() && best == global_best.load()) {
                std::vector<int> partial;
                load_code(thread_out, partial);
                save_code(out, partial);
            }
#pragma omp critical
            {
                std::cout << "restart " << r << " best_unc=" << best
                          << " global=" << global_best.load() << "\n";
                std::cout.flush();
            }
        }
    }
    std::cout << "FOCUS DONE best_unc=" << global_best.load() << "\n";
    return global_best.load() == 0 ? 0 : 1;
}
