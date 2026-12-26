// Search engine for K_4(8,3): simulated annealing, hole-directed moves,
// ruin-and-recreate LNS, and greedy Yates-style placement on Z_4^8.
// Verification of claimed coverings is done by separate programs.

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

static constexpr int N = 8;
static constexpr int Q = 4;
static constexpr int R = 3;
static constexpr int SPACE = 1 << 16;
static constexpr int BALL = 1789;

static inline int get_sym(int w, int i) { return (w >> (2 * i)) & 3; }
static inline int set_sym(int w, int i, int s) {
    return (w & ~(3 << (2 * i))) | (s << (2 * i));
}

static std::string word_str(int w) {
    std::string s(8, '0');
    for (int i = 7; i >= 0; --i) {
        s[i] = char('0' + (w & 3));
        w >>= 2;
    }
    return s;
}

static int parse_word_token(const std::string& tok) {
    if (tok.size() != 8) throw std::runtime_error("bad word " + tok);
    int w = 0;
    for (char ch : tok) {
        if (ch < '0' || ch > '3') throw std::runtime_error("bad digit");
        w = (w << 2) | (ch - '0');
    }
    return w;
}

static std::vector<int> load_code(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    std::vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        auto hash = line.find('#');
        if (hash != std::string::npos) line = line.substr(0, hash);
        std::istringstream ss(line);
        std::vector<std::string> parts;
        std::string p;
        while (ss >> p) parts.push_back(p);
        if (parts.empty()) continue;
        if (parts.size() == 1) code.push_back(parse_word_token(parts[0]));
        else if (parts.size() == 8) {
            std::string cat;
            for (auto& d : parts) cat += d;
            code.push_back(parse_word_token(cat));
        } else {
            throw std::runtime_error("bad line in " + path);
        }
    }
    return code;
}

static void save_code(const std::string& path, const std::vector<int>& code) {
    std::ofstream out(path);
    auto sorted = code;
    std::sort(sorted.begin(), sorted.end());
    for (int w : sorted) out << word_str(w) << "\n";
}

template <class F>
static void for_ball(int c, F f) {
    f(c);
    for (int i = 0; i < N; ++i) {
        int oi = get_sym(c, i);
        for (int s = 0; s < Q; ++s) if (s != oi) f(set_sym(c, i, s));
    }
    for (int i = 0; i < N; ++i) {
        int oi = get_sym(c, i);
        for (int j = i + 1; j < N; ++j) {
            int oj = get_sym(c, j);
            for (int si = 0; si < Q; ++si) if (si != oi)
                for (int sj = 0; sj < Q; ++sj) if (sj != oj)
                    f(set_sym(set_sym(c, i, si), j, sj));
        }
    }
    for (int i = 0; i < N; ++i) {
        int oi = get_sym(c, i);
        for (int j = i + 1; j < N; ++j) {
            int oj = get_sym(c, j);
            for (int k = j + 1; k < N; ++k) {
                int ok = get_sym(c, k);
                for (int si = 0; si < Q; ++si) if (si != oi)
                    for (int sj = 0; sj < Q; ++sj) if (sj != oj)
                        for (int sk = 0; sk < Q; ++sk) if (sk != ok)
                            f(set_sym(set_sym(set_sym(c, i, si), j, sj), k, sk));
            }
        }
    }
}

struct State {
    std::vector<int> code;
    std::vector<uint16_t> cnt;
    std::vector<uint8_t> used;
    int uncovered = SPACE;
    std::mt19937 rng;

    explicit State(uint32_t seed) : cnt(SPACE, 0), used(SPACE, 0), rng(seed) {}

    void clear() {
        std::fill(cnt.begin(), cnt.end(), 0);
        std::fill(used.begin(), used.end(), 0);
        code.clear();
        uncovered = SPACE;
    }

    void mark(int c) {
        for_ball(c, [&](int y) {
            if (cnt[y]++ == 0) --uncovered;
        });
    }
    void unmark(int c) {
        for_ball(c, [&](int y) {
            if (--cnt[y] == 0) ++uncovered;
        });
    }

    void add(int c) {
        if (used[c]) return;
        used[c] = 1;
        code.push_back(c);
        mark(c);
    }

    void rebuild(const std::vector<int>& words) {
        clear();
        for (int w : words) add(w);
    }

    int unique_loss(int c) const {
        int loss = 0;
        for_ball(c, [&](int y) {
            if (cnt[y] == 1) ++loss;
        });
        return loss;
    }

    int gain_at(int c) const {
        int g = 0;
        for_ball(c, [&](int y) {
            if (cnt[y] == 0) ++g;
        });
        return g;
    }

    std::vector<int> holes() const {
        std::vector<int> h;
        h.reserve(uncovered);
        for (int y = 0; y < SPACE; ++y) if (cnt[y] == 0) h.push_back(y);
        return h;
    }

    int random_unused() {
        std::uniform_int_distribution<int> dist(0, SPACE - 1);
        for (int t = 0; t < 10000; ++t) {
            int x = dist(rng);
            if (!used[x]) return x;
        }
        for (int x = 0; x < SPACE; ++x) if (!used[x]) return x;
        return 0;
    }
};

static void fill_random(State& st, int M) {
    while ((int)st.code.size() < M) st.add(st.random_unused());
}

static void fill_greedy(State& st, int M) {
    std::vector<int> gain(SPACE);
    while ((int)st.code.size() < M) {
        auto hs = st.holes();
        std::fill(gain.begin(), gain.end(), 0);
        if ((int)hs.size() <= 6000) {
            for (int h : hs) for_ball(h, [&](int c) { ++gain[c]; });
        } else {
            for (int c = 0; c < SPACE; ++c) if (!st.used[c]) gain[c] = st.gain_at(c);
        }
        int best = -1, bestg = -1;
        // reservoir among ties, skip used
        int ties = 0;
        for (int c = 0; c < SPACE; ++c) {
            if (st.used[c]) continue;
            if (gain[c] > bestg) {
                bestg = gain[c];
                best = c;
                ties = 1;
            } else if (gain[c] == bestg) {
                ++ties;
                if (std::uniform_int_distribution<int>(1, ties)(st.rng) == 1) best = c;
            }
        }
        if (best < 0) best = st.random_unused();
        st.add(best);
        if (st.uncovered == 0 && (int)st.code.size() < M) {
            // still fill remaining randomly so M is exact
            while ((int)st.code.size() < M) st.add(st.random_unused());
            break;
        }
    }
}

static int random_ball_point(int center, std::mt19937& rng) {
    // Sample a word at distance <= 3 by applying up to 3 random edits.
    std::uniform_int_distribution<int> dR(0, R);
    std::uniform_int_distribution<int> dN(0, N - 1);
    std::uniform_int_distribution<int> dS(1, 3);
    int w = center;
    int r = dR(rng);
    int pos[8] = {0, 1, 2, 3, 4, 5, 6, 7};
    for (int i = 0; i < r; ++i) {
        std::uniform_int_distribution<int> pick(i, N - 1);
        int j = pick(rng);
        std::swap(pos[i], pos[j]);
        int s = (get_sym(w, pos[i]) + dS(rng)) & 3;
        w = set_sym(w, pos[i], s);
    }
    (void)dN;
    return w;
}

static bool try_relocate(State& st, int idx, int neu, int& uncovered_after) {
    int old = st.code[idx];
    if (neu == old || st.used[neu]) {
        uncovered_after = st.uncovered;
        return false;
    }
    st.unmark(old);
    st.used[old] = 0;
    st.used[neu] = 1;
    st.code[idx] = neu;
    st.mark(neu);
    uncovered_after = st.uncovered;
    return true;
}

static void undo_relocate(State& st, int idx, int old, int neu) {
    st.unmark(neu);
    st.used[neu] = 0;
    st.used[old] = 1;
    st.code[idx] = old;
    st.mark(old);
}

struct SearchResult {
    int uncovered = SPACE;
    std::vector<int> code;
};

static SearchResult anneal(State& st, double seconds, int lns_every) {
    using clock = std::chrono::steady_clock;
    auto t0 = clock::now();
    auto deadline = t0 + std::chrono::duration<double>(seconds);
    SearchResult best{st.uncovered, st.code};

    std::uniform_real_distribution<double> U(0.0, 1.0);
    std::uniform_int_distribution<int> pickM(0, (int)st.code.size() - 1);

    double T = 2.5;
    int step = 0;
    int last_improve = 0;
    while (clock::now() < deadline) {
        ++step;
        if (st.code.empty()) break;
        pickM = std::uniform_int_distribution<int>(0, (int)st.code.size() - 1);

        int idx = pickM(st.rng);
        int neu;
        double mode = U(st.rng);
        if (st.uncovered > 0 && mode < 0.72) {
            auto hs = st.holes();
            int h = hs[std::uniform_int_distribution<int>(0, (int)hs.size() - 1)(st.rng)];
            neu = random_ball_point(h, st.rng);
            // Sometimes place the codeword exactly on a nearby center of the hole.
            if (U(st.rng) < 0.35) neu = h;
        } else if (mode < 0.88) {
            // small mutation of an existing word
            neu = st.code[idx];
            int flips = 1 + (U(st.rng) < 0.25 ? 1 : 0);
            for (int f = 0; f < flips; ++f) {
                int i = std::uniform_int_distribution<int>(0, N - 1)(st.rng);
                int s = (get_sym(neu, i) + std::uniform_int_distribution<int>(1, 3)(st.rng)) & 3;
                neu = set_sym(neu, i, s);
            }
        } else {
            neu = std::uniform_int_distribution<int>(0, SPACE - 1)(st.rng);
        }

        int old = st.code[idx];
        int before = st.uncovered;
        int after = before;
        if (!try_relocate(st, idx, neu, after)) continue;
        int delta = after - before;
        bool accept = delta <= 0 || U(st.rng) < std::exp(-delta / std::max(T, 1e-6));
        if (!accept) {
            undo_relocate(st, idx, old, neu);
        } else if (st.uncovered < best.uncovered) {
            best.uncovered = st.uncovered;
            best.code = st.code;
            last_improve = step;
            if (st.uncovered == 0) return best;
        }

        if (step % 4000 == 0) {
            T *= 0.92;
            if (T < 0.05) T = 0.8;  // reheat
        }

        if (lns_every > 0 && step % lns_every == 0 && st.uncovered > 0) {
            // Ruin k words with smallest unique-loss or random, then greedy recreate.
            int k = 2 + std::uniform_int_distribution<int>(0, 4)(st.rng);
            if (k >= (int)st.code.size()) k = 1;
            std::vector<int> order(st.code.size());
            std::iota(order.begin(), order.end(), 0);
            std::shuffle(order.begin(), order.end(), st.rng);
            std::vector<int> removed;
            for (int t = 0; t < k; ++t) {
                int i = order[t];
                removed.push_back(st.code[i]);
            }
            auto snapshot = st.code;
            int snap_unc = st.uncovered;
            // remove selected words by value
            std::vector<int> remain;
            std::unordered_set<int> remset(removed.begin(), removed.end());
            for (int w : st.code) if (!remset.count(w)) remain.push_back(w);
            st.rebuild(remain);
            // greedy recreate
            std::vector<int> gain(SPACE, 0);
            while ((int)st.code.size() < (int)snapshot.size()) {
                auto hs = st.holes();
                std::fill(gain.begin(), gain.end(), 0);
                if (!hs.empty() && (int)hs.size() <= 8000) {
                    for (int h : hs) for_ball(h, [&](int c) { ++gain[c]; });
                } else {
                    for (int c = 0; c < SPACE; ++c) if (!st.used[c]) gain[c] = st.gain_at(c);
                }
                int bestc = -1, bestg = -1;
                for (int c = 0; c < SPACE; ++c) {
                    if (st.used[c]) continue;
                    if (gain[c] > bestg) {
                        bestg = gain[c];
                        bestc = c;
                    }
                }
                if (bestc < 0) bestc = st.random_unused();
                st.add(bestc);
            }
            if (st.uncovered <= snap_unc) {
                if (st.uncovered < best.uncovered) {
                    best.uncovered = st.uncovered;
                    best.code = st.code;
                    last_improve = step;
                    if (st.uncovered == 0) return best;
                }
            } else if (U(st.rng) < 0.15) {
                // occasionally keep a worse LNS state
            } else {
                st.rebuild(snapshot);
            }
        }

        if (step - last_improve > 80000 && st.uncovered > 0) {
            // kick a few words toward holes
            auto hs = st.holes();
            if (!hs.empty()) {
                int kicks = 3 + std::uniform_int_distribution<int>(0, 3)(st.rng);
                for (int t = 0; t < kicks; ++t) {
                    int i = pickM(st.rng);
                    int h = hs[std::uniform_int_distribution<int>(0, (int)hs.size() - 1)(st.rng)];
                    int neu2 = random_ball_point(h, st.rng);
                    int dummy;
                    try_relocate(st, i, neu2, dummy);
                }
            }
            last_improve = step;
            T = 1.5;
        }
    }
    if (st.uncovered < best.uncovered) {
        best.uncovered = st.uncovered;
        best.code = st.code;
    }
    return best;
}

static int count_uncovered_code(const std::vector<int>& code) {
    State st(1);
    st.rebuild(code);
    return st.uncovered;
}

struct GlobalBest {
    std::mutex mu;
    int uncovered = SPACE;
    std::vector<int> code;
    std::string log;
};

static void consider(GlobalBest& g, const SearchResult& r, const std::string& tag) {
    std::lock_guard<std::mutex> lock(g.mu);
    if (r.uncovered < g.uncovered) {
        g.uncovered = r.uncovered;
        g.code = r.code;
        std::ostringstream oss;
        oss << tag << " uncovered=" << r.uncovered << " M=" << r.code.size() << "\n";
        g.log += oss.str();
        std::cerr << oss.str();
    }
}

int main(int argc, char** argv) {
    try {
        std::string mode = "search";
        std::string seedfile, outfile = "best.txt", logfile;
        int M = 95;
        double seconds = 60;
        int threads = 4;
        uint32_t seed = 1;
        bool greedy_init = true;
        for (int i = 1; i < argc; ++i) {
            std::string a = argv[i];
            auto next = [&]() { return std::string(argv[++i]); };
            if (a == "--mode") mode = next();
            else if (a == "--m") M = std::stoi(next());
            else if (a == "--seconds") seconds = std::stod(next());
            else if (a == "--threads") threads = std::stoi(next());
            else if (a == "--seed") seed = (uint32_t)std::stoul(next());
            else if (a == "--seedfile") seedfile = next();
            else if (a == "--out") outfile = next();
            else if (a == "--log") logfile = next();
            else if (a == "--random-init") greedy_init = false;
            else if (a == "--self-test") {
                State st(1);
                int vol = 0;
                for_ball(0, [&](int) { ++vol; });
                if (vol != BALL) {
                    std::cerr << "FAIL ball volume " << vol << "\n";
                    return 1;
                }
                auto keri = load_code("seeds/keri96.txt");
                st.rebuild(keri);
                std::cout << "ball=" << vol << " keri96 uncovered=" << st.uncovered
                          << " M=" << st.code.size() << "\n";
                if (st.uncovered != 0 || (int)st.code.size() != 96) return 1;
                std::cout << "SELF-TEST PASSED\n";
                return 0;
            } else {
                throw std::runtime_error("unknown arg " + a);
            }
        }

        if (mode == "holes") {
            if (seedfile.empty()) throw std::runtime_error("--seedfile required");
            auto code = load_code(seedfile);
            int unc = count_uncovered_code(code);
            std::cout << "M=" << code.size() << " uncovered=" << unc << "\n";
            return 0;
        }

        std::vector<int> seed_code;
        if (!seedfile.empty()) seed_code = load_code(seedfile);

        GlobalBest global;
        if (!seed_code.empty()) {
            State st(seed);
            // If seed is larger than M, drop words with smallest unique loss after building.
            st.rebuild(seed_code);
            while ((int)st.code.size() > M) {
                int best_i = 0, best_loss = 1e9;
                for (int i = 0; i < (int)st.code.size(); ++i) {
                    int loss = st.unique_loss(st.code[i]);
                    if (loss < best_loss) {
                        best_loss = loss;
                        best_i = i;
                    }
                }
                int w = st.code[best_i];
                st.unmark(w);
                st.used[w] = 0;
                st.code.erase(st.code.begin() + best_i);
            }
            while ((int)st.code.size() < M) st.add(st.random_unused());
            global.uncovered = st.uncovered;
            global.code = st.code;
            std::cerr << "seed start M=" << st.code.size() << " uncovered=" << st.uncovered << "\n";
        }

        auto worker = [&](int tid) {
            using clock = std::chrono::steady_clock;
            auto t0 = clock::now();
            auto deadline = t0 + std::chrono::duration<double>(seconds);
            int restart = 0;
            while (clock::now() < deadline) {
                double remain = std::chrono::duration<double>(deadline - clock::now()).count();
                if (remain < 0.2) break;
                double slice = std::min(remain, std::max(4.0, seconds / 8.0));
                State st(seed + 10007u * (uint32_t)tid + 17u * (uint32_t)restart);
                if (!seed_code.empty() && restart % 3 != 2) {
                    st.rebuild(seed_code);
                    // Drop to M by deleting a random or low-loss word.
                    while ((int)st.code.size() > M) {
                        int idx;
                        if (st.rng() & 1) {
                            int best_i = 0, best_loss = 1e9;
                            for (int i = 0; i < (int)st.code.size(); ++i) {
                                int loss = st.unique_loss(st.code[i]);
                                if (loss < best_loss) {
                                    best_loss = loss;
                                    best_i = i;
                                }
                            }
                            idx = best_i;
                        } else {
                            idx = std::uniform_int_distribution<int>(0, (int)st.code.size() - 1)(st.rng);
                        }
                        int w = st.code[idx];
                        st.unmark(w);
                        st.used[w] = 0;
                        st.code.erase(st.code.begin() + idx);
                    }
                    while ((int)st.code.size() < M) st.add(st.random_unused());
                    // light perturbation
                    int pert = 2 + (int)(st.rng() % 6);
                    for (int p = 0; p < pert; ++p) {
                        int i = std::uniform_int_distribution<int>(0, M - 1)(st.rng);
                        int dummy;
                        try_relocate(st, i, st.random_unused(), dummy);
                    }
                } else {
                    st.clear();
                    if (greedy_init) fill_greedy(st, M);
                    else fill_random(st, M);
                }
                auto res = anneal(st, slice, 2500);
                consider(global, res, "tid=" + std::to_string(tid) + " restart=" + std::to_string(restart));
                if (res.uncovered == 0) return;
                ++restart;
            }
        };

        std::vector<std::thread> pool;
        for (int t = 0; t < threads; ++t) pool.emplace_back(worker, t);
        for (auto& th : pool) th.join();

        if (global.code.empty()) {
            std::cerr << "no candidate produced\n";
            return 1;
        }
        save_code(outfile, global.code);
        std::cout << "BEST M=" << global.code.size() << " uncovered=" << global.uncovered
                  << " out=" << outfile << "\n";
        if (!logfile.empty()) {
            std::ofstream lg(logfile, std::ios::app);
            lg << global.log;
            lg << "BEST M=" << global.code.size() << " uncovered=" << global.uncovered << "\n";
        }
        return global.uncovered == 0 ? 0 : 2;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
