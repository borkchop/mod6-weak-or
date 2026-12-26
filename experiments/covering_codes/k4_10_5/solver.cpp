// Quaternary covering-code solver and C++ ball-marking verifier for K_4(10,5).
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 -o solver solver.cpp

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int Q = 4;
static constexpr int NCOORD = 10;
static constexpr int RADIUS = 5;
static constexpr int SPACE = 1 << 20;  // 4^10
static constexpr int BALL = 81922;     // 1+30+405+3240+17010+61236

static inline int get_sym(int x, int i) { return (x >> (2 * i)) & 3; }
static inline int set_sym(int x, int i, int a) {
    return (x & ~(3 << (2 * i))) | (a << (2 * i));
}

static int hamming(int a, int b) {
    int d = 0;
    int x = a ^ b;
    for (int i = 0; i < NCOORD; ++i) {
        if ((x >> (2 * i)) & 3) ++d;
    }
    return d;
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

// Enumerate every word at distance <= R from center, calling fn(y).
template <typename Fn>
static void walk_ball(int center, int R, Fn&& fn) {
    fn(center);
    int pos[NCOORD];
    int alt[NCOORD];
    // Recurse over increasing coordinates so each subset is generated once.
    struct Rec {
        int center;
        int R;
        Fn& fn;
        int pos[NCOORD];
        int alt[NCOORD];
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
    } rec{center, R, fn, {}, {}};
    rec.go(0, R, center);
}

struct Coverage {
    std::vector<uint8_t> cov;
    int uncovered = SPACE;
    Coverage() : cov(SPACE, 0) {}

    void clear() {
        std::fill(cov.begin(), cov.end(), 0);
        uncovered = SPACE;
    }

    void add_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            uint8_t& v = cov[y];
            if (v == 0) --uncovered;
            if (v < 255) ++v;
        });
    }

    void remove_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            uint8_t& v = cov[y];
            if (v == 0) return;
            --v;
            if (v == 0) ++uncovered;
        });
    }

    void rebuild(const std::vector<int>& code) {
        clear();
        for (int c : code) add_word(c);
    }

    int count_uncovered() const {
        int u = 0;
        for (int i = 0; i < SPACE; ++i) u += (cov[i] == 0);
        return u;
    }

    int first_uncovered() const {
        for (int i = 0; i < SPACE; ++i)
            if (cov[i] == 0) return i;
        return -1;
    }

    void collect_uncovered(std::vector<int>& out) const {
        out.clear();
        for (int i = 0; i < SPACE; ++i)
            if (cov[i] == 0) out.push_back(i);
    }
};

static bool load_code(const std::string& path, std::vector<int>& code) {
    std::ifstream in(path);
    if (!in) return false;
    code.clear();
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::string w;
        for (char ch : line) {
            if (ch >= '0' && ch <= '3') w.push_back(ch);
        }
        if ((int)w.size() == NCOORD) code.push_back(str_to_word(w));
        else if (!w.empty()) {
            // maybe whitespace-separated words on one line
            std::istringstream iss(line);
            std::string tok;
            while (iss >> tok) {
                if ((int)tok.size() == NCOORD) code.push_back(str_to_word(tok));
            }
        }
    }
    return !code.empty();
}

static void save_code(const std::string& path, std::vector<int> code) {
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    std::ofstream out(path);
    for (int c : code) out << word_to_str(c) << "\n";
}

static int unique_count_after_rebuild(Coverage& C, int word) {
    // unique coverage of `word` assuming C currently includes it
    int u = 0;
    walk_ball(word, RADIUS, [&](int y) {
        if (C.cov[y] == 1) ++u;
    });
    return u;
}

// -------------------- C++ ball-marking verifier --------------------
static int cmd_verify(const std::string& path) {
    std::vector<int> code;
    if (!load_code(path, code)) {
        std::cerr << "failed to load " << path << "\n";
        return 2;
    }
    std::unordered_set<int> uniq(code.begin(), code.end());
    std::cout << "loaded " << code.size() << " words, unique " << uniq.size() << "\n";
    if (uniq.size() != code.size()) {
        std::cerr << "DUPLICATES present\n";
        return 1;
    }
    Coverage C;
    C.rebuild(code);
    int unc = C.count_uncovered();
    int maxd = 0;
    // exact radius via BFS from code
    std::vector<uint8_t> dist(SPACE, 255);
    std::vector<int> q;
    q.reserve(SPACE);
    for (int c : code) {
        dist[c] = 0;
        q.push_back(c);
    }
    size_t head = 0;
    while (head < q.size()) {
        int x = q[head++];
        int d = dist[x];
        if (d > maxd) maxd = d;
        if (d >= RADIUS && unc == 0) {
            // still finish BFS for exact radius
        }
        for (int i = 0; i < NCOORD; ++i) {
            int orig = get_sym(x, i);
            for (int a = 0; a < Q; ++a) {
                if (a == orig) continue;
                int y = set_sym(x, i, a);
                if (dist[y] == 255) {
                    dist[y] = uint8_t(d + 1);
                    q.push_back(y);
                }
            }
        }
    }
    int bfs_unc = 0;
    int hist[16] = {};
    for (int i = 0; i < SPACE; ++i) {
        int d = dist[i];
        if (d > RADIUS) ++bfs_unc;
        if (d < 16) hist[d]++;
        if (d > maxd) maxd = d;
    }
    std::cout << "ball-marking uncovered: " << unc << "\n";
    std::cout << "BFS uncovered: " << bfs_unc << "  exact radius: " << maxd << "\n";
    std::cout << "distance histogram:";
    for (int d = 0; d <= maxd; ++d) std::cout << " " << d << ":" << hist[d];
    std::cout << "\n";
    if (unc != 0 || bfs_unc != 0) return 1;
    std::cout << "C++ VERIFY OK  M=" << code.size() << " R<=" << RADIUS << "\n";
    return 0;
}

static int cmd_deletion(const std::string& path) {
    std::vector<int> code;
    if (!load_code(path, code)) return 2;
    Coverage C;
    C.rebuild(code);
    if (C.count_uncovered() != 0) {
        std::cerr << "code does not cover; deletion check skipped\n";
        return 1;
    }
    int essential = 0;
    int redundant = 0;
    for (size_t i = 0; i < code.size(); ++i) {
        C.remove_word(code[i]);
        int unc = C.uncovered;
        if (unc > 0) ++essential;
        else {
            ++redundant;
            std::cout << "redundant word " << word_to_str(code[i]) << "\n";
        }
        std::cout << "delete " << i << " " << word_to_str(code[i])
                  << " uncovered=" << unc << "\n";
        C.add_word(code[i]);
    }
    std::cout << "essential=" << essential << " redundant=" << redundant << "\n";
    return redundant ? 1 : 0;
}

static int cmd_stats(const std::string& path) {
    std::vector<int> code;
    if (!load_code(path, code)) return 2;
    Coverage C;
    C.rebuild(code);
    std::cout << "M=" << code.size() << " uncovered=" << C.count_uncovered() << "\n";
    int min_u = BALL, max_u = 0, sum_u = 0;
    for (int c : code) {
        int u = unique_count_after_rebuild(C, c);
        min_u = std::min(min_u, u);
        max_u = std::max(max_u, u);
        sum_u += u;
        std::cout << word_to_str(c) << " unique=" << u << "\n";
    }
    std::cout << "unique min/avg/max " << min_u << " " << (sum_u / (double)code.size())
              << " " << max_u << "\n";
    return 0;
}

// -------------------- seeds --------------------
static std::vector<int> greedy_seed(int M, std::mt19937& rng) {
    Coverage C;
    std::vector<int> code;
    std::vector<int> holes;
    std::uniform_int_distribution<int> dist(0, SPACE - 1);
    while ((int)code.size() < M) {
        C.collect_uncovered(holes);
        int target = holes.empty() ? dist(rng) : holes[rng() % holes.size()];
        // pick a candidate in the ball of target that covers the most holes
        int best = target;
        int best_gain = -1;
        // sample candidates: target itself plus random ball points via random walks
        for (int t = 0; t < 64; ++t) {
            int cand = target;
            int flips = (t == 0) ? 0 : (1 + (rng() % RADIUS));
            for (int f = 0; f < flips; ++f) {
                int i = rng() % NCOORD;
                int a = rng() % Q;
                cand = set_sym(cand, i, a);
            }
            int gain = 0;
            walk_ball(cand, RADIUS, [&](int y) {
                if (C.cov[y] == 0) ++gain;
            });
            if (gain > best_gain) {
                best_gain = gain;
                best = cand;
            }
        }
        // also try the target itself already included
        code.push_back(best);
        C.add_word(best);
    }
    return code;
}

static std::vector<int> random_seed(int M, std::mt19937& rng) {
    std::unordered_set<int> s;
    std::uniform_int_distribution<int> dist(0, SPACE - 1);
    while ((int)s.size() < M) s.insert(dist(rng));
    return std::vector<int>(s.begin(), s.end());
}

// Octacode over Z4: generator [I4 | A]
static std::vector<int> octacode_words() {
    int A[4][4] = {
        {1, 3, 1, 2},
        {1, 2, 3, 1},
        {1, 1, 2, 3},
        {2, 3, 3, 3},
    };
    std::vector<int> words;
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            for (int c = 0; c < 4; ++c)
                for (int d = 0; d < 4; ++d) {
                    int msg[4] = {a, b, c, d};
                    int w[8];
                    for (int i = 0; i < 4; ++i) w[i] = msg[i];
                    for (int j = 0; j < 4; ++j) {
                        int s = 0;
                        for (int i = 0; i < 4; ++i) s += msg[i] * A[i][j];
                        w[4 + j] = s & 3;
                    }
                    int x = 0;
                    for (int i = 0; i < 8; ++i) x = set_sym(x, i, w[i]);
                    words.push_back(x);  // only 8 coords packed; last 2 unused
                }
    return words;
}

static std::vector<int> octacode_suffix_seed(int M, std::mt19937& rng) {
    auto octa = octacode_words();
    // Score prefixes by how well they cover Z4^8 at radius 2 (octacode covering radius).
    // Choose a subset of prefixes, then pair with a 2-word suffix palette.
    std::vector<int> prefixes = octa;
    std::shuffle(prefixes.begin(), prefixes.end(), rng);
    int npref = std::max(1, M / 2);
    if (npref > (int)prefixes.size()) npref = (int)prefixes.size();
    prefixes.resize(npref);
    int s0 = rng() % 16;
    int s1 = rng() % 16;
    if (s1 == s0) s1 = (s0 + 1) % 16;
    std::vector<int> code;
    for (int p : prefixes) {
        for (int s : {s0, s1}) {
            int x = p;
            x = set_sym(x, 8, s & 3);
            x = set_sym(x, 9, (s >> 2) & 3);
            code.push_back(x);
            if ((int)code.size() >= M) return code;
        }
    }
    while ((int)code.size() < M) code.push_back(rng() % SPACE);
    return code;
}

// Piecewise-constant seed: words constant on blocks.
static std::vector<int> piecewise_seed(int M, std::mt19937& rng) {
    // blocks of sizes 2,2,2,2,2
    std::vector<int> code;
    std::unordered_set<int> used;
    while ((int)code.size() < M) {
        int x = 0;
        for (int b = 0; b < 5; ++b) {
            int a = rng() % Q;
            x = set_sym(x, 2 * b, a);
            x = set_sym(x, 2 * b + 1, a);
        }
        if (used.insert(x).second) code.push_back(x);
    }
    return code;
}

// 13 cosets of the GF(4)/F2 repetition code, leaders from a file or given M52.
static const int REP[4] = {0x00000, 0x55555, 0xAAAAA, 0xFFFFF};

static std::vector<int> expand_repetition_cosets(const std::vector<int>& leaders) {
    std::vector<int> code;
    std::unordered_set<int> seen;
    for (int L : leaders) {
        for (int r : REP) {
            int w = L ^ r;
            if (seen.insert(w).second) code.push_back(w);
        }
    }
    return code;
}

// -------------------- local search --------------------
struct SearchState {
    std::vector<int> code;
    Coverage C;
    int best_unc = SPACE;
    std::vector<int> best_code;
};

static int eval_move_gain(Coverage& C, int oldw, int neww) {
    // Change in uncovered if replace oldw by neww. Temporarily modify C.
    if (oldw == neww) return 0;
    int before = C.uncovered;
    C.remove_word(oldw);
    C.add_word(neww);
    int after = C.uncovered;
    C.remove_word(neww);
    C.add_word(oldw);
    return before - after;  // positive = improvement
}

static void apply_move(SearchState& S, int idx, int neww) {
    S.C.remove_word(S.code[idx]);
    S.code[idx] = neww;
    S.C.add_word(neww);
}

static int pick_low_unique(SearchState& S, std::mt19937& rng) {
    int M = (int)S.code.size();
    int best_i = rng() % M;
    int best_u = unique_count_after_rebuild(S.C, S.code[best_i]);
    for (int t = 0; t < 8; ++t) {
        int i = rng() % M;
        int u = unique_count_after_rebuild(S.C, S.code[i]);
        if (u < best_u) {
            best_u = u;
            best_i = i;
        }
    }
    return best_i;
}

static int random_in_ball(int center, int R, std::mt19937& rng) {
    int x = center;
    int flips = rng() % (R + 1);
    // choose distinct positions
    int pos[NCOORD];
    std::iota(pos, pos + NCOORD, 0);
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

static void maybe_record(SearchState& S) {
    if (S.C.uncovered < S.best_unc) {
        S.best_unc = S.C.uncovered;
        S.best_code = S.code;
    }
}

static void local_search(SearchState& S, int steps, std::mt19937& rng, double T0,
                         double T1, int tabu_tenure, std::atomic<int>* global_best,
                         int thread_id) {
    int M = (int)S.code.size();
    std::vector<int> tabu(SPACE, 0);
    std::vector<int> holes;
    std::unordered_set<int> in_code(S.code.begin(), S.code.end());
    maybe_record(S);

    for (int step = 1; step <= steps; ++step) {
        if (S.C.uncovered == 0) {
            maybe_record(S);
            return;
        }
        double T = T0 * std::pow(T1 / T0, double(step) / steps);
        S.C.collect_uncovered(holes);
        int hole = holes[rng() % holes.size()];

        int move_type = rng() % 10;
        int idx = (move_type < 6) ? pick_low_unique(S, rng) : (int)(rng() % M);
        int oldw = S.code[idx];
        int neww = oldw;

        if (move_type < 5) {
            // focused: relocate into the hole ball
            neww = random_in_ball(hole, RADIUS, rng);
        } else if (move_type < 7) {
            // 1-coordinate flip
            int i = rng() % NCOORD;
            int orig = get_sym(oldw, i);
            int a = rng() % (Q - 1);
            if (a >= orig) ++a;
            neww = set_sym(oldw, i, a);
        } else if (move_type < 9) {
            // 2-coordinate flip
            int i = rng() % NCOORD;
            int j = rng() % NCOORD;
            if (j == i) j = (i + 1) % NCOORD;
            int oi = get_sym(oldw, i), oj = get_sym(oldw, j);
            int ai = rng() % (Q - 1);
            if (ai >= oi) ++ai;
            int aj = rng() % (Q - 1);
            if (aj >= oj) ++aj;
            neww = set_sym(set_sym(oldw, i, ai), j, aj);
        } else {
            // ruin-and-recreate flavour: move toward hole by copying a differing coord
            neww = oldw;
            int diffs[NCOORD];
            int nd = 0;
            for (int i = 0; i < NCOORD; ++i)
                if (get_sym(oldw, i) != get_sym(hole, i)) diffs[nd++] = i;
            if (nd) {
                int i = diffs[rng() % nd];
                neww = set_sym(oldw, i, get_sym(hole, i));
            } else {
                neww = random_in_ball(hole, RADIUS, rng);
            }
        }

        if (neww == oldw || in_code.count(neww)) continue;
        if (tabu[neww] > step && S.C.uncovered <= S.best_unc) continue;

        int before = S.C.uncovered;
        S.C.remove_word(oldw);
        S.C.add_word(neww);
        int after = S.C.uncovered;
        int delta = after - before;
        bool accept = false;
        if (delta <= 0) accept = true;
        else {
            double p = std::exp(-double(delta) / std::max(T, 1e-9));
            std::uniform_real_distribution<double> U(0.0, 1.0);
            if (U(rng) < p) accept = true;
        }
        if (accept) {
            in_code.erase(oldw);
            in_code.insert(neww);
            S.code[idx] = neww;
            tabu[oldw] = step + tabu_tenure;
            maybe_record(S);
            if (global_best && S.best_unc < global_best->load()) {
                global_best->store(S.best_unc);
            }
        } else {
            S.C.remove_word(neww);
            S.C.add_word(oldw);
        }

        if ((step % 2000) == 0) {
#pragma omp critical
            {
                std::cout << "[t" << thread_id << "] step " << step
                          << " unc=" << S.C.uncovered << " best=" << S.best_unc
                          << " T=" << T << "\n";
                std::cout.flush();
            }
        }
    }
}

static int cmd_search(int M, int steps, int restarts, uint64_t seed,
                      const std::string& warm_path, const std::string& out_path) {
    std::atomic<int> global_best{SPACE};
    std::vector<int> global_code;
    std::atomic<bool> found{false};

    std::vector<int> warm;
    if (!warm_path.empty()) load_code(warm_path, warm);

#pragma omp parallel
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
        int nthreads = omp_get_num_threads();
#else
        int nthreads = 1;
#endif
        std::mt19937 rng(seed + 0x9e3779b97f4a7c15ULL * (tid + 1));
        for (int r = tid; r < restarts && !found.load(); r += nthreads) {
            SearchState S;
            if (!warm.empty()) {
                S.code = warm;
                if ((int)S.code.size() > M) {
                    std::shuffle(S.code.begin(), S.code.end(), rng);
                    S.code.resize(M);
                }
                while ((int)S.code.size() < M) {
                    int w = rng() % SPACE;
                    if (std::find(S.code.begin(), S.code.end(), w) == S.code.end())
                        S.code.push_back(w);
                }
                // unique
                std::unordered_set<int> u(S.code.begin(), S.code.end());
                S.code.assign(u.begin(), u.end());
                while ((int)S.code.size() < M) {
                    int w = rng() % SPACE;
                    if (u.insert(w).second) S.code.push_back(w);
                }
            } else if (r % 3 == 1) {
                S.code = greedy_seed(M, rng);
            } else if (r % 5 == 2) {
                S.code = octacode_suffix_seed(M, rng);
            } else if (r % 5 == 4) {
                S.code = piecewise_seed(M, rng);
            } else {
                S.code = random_seed(M, rng);
            }
            S.C.rebuild(S.code);
            S.best_unc = S.C.uncovered;
            S.best_code = S.code;
            maybe_record(S);
#pragma omp critical
            {
                std::cout << "restart " << r << " tid " << tid
                          << " start_unc=" << S.C.uncovered << " M=" << S.code.size()
                          << "\n";
                std::cout.flush();
            }
            local_search(S, steps, rng, 4.0, 0.02, 12, &global_best, tid);
            if (S.best_unc == 0) found.store(true);
#pragma omp critical
            {
                if (S.best_unc < (int)global_code.size() || global_code.empty() ||
                    S.best_unc <= global_best.load()) {
                    if (global_code.empty() || S.best_unc <= global_best.load()) {
                        // keep the code corresponding to this best if it matches
                    }
                }
                static int stored_best = SPACE;
                if (S.best_unc < stored_best) {
                    stored_best = S.best_unc;
                    global_code = S.best_code;
                    global_best.store(stored_best);
                    std::cout << "NEW BEST unc=" << stored_best << " M=" << M
                              << " restart=" << r << "\n";
                    if (!out_path.empty()) save_code(out_path, global_code);
                    std::cout.flush();
                }
            }
        }
    }
    std::cout << "SEARCH DONE best_unc=" << global_best.load() << " M=" << M << "\n";
    if (!out_path.empty() && !global_code.empty()) save_code(out_path, global_code);
    return global_best.load() == 0 ? 0 : 1;
}

// Search unions of repetition-code cosets, optionally with patch words.
static int holes_of(const std::vector<int>& code) {
    Coverage C;
    C.rebuild(code);
    return C.count_uncovered();
}

static int cmd_coset_search(int ncosets, int npatches, int steps, uint64_t seed,
                            const std::string& out_path) {
    std::mt19937 rng(seed);
    std::vector<int> leaders;
    // start from random leaders with distinct repetition-cosets
    std::unordered_set<int> used_coset;
    auto coset_id = [](int x) {
        // canonical leader: xor with repetition word to minimize integer
        int best = x;
        for (int r : REP) best = std::min(best, x ^ r);
        return best;
    };
    while ((int)leaders.size() < ncosets) {
        int L = rng() % SPACE;
        int id = coset_id(L);
        if (used_coset.insert(id).second) leaders.push_back(L);
    }
    std::vector<int> patches;
    std::unordered_set<int> code_set;
    auto rebuild_set = [&]() {
        code_set.clear();
        auto code = expand_repetition_cosets(leaders);
        for (int p : patches) code.push_back(p);
        for (int w : code) code_set.insert(w);
        return code;
    };
    auto code = rebuild_set();
    Coverage C;
    C.rebuild(code);
    int best = C.uncovered;
    auto best_leaders = leaders;
    auto best_patches = patches;
    std::cout << "coset start unc=" << best << " ncosets=" << ncosets
              << " patches=" << npatches << " M=" << code.size() << "\n";

    std::vector<int> holes;
    for (int step = 1; step <= steps; ++step) {
        if (C.uncovered == 0) break;
        C.collect_uncovered(holes);
        int hole = holes[rng() % holes.size()];
        double T = 6.0 * std::pow(0.02 / 6.0, double(step) / steps);

        bool patch_move = npatches > 0 && (rng() % 3 == 0);
        if (patch_move) {
            if ((int)patches.size() < npatches) {
                patches.push_back(random_in_ball(hole, RADIUS, rng));
                code = rebuild_set();
                C.rebuild(code);
            } else {
                int i = rng() % npatches;
                int old = patches[i];
                int nw = random_in_ball(hole, RADIUS, rng);
                patches[i] = nw;
                auto newcode = rebuild_set();
                Coverage C2;
                C2.rebuild(newcode);
                int delta = C2.uncovered - C.uncovered;
                bool accept = delta <= 0;
                if (!accept) {
                    std::uniform_real_distribution<double> U(0, 1);
                    accept = U(rng) < std::exp(-delta / std::max(T, 1e-9));
                }
                if (accept) {
                    code.swap(newcode);
                    C.cov.swap(C2.cov);
                    C.uncovered = C2.uncovered;
                } else {
                    patches[i] = old;
                    rebuild_set();
                }
            }
        } else {
            int i = rng() % ncosets;
            int old = leaders[i];
            int nw;
            if (rng() % 2 == 0) nw = random_in_ball(hole, RADIUS, rng);
            else {
                nw = old;
                int c = rng() % NCOORD;
                int orig = get_sym(old, c);
                int a = rng() % (Q - 1);
                if (a >= orig) ++a;
                nw = set_sym(old, c, a);
            }
            int id = coset_id(nw);
            bool clash = false;
            for (int j = 0; j < ncosets; ++j)
                if (j != i && coset_id(leaders[j]) == id) clash = true;
            if (clash) continue;
            leaders[i] = nw;
            auto newcode = rebuild_set();
            Coverage C2;
            C2.rebuild(newcode);
            int delta = C2.uncovered - C.uncovered;
            bool accept = delta <= 0;
            if (!accept) {
                std::uniform_real_distribution<double> U(0, 1);
                accept = U(rng) < std::exp(-delta / std::max(T, 1e-9));
            }
            if (accept) {
                code.swap(newcode);
                C.cov.swap(C2.cov);
                C.uncovered = C2.uncovered;
            } else {
                leaders[i] = old;
                rebuild_set();
            }
        }
        if (C.uncovered < best) {
            best = C.uncovered;
            best_leaders = leaders;
            best_patches = patches;
            std::cout << "coset best unc=" << best << " step=" << step
                      << " M=" << (ncosets * 4 + (int)best_patches.size()) << "\n";
            std::cout.flush();
            if (!out_path.empty()) {
                auto bc = expand_repetition_cosets(best_leaders);
                for (int p : best_patches) bc.push_back(p);
                save_code(out_path, bc);
            }
            if (best == 0) break;
        }
        if (step % 500 == 0) {
            std::cout << "coset step " << step << " unc=" << C.uncovered
                      << " best=" << best << "\n";
            std::cout.flush();
        }
    }
    std::cout << "COSET SEARCH DONE best_unc=" << best << "\n";
    return best == 0 ? 0 : 1;
}

// Drop one word from a covering and try to repair at size M-? keep same size by
// relocating remaining words. Used for 52 -> 51: start with 51 words.
static int cmd_drop_repair(const std::string& path, int drop_idx, int steps,
                           uint64_t seed, const std::string& out_path) {
    std::vector<int> code;
    if (!load_code(path, code)) return 2;
    if (drop_idx < 0 || drop_idx >= (int)code.size()) {
        std::cerr << "bad drop index\n";
        return 2;
    }
    std::cout << "dropping " << word_to_str(code[drop_idx]) << "\n";
    code.erase(code.begin() + drop_idx);
    SearchState S;
    S.code = code;
    S.C.rebuild(S.code);
    S.best_unc = S.C.uncovered;
    S.best_code = S.code;
    std::cout << "after drop M=" << S.code.size() << " unc=" << S.C.uncovered << "\n";
    std::mt19937 rng(seed);
    local_search(S, steps, rng, 4.0, 0.02, 10, nullptr, 0);
    std::cout << "drop-repair best_unc=" << S.best_unc << "\n";
    if (!out_path.empty()) save_code(out_path, S.best_code);
    return S.best_unc == 0 ? 0 : 1;
}

static void usage() {
    std::cerr
        << "usage:\n"
        << "  solver verify <code.txt>\n"
        << "  solver deletion <code.txt>\n"
        << "  solver stats <code.txt>\n"
        << "  solver search <M> <steps> <restarts> <seed> [warm.txt] [out.txt]\n"
        << "  solver coset <ncosets> <npatches> <steps> <seed> [out.txt]\n"
        << "  solver droprepair <code.txt> <drop_idx> <steps> <seed> [out.txt]\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        usage();
        return 2;
    }
    std::string cmd = argv[1];
    if (cmd == "verify" && argc >= 3) return cmd_verify(argv[2]);
    if (cmd == "deletion" && argc >= 3) return cmd_deletion(argv[2]);
    if (cmd == "stats" && argc >= 3) return cmd_stats(argv[2]);
    if (cmd == "search" && argc >= 6) {
        int M = atoi(argv[2]);
        int steps = atoi(argv[3]);
        int restarts = atoi(argv[4]);
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        std::string warm = argc >= 7 ? argv[6] : "";
        std::string out = argc >= 8 ? argv[7] : "";
        if (warm == "-") warm.clear();
        return cmd_search(M, steps, restarts, seed, warm, out);
    }
    if (cmd == "coset" && argc >= 6) {
        int ncosets = atoi(argv[2]);
        int npatches = atoi(argv[3]);
        int steps = atoi(argv[4]);
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        std::string out = argc >= 7 ? argv[6] : "";
        return cmd_coset_search(ncosets, npatches, steps, seed, out);
    }
    if (cmd == "droprepair" && argc >= 6) {
        std::string path = argv[2];
        int drop = atoi(argv[3]);
        int steps = atoi(argv[4]);
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        std::string out = argc >= 7 ? argv[6] : "";
        return cmd_drop_repair(path, drop, steps, seed, out);
    }
    usage();
    return 2;
}
