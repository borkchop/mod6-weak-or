// Fast ternary covering-code search for K_3(11,3).
// Incremental coverage, hole list, SA, tabu, LNS ruin-and-recreate.
//
// Build: g++ -O3 -march=native -fopenmp -std=c++17 solver.cpp -o solver

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int Q = 3;
static constexpr int N = 11;
static constexpr int R = 3;
static constexpr int SPACE = 177147;
static constexpr int BALL = 1563;

static uint8_t DIG[SPACE][N];
static int POW3[N];

static inline int encode_digits(const uint8_t* d) {
    int x = 0;
    for (int i = N - 1; i >= 0; --i) x = x * Q + d[i];
    return x;
}

static void init_tables() {
    POW3[0] = 1;
    for (int i = 1; i < N; ++i) POW3[i] = POW3[i - 1] * Q;
    for (int x = 0; x < SPACE; ++x) {
        int t = x;
        for (int i = 0; i < N; ++i) {
            DIG[x][i] = static_cast<uint8_t>(t % Q);
            t /= Q;
        }
    }
}

static inline int add_coord(int center, int p, int delta) {
    int nd = DIG[center][p] + delta;
    if (nd >= Q) nd -= Q;
    return center + (nd - DIG[center][p]) * POW3[p];
}

static inline void fill_ball(int center, int* out) {
    int n = 0;
    out[n++] = center;
    for (int p = 0; p < N; ++p)
        for (int d1 = 1; d1 <= 2; ++d1) out[n++] = add_coord(center, p, d1);
    for (int p = 0; p < N; ++p)
        for (int q = p + 1; q < N; ++q)
            for (int d1 = 1; d1 <= 2; ++d1)
                for (int d2 = 1; d2 <= 2; ++d2)
                    out[n++] = add_coord(add_coord(center, p, d1), q, d2);
    for (int p = 0; p < N; ++p)
        for (int q = p + 1; q < N; ++q)
            for (int r = q + 1; r < N; ++r)
                for (int d1 = 1; d1 <= 2; ++d1)
                    for (int d2 = 1; d2 <= 2; ++d2)
                        for (int d3 = 1; d3 <= 2; ++d3)
                            out[n++] = add_coord(add_coord(add_coord(center, p, d1), q, d2),
                                                 r, d3);
}

static std::string word_str(int x) {
    std::string s(N, '0');
    for (int i = 0; i < N; ++i) s[i] = static_cast<char>('0' + DIG[x][i]);
    return s;
}

static int parse_word(const std::string& s) {
    if (static_cast<int>(s.size()) != N) return -1;
    uint8_t d[N];
    for (int i = 0; i < N; ++i) {
        if (s[i] < '0' || s[i] >= '0' + Q) return -1;
        d[i] = static_cast<uint8_t>(s[i] - '0');
    }
    return encode_digits(d);
}

struct CoverState {
    int M = 0;
    std::vector<int> code;
    std::vector<int> pos_in_code;  // SPACE -> index or -1
    std::vector<uint16_t> cov;
    std::vector<int> holes_list;
    std::vector<int> hole_pos;  // SPACE -> index in holes_list or -1
    int holes = 0;
    int ball_buf[BALL];
    int ball_buf2[BALL];

    explicit CoverState(int M_ = 0)
        : M(M_),
          pos_in_code(SPACE, -1),
          cov(SPACE, 0),
          hole_pos(SPACE, -1) {
        code.reserve(M);
        holes_list.reserve(SPACE);
    }

    void add_hole(int x) {
        if (hole_pos[x] != -1) return;
        hole_pos[x] = static_cast<int>(holes_list.size());
        holes_list.push_back(x);
        ++holes;
    }
    void remove_hole(int x) {
        int p = hole_pos[x];
        if (p < 0) return;
        int last = holes_list.back();
        holes_list[p] = last;
        hole_pos[last] = p;
        holes_list.pop_back();
        hole_pos[x] = -1;
        --holes;
    }

    void clear() {
        code.clear();
        std::fill(pos_in_code.begin(), pos_in_code.end(), -1);
        std::fill(cov.begin(), cov.end(), 0);
        holes_list.clear();
        std::fill(hole_pos.begin(), hole_pos.end(), -1);
        holes = 0;
        for (int x = 0; x < SPACE; ++x) add_hole(x);
    }

    bool contains(int c) const { return pos_in_code[c] >= 0; }

    void add_word(int c) {
        if (contains(c)) return;
        pos_in_code[c] = static_cast<int>(code.size());
        code.push_back(c);
        fill_ball(c, ball_buf);
        for (int i = 0; i < BALL; ++i) {
            int x = ball_buf[i];
            if (cov[x] == 0) remove_hole(x);
            ++cov[x];
        }
    }

    void remove_word_at(int idx) {
        int c = code[idx];
        fill_ball(c, ball_buf);
        for (int i = 0; i < BALL; ++i) {
            int x = ball_buf[i];
            --cov[x];
            if (cov[x] == 0) add_hole(x);
        }
        int last = code.back();
        code[idx] = last;
        pos_in_code[last] = idx;
        code.pop_back();
        pos_in_code[c] = -1;
    }

    void replace_at(int idx, int neu) {
        int old = code[idx];
        if (old == neu) return;
        fill_ball(old, ball_buf);
        fill_ball(neu, ball_buf2);
        for (int i = 0; i < BALL; ++i) {
            int x = ball_buf[i];
            --cov[x];
            if (cov[x] == 0) add_hole(x);
        }
        for (int i = 0; i < BALL; ++i) {
            int x = ball_buf2[i];
            if (cov[x] == 0) remove_hole(x);
            ++cov[x];
        }
        pos_in_code[old] = -1;
        pos_in_code[neu] = idx;
        code[idx] = neu;
    }

    int unique_coverage_at(int idx) {
        fill_ball(code[idx], ball_buf);
        int u = 0;
        for (int i = 0; i < BALL; ++i) u += cov[ball_buf[i]] == 1;
        return u;
    }

    int gain_if_added(int c) {
        fill_ball(c, ball_buf);
        int g = 0;
        for (int i = 0; i < BALL; ++i) g += cov[ball_buf[i]] == 0;
        return g;
    }

    void save(const std::string& path) const {
        std::vector<int> sorted = code;
        std::sort(sorted.begin(), sorted.end());
        std::ofstream out(path);
        for (int c : sorted) out << word_str(c) << '\n';
    }

    void snapshot_from(const CoverState& src) {
        M = src.M;
        code = src.code;
        pos_in_code = src.pos_in_code;
        cov = src.cov;
        holes_list = src.holes_list;
        hole_pos = src.hole_pos;
        holes = src.holes;
    }
};

static std::vector<int> read_code_file(const std::string& path) {
    std::ifstream in(path);
    std::vector<int> words;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::string tok;
        auto flush = [&]() {
            if (tok.empty()) return;
            int w = parse_word(tok);
            if (w >= 0) words.push_back(w);
            tok.clear();
        };
        for (char ch : line) {
            if (ch == ' ' || ch == '\t' || ch == ',' || ch == '\r')
                flush();
            else
                tok.push_back(ch);
        }
        flush();
    }
    return words;
}

static int random_unused(const CoverState& st, std::mt19937& rng) {
    std::uniform_int_distribution<int> dist(0, SPACE - 1);
    for (int t = 0; t < 20000; ++t) {
        int x = dist(rng);
        if (!st.contains(x)) return x;
    }
    for (int x = 0; x < SPACE; ++x)
        if (!st.contains(x)) return x;
    return 0;
}

static void greedy_build(CoverState& st, std::mt19937& rng, int noise) {
    st.clear();
    std::vector<int> score(SPACE, BALL);
    int buf[BALL];
    int buf2[BALL];
    std::vector<uint8_t> uncovered(SPACE, 1);
    while (static_cast<int>(st.code.size()) < st.M) {
        int best = -1, bests = -1;
        for (int x = 0; x < SPACE; ++x) {
            if (st.contains(x)) continue;
            int s = score[x];
            if (noise) s += static_cast<int>(rng() % (noise + 1));
            if (s > bests) {
                bests = s;
                best = x;
            }
        }
        if (best < 0) best = random_unused(st, rng);
        fill_ball(best, buf);
        std::vector<int> newly;
        newly.reserve(BALL);
        for (int i = 0; i < BALL; ++i) {
            int y = buf[i];
            if (uncovered[y]) {
                uncovered[y] = 0;
                newly.push_back(y);
            }
        }
        for (int y : newly) {
            fill_ball(y, buf2);
            for (int i = 0; i < BALL; ++i) --score[buf2[i]];
        }
        st.add_word(best);
    }
}

static void linear_code_words(std::vector<int>& out) {
    static const int G[5][N] = {
        {1, 1, 0, 2, 1, 0, 1, 0, 0, 0, 0},
        {1, 2, 2, 0, 2, 1, 0, 1, 0, 0, 0},
        {2, 1, 0, 2, 0, 2, 0, 0, 1, 0, 0},
        {0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0},
        {2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 1},
    };
    out.clear();
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c)
                for (int d = 0; d < 3; ++d)
                    for (int e = 0; e < 3; ++e) {
                        uint8_t w[N] = {0};
                        int coeff[5] = {a, b, c, d, e};
                        for (int g = 0; g < 5; ++g)
                            for (int i = 0; i < N; ++i)
                                w[i] = static_cast<uint8_t>((w[i] + coeff[g] * G[g][i]) % Q);
                        out.push_back(encode_digits(w));
                    }
}

static int min_unique_index(CoverState& st, std::mt19937& rng, int samples) {
    int M = static_cast<int>(st.code.size());
    std::uniform_int_distribution<int> id(0, M - 1);
    int best_i = id(rng);
    int best_u = st.unique_coverage_at(best_i);
    int trials = std::min(M, std::max(1, samples));
    for (int t = 1; t < trials; ++t) {
        int i = id(rng);
        int u = st.unique_coverage_at(i);
        if (u < best_u) {
            best_u = u;
            best_i = i;
        }
    }
    return best_i;
}

static int mutate_word(int w, int nchg, std::mt19937& rng) {
    uint8_t tmp[N];
    std::memcpy(tmp, DIG[w], N);
    int used[N] = {0};
    int placed = 0;
    std::uniform_int_distribution<int> posd(0, N - 1);
    std::uniform_int_distribution<int> deld(1, 2);
    while (placed < nchg) {
        int p = posd(rng);
        if (used[p]) continue;
        used[p] = 1;
        tmp[p] = static_cast<uint8_t>((tmp[p] + deld(rng)) % Q);
        ++placed;
    }
    return encode_digits(tmp);
}

static int pull_toward(int w, int target, int nchg, std::mt19937& rng) {
    uint8_t tmp[N];
    std::memcpy(tmp, DIG[w], N);
    int diff[N];
    int nd = 0;
    for (int i = 0; i < N; ++i)
        if (DIG[w][i] != DIG[target][i]) diff[nd++] = i;
    if (nd == 0) return mutate_word(w, 1, rng);
    std::shuffle(diff, diff + nd, rng);
    int use = std::min(nchg, nd);
    for (int k = 0; k < use; ++k) tmp[diff[k]] = DIG[target][diff[k]];
    return encode_digits(tmp);
}

struct SearchConfig {
    int M = 242;
    double seconds = 60;
    uint64_t seed = 1;
    std::string init_file;
    std::string init_mode = "greedy";
    std::string out_best = "best.txt";
    std::string out_cover = "cover.txt";
    int report_every = 50000;
    double t0 = 3.0;
    double t1 = 0.05;
};

static bool search_once(const SearchConfig& cfg, int* best_holes_out) {
    std::mt19937 rng(static_cast<uint32_t>(cfg.seed) ^
                     static_cast<uint32_t>(cfg.seed >> 32) ^ 0x9e3779b9u);
    CoverState st(cfg.M);
    CoverState best(cfg.M);
    CoverState backup(cfg.M);

    auto load_words = [&](std::vector<int> words) {
        st.clear();
        std::unordered_set<int> seen;
        for (int w : words) {
            if (w < 0 || w >= SPACE || !seen.insert(w).second) continue;
            st.add_word(w);
            if (static_cast<int>(st.code.size()) == cfg.M) break;
        }
        while (static_cast<int>(st.code.size()) < cfg.M) st.add_word(random_unused(st, rng));
    };

    if (!cfg.init_file.empty()) {
        auto words = read_code_file(cfg.init_file);
        if (words.empty()) {
            std::fprintf(stderr, "failed to read init %s\n", cfg.init_file.c_str());
            return false;
        }
        load_words(words);
    } else if (cfg.init_mode == "random") {
        st.clear();
        while (static_cast<int>(st.code.size()) < cfg.M) st.add_word(random_unused(st, rng));
    } else if (cfg.init_mode == "linear-drop") {
        std::vector<int> lin;
        linear_code_words(lin);
        std::shuffle(lin.begin(), lin.end(), rng);
        lin.resize(cfg.M);
        load_words(lin);
    } else if (cfg.init_mode == "linear-shift") {
        std::vector<int> lin;
        linear_code_words(lin);
        std::shuffle(lin.begin(), lin.end(), rng);
        lin.resize(std::min(cfg.M, static_cast<int>(lin.size())));
        for (int& w : lin) {
            if ((rng() % 100) < 15) w = mutate_word(w, 1, rng);
        }
        load_words(lin);
    } else {
        greedy_build(st, rng, (cfg.seed % 2) ? 0 : 3);
    }

    best.snapshot_from(st);
    int best_holes = st.holes;

    auto t_start = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start)
            .count();
    };

    std::printf("INIT seed=%llu mode=%s holes=%d M=%d\n", (unsigned long long)cfg.seed,
                cfg.init_file.empty() ? cfg.init_mode.c_str() : "file", st.holes, cfg.M);
    std::fflush(stdout);
    st.save(cfg.out_best);

    std::vector<int> tabu_until(SPACE, 0);
    long long iter = 0;
    long long last_improve = 0;
    std::uniform_real_distribution<double> U(0.0, 1.0);

    auto consider_best = [&]() {
        if (st.holes < best_holes) {
            best_holes = st.holes;
            best.snapshot_from(st);
            last_improve = iter;
            st.save(cfg.out_best);
            std::printf("seed=%llu iter=%lld holes=%d M=%d t=%.1fs\n",
                        (unsigned long long)cfg.seed, iter, best_holes, cfg.M, elapsed());
            std::fflush(stdout);
            if (best_holes == 0) st.save(cfg.out_cover);
        }
    };

    if (best_holes == 0) {
        st.save(cfg.out_cover);
        if (best_holes_out) *best_holes_out = 0;
        return true;
    }

    while (elapsed() < cfg.seconds) {
        ++iter;
        double frac = std::min(1.0, elapsed() / cfg.seconds);
        double T = cfg.t0 * std::pow(cfg.t1 / cfg.t0, frac);
        int old_holes = st.holes;
        int move_type = static_cast<int>(rng() % 100);

        if (move_type < 8) {
            // LNS: remove k low-unique words, greedy refill on holes.
            backup.snapshot_from(st);
            int k = 3 + static_cast<int>(rng() % 8);  // 3..10
            for (int r = 0; r < k && !st.code.empty(); ++r) {
                int i = min_unique_index(st, rng, 12);
                st.remove_word_at(i);
            }
            while (static_cast<int>(st.code.size()) < cfg.M) {
                int pick = -1, pick_gain = -1;
                int trials = 24;
                for (int t = 0; t < trials; ++t) {
                    int cand;
                    if (!st.holes_list.empty() && (rng() % 100) < 85) {
                        int hole = st.holes_list[rng() % st.holes_list.size()];
                        // random ball point of hole
                        int buf[BALL];
                        fill_ball(hole, buf);
                        cand = buf[rng() % BALL];
                    } else {
                        cand = random_unused(st, rng);
                    }
                    if (st.contains(cand)) continue;
                    int g = st.gain_if_added(cand);
                    if (g > pick_gain) {
                        pick_gain = g;
                        pick = cand;
                    }
                }
                if (pick < 0) pick = random_unused(st, rng);
                st.add_word(pick);
            }
            int delta = st.holes - old_holes;
            bool accept = delta <= 0 || U(rng) < std::exp(-delta / std::max(T, 1e-9));
            if (!accept) st.snapshot_from(backup);
            consider_best();
            if (best_holes == 0) {
                if (best_holes_out) *best_holes_out = 0;
                return true;
            }
            continue;
        }

        int idx = static_cast<int>(rng() % st.code.size());
        int old_word = st.code[idx];
        int neu = -1;

        if (st.holes > 0 && move_type < 55) {
            // Hole-directed pull.
            int hole = st.holes_list[rng() % st.holes_list.size()];
            if ((rng() % 100) < 40) idx = min_unique_index(st, rng, 8);
            old_word = st.code[idx];
            int nchg = 1 + static_cast<int>(rng() % 3);
            neu = pull_toward(old_word, hole, nchg, rng);
            if (st.contains(neu) || neu == old_word) {
                // place a random coverer of the hole by replacing this word
                int buf[BALL];
                fill_ball(hole, buf);
                neu = buf[rng() % BALL];
            }
        } else if (move_type < 85) {
            // Classic SA: change 1 coordinate of a random codeword.
            int p = static_cast<int>(rng() % N);
            uint8_t tmp[N];
            std::memcpy(tmp, DIG[old_word], N);
            uint8_t nd = static_cast<uint8_t>((tmp[p] + 1 + (rng() % 2)) % Q);
            tmp[p] = nd;
            neu = encode_digits(tmp);
        } else {
            neu = mutate_word(old_word, 2, rng);
        }

        if (neu < 0 || neu == old_word || st.contains(neu)) continue;
        if (tabu_until[neu] > iter && (rng() % 100) < 70 && st.holes >= best_holes) continue;

        st.replace_at(idx, neu);
        int delta = st.holes - old_holes;
        bool accept = false;
        if (delta <= 0)
            accept = true;
        else if (U(rng) < std::exp(-static_cast<double>(delta) / std::max(T, 1e-9)))
            accept = true;
        if (!accept) {
            int cur = st.pos_in_code[neu];
            st.replace_at(cur, old_word);
        } else {
            tabu_until[neu] = static_cast<int>(iter + 6 + (rng() % 10));
        }

        consider_best();
        if (best_holes == 0) {
            if (best_holes_out) *best_holes_out = 0;
            return true;
        }

        if (iter - last_improve > 25000) {
            st.snapshot_from(best);
            int kicks = 8 + static_cast<int>(rng() % 16);
            for (int k = 0; k < kicks; ++k) {
                int i = static_cast<int>(rng() % st.code.size());
                int nword = mutate_word(st.code[i], 1 + (rng() % 2), rng);
                if (!st.contains(nword)) st.replace_at(i, nword);
            }
            last_improve = iter;
        }

        if (cfg.report_every > 0 && iter % cfg.report_every == 0) {
            std::printf("seed=%llu iter=%lld cur=%d best=%d T=%.3f t=%.1fs\n",
                        (unsigned long long)cfg.seed, iter, st.holes, best_holes, T,
                        elapsed());
            std::fflush(stdout);
        }
    }

    st.snapshot_from(best);
    st.save(cfg.out_best);
    if (best_holes_out) *best_holes_out = best_holes;
    std::printf("DONE seed=%llu best_holes=%d M=%d iters=%lld\n",
                (unsigned long long)cfg.seed, best_holes, cfg.M, iter);
    std::fflush(stdout);
    return best_holes == 0;
}

int main(int argc, char** argv) {
    init_tables();
    SearchConfig cfg;
    int restarts = 1;
    int threads = 1;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&](const char* name) -> const char* {
            if (i + 1 >= argc) {
                std::fprintf(stderr, "missing value for %s\n", name);
                std::exit(1);
            }
            return argv[++i];
        };
        if (a == "--M")
            cfg.M = std::atoi(need("--M"));
        else if (a == "--seconds")
            cfg.seconds = std::atof(need("--seconds"));
        else if (a == "--seed")
            cfg.seed = std::strtoull(need("--seed"), nullptr, 10);
        else if (a == "--init")
            cfg.init_file = need("--init");
        else if (a == "--init-mode")
            cfg.init_mode = need("--init-mode");
        else if (a == "--out-best")
            cfg.out_best = need("--out-best");
        else if (a == "--out-cover")
            cfg.out_cover = need("--out-cover");
        else if (a == "--t0")
            cfg.t0 = std::atof(need("--t0"));
        else if (a == "--t1")
            cfg.t1 = std::atof(need("--t1"));
        else if (a == "--restarts")
            restarts = std::atoi(need("--restarts"));
        else if (a == "--threads")
            threads = std::atoi(need("--threads"));
        else if (a == "--report-every")
            cfg.report_every = std::atoi(need("--report-every"));
        else {
            std::fprintf(stderr, "unknown arg %s\n", a.c_str());
            return 1;
        }
    }

#ifdef _OPENMP
    omp_set_num_threads(std::max(1, threads));
#endif

    int global_best = 1000000000;
    bool found = false;

#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) if (restarts > 1)
#endif
    for (int r = 0; r < restarts; ++r) {
        SearchConfig c = cfg;
        c.seed = cfg.seed + 10007ull * static_cast<uint64_t>(r + 1);
        if (restarts > 1) {
            c.out_best = cfg.out_best + ".r" + std::to_string(r);
            c.out_cover = cfg.out_cover + ".r" + std::to_string(r);
        }
        int bh = 0;
        bool ok = search_once(c, &bh);
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            if (bh < global_best) {
                global_best = bh;
                if (c.out_best != cfg.out_best) {
                    std::ifstream in(c.out_best);
                    std::ofstream out(cfg.out_best);
                    out << in.rdbuf();
                }
            }
            if (ok) {
                found = true;
                if (c.out_cover != cfg.out_cover) {
                    std::ifstream in(c.out_cover);
                    std::ofstream out(cfg.out_cover);
                    out << in.rdbuf();
                }
            }
        }
    }

    std::printf("GLOBAL best_holes=%d found=%d M=%d\n", global_best, found ? 1 : 0, cfg.M);
    return found ? 0 : 2;
}
