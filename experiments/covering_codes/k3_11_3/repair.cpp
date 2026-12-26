// Hole-directed repair search for K_3(11,3) at fixed M.
// Fast replacement delta via ball stamps.
//
// Build: g++ -O3 -march=native -fopenmp -std=c++17 repair.cpp -o repair

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int Q = 3, N = 11, R = 3, SPACE = 177147, BALL = 1563;

static uint8_t DIG[SPACE][N];
static int POW3[N];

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
                            out[n++] =
                                add_coord(add_coord(add_coord(center, p, d1), q, d2), r, d3);
}

static int parse_word(const std::string& s) {
    int x = 0;
    for (int i = 0; i < N; ++i) x += (s[i] - '0') * POW3[i];
    return x;
}
static std::string word_str(int x) {
    std::string s(N, '0');
    for (int i = 0; i < N; ++i) s[i] = static_cast<char>('0' + DIG[x][i]);
    return s;
}

struct State {
    int M = 0;
    std::vector<int> code;
    std::vector<int> pos;
    std::vector<uint16_t> cov;
    std::vector<int> holes_list;
    std::vector<int> hole_pos;
    int holes = 0;
    int buf[BALL], buf2[BALL];
    std::vector<int> stamp;
    int stamp_id = 1;

    explicit State(int M_ = 0)
        : M(M_), pos(SPACE, -1), cov(SPACE, 0), hole_pos(SPACE, -1), stamp(SPACE, 0) {
        holes_list.reserve(SPACE);
    }

    void add_hole(int x) {
        if (hole_pos[x] != -1) return;
        hole_pos[x] = (int)holes_list.size();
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
    void clear_empty() {
        code.clear();
        std::fill(pos.begin(), pos.end(), -1);
        std::fill(cov.begin(), cov.end(), 0);
        holes_list.clear();
        std::fill(hole_pos.begin(), hole_pos.end(), -1);
        holes = 0;
        for (int x = 0; x < SPACE; ++x) add_hole(x);
    }
    bool contains(int c) const { return pos[c] >= 0; }

    void add_word(int c) {
        if (contains(c)) return;
        pos[c] = (int)code.size();
        code.push_back(c);
        fill_ball(c, buf);
        for (int i = 0; i < BALL; ++i) {
            int x = buf[i];
            if (cov[x] == 0) remove_hole(x);
            ++cov[x];
        }
    }
    void remove_word_at(int idx) {
        int c = code[idx];
        fill_ball(c, buf);
        for (int i = 0; i < BALL; ++i) {
            int x = buf[i];
            --cov[x];
            if (cov[x] == 0) add_hole(x);
        }
        int last = code.back();
        code[idx] = last;
        pos[last] = idx;
        code.pop_back();
        pos[c] = -1;
    }
    void replace_at(int idx, int neu) {
        int old = code[idx];
        if (old == neu) return;
        fill_ball(old, buf);
        fill_ball(neu, buf2);
        for (int i = 0; i < BALL; ++i) {
            int x = buf[i];
            --cov[x];
            if (cov[x] == 0) add_hole(x);
        }
        for (int i = 0; i < BALL; ++i) {
            int x = buf2[i];
            if (cov[x] == 0) remove_hole(x);
            ++cov[x];
        }
        pos[old] = -1;
        pos[neu] = idx;
        code[idx] = neu;
    }

    int next_stamp() {
        ++stamp_id;
        if (stamp_id == 0x7fffffff) {
            std::fill(stamp.begin(), stamp.end(), 0);
            stamp_id = 1;
        }
        return stamp_id;
    }

    // Hole delta if code[idx] is replaced by neu. Does not modify state.
    int delta_replace(int idx, int neu) {
        int old = code[idx];
        if (old == neu || contains(neu)) return 0;
        fill_ball(old, buf);
        fill_ball(neu, buf2);
        int sid_old = next_stamp();
        for (int i = 0; i < BALL; ++i) stamp[buf[i]] = sid_old;
        int sid_neu = next_stamp();
        for (int i = 0; i < BALL; ++i) stamp[buf2[i]] = sid_neu;
        int delta = 0;
        for (int i = 0; i < BALL; ++i) {
            int x = buf[i];
            if (stamp[x] == sid_neu) continue;  // still covered by neu
            if (cov[x] == 1) ++delta;           // uniquely covered by old
        }
        for (int i = 0; i < BALL; ++i) {
            int x = buf2[i];
            if (stamp[x] == sid_old) continue;
            if (cov[x] == 0) --delta;
        }
        return delta;
    }

    int unique_coverage_at(int idx) {
        fill_ball(code[idx], buf);
        int u = 0;
        for (int i = 0; i < BALL; ++i) u += cov[buf[i]] == 1;
        return u;
    }

    void snapshot_from(const State& src) {
        M = src.M;
        code = src.code;
        pos = src.pos;
        cov = src.cov;
        holes_list = src.holes_list;
        hole_pos = src.hole_pos;
        holes = src.holes;
    }

    void save(const std::string& path) const {
        auto sorted = code;
        std::sort(sorted.begin(), sorted.end());
        std::ofstream out(path);
        for (int c : sorted) out << word_str(c) << '\n';
    }
};

static std::vector<int> read_code(const std::string& path) {
    std::ifstream in(path);
    std::vector<int> w;
    std::string line;
    while (std::getline(in, line)) {
        if (line.size() >= (size_t)N) w.push_back(parse_word(line));
    }
    return w;
}

static void linear_code_words(std::vector<int>& out) {
    static const int G[5][N] = {
        {1, 1, 0, 2, 1, 0, 1, 0, 0, 0, 0}, {1, 2, 2, 0, 2, 1, 0, 1, 0, 0, 0},
        {2, 1, 0, 2, 0, 2, 0, 0, 1, 0, 0}, {0, 0, 0, 1, 2, 0, 0, 0, 0, 1, 0},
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
                                w[i] = (uint8_t)((w[i] + coeff[g] * G[g][i]) % Q);
                        int x = 0;
                        for (int i = N - 1; i >= 0; --i) x = x * Q + w[i];
                        out.push_back(x);
                    }
}

struct Config {
    int M = 242;
    double seconds = 60;
    uint64_t seed = 1;
    std::string init;
    std::string out_best = "best.txt";
    std::string out_cover = "cover.txt";
    std::string mode = "linear-drop";
};

static bool search(const Config& cfg, int* best_out) {
    std::mt19937 rng((uint32_t)cfg.seed ^ (uint32_t)(cfg.seed >> 32) ^ 0x85ebca6bu);
    State st(cfg.M), best(cfg.M), backup(cfg.M);
    st.clear_empty();

    std::vector<int> words;
    if (!cfg.init.empty())
        words = read_code(cfg.init);
    else if (cfg.mode == "linear-drop") {
        linear_code_words(words);
        std::shuffle(words.begin(), words.end(), rng);
        words.resize(cfg.M);
    } else if (cfg.mode == "linear") {
        linear_code_words(words);
    }
    for (int w : words) {
        if ((int)st.code.size() >= cfg.M) break;
        st.add_word(w);
    }
    while ((int)st.code.size() < cfg.M) {
        int x = (int)(rng() % SPACE);
        if (!st.contains(x)) st.add_word(x);
    }

    best.snapshot_from(st);
    int best_holes = st.holes;
    st.save(cfg.out_best);
    std::printf("INIT seed=%llu holes=%d M=%d\n", (unsigned long long)cfg.seed, st.holes,
                cfg.M);
    std::fflush(stdout);
    if (best_holes == 0) {
        st.save(cfg.out_cover);
        if (best_out) *best_out = 0;
        return true;
    }

    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    std::uniform_real_distribution<double> U(0, 1);
    long long iter = 0, last_improve = 0;
    std::vector<int> order(cfg.M);
    std::iota(order.begin(), order.end(), 0);

    auto consider = [&]() {
        if (st.holes < best_holes) {
            best_holes = st.holes;
            best.snapshot_from(st);
            last_improve = iter;
            st.save(cfg.out_best);
            std::printf("seed=%llu iter=%lld holes=%d t=%.1f\n", (unsigned long long)cfg.seed,
                        iter, best_holes, elapsed());
            std::fflush(stdout);
            if (best_holes == 0) st.save(cfg.out_cover);
        }
    };

    while (elapsed() < cfg.seconds) {
        ++iter;
        double frac = std::min(1.0, elapsed() / cfg.seconds);
        double T = 4.0 * std::pow(0.03 / 4.0, frac);
        int old_holes = st.holes;
        int kind = (int)(rng() % 100);

        if (kind < 55 && st.holes > 0) {
            // Evaluate candidate replacements covering a random hole; pick best / SA.
            int hole = st.holes_list[rng() % st.holes_list.size()];
            fill_ball(hole, st.buf);
            int best_d = 1000000000, bi = -1, bn = -1;
            int samples_c = 24;
            int samples_w = 24;
            for (int sc = 0; sc < samples_c; ++sc) {
                int cand = st.buf[rng() % BALL];
                if (st.contains(cand)) continue;
                for (int sw = 0; sw < samples_w; ++sw) {
                    int idx = (int)(rng() % st.code.size());
                    int d = st.delta_replace(idx, cand);
                    if (d < best_d) {
                        best_d = d;
                        bi = idx;
                        bn = cand;
                    }
                }
            }
            if (bi < 0) continue;
            bool accept = best_d <= 0 || U(rng) < std::exp(-best_d / std::max(T, 1e-9));
            if (accept) st.replace_at(bi, bn);
        } else if (kind < 75) {
            // 1-coordinate SA move
            int idx = (int)(rng() % st.code.size());
            int old = st.code[idx];
            int p = (int)(rng() % N);
            int neu = add_coord(old, p, 1 + (int)(rng() % 2));
            if (st.contains(neu)) continue;
            int d = st.delta_replace(idx, neu);
            bool accept = d <= 0 || U(rng) < std::exp(-d / std::max(T, 1e-9));
            if (accept) st.replace_at(idx, neu);
        } else if (kind < 90) {
            // Replace a low-unique word by a word covering a hole, exhaustive over sampled words.
            if (st.holes == 0) continue;
            int hole = st.holes_list[rng() % st.holes_list.size()];
            fill_ball(hole, st.buf2);
            // choose low unique word among samples
            int bi = (int)(rng() % st.code.size());
            int bu = st.unique_coverage_at(bi);
            for (int s = 0; s < 16; ++s) {
                int i = (int)(rng() % st.code.size());
                int u = st.unique_coverage_at(i);
                if (u < bu) {
                    bu = u;
                    bi = i;
                }
            }
            int best_d = 1000000000, bn = -1;
            for (int t = 0; t < BALL; t += 1 + (int)(rng() % 3)) {
                int cand = st.buf2[t];
                if (st.contains(cand)) continue;
                int d = st.delta_replace(bi, cand);
                if (d < best_d) {
                    best_d = d;
                    bn = cand;
                }
            }
            if (bn < 0) continue;
            bool accept = best_d <= 0 || U(rng) < std::exp(-best_d / std::max(T, 1e-9));
            if (accept) st.replace_at(bi, bn);
        } else {
            // Small LNS
            backup.snapshot_from(st);
            int k = 1 + (int)(rng() % 4);
            for (int r = 0; r < k; ++r) {
                int bi = (int)(rng() % st.code.size());
                int bu = st.unique_coverage_at(bi);
                for (int s = 0; s < 10; ++s) {
                    int i = (int)(rng() % st.code.size());
                    int u = st.unique_coverage_at(i);
                    if (u < bu) {
                        bu = u;
                        bi = i;
                    }
                }
                st.remove_word_at(bi);
            }
            while ((int)st.code.size() < cfg.M) {
                int pick = -1, gain = -1;
                int trials = 40;
                int buf[BALL];
                for (int t = 0; t < trials; ++t) {
                    int cand;
                    if (!st.holes_list.empty() && (rng() % 100) < 90) {
                        int hole = st.holes_list[rng() % st.holes_list.size()];
                        fill_ball(hole, buf);
                        cand = buf[rng() % BALL];
                    } else
                        cand = (int)(rng() % SPACE);
                    if (st.contains(cand)) continue;
                    fill_ball(cand, buf);
                    int g = 0;
                    for (int i = 0; i < BALL; ++i) g += st.cov[buf[i]] == 0;
                    if (g > gain) {
                        gain = g;
                        pick = cand;
                    }
                }
                if (pick < 0) {
                    for (int x = 0; x < SPACE; ++x)
                        if (!st.contains(x)) {
                            pick = x;
                            break;
                        }
                }
                st.add_word(pick);
            }
            int d = st.holes - old_holes;
            bool accept = d <= 0 || U(rng) < std::exp(-d / std::max(T, 1e-9));
            if (!accept) st.snapshot_from(backup);
        }

        consider();
        if (best_holes == 0) {
            if (best_out) *best_out = 0;
            return true;
        }

        if (iter - last_improve > 20000) {
            st.snapshot_from(best);
            int kicks = 4 + (int)(rng() % 10);
            for (int k = 0; k < kicks; ++k) {
                int idx = (int)(rng() % st.code.size());
                int old = st.code[idx];
                int neu = old;
                int nchg = 1 + (int)(rng() % 2);
                for (int c = 0; c < nchg; ++c) {
                    int p = (int)(rng() % N);
                    neu = add_coord(neu, p, 1 + (int)(rng() % 2));
                }
                if (!st.contains(neu) && neu != old) st.replace_at(idx, neu);
            }
            last_improve = iter;
        }

        if (iter % 5000 == 0) {
            std::printf("seed=%llu iter=%lld cur=%d best=%d T=%.3f t=%.1f\n",
                        (unsigned long long)cfg.seed, iter, st.holes, best_holes, T,
                        elapsed());
            std::fflush(stdout);
        }
    }

    st.snapshot_from(best);
    st.save(cfg.out_best);
    if (best_out) *best_out = best_holes;
    std::printf("DONE seed=%llu best_holes=%d iters=%lld\n", (unsigned long long)cfg.seed,
                best_holes, iter);
    return best_holes == 0;
}

int main(int argc, char** argv) {
    POW3[0] = 1;
    for (int i = 1; i < N; ++i) POW3[i] = POW3[i - 1] * Q;
    for (int x = 0; x < SPACE; ++x) {
        int t = x;
        for (int i = 0; i < N; ++i) {
            DIG[x][i] = (uint8_t)(t % Q);
            t /= Q;
        }
    }
    Config cfg;
    int restarts = 1, threads = 1;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&]() { return argv[++i]; };
        if (a == "--M")
            cfg.M = std::atoi(need());
        else if (a == "--seconds")
            cfg.seconds = std::atof(need());
        else if (a == "--seed")
            cfg.seed = std::strtoull(need(), nullptr, 10);
        else if (a == "--init")
            cfg.init = need();
        else if (a == "--mode")
            cfg.mode = need();
        else if (a == "--out-best")
            cfg.out_best = need();
        else if (a == "--out-cover")
            cfg.out_cover = need();
        else if (a == "--restarts")
            restarts = std::atoi(need());
        else if (a == "--threads")
            threads = std::atoi(need());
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
        Config c = cfg;
        c.seed = cfg.seed + 10007ull * (uint64_t)(r + 1);
        if (restarts > 1) {
            c.out_best = cfg.out_best + ".r" + std::to_string(r);
            c.out_cover = cfg.out_cover + ".r" + std::to_string(r);
        }
        int bh = 0;
        bool ok = search(c, &bh);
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
