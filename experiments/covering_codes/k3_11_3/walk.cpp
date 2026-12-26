// Plateau walk for K_3(11,3): primary holes, secondary sum of hole distances.
// Build: g++ -O3 -march=native -fopenmp -std=c++17 walk.cpp -o walk

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <queue>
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
    for (int i = 0; i < N; ++i) s[i] = (char)('0' + DIG[x][i]);
    return s;
}

struct State {
    int M = 0;
    std::vector<int> code, pos, holes_list, hole_pos, dist;
    std::vector<uint16_t> cov;
    int holes = 0;
    long long hole_dist_sum = 0;
    int buf[BALL];

    explicit State(int M_ = 0)
        : M(M_), pos(SPACE, -1), hole_pos(SPACE, -1), dist(SPACE, -1), cov(SPACE, 0) {}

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
    void rebuild_cov_holes() {
        std::fill(cov.begin(), cov.end(), 0);
        holes_list.clear();
        std::fill(hole_pos.begin(), hole_pos.end(), -1);
        holes = 0;
        for (int c : code) {
            fill_ball(c, buf);
            for (int i = 0; i < BALL; ++i) ++cov[buf[i]];
        }
        for (int x = 0; x < SPACE; ++x)
            if (cov[x] == 0) add_hole(x);
    }
    void bfs_dist() {
        std::fill(dist.begin(), dist.end(), -1);
        std::queue<int> q;
        for (int c : code) {
            dist[c] = 0;
            q.push(c);
        }
        while (!q.empty()) {
            int u = q.front();
            q.pop();
            int du = dist[u];
            for (int p = 0; p < N; ++p) {
                int orig = DIG[u][p];
                for (int nd = 0; nd < Q; ++nd) {
                    if (nd == orig) continue;
                    int v = add_coord(u, p, (nd - orig + Q) % Q);
                    if (dist[v] < 0) {
                        dist[v] = du + 1;
                        q.push(v);
                    }
                }
            }
        }
        hole_dist_sum = 0;
        for (int h : holes_list) hole_dist_sum += dist[h];
    }
    long long energy() const { return 1000000LL * holes + hole_dist_sum; }

    void set_code(const std::vector<int>& words) {
        code = words;
        std::fill(pos.begin(), pos.end(), -1);
        for (int i = 0; i < (int)code.size(); ++i) pos[code[i]] = i;
        rebuild_cov_holes();
        bfs_dist();
    }
    void replace_at(int idx, int neu) {
        code[idx] = neu;
        std::fill(pos.begin(), pos.end(), -1);
        for (int i = 0; i < (int)code.size(); ++i) pos[code[i]] = i;
        rebuild_cov_holes();
        bfs_dist();
    }
    void save(const std::string& path) const {
        auto s = code;
        std::sort(s.begin(), s.end());
        std::ofstream out(path);
        for (int c : s) out << word_str(c) << '\n';
    }
};

static std::vector<int> read_code(const std::string& path) {
    std::ifstream in(path);
    std::vector<int> w;
    std::string line;
    while (std::getline(in, line))
        if (line.size() >= (size_t)N) w.push_back(parse_word(line));
    return w;
}

static void linear_drop(std::vector<int>& out, int M, std::mt19937& rng) {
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
    std::shuffle(out.begin(), out.end(), rng);
    if ((int)out.size() > M) out.resize(M);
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
    int M = 242;
    double seconds = 60;
    uint64_t seed = 1;
    std::string init, out_best = "best.txt", out_cover = "cover.txt";
    int restarts = 1, threads = 1;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&]() { return argv[++i]; };
        if (a == "--M")
            M = std::atoi(need());
        else if (a == "--seconds")
            seconds = std::atof(need());
        else if (a == "--seed")
            seed = std::strtoull(need(), nullptr, 10);
        else if (a == "--init")
            init = need();
        else if (a == "--out-best")
            out_best = need();
        else if (a == "--out-cover")
            out_cover = need();
        else if (a == "--restarts")
            restarts = std::atoi(need());
        else if (a == "--threads")
            threads = std::atoi(need());
    }
#ifdef _OPENMP
    omp_set_num_threads(std::max(1, threads));
#endif

    int global_best_holes = 1e9;
    long long global_best_e = (1LL << 60);
    bool found = false;

#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) if (restarts > 1)
#endif
    for (int r = 0; r < restarts; ++r) {
        std::mt19937 rng((uint32_t)(seed + 10007ull * (r + 1)));
        std::vector<int> words;
        if (!init.empty())
            words = read_code(init);
        else
            linear_drop(words, M, rng);
        if ((int)words.size() > M) words.resize(M);
        while ((int)words.size() < M) {
            int x = rng() % SPACE;
            if (std::find(words.begin(), words.end(), x) == words.end()) words.push_back(x);
        }
        State st(M), best(M);
        st.set_code(words);
        best = st;  // vectors copy; raw buf not needed
        int best_holes = st.holes;
        long long best_e = st.energy();
        std::string best_path = out_best + (restarts > 1 ? ".r" + std::to_string(r) : "");
        std::string cover_path = out_cover + (restarts > 1 ? ".r" + std::to_string(r) : "");
        st.save(best_path);
        std::printf("INIT r=%d holes=%d distsum=%lld\n", r, st.holes, st.hole_dist_sum);
        std::fflush(stdout);

        auto t0 = std::chrono::steady_clock::now();
        auto elapsed = [&]() {
            return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                .count();
        };
        std::uniform_real_distribution<double> U(0, 1);
        long long iter = 0, last_imp = 0;
        while (elapsed() < seconds) {
            ++iter;
            double T = 2.5 * std::pow(0.02 / 2.5, std::min(1.0, elapsed() / seconds));
            int idx = rng() % st.code.size();
            int old = st.code[idx];
            int neu = old;
            int kind = rng() % 100;
            if (kind < 50 && !st.holes_list.empty()) {
                int hole = st.holes_list[rng() % st.holes_list.size()];
                // pull old toward hole by 1..3 coords
                int diff[N], nd = 0;
                for (int i = 0; i < N; ++i)
                    if (DIG[old][i] != DIG[hole][i]) diff[nd++] = i;
                if (nd) {
                    int nchg = 1 + rng() % std::min(3, nd);
                    for (int i = 0; i < nd; ++i) {
                        int j = i + rng() % (nd - i);
                        std::swap(diff[i], diff[j]);
                    }
                    uint8_t tmp[N];
                    for (int i = 0; i < N; ++i) tmp[i] = DIG[old][i];
                    for (int k = 0; k < nchg; ++k) tmp[diff[k]] = DIG[hole][diff[k]];
                    neu = 0;
                    for (int i = N - 1; i >= 0; --i) neu = neu * Q + tmp[i];
                }
            } else if (kind < 80) {
                int p = rng() % N;
                neu = add_coord(old, p, 1 + rng() % 2);
            } else {
                neu = rng() % SPACE;
            }
            if (neu == old || st.pos[neu] >= 0) continue;

            State trial = st;
            trial.replace_at(idx, neu);
            long long de = trial.energy() - st.energy();
            bool accept = de <= 0 || U(rng) < std::exp(-(double)de / std::max(T * 1000.0, 1.0));
            // energy differences for distsum are small; scale T
            if (de > 0) {
                // holes dominate; if holes increase, use hole delta
                int dh = trial.holes - st.holes;
                if (dh > 0)
                    accept = U(rng) < std::exp(-(double)dh / std::max(T, 1e-9));
                else
                    accept = U(rng) < std::exp(-(double)de / std::max(T * 50.0, 1.0));
            }
            if (accept) st = trial;

            if (st.holes < best_holes || (st.holes == best_holes && st.energy() < best_e)) {
                best_holes = st.holes;
                best_e = st.energy();
                best = st;
                last_imp = iter;
                st.save(best_path);
                std::printf("r=%d iter=%lld holes=%d distsum=%lld t=%.1f\n", r, iter,
                            best_holes, st.hole_dist_sum, elapsed());
                std::fflush(stdout);
                if (best_holes == 0) st.save(cover_path);
            }
            if (best_holes == 0) break;
            if (iter - last_imp > 400) {
                st = best;
                // kick
                for (int k = 0; k < 3; ++k) {
                    int i = rng() % st.code.size();
                    int nword = add_coord(st.code[i], rng() % N, 1 + rng() % 2);
                    if (st.pos[nword] < 0) st.replace_at(i, nword);
                }
                last_imp = iter;
            }
            if (iter % 200 == 0) {
                std::printf("r=%d iter=%lld cur_holes=%d cur_dist=%lld best=%d t=%.1f\n", r,
                            iter, st.holes, st.hole_dist_sum, best_holes, elapsed());
                std::fflush(stdout);
            }
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            if (best_holes < global_best_holes ||
                (best_holes == global_best_holes && best_e < global_best_e)) {
                global_best_holes = best_holes;
                global_best_e = best_e;
                if (best_path != out_best) {
                    std::ifstream in(best_path);
                    std::ofstream out(out_best);
                    out << in.rdbuf();
                }
            }
            if (best_holes == 0) {
                found = true;
                if (cover_path != out_cover) {
                    std::ifstream in(cover_path);
                    std::ofstream out(out_cover);
                    out << in.rdbuf();
                }
            }
        }
        std::printf("DONE r=%d best_holes=%d\n", r, best_holes);
    }
    std::printf("GLOBAL best_holes=%d found=%d\n", global_best_holes, found ? 1 : 0);
    return found ? 0 : 2;
}
