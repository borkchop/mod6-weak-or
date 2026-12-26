// Search C_11-invariant ternary codes of length 11 for covering radius 3.
// Size 242 = 22 orbits of length 11 under coordinate rotation.
// Build: g++ -O3 -march=native -fopenmp -std=c++17 cyclic_search.cpp -o cyclic_search

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int Q = 3, N = 11, R = 3, SPACE = 177147, BALL = 1563;
static uint8_t DIG[SPACE][N];
static int POW3[N];
static int ROT[SPACE];  // rotate coordinates left by 1

static inline int add_coord(int center, int p, int delta) {
    int nd = DIG[center][p] + delta;
    if (nd >= Q) nd -= Q;
    return center + (nd - DIG[center][p]) * POW3[p];
}
static void fill_ball(int center, int* out) {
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
static std::string word_str(int x) {
    std::string s(N, '0');
    for (int i = 0; i < N; ++i) s[i] = (char)('0' + DIG[x][i]);
    return s;
}
static int orbit_rep(int x) {
    int best = x, y = x;
    for (int i = 0; i < N - 1; ++i) {
        y = ROT[y];
        if (y < best) best = y;
    }
    return best;
}
static int orbit_size(int x) {
    int y = ROT[x], s = 1;
    while (y != x) {
        y = ROT[y];
        ++s;
        if (s > N) break;
    }
    return s;
}

struct Cov {
    std::vector<uint16_t> cov;
    int holes = SPACE;
    int buf[BALL];
    Cov() : cov(SPACE, 0) {}
    void clear() {
        std::fill(cov.begin(), cov.end(), 0);
        holes = SPACE;
    }
    void add_word(int c) {
        fill_ball(c, buf);
        for (int i = 0; i < BALL; ++i) {
            if (cov[buf[i]] == 0) --holes;
            ++cov[buf[i]];
        }
    }
    void add_orbit(int rep) {
        int y = rep;
        for (int i = 0; i < N; ++i) {
            add_word(y);
            y = ROT[y];
            if (y == rep) break;
        }
    }
};

static std::vector<int> expand(const std::vector<int>& reps) {
    std::unordered_set<int> s;
    for (int r : reps) {
        int y = r;
        for (int i = 0; i < N; ++i) {
            s.insert(y);
            y = ROT[y];
            if (y == r) break;
        }
    }
    return std::vector<int>(s.begin(), s.end());
}

static int eval_reps(const std::vector<int>& reps) {
    Cov c;
    c.clear();
    auto words = expand(reps);
    for (int w : words) c.add_word(w);
    return c.holes;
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
    for (int x = 0; x < SPACE; ++x) {
        // rotate left: new[i] = old[i+1], new[n-1] = old[0]
        int y = 0;
        for (int i = N - 1; i >= 0; --i) {
            int src = (i + 1) % N;
            y = y * Q + DIG[x][src];
        }
        ROT[x] = y;
    }

    int M = 242;
    int norb = M / N;  // 22 for 242
    double seconds = 60;
    uint64_t seed = 1;
    int restarts = 4, threads = 4;
    std::string out_best = "cyclic_best.txt", out_cover = "cyclic_cover.txt";
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&]() { return argv[++i]; };
        if (a == "--M") {
            M = std::atoi(need());
            norb = M / N;
        } else if (a == "--seconds")
            seconds = std::atof(need());
        else if (a == "--seed")
            seed = std::strtoull(need(), nullptr, 10);
        else if (a == "--restarts")
            restarts = std::atoi(need());
        else if (a == "--threads")
            threads = std::atoi(need());
        else if (a == "--out-best")
            out_best = need();
        else if (a == "--out-cover")
            out_cover = need();
    }
    if (M % N != 0) {
        std::fprintf(stderr, "M must be divisible by 11 for pure C11 orbits\n");
        return 1;
    }

#ifdef _OPENMP
    omp_set_num_threads(threads);
#endif
    int global_best = 1e9;
    bool found = false;

#pragma omp parallel for schedule(dynamic)
    for (int r = 0; r < restarts; ++r) {
        std::mt19937 rng((uint32_t)(seed + 9001ull * (r + 1)));
        std::vector<int> reps;
        std::unordered_set<int> used;
        while ((int)reps.size() < norb) {
            int x = rng() % SPACE;
            int rep = orbit_rep(x);
            if (orbit_size(rep) != N) continue;
            if (used.insert(rep).second) reps.push_back(rep);
        }
        int holes = eval_reps(reps);
        int best_holes = holes;
        auto best_reps = reps;
        auto t0 = std::chrono::steady_clock::now();
        auto elapsed = [&]() {
            return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
                .count();
        };
        std::uniform_real_distribution<double> U(0, 1);
        long long iter = 0;
        std::printf("INIT r=%d holes=%d norb=%d\n", r, holes, norb);
        std::fflush(stdout);
        while (elapsed() < seconds) {
            ++iter;
            double T = 8.0 * std::pow(0.05 / 8.0, std::min(1.0, elapsed() / seconds));
            int i = rng() % norb;
            int old = reps[i];
            int neu;
            if ((rng() % 100) < 70) {
                // mutate representative by 1 coord
                int p = rng() % N;
                neu = orbit_rep(add_coord(old, p, 1 + rng() % 2));
            } else {
                neu = orbit_rep(rng() % SPACE);
            }
            if (orbit_size(neu) != N || used.count(neu)) continue;
            used.erase(old);
            reps[i] = neu;
            used.insert(neu);
            int nh = eval_reps(reps);
            int d = nh - holes;
            bool accept = d <= 0 || U(rng) < std::exp(-(double)d / std::max(T, 1e-9));
            if (accept) {
                holes = nh;
                if (holes < best_holes) {
                    best_holes = holes;
                    best_reps = reps;
                    std::printf("r=%d iter=%lld holes=%d t=%.1f\n", r, iter, best_holes,
                                elapsed());
                    std::fflush(stdout);
                }
            } else {
                used.erase(neu);
                reps[i] = old;
                used.insert(old);
            }
        }
        auto words = expand(best_reps);
        std::string path = out_best + ".r" + std::to_string(r);
        {
            std::sort(words.begin(), words.end());
            std::ofstream out(path);
            for (int w : words) out << word_str(w) << '\n';
        }
#pragma omp critical
        {
            if (best_holes < global_best) {
                global_best = best_holes;
                std::ifstream in(path);
                std::ofstream out(out_best);
                out << in.rdbuf();
            }
            if (best_holes == 0) {
                found = true;
                std::ifstream in(path);
                std::ofstream out(out_cover);
                out << in.rdbuf();
            }
        }
        std::printf("DONE r=%d best_holes=%d size=%zu\n", r, best_holes, words.size());
    }
    std::printf("GLOBAL best_holes=%d found=%d M=%d\n", global_best, found ? 1 : 0, M);
    return found ? 0 : 2;
}
