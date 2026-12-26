// Fast weighted search for a 51-word K_4(10,5) covering.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 -o attack51 attack51.cpp
#include <algorithm>
#include <atomic>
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

struct Eng {
    std::vector<uint8_t> cov;
    std::vector<int> holes, pos, wt, score;
    int unc = 0;
    Eng() : cov(SPACE, 0), pos(SPACE, -1), wt(SPACE, 1), score(SPACE, 0) {}
    void add_hole(int y) { pos[y] = (int)holes.size(); holes.push_back(y); }
    void del_hole(int y) {
        int p = pos[y], last = holes.back();
        holes[p] = last; pos[last] = p; holes.pop_back(); pos[y] = -1;
    }
    void add(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) { del_hole(y); --unc; }
            if (cov[y] < 255) ++cov[y];
        });
    }
    void rem(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) return;
            if (--cov[y] == 0) { add_hole(y); ++unc; }
        });
    }
    void rebuild(const std::vector<int>& code) {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear(); std::fill(pos.begin(), pos.end(), -1); unc = 0;
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        unc = SPACE;
        for (int c : code) add(c);
    }
    void vote() {
        std::fill(score.begin(), score.end(), 0);
        int n = (int)holes.size();
        int lim = n <= 48 ? n : 48;
        for (int i = 0; i < lim; ++i) {
            int h = holes[i];
            int w = wt[h];
            walk_ball(h, RADIUS, [&](int y) { score[y] += w; });
        }
    }
    int best_center(const std::unordered_set<int>& used, std::mt19937& rng) {
        vote();
        int best = -1, bs = -1, ties = 0;
        for (int x = 0; x < SPACE; ++x) {
            if (used.count(x)) continue;
            int s = score[x];
            if (s > bs) { bs = s; best = x; ties = 1; }
            else if (s == bs) { ++ties; if ((int)(rng() % ties) == 0) best = x; }
        }
        return best;
    }
    void bump() { for (int h : holes) wt[h] += 1; }
    void decay() { for (int& w : wt) if (w > 1) w = 1 + (w - 1) / 2; }
};

static int run_search(std::vector<int> code, int steps, std::mt19937& rng,
                      const std::string& out, int tid, std::atomic<int>* gbest) {
    Eng E; E.rebuild(code);
    int best = E.unc;
    auto best_code = code;
    std::unordered_set<int> used(code.begin(), code.end());
    int M = (int)code.size();
    int stagnant = 0;
    auto record = [&]() {
        if (E.unc < best) {
            best = E.unc; best_code = code; stagnant = 0;
            if (!out.empty()) save_code(out, best_code);
#pragma omp critical
            {
                std::cout << "[t" << tid << "] BEST holes=" << best << "\n";
                std::cout.flush();
            }
            if (gbest) {
                int g = gbest->load();
                while (best < g && !gbest->compare_exchange_weak(g, best)) {}
            }
        }
    };
    if (!out.empty()) save_code(out, code);
#pragma omp critical
    {
        std::cout << "[t" << tid << "] start holes=" << E.unc << "\n";
        std::cout.flush();
    }

    for (int step = 1; step <= steps; ++step) {
        if (E.unc == 0) { record(); return 0; }
        int kind = rng() % 10;
        if (kind < 5) {
            // relocate one word to the current best weighted center, or a hole-ball sample
            int idx = rng() % M;
            int old = code[idx];
            int holes_before = E.unc;
            E.rem(old); used.erase(old);
            int nw;
            if (rng() % 3 == 0) nw = E.best_center(used, rng);
            else {
                int h = E.holes[rng() % E.holes.size()];
                nw = h;
                int flips = rng() % 4;
                for (int f = 0; f < flips; ++f) {
                    int p = rng() % NCOORD;
                    int a = rng() % Q;
                    nw = set_sym(nw, p, a);
                }
                if (used.count(nw)) nw = E.best_center(used, rng);
            }
            E.add(nw);
            bool accept = E.unc <= best + 2 && (E.unc <= holes_before || (rng() % 8 == 0));
            if (accept) {
                code[idx] = nw; used.insert(nw);
                if (E.unc >= best) ++stagnant;
                record();
            } else {
                E.rem(nw); E.add(old); used.insert(old); ++stagnant;
            }
        } else if (kind < 8) {
            // 2-word move via reverse voting
            int i = rng() % M, j = rng() % M; if (i == j) continue;
            int a = code[i], b = code[j];
            int before = E.unc;
            E.rem(a); E.rem(b); used.erase(a); used.erase(b);
            int n1 = E.best_center(used, rng); used.insert(n1); E.add(n1);
            int n2 = E.best_center(used, rng); used.insert(n2); E.add(n2);
            if (E.unc <= best + 2) {
                code[i] = n1; code[j] = n2; record();
            } else {
                E.rem(n1); E.rem(n2); used.erase(n1); used.erase(n2);
                E.add(a); E.add(b); used.insert(a); used.insert(b);
                ++stagnant;
            }
        } else {
            int k = 4 + rng() % 5;
            std::vector<int> idx, olds;
            while ((int)idx.size() < k) {
                int j = rng() % M;
                if (std::find(idx.begin(), idx.end(), j) == idx.end()) idx.push_back(j);
            }
            int before = E.unc;
            for (int j : idx) { olds.push_back(code[j]); E.rem(code[j]); used.erase(code[j]); }
            for (int t = 0; t < k; ++t) {
                int nw = E.best_center(used, rng);
                code[idx[t]] = nw; used.insert(nw); E.add(nw);
            }
            if (E.unc <= best + 3) record();
            else {
                for (int t = 0; t < k; ++t) { E.rem(code[idx[t]]); used.erase(code[idx[t]]); }
                for (int t = 0; t < k; ++t) { code[idx[t]] = olds[t]; used.insert(olds[t]); E.add(olds[t]); }
                ++stagnant;
            }
        }
        if (stagnant > 0 && stagnant % 30 == 0) E.bump();
        if (step % 300 == 0) E.decay();
        if (step % 100 == 0) {
#pragma omp critical
            {
                std::cout << "[t" << tid << "] step " << step << " holes=" << E.unc
                          << " best=" << best << "\n";
                std::cout.flush();
            }
        }
        if (gbest && gbest->load() == 0) break;
    }
    if (!out.empty()) save_code(out, best_code);
    return best;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "usage: attack51 <code> <steps> <restarts> <seed> <out>\n";
        return 2;
    }
    std::vector<int> warm;
    if (!load_code(argv[1], warm)) return 2;
    int steps = std::atoi(argv[2]), restarts = std::atoi(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string out = argv[5];
    std::atomic<int> gbest{1 << 30};
#pragma omp parallel
    {
        int tid = 0, nth = 1;
#ifdef _OPENMP
        tid = omp_get_thread_num(); nth = omp_get_num_threads();
#endif
        std::mt19937 rng(seed + 0x9e3779b97f4a7c15ULL * (tid + 1));
        for (int r = tid; r < restarts && gbest.load() > 0; r += nth) {
            auto code = warm;
            int best = run_search(code, steps, rng, out + ".t" + std::to_string(tid), tid, &gbest);
            if (best <= gbest.load()) {
                std::vector<int> partial;
                load_code(out + ".t" + std::to_string(tid), partial);
                save_code(out, partial);
            }
#pragma omp critical
            {
                std::cout << "restart " << r << " best=" << best << " global=" << gbest.load() << "\n";
                std::cout.flush();
            }
        }
    }
    std::cout << "ATTACK DONE best=" << gbest.load() << "\n";
    return gbest.load() == 0 ? 0 : 1;
}
