// All-out M=51 search: low-temp SA, threshold acceptance, great deluge,
// ejection chains, and 2-/3-word moves with dynamic hole weights.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 -o push51 push51.cpp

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
        int center;
        Fn& fn;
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
    std::string tok;
    code.clear();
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
    long long wcost = 0;
    Eng() : cov(SPACE, 0), pos(SPACE, -1), wt(SPACE, 1), score(SPACE, 0) {}
    void add_hole(int y) { pos[y] = (int)holes.size(); holes.push_back(y); }
    void del_hole(int y) {
        int p = pos[y], last = holes.back();
        holes[p] = last; pos[last] = p; holes.pop_back(); pos[y] = -1;
    }
    void add(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) { del_hole(y); --unc; wcost -= wt[y]; }
            if (cov[y] < 255) ++cov[y];
        });
    }
    void rem(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) return;
            if (--cov[y] == 0) { add_hole(y); ++unc; wcost += wt[y]; }
        });
    }
    void rebuild(const std::vector<int>& code) {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear();
        std::fill(pos.begin(), pos.end(), -1);
        unc = 0; wcost = 0;
        for (int i = 0; i < SPACE; ++i) { add_hole(i); wcost += wt[i]; }
        unc = SPACE;
        for (int c : code) add(c);
    }
    void bump() {
        for (int h : holes) { wt[h] += 1; wcost += 1; }
    }
    void decay() {
        wcost = 0;
        for (int i = 0; i < SPACE; ++i) {
            if (wt[i] > 1) wt[i] = 1 + (wt[i] - 1) / 2;
            if (!cov[i]) wcost += wt[i];
        }
    }
    void vote() {
        std::fill(score.begin(), score.end(), 0);
        int n = (int)holes.size();
        int lim = n <= 64 ? n : 64;
        for (int i = 0; i < lim; ++i) {
            int h = holes[i], w = wt[h];
            walk_ball(h, RADIUS, [&](int y) { score[y] += w; });
        }
    }
    int best_center(const std::unordered_set<int>& used, std::mt19937& rng) {
        vote();
        int best = -1, bs = -1, ties = 0;
        int n = (int)holes.size();
        int lim = n <= 64 ? n : 64;
        auto consider = [&](int x) {
            if (used.count(x)) return;
            int s = score[x];
            if (s > bs) { bs = s; best = x; ties = 1; }
            else if (s == bs && s > 0) { ++ties; if ((int)(rng() % ties) == 0) best = x; }
        };
        for (int i = 0; i < lim; ++i) {
            int h = holes[i];
            consider(h);
            walk_ball(h, RADIUS, consider);
        }
        return best;
    }
    int unique_of(int c) const {
        int u = 0;
        walk_ball(c, RADIUS, [&](int y) { if (cov[y] == 1) ++u; });
        return u;
    }
};

static int rand_near_hole(const Eng& E, std::mt19937& rng) {
    int h = E.holes[rng() % E.holes.size()];
    int x = h;
    int flips = rng() % 4;
    for (int f = 0; f < flips; ++f) x = set_sym(x, rng() % NCOORD, rng() % Q);
    return x;
}

struct Result {
    int best = SPACE;
    std::vector<int> code;
};

static Result search_one(std::vector<int> code, int steps, std::mt19937& rng,
                         int mode, int tid, std::atomic<int>* gbest,
                         const std::string& out) {
    Eng E;
    E.rebuild(code);
    Result R;
    R.best = E.unc;
    R.code = code;
    std::unordered_set<int> used(code.begin(), code.end());
    int M = (int)code.size();
    int stagnant = 0;
    double T = (mode == 0) ? 0.6 : 1.2;
    int threshold = R.best + 3;
    int deluge = R.best + 4;

    auto record = [&]() {
        if (E.unc < R.best) {
            R.best = E.unc;
            R.code = code;
            stagnant = 0;
            if (!out.empty()) save_code(out, R.code);
#pragma omp critical
            {
                std::cout << "[t" << tid << "] BEST holes=" << R.best << "\n";
                std::cout.flush();
            }
            if (gbest) {
                int g = gbest->load();
                while (R.best < g && !gbest->compare_exchange_weak(g, R.best)) {}
            }
        }
    };
    record();
#pragma omp critical
    {
        std::cout << "[t" << tid << "] start holes=" << E.unc << " mode=" << mode << "\n";
        std::cout.flush();
    }

    auto try_replace = [&](int idx, int nw, int accept_slack) -> bool {
        if (nw < 0 || used.count(nw) || nw == code[idx]) return false;
        int old = code[idx];
        int before_u = E.unc;
        long long before_w = E.wcost;
        E.rem(old); used.erase(old);
        E.add(nw);
        bool accept = false;
        if (E.unc <= R.best + accept_slack) {
            if (mode == 0) {
                // low-temp SA on weighted cost, plus hole slack
                if (E.unc < before_u || E.wcost <= before_w) accept = true;
                else {
                    double p = std::exp(-(E.wcost - before_w) / std::max(T, 0.05));
                    std::uniform_real_distribution<double> U(0, 1);
                    accept = U(rng) < p;
                }
            } else if (mode == 1) {
                accept = E.unc <= threshold;
            } else {
                accept = E.unc <= deluge;
            }
        }
        if (accept) {
            code[idx] = nw; used.insert(nw);
            if (E.unc >= R.best) ++stagnant;
            record();
            return true;
        }
        E.rem(nw); E.add(old); used.insert(old);
        ++stagnant;
        return false;
    };

    for (int step = 1; step <= steps; ++step) {
        if (E.unc == 0) { record(); return R; }
        if (gbest && gbest->load() == 0) break;
        int kind = rng() % 12;

        if (kind < 5) {
            int idx = rng() % M;
            // bias toward low unique coverage
            if (rng() % 8 == 0) {
                int best_i = idx, bu = E.unique_of(code[idx]);
                for (int t = 0; t < 3; ++t) {
                    int j = rng() % M;
                    int u = E.unique_of(code[j]);
                    if (u < bu) { bu = u; best_i = j; }
                }
                idx = best_i;
            }
            int nw = (rng() % 6 == 0) ? E.best_center(used, rng) : rand_near_hole(E, rng);
            if (used.count(nw)) nw = rand_near_hole(E, rng);
            try_replace(idx, nw, 3);
        } else if (kind < 8) {
            // 2-word joint move
            int i = rng() % M, j = rng() % M;
            if (i == j) continue;
            int a = code[i], b = code[j];
            int before = E.unc;
            E.rem(a); E.rem(b); used.erase(a); used.erase(b);
            int n1 = E.best_center(used, rng); used.insert(n1); E.add(n1);
            int n2 = E.best_center(used, rng); used.insert(n2); E.add(n2);
            if (E.unc <= R.best + 3) {
                code[i] = n1; code[j] = n2; record();
            } else {
                E.rem(n1); E.rem(n2); used.erase(n1); used.erase(n2);
                E.add(a); E.add(b); used.insert(a); used.insert(b);
                (void)before;
            }
        } else if (kind < 10) {
            // ejection chain depth 2-4
            int depth = 2 + rng() % 3;
            std::vector<int> idxs, olds;
            auto snapshot = code;
            auto used_snap = used;
            // work on a copy of coverage via rem/add, rollback if fail
            bool ok = true;
            for (int d = 0; d < depth; ++d) {
                if (E.holes.empty()) break;
                int idx = rng() % M;
                if (std::find(idxs.begin(), idxs.end(), idx) != idxs.end()) continue;
                int old = code[idx];
                E.rem(old); used.erase(old);
                int nw = E.best_center(used, rng);
                if (nw < 0) { E.add(old); used.insert(old); ok = false; break; }
                idxs.push_back(idx); olds.push_back(old);
                code[idx] = nw; used.insert(nw); E.add(nw);
            }
            if (!ok || E.unc > R.best + 2) {
                // rollback
                for (int t = (int)idxs.size() - 1; t >= 0; --t) {
                    E.rem(code[idxs[t]]); used.erase(code[idxs[t]]);
                    code[idxs[t]] = olds[t]; used.insert(olds[t]); E.add(olds[t]);
                }
            } else {
                record();
            }
            (void)snapshot; (void)used_snap;
        } else {
            // 3-word ruin and greedy refill
            int k = 3;
            std::vector<int> idx, olds;
            while ((int)idx.size() < k) {
                int j = rng() % M;
                if (std::find(idx.begin(), idx.end(), j) == idx.end()) idx.push_back(j);
            }
            for (int j : idx) { olds.push_back(code[j]); E.rem(code[j]); used.erase(code[j]); }
            for (int t = 0; t < k; ++t) {
                int nw = E.best_center(used, rng);
                code[idx[t]] = nw; used.insert(nw); E.add(nw);
            }
            if (E.unc <= R.best + 2) record();
            else {
                for (int t = 0; t < k; ++t) { E.rem(code[idx[t]]); used.erase(code[idx[t]]); }
                for (int t = 0; t < k; ++t) {
                    code[idx[t]] = olds[t]; used.insert(olds[t]); E.add(olds[t]);
                }
            }
        }

        if (stagnant > 0 && stagnant % 25 == 0) E.bump();
        if (step % 200 == 0) {
            E.decay();
            T *= 0.995;
            if (threshold > R.best) --threshold;
            if (step % 2000 == 0 && deluge > R.best) --deluge;
            // reheating
            if (stagnant > 400) { T = std::min(1.5, T + 0.4); stagnant = 0; threshold = R.best + 3; }
        }
        if (step % 500 == 0) {
#pragma omp critical
            {
                std::cout << "[t" << tid << "] step " << step << " holes=" << E.unc
                          << " best=" << R.best << " T=" << T << "\n";
                std::cout.flush();
            }
        }
    }
    if (!out.empty()) save_code(out, R.code);
    return R;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "usage: push51 <code> <steps> <restarts> <seed> <out>\n";
        return 2;
    }
    std::vector<int> warm;
    if (!load_code(argv[1], warm)) return 2;
    int steps = std::atoi(argv[2]);
    int restarts = std::atoi(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    std::string out = argv[5];
    std::atomic<int> gbest{1 << 30};
    save_code(out, warm);
    {
        Eng E0; E0.rebuild(warm);
        gbest.store(E0.unc);
        std::cout << "initial holes=" << E0.unc << " M=" << warm.size() << "\n";
    }

#pragma omp parallel
    {
        int tid = 0, nth = 1;
#ifdef _OPENMP
        tid = omp_get_thread_num();
        nth = omp_get_num_threads();
#endif
        std::mt19937 rng(seed + 0x9e3779b97f4a7c15ULL * (tid + 1));
        for (int r = tid; r < restarts && gbest.load() > 0; r += nth) {
            auto code = warm;
            int mode = r % 3;  // 0 SA, 1 threshold, 2 deluge
            std::string tout = out + ".t" + std::to_string(tid);
            Result R = search_one(code, steps, rng, mode, tid, &gbest, tout);
            {
                int g = gbest.load();
                while (R.best < g && !gbest.compare_exchange_weak(g, R.best)) {}
            }
#pragma omp critical
            {
                if (R.best <= gbest.load()) save_code(out, R.code);
                std::cout << "restart " << r << " mode=" << mode << " best=" << R.best
                          << " global=" << gbest.load() << "\n";
                std::cout.flush();
            }
        }
    }
    std::cout << "PUSH51 DONE best=" << gbest.load() << "\n";
    return gbest.load() == 0 ? 0 : 1;
}
