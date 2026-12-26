// Fast simulated annealing / late-acceptance search for M-word radius-3 covers.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

static constexpr int N = 8, Q = 4, SPACE = 1 << 16;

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

static std::vector<int> load_code(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    std::vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        int w = 0, n = 0;
        for (char ch : line) if (ch >= '0' && ch <= '3') {
            w = (w << 2) | (ch - '0');
            ++n;
        }
        if (n == 8) code.push_back(w);
    }
    return code;
}

static void save_code(const std::string& path, std::vector<int> code) {
    std::sort(code.begin(), code.end());
    std::ofstream out(path);
    for (int w : code) out << word_str(w) << "\n";
}

int main(int argc, char** argv) {
    try {
        std::string infile, outfile = "sa_best.txt";
        double seconds = 60;
        uint32_t seed = 1;
        for (int i = 1; i < argc; ++i) {
            std::string a = argv[i];
            auto next = [&] { return std::string(argv[++i]); };
            if (a == "--in") infile = next();
            else if (a == "--out") outfile = next();
            else if (a == "--seconds") seconds = std::stod(next());
            else if (a == "--seed") seed = (uint32_t)std::stoul(next());
            else throw std::runtime_error("bad arg " + a);
        }
        auto code = load_code(infile);
        std::vector<uint16_t> cnt(SPACE, 0);
        std::vector<uint8_t> used(SPACE, 0);
        int uncovered = SPACE;
        auto mark = [&](int c, int dir) {
            for_ball(c, [&](int y) {
                if (dir > 0) {
                    if (cnt[y]++ == 0) --uncovered;
                } else {
                    if (--cnt[y] == 0) ++uncovered;
                }
            });
        };
        for (int c : code) {
            used[c] = 1;
            mark(c, +1);
        }
        std::mt19937 rng(seed);
        std::uniform_real_distribution<double> U(0, 1);
        int best = uncovered;
        auto best_code = code;
        std::cerr << "start M=" << code.size() << " uncovered=" << uncovered << "\n";

        const int LA = 64;
        std::vector<int> hist(LA, uncovered);
        auto t0 = std::chrono::steady_clock::now();
        auto deadline = t0 + std::chrono::duration<double>(seconds);
        long long steps = 0;
        double T = 12.0;
        while (std::chrono::steady_clock::now() < deadline && uncovered > 0) {
            ++steps;
            std::vector<int> holes;
            holes.reserve(uncovered);
            for (int y = 0; y < SPACE; ++y) if (!cnt[y]) holes.push_back(y);
            int idx = (int)(rng() % code.size());
            int neu;
            int mode = (int)(rng() % 10);
            if (!holes.empty() && mode < 7) {
                int h = holes[rng() % holes.size()];
                // random point of ball(h): apply 0..3 edits
                neu = h;
                int r = (int)(rng() % 4);
                int pos[8] = {0, 1, 2, 3, 4, 5, 6, 7};
                for (int t = 0; t < r; ++t) {
                    int j = t + (int)(rng() % (8 - t));
                    std::swap(pos[t], pos[j]);
                    int s = (get_sym(neu, pos[t]) + 1 + (int)(rng() % 3)) & 3;
                    neu = set_sym(neu, pos[t], s);
                }
            } else if (mode < 9) {
                neu = code[idx];
                int i = (int)(rng() % 8);
                int s = (get_sym(neu, i) + 1 + (int)(rng() % 3)) & 3;
                neu = set_sym(neu, i, s);
            } else {
                neu = (int)(rng() % SPACE);
            }
            int old = code[idx];
            if (neu == old || used[neu]) continue;
            int before = uncovered;
            mark(old, -1);
            used[old] = 0;
            used[neu] = 1;
            code[idx] = neu;
            mark(neu, +1);
            int after = uncovered;
            int la = hist[steps % LA];
            bool accept = after <= before || after <= la || U(rng) < std::exp(-(after - before) / std::max(T, 1e-6));
            if (!accept) {
                mark(neu, -1);
                used[neu] = 0;
                used[old] = 1;
                code[idx] = old;
                mark(old, +1);
            } else {
                hist[steps % LA] = after;
                if (after < best) {
                    best = after;
                    best_code = code;
                    std::cerr << "improve steps=" << steps << " uncovered=" << best << "\n";
                    if (best == 0) break;
                }
            }
            if (steps % 20000 == 0) {
                T *= 0.985;
                if (T < 0.4) T = 8.0;
                std::cerr << "steps=" << steps << " cur=" << uncovered << " best=" << best << " T=" << T << "\n";
            }
            if (steps % 50000 == 0 && uncovered > 0) {
                // Kick several words toward current holes.
                holes.clear();
                for (int y = 0; y < SPACE; ++y) if (!cnt[y]) holes.push_back(y);
                int kicks = 4 + (int)(rng() % 5);
                for (int t = 0; t < kicks && !holes.empty(); ++t) {
                    int i = (int)(rng() % code.size());
                    int h = holes[rng() % holes.size()];
                    int cand = h;
                    int oldw = code[i];
                    if (cand == oldw || used[cand]) continue;
                    mark(oldw, -1); used[oldw] = 0;
                    used[cand] = 1; code[i] = cand; mark(cand, +1);
                }
                if (uncovered < best) {
                    best = uncovered;
                    best_code = code;
                    std::cerr << "kick improve uncovered=" << best << "\n";
                }
            }
        }
        save_code(outfile, best_code);
        std::cout << "BEST M=" << best_code.size() << " uncovered=" << best
                  << " steps=" << steps << " out=" << outfile << "\n";
        return best == 0 ? 0 : 2;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
