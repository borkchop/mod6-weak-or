// Large-neighbourhood search for a near-covering: ruin k words and refill.
// Compile: g++ -O3 -march=native -std=c++17 -o lns lns.cpp

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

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
    std::ifstream in(path); if (!in) return false;
    std::string tok; code.clear();
    while (in >> tok) if (tok.size() == NCOORD) code.push_back(str_to_word(tok));
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return !code.empty();
}
static void save_code(const std::string& path, std::vector<int> code) {
    std::sort(code.begin(), code.end());
    std::ofstream out(path);
    for (int w : code) out << word_to_str(w) << "\n";
}

struct Cov {
    std::vector<uint8_t> cov;
    std::vector<int> holes, pos;
    int uncovered = 0;
    Cov() : cov(SPACE, 0), pos(SPACE, -1) {
        for (int i = 0; i < SPACE; ++i) { pos[i] = i; holes.push_back(i); }
        uncovered = SPACE;
    }
    void add_hole(int y) { pos[y] = (int)holes.size(); holes.push_back(y); }
    void del_hole(int y) {
        int p = pos[y], last = holes.back();
        holes[p] = last; pos[last] = p; holes.pop_back(); pos[y] = -1;
    }
    void add_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (cov[y] == 0) { del_hole(y); --uncovered; }
            if (cov[y] < 255) ++cov[y];
        });
    }
    void remove_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) return;
            if (--cov[y] == 0) { add_hole(y); ++uncovered; }
        });
    }
    void rebuild(const std::vector<int>& code) {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear(); std::fill(pos.begin(), pos.end(), -1);
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        uncovered = SPACE;
        for (int c : code) add_word(c);
    }
    int unique_of(int c) const {
        int u = 0; walk_ball(c, RADIUS, [&](int y) { u += cov[y] == 1; }); return u;
    }
};

static void vote_holes(const std::vector<int>& holes, std::vector<int>& score) {
    std::fill(score.begin(), score.end(), 0);
    for (int h : holes) walk_ball(h, RADIUS, [&](int y) { ++score[y]; });
}
static int best_center(const std::vector<int>& score, const std::unordered_set<int>& used,
                       std::mt19937& rng) {
    int best = -1, bests = -1, ties = 0;
    for (int x = 0; x < SPACE; ++x) {
        if (used.count(x)) continue;
        int s = score[x];
        if (s > bests) { bests = s; best = x; ties = 1; }
        else if (s == bests) { ++ties; if ((int)(rng() % ties) == 0) best = x; }
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "usage: lns <code.txt> <iters> <seed> <out.txt>\n";
        return 2;
    }
    std::vector<int> code;
    if (!load_code(argv[1], code)) return 2;
    int iters = std::atoi(argv[2]);
    std::mt19937 rng(std::strtoull(argv[3], nullptr, 10));
    std::string out = argv[4];
    Cov C; C.rebuild(code);
    int best = C.uncovered;
    auto best_code = code;
    std::vector<int> score(SPACE);
    std::cout << "start M=" << code.size() << " unc=" << C.uncovered << std::endl;

    // Print holes.
    std::cout << "holes:";
    for (int h : C.holes) std::cout << " " << word_to_str(h);
    std::cout << std::endl;

    for (int it = 1; it <= iters; ++it) {
        if (C.uncovered == 0) break;
        int M = (int)code.size();
        int k = 4 + (rng() % 8);  // ruin 4..11 words
        std::vector<int> order(M);
        std::iota(order.begin(), order.end(), 0);
        std::shuffle(order.begin(), order.end(), rng);
        if (rng() % 2 == 0) {
            std::stable_sort(order.begin(), order.end(), [&](int i, int j) {
                return C.unique_of(code[i]) < C.unique_of(code[j]);
            });
        }
        std::vector<int> idx(order.begin(), order.begin() + k);
        std::vector<int> removed;
        std::unordered_set<int> used(code.begin(), code.end());
        for (int i : idx) {
            removed.push_back(code[i]);
            C.remove_word(code[i]);
            used.erase(code[i]);
        }
        for (int t = 0; t < k; ++t) {
            vote_holes(C.holes, score);
            int nw = best_center(score, used, rng);
            code[idx[t]] = nw;
            used.insert(nw);
            C.add_word(nw);
        }
        if (C.uncovered < best) {
            best = C.uncovered;
            best_code = code;
            save_code(out, best_code);
            std::cout << "iter " << it << " BEST unc=" << best << " k=" << k << std::endl;
        } else {
            if (C.uncovered > best || (rng() % 4 != 0)) {
                code = best_code;
                C.rebuild(code);
            }
            if (it % 20 == 0)
                std::cout << "iter " << it << " unc=" << C.uncovered << " best=" << best << std::endl;
        }
    }
    save_code(out, best_code);
    std::cout << "LNS DONE best_unc=" << best << std::endl;
    return best == 0 ? 0 : 1;
}
