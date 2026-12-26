// Intensive repair for a near-covering of K_4(10,5).
// Candidate scoring uses reverse ball voting over the current hole list.
// Compile: g++ -O3 -march=native -std=c++17 -o repair repair.cpp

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
        int center;
        Fn& fn;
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
    } rec{center, fn};
    rec.go(0, R, center);
}

static bool load_code(const std::string& path, std::vector<int>& code) {
    std::ifstream in(path);
    if (!in) return false;
    std::string tok;
    code.clear();
    while (in >> tok)
        if (tok.size() == NCOORD) code.push_back(str_to_word(tok));
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return !code.empty();
}
static void save_code(const std::string& path, const std::vector<int>& code) {
    std::ofstream out(path);
    auto c = code;
    std::sort(c.begin(), c.end());
    for (int w : c) out << word_to_str(w) << "\n";
}

struct Cov {
    std::vector<uint8_t> cov;
    std::vector<int> holes;
    std::vector<int> pos;
    int uncovered = 0;
    Cov() : cov(SPACE, 0), pos(SPACE, -1) {
        holes.reserve(SPACE);
        for (int i = 0; i < SPACE; ++i) {
            pos[i] = (int)holes.size();
            holes.push_back(i);
        }
        uncovered = SPACE;
    }
    void add_hole(int y) {
        pos[y] = (int)holes.size();
        holes.push_back(y);
    }
    void del_hole(int y) {
        int p = pos[y], last = holes.back();
        holes[p] = last;
        pos[last] = p;
        holes.pop_back();
        pos[y] = -1;
    }
    void add_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (cov[y] == 0) {
                del_hole(y);
                --uncovered;
            }
            if (cov[y] < 255) ++cov[y];
        });
    }
    void remove_word(int c) {
        walk_ball(c, RADIUS, [&](int y) {
            if (!cov[y]) return;
            if (--cov[y] == 0) {
                add_hole(y);
                ++uncovered;
            }
        });
    }
    void rebuild(const std::vector<int>& code) {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear();
        std::fill(pos.begin(), pos.end(), -1);
        for (int i = 0; i < SPACE; ++i) add_hole(i);
        uncovered = SPACE;
        for (int c : code) add_word(c);
    }
    int unique_of(int c) const {
        int u = 0;
        walk_ball(c, RADIUS, [&](int y) { u += cov[y] == 1; });
        return u;
    }
};

// Score every ambient word by how many current holes it covers.
static void vote_holes(const std::vector<int>& holes, std::vector<int>& score) {
    std::fill(score.begin(), score.end(), 0);
    for (int h : holes) {
        walk_ball(h, RADIUS, [&](int y) { ++score[y]; });
    }
}

static int best_center(const std::vector<int>& score, const std::unordered_set<int>& used,
                       std::mt19937& rng) {
    int best = -1, bests = -1;
    // Reservoir among ties.
    int ties = 0;
    for (int x = 0; x < SPACE; ++x) {
        if (used.count(x)) continue;
        int s = score[x];
        if (s > bests) {
            bests = s;
            best = x;
            ties = 1;
        } else if (s == bests) {
            ++ties;
            if ((int)(rng() % ties) == 0) best = x;
        }
    }
    return best;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        std::cerr << "usage: repair <code.txt> <iters> <seed> <out.txt>\n";
        return 2;
    }
    std::vector<int> code;
    if (!load_code(argv[1], code)) return 2;
    int iters = std::atoi(argv[2]);
    std::mt19937 rng(std::strtoull(argv[3], nullptr, 10));
    std::string out = argv[4];

    Cov C;
    C.rebuild(code);
    int best = C.uncovered;
    auto best_code = code;
    std::unordered_set<int> used(code.begin(), code.end());
    std::vector<int> score(SPACE, 0);
    std::cout << "start M=" << code.size() << " unc=" << C.uncovered << std::endl;

    for (int it = 1; it <= iters; ++it) {
        if (C.uncovered == 0) break;
        int M = (int)code.size();

        // Order words by unique coverage, low first: they are cheapest to move.
        std::vector<int> order(M);
        std::iota(order.begin(), order.end(), 0);
        std::shuffle(order.begin(), order.end(), rng);
        std::stable_sort(order.begin(), order.end(), [&](int i, int j) {
            return C.unique_of(code[i]) < C.unique_of(code[j]);
        });

        // Full 1-opt: evaluate replacing every word by the center that covers
        // the most current holes, and take the replacement with the fewest
        // resulting holes. Sideways moves are allowed.
        int best_idx = -1, best_new = -1, best_res = C.uncovered;
        int plateau_idx = -1, plateau_new = -1;
        for (int idx = 0; idx < M; ++idx) {
            int oldw = code[idx];
            C.remove_word(oldw);
            used.erase(oldw);
            vote_holes(C.holes, score);
            int nw = best_center(score, used, rng);
            int res = C.uncovered - ((nw < 0) ? 0 : score[nw]);
            if (nw >= 0 && nw != oldw && res < best_res) {
                best_res = res;
                best_idx = idx;
                best_new = nw;
            } else if (nw >= 0 && nw != oldw && res == C.uncovered && plateau_idx < 0) {
                plateau_idx = idx;
                plateau_new = nw;
            }
            C.add_word(oldw);
            used.insert(oldw);
        }

        int moved = 0;
        if (best_idx >= 0) {
            int oldw = code[best_idx];
            C.remove_word(oldw);
            used.erase(oldw);
            code[best_idx] = best_new;
            C.add_word(best_new);
            used.insert(best_new);
            moved = 1;
        } else if (plateau_idx >= 0 && (rng() % 2 == 0)) {
            int oldw = code[plateau_idx];
            C.remove_word(oldw);
            used.erase(oldw);
            code[plateau_idx] = plateau_new;
            C.add_word(plateau_new);
            used.insert(plateau_new);
            moved = 1;
        } else if (C.uncovered > 0) {
            // 2-opt: try several pairs of low-unique words and keep the best refill.
            int trial_best = C.uncovered;
            int bi = -1, bj = -1, bn1 = -1, bn2 = -1;
            int trials = std::min(40, M * (M - 1) / 2);
            for (int t = 0; t < trials; ++t) {
                int i = order[t % std::min(M, 12)];
                int j = order[(t * 3 + 1) % std::min(M, 16)];
                if (i == j) continue;
                int a = code[i], b = code[j];
                C.remove_word(a);
                C.remove_word(b);
                used.erase(a);
                used.erase(b);
                vote_holes(C.holes, score);
                int n1 = best_center(score, used, rng);
                used.insert(n1);
                C.add_word(n1);
                vote_holes(C.holes, score);
                int n2 = best_center(score, used, rng);
                int res = C.uncovered - ((n2 < 0) ? 0 : score[n2]);
                if (n2 >= 0 && res < trial_best) {
                    trial_best = res;
                    bi = i;
                    bj = j;
                    bn1 = n1;
                    bn2 = n2;
                }
                C.remove_word(n1);
                used.erase(n1);
                C.add_word(a);
                C.add_word(b);
                used.insert(a);
                used.insert(b);
            }
            if (bi >= 0) {
                int a = code[bi], b = code[bj];
                C.remove_word(a);
                C.remove_word(b);
                used.erase(a);
                used.erase(b);
                code[bi] = bn1;
                code[bj] = bn2;
                used.insert(bn1);
                used.insert(bn2);
                C.add_word(bn1);
                C.add_word(bn2);
                moved = 2;
            }
        }

        if (C.uncovered < best) {
            best = C.uncovered;
            best_code = code;
            save_code(out, best_code);
            std::cout << "iter " << it << " BEST unc=" << best << " moved=" << moved
                      << std::endl;
        } else {
            std::cout << "iter " << it << " unc=" << C.uncovered << " best=" << best
                      << " moved=" << moved << std::endl;
            // If we got worse, restore the best code.
            if (C.uncovered > best) {
                code = best_code;
                used = std::unordered_set<int>(code.begin(), code.end());
                C.rebuild(code);
            }
        }
        if (best == 0) break;
    }
    save_code(out, best_code);
    std::cout << "REPAIR DONE best_unc=" << best << std::endl;
    return best == 0 ? 0 : 1;
}
