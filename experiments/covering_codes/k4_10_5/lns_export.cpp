// Export an exact LNS subproblem for K_4(10,5): unfix k words, dump U and candidates.
// Compile: g++ -O3 -march=native -std=c++17 -o lns_export lns_export.cpp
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
static int hamming(int a, int b) {
    int d = 0;
    for (int i = 0; i < NCOORD; ++i) if (get_sym(a, i) != get_sym(b, i)) ++d;
    return d;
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
    return !code.empty();
}

int main(int argc, char** argv) {
    if (argc < 6) {
        std::cerr << "usage: lns_export <code> <k> <mode> <seed> <outdir> [cand_cap]\n";
        std::cerr << "mode: dist6 | unique | holebias | random\n";
        return 2;
    }
    std::vector<int> code;
    if (!load_code(argv[1], code)) return 2;
    int k = std::atoi(argv[2]);
    std::string mode = argv[3];
    std::mt19937 rng(std::strtoull(argv[4], nullptr, 10));
    std::string outdir = argv[5];
    int cand_cap = argc >= 7 ? std::atoi(argv[6]) : 4000;
    int M = (int)code.size();
    if (k < 1 || k >= M) return 2;

    std::vector<uint8_t> cov(SPACE, 0);
    for (int c : code) walk_ball(c, RADIUS, [&](int y) { if (cov[y] < 255) ++cov[y]; });
    std::vector<int> holes;
    for (int i = 0; i < SPACE; ++i) if (!cov[i]) holes.push_back(i);

    std::vector<int> unique(M, 0), mind(M, 99);
    for (int i = 0; i < M; ++i) {
        walk_ball(code[i], RADIUS, [&](int y) { if (cov[y] == 1) ++unique[i]; });
        for (int h : holes) mind[i] = std::min(mind[i], hamming(code[i], h));
    }

    std::vector<int> order(M);
    std::iota(order.begin(), order.end(), 0);
    if (mode == "dist6") {
        std::shuffle(order.begin(), order.end(), rng);
        std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
            bool a6 = mind[a] == 6, b6 = mind[b] == 6;
            if (a6 != b6) return a6 > b6;
            return unique[a] < unique[b];
        });
    } else if (mode == "unique") {
        std::shuffle(order.begin(), order.end(), rng);
        std::stable_sort(order.begin(), order.end(), [&](int a, int b) {
            return unique[a] < unique[b];
        });
    } else if (mode == "holebias") {
        std::vector<double> w(M);
        for (int i = 0; i < M; ++i) w[i] = 1.0 / (1.0 + mind[i]) + 1.0 / (1.0 + unique[i]);
        // weighted sample without replacement
        std::vector<int> chosen;
        std::vector<char> used(M, 0);
        for (int t = 0; t < k; ++t) {
            double sum = 0;
            for (int i = 0; i < M; ++i) if (!used[i]) sum += w[i];
            std::uniform_real_distribution<double> U(0, sum);
            double r = U(rng), acc = 0;
            int pick = 0;
            for (int i = 0; i < M; ++i) if (!used[i]) {
                acc += w[i];
                if (acc >= r) { pick = i; break; }
            }
            used[pick] = 1;
            chosen.push_back(pick);
        }
        order = chosen;
        for (int i = 0; i < M; ++i) if (!used[i]) order.push_back(i);
    } else {
        std::shuffle(order.begin(), order.end(), rng);
    }

    std::vector<int> movable(order.begin(), order.begin() + k);
    std::vector<char> is_mov(M, 0);
    for (int i : movable) is_mov[i] = 1;

    // Remove movable words.
    for (int i : movable) walk_ball(code[i], RADIUS, [&](int y) { if (cov[y]) --cov[y]; });
    std::vector<int> U;
    for (int i = 0; i < SPACE; ++i) if (!cov[i]) U.push_back(i);

    // Candidate pool.
    std::unordered_set<int> fixed;
    for (int i = 0; i < M; ++i) if (!is_mov[i]) fixed.insert(code[i]);
    std::unordered_set<int> candset;
    auto add_cand = [&](int x) {
        if (!fixed.count(x)) candset.insert(x);
    };
    for (int i : movable) add_cand(code[i]);
    for (int h : holes) {
        add_cand(h);
        walk_ball(h, RADIUS, [&](int y) { add_cand(y); });
    }
    // Hamming-1/2 neighbors of removed words.
    for (int i : movable) {
        int c = code[i];
        add_cand(c);
        for (int p = 0; p < NCOORD; ++p) {
            int orig = get_sym(c, p);
            for (int a = 0; a < Q; ++a) if (a != orig) {
                int n1 = set_sym(c, p, a);
                add_cand(n1);
                for (int q = p + 1; q < NCOORD; ++q) {
                    int orig2 = get_sym(n1, q);
                    for (int b = 0; b < Q; ++b) if (b != orig2) add_cand(set_sym(n1, q, b));
                }
            }
        }
    }
    // Top coverage-gain words over U via reverse voting.
    std::vector<int> score(SPACE, 0);
    for (int u : U) walk_ball(u, RADIUS, [&](int y) { ++score[y]; });
    std::vector<int> ranked;
    ranked.reserve(SPACE);
    for (int x = 0; x < SPACE; ++x) if (!fixed.count(x) && score[x] > 0) ranked.push_back(x);
    std::nth_element(ranked.begin(), ranked.begin() + std::min(cand_cap, (int)ranked.size()) - (ranked.empty() ? 0 : 1),
                     ranked.end(), [&](int a, int b) { return score[a] > score[b]; });
    std::sort(ranked.begin(), ranked.end(), [&](int a, int b) { return score[a] > score[b]; });
    for (int i = 0; i < (int)ranked.size() && (int)candset.size() < cand_cap; ++i) add_cand(ranked[i]);
    // If still under cap, keep going through ranked.
    for (int x : ranked) {
        if ((int)candset.size() >= cand_cap) break;
        add_cand(x);
    }

    std::vector<int> cands(candset.begin(), candset.end());
    // Prefer high score first.
    std::sort(cands.begin(), cands.end(), [&](int a, int b) { return score[a] > score[b]; });
    if ((int)cands.size() > cand_cap) cands.resize(cand_cap);
    // Always keep the original movable words if they survived the cap.
    for (int i : movable) {
        if (std::find(cands.begin(), cands.end(), code[i]) == cands.end()) cands.push_back(code[i]);
    }

    // Map U index.
    std::vector<int> uindex(SPACE, -1);
    for (int i = 0; i < (int)U.size(); ++i) uindex[U[i]] = i;

    std::ofstream fu(outdir + "/U.txt");
    for (int u : U) fu << word_to_str(u) << "\n";
    std::ofstream ff(outdir + "/fixed.txt");
    for (int i = 0; i < M; ++i) if (!is_mov[i]) ff << word_to_str(code[i]) << "\n";
    std::ofstream fm(outdir + "/movable.txt");
    for (int i : movable) fm << word_to_str(code[i]) << "\n";
    std::ofstream fc(outdir + "/cands.txt");
    std::ofstream fcov(outdir + "/covers.txt");
    for (int c : cands) {
        fc << word_to_str(c) << "\n";
        bool first = true;
        walk_ball(c, RADIUS, [&](int y) {
            int ui = uindex[y];
            if (ui >= 0) {
                if (!first) fcov << " ";
                fcov << ui;
                first = false;
            }
        });
        fcov << "\n";
    }
    std::ofstream meta(outdir + "/meta.txt");
    meta << "k " << k << "\nM " << M << "\nU " << U.size() << "\ncands " << cands.size()
         << "\nholes_before " << holes.size() << "\nmode " << mode << "\n";
    std::cout << "exported k=" << k << " U=" << U.size() << " cands=" << cands.size()
              << " holes_before=" << holes.size() << " mode=" << mode << "\n";
    return 0;
}
