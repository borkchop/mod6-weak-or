// 2-opt repair: remove two words and reinsert two words covering the hole set.
// Build: g++ -O3 -march=native -std=c++17 two_opt.cpp -o two_opt

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int Q = 3, N = 11, R = 3, SPACE = 177147, BALL = 1563;
static uint8_t DIG[SPACE][N];
static int POW3[N];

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
    std::vector<int> code, pos;
    std::vector<uint16_t> cov;
    int holes = 0;
    int buf[BALL];
    State() : pos(SPACE, -1), cov(SPACE, 0) {}
    void load(const std::vector<int>& words) {
        code = words;
        std::fill(pos.begin(), pos.end(), -1);
        std::fill(cov.begin(), cov.end(), 0);
        holes = SPACE;
        for (int i = 0; i < (int)code.size(); ++i) {
            pos[code[i]] = i;
            fill_ball(code[i], buf);
            for (int k = 0; k < BALL; ++k) {
                if (cov[buf[k]] == 0) --holes;
                ++cov[buf[k]];
            }
        }
    }
    void save(const std::string& path) const {
        auto s = code;
        std::sort(s.begin(), s.end());
        std::ofstream out(path);
        for (int c : s) out << word_str(c) << '\n';
    }
};

static int cover_count_on_holes(int cand, const std::vector<uint8_t>& is_hole, int* buf) {
    fill_ball(cand, buf);
    int g = 0;
    for (int i = 0; i < BALL; ++i) g += is_hole[buf[i]];
    return g;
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
    if (argc < 3) {
        std::fprintf(stderr, "Usage: two_opt in.txt out.txt [seconds] [seed]\n");
        return 1;
    }
    double seconds = argc >= 4 ? atof(argv[3]) : 60;
    uint64_t seed = argc >= 5 ? strtoull(argv[4], nullptr, 10) : 1;
    std::vector<int> words;
    {
        std::ifstream in(argv[1]);
        std::string line;
        while (std::getline(in, line))
            if (line.size() >= (size_t)N) words.push_back(parse_word(line));
    }
    State st;
    st.load(words);
    std::printf("INIT M=%zu holes=%d\n", st.code.size(), st.holes);
    int best_holes = st.holes;
    st.save(argv[2]);

    std::mt19937 rng((uint32_t)seed);
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    std::vector<uint8_t> is_hole(SPACE, 0);
    int buf[BALL];
    long long trials = 0, improved = 0;
    while (elapsed() < seconds && st.holes > 0) {
        ++trials;
        int i = rng() % st.code.size();
        int j = rng() % st.code.size();
        if (i == j) continue;
        int w1 = st.code[i], w2 = st.code[j];
        // remove
        std::vector<int> rest;
        rest.reserve(st.code.size() - 2);
        for (int k = 0; k < (int)st.code.size(); ++k)
            if (k != i && k != j) rest.push_back(st.code[k]);
        State tmp;
        tmp.load(rest);
        std::vector<int> holes;
        for (int x = 0; x < SPACE; ++x)
            if (tmp.cov[x] == 0) {
                holes.push_back(x);
                is_hole[x] = 1;
            }
        // candidate pool: balls of holes, subsampled
        std::unordered_set<int> pool;
        for (int h : holes) {
            fill_ball(h, buf);
            for (int t = 0; t < BALL; t += 1 + (rng() % 2)) pool.insert(buf[t]);
        }
        int best1 = -1, g1 = -1;
        for (int c : pool) {
            if (tmp.pos[c] >= 0) continue;
            int g = cover_count_on_holes(c, is_hole, buf);
            if (g > g1) {
                g1 = g;
                best1 = c;
            }
        }
        if (best1 < 0) {
            for (int h : holes) is_hole[h] = 0;
            continue;
        }
        // mark covered by best1
        fill_ball(best1, buf);
        for (int k = 0; k < BALL; ++k) is_hole[buf[k]] = 0;
        int best2 = -1, g2 = -1;
        for (int c : pool) {
            if (c == best1 || tmp.pos[c] >= 0) continue;
            int g = cover_count_on_holes(c, is_hole, buf);
            if (g > g2) {
                g2 = g;
                best2 = c;
            }
        }
        for (int h : holes) is_hole[h] = 0;
        if (best2 < 0) continue;
        rest.push_back(best1);
        rest.push_back(best2);
        State nxt;
        nxt.load(rest);
        if (nxt.holes <= st.holes) {
            if (nxt.holes < st.holes || (rng() % 100) < 20) {
                st = nxt;
                if (st.holes < best_holes) {
                    best_holes = st.holes;
                    ++improved;
                    st.save(argv[2]);
                    std::printf("trial=%lld holes=%d t=%.1f\n", trials, best_holes, elapsed());
                    std::fflush(stdout);
                }
            }
        }
        (void)w1;
        (void)w2;
    }
    std::printf("DONE best_holes=%d trials=%lld improved=%lld\n", best_holes, trials,
                improved);
    return best_holes == 0 ? 0 : 2;
}
