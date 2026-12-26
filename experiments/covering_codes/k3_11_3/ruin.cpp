// Large ruin-and-recreate around a near-cover.
// Build: g++ -O3 -march=native -std=c++17 ruin.cpp -o ruin

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <random>
#include <string>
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
        code.clear();
        std::fill(pos.begin(), pos.end(), -1);
        std::fill(cov.begin(), cov.end(), 0);
        holes = SPACE;
        for (int w : words) add(w);
    }
    void add(int c) {
        if (pos[c] >= 0) return;
        pos[c] = (int)code.size();
        code.push_back(c);
        fill_ball(c, buf);
        for (int i = 0; i < BALL; ++i) {
            if (cov[buf[i]] == 0) --holes;
            ++cov[buf[i]];
        }
    }
    void save(const std::string& path) const {
        auto s = code;
        std::sort(s.begin(), s.end());
        std::ofstream out(path);
        for (int c : s) out << word_str(c) << '\n';
    }
};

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
        std::fprintf(stderr, "Usage: ruin in.txt out.txt [seconds] [seed]\n");
        return 1;
    }
    double seconds = argc >= 4 ? atof(argv[3]) : 120;
    uint64_t seed = argc >= 5 ? strtoull(argv[4], nullptr, 10) : 1;
    std::vector<int> words;
    {
        std::ifstream in(argv[1]);
        std::string line;
        while (std::getline(in, line))
            if (line.size() >= (size_t)N) words.push_back(parse_word(line));
    }
    int M = (int)words.size();
    State best;
    best.load(words);
    std::printf("INIT M=%d holes=%d\n", M, best.holes);
    best.save(argv[2]);
    std::mt19937 rng((uint32_t)seed);
    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };
    int buf[BALL];
    long long trials = 0;
    while (elapsed() < seconds && best.holes > 0) {
        ++trials;
        int k = 8 + (int)(rng() % 33);  // 8..40
        std::vector<int> rest = best.code;
        std::shuffle(rest.begin(), rest.end(), rng);
        rest.resize(M - k);
        State st;
        st.load(rest);
        // greedy refill using hole balls
        while ((int)st.code.size() < M) {
            std::vector<int> holes;
            for (int x = 0; x < SPACE; ++x)
                if (st.cov[x] == 0) holes.push_back(x);
            int pick = -1, gain = -1;
            int trials_c = 80;
            for (int t = 0; t < trials_c; ++t) {
                int cand;
                if (!holes.empty() && (rng() % 100) < 90) {
                    int h = holes[rng() % holes.size()];
                    fill_ball(h, buf);
                    cand = buf[rng() % BALL];
                } else
                    cand = rng() % SPACE;
                if (st.pos[cand] >= 0) continue;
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
                    if (st.pos[x] < 0) {
                        pick = x;
                        break;
                    }
            }
            st.add(pick);
        }
        if (st.holes < best.holes) {
            best = st;
            best.save(argv[2]);
            std::printf("trial=%lld k_ruin holes=%d t=%.1f\n", trials, best.holes, elapsed());
            std::fflush(stdout);
        }
        if (trials % 20 == 0) {
            std::printf("trial=%lld best=%d last=%d t=%.1f\n", trials, best.holes, st.holes,
                        elapsed());
            std::fflush(stdout);
        }
    }
    std::printf("DONE best_holes=%d trials=%lld\n", best.holes, trials);
    return best.holes == 0 ? 0 : 2;
}
