// Exhaustive 1-coordinate steepest descent and hole-directed repair.
// Build: g++ -O3 -march=native -std=c++17 local_opt.cpp -o local_opt

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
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

struct State {
    std::vector<int> code;
    std::vector<int> pos;
    std::vector<uint16_t> cov;
    int holes = 0;
    int buf[BALL], buf2[BALL];
    explicit State() : pos(SPACE, -1), cov(SPACE, 0) {}
    void add(int c) {
        pos[c] = (int)code.size();
        code.push_back(c);
        fill_ball(c, buf);
        for (int i = 0; i < BALL; ++i) {
            if (cov[buf[i]] == 0) --holes;
            ++cov[buf[i]];
        }
    }
    void replace(int idx, int neu) {
        int old = code[idx];
        fill_ball(old, buf);
        fill_ball(neu, buf2);
        for (int i = 0; i < BALL; ++i) {
            --cov[buf[i]];
            if (cov[buf[i]] == 0) ++holes;
        }
        for (int i = 0; i < BALL; ++i) {
            if (cov[buf2[i]] == 0) --holes;
            ++cov[buf2[i]];
        }
        pos[old] = -1;
        pos[neu] = idx;
        code[idx] = neu;
    }
    int delta_replace(int idx, int neu) {
        int oldh = holes;
        int old = code[idx];
        replace(idx, neu);
        int d = holes - oldh;
        replace(pos[neu], old);
        return d;
    }
};

static int parse_word(const std::string& s) {
    int x = 0;
    for (int i = 0; i < N; ++i) x += (s[i] - '0') * POW3[i];
    return x;
}
static std::string word_str(int x) {
    std::string s(N, '0');
    for (int i = 0; i < N; ++i) s[i] = char('0' + DIG[x][i]);
    return s;
}

int main(int argc, char** argv) {
    POW3[0] = 1;
    for (int i = 1; i < N; ++i) POW3[i] = POW3[i - 1] * Q;
    for (int x = 0; x < SPACE; ++x) {
        int t = x;
        for (int i = 0; i < N; ++i) {
            DIG[x][i] = t % Q;
            t /= Q;
        }
    }
    if (argc < 3) {
        std::fprintf(stderr, "Usage: local_opt in.txt out.txt [seconds]\n");
        return 1;
    }
    double seconds = argc >= 4 ? std::atof(argv[3]) : 30.0;
    State st;
    st.holes = SPACE;
    std::ifstream in(argv[1]);
    std::string line;
    while (std::getline(in, line)) {
        if (line.size() >= (size_t)N) st.add(parse_word(line));
    }
    std::printf("loaded M=%zu holes=%d\n", st.code.size(), st.holes);

    auto t0 = std::chrono::steady_clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    int passes = 0;
    int best = st.holes;
    while (elapsed() < seconds && st.holes > 0) {
        ++passes;
        int improved = 0;
        // exhaustive 1-opt
        int best_delta = 0, bi = -1, bn = -1;
        for (int i = 0; i < (int)st.code.size(); ++i) {
            int old = st.code[i];
            for (int p = 0; p < N; ++p) {
                for (int dlt = 1; dlt <= 2; ++dlt) {
                    int neu = add_coord(old, p, dlt);
                    if (st.pos[neu] >= 0) continue;
                    int d = st.delta_replace(i, neu);
                    if (d < best_delta) {
                        best_delta = d;
                        bi = i;
                        bn = neu;
                    }
                }
            }
        }
        if (bi >= 0) {
            st.replace(bi, bn);
            improved = 1;
            if (st.holes < best) best = st.holes;
            std::printf("1opt pass=%d holes=%d delta=%d t=%.1f\n", passes, st.holes,
                        best_delta, elapsed());
            continue;
        }

        // hole-directed: replace a word by a ball point of a hole
        std::vector<int> holes;
        for (int x = 0; x < SPACE; ++x)
            if (st.cov[x] == 0) holes.push_back(x);
        int bdelta = 0, bii = -1, bnn = -1;
        int buf[BALL];
        for (int h : holes) {
            fill_ball(h, buf);
            for (int t = 0; t < BALL; ++t) {
                int cand = buf[t];
                if (st.pos[cand] >= 0) continue;
                // try replacing each of a sample of words; full M is OK for small M
                for (int i = 0; i < (int)st.code.size(); ++i) {
                    int d = st.delta_replace(i, cand);
                    if (d < bdelta) {
                        bdelta = d;
                        bii = i;
                        bnn = cand;
                    }
                }
            }
            if (bdelta < 0) break;  // take first improving hole repair if found after a hole
        }
        if (bii >= 0) {
            st.replace(bii, bnn);
            if (st.holes < best) best = st.holes;
            std::printf("hole-repair pass=%d holes=%d delta=%d t=%.1f\n", passes, st.holes,
                        bdelta, elapsed());
            continue;
        }
        std::printf("local optimum holes=%d passes=%d t=%.1f\n", st.holes, passes, elapsed());
        break;
    }

    std::ofstream out(argv[2]);
    auto sorted = st.code;
    std::sort(sorted.begin(), sorted.end());
    for (int c : sorted) out << word_str(c) << '\n';
    std::printf("FINAL M=%zu holes=%d best=%d\n", st.code.size(), st.holes, best);
    return st.holes == 0 ? 0 : 2;
}
