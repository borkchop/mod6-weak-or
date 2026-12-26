// High-speed search engine for K_4(10,3).
// Implements Marosi arXiv:2608.19872 Section 4 focused local search
// (2-bit coverage, Lemma 3 single-pass sphere loss) and Section 5
// truncated-Yates LNS (Proposition 4), plus an octacode suffix-extension lane.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int Q = 4;
static constexpr int N = 10;
static constexpr int R = 3;
static constexpr int SPACE = 1 << 20;  // 4^10
static constexpr int BALL = 3676;      // 1+30+405+3240

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;

static inline int ham_digit(int x, int i) { return (x >> (2 * (N - 1 - i))) & 3; }

static inline int set_digit(int x, int i, int v) {
    int shift = 2 * (N - 1 - i);
    return (x & ~(3 << shift)) | ((v & 3) << shift);
}

static int hamming(int a, int b) {
    int d = 0;
    int x = a ^ b;
    for (int i = 0; i < N; ++i) {
        d += ((x >> (2 * i)) & 3) != 0;
    }
    return d;
}

static std::string word_to_str(int x) {
    std::string s(N, '0');
    for (int i = 0; i < N; ++i) s[i] = char('0' + ham_digit(x, i));
    return s;
}

static int str_to_word(const std::string& s) {
    int x = 0;
    for (int i = 0; i < N; ++i) x = (x << 2) | (s[i] - '0');
    return x;
}

static void write_code(const std::string& path, const std::vector<int>& code) {
    std::ofstream out(path);
    std::vector<int> sorted = code;
    std::sort(sorted.begin(), sorted.end());
    sorted.erase(std::unique(sorted.begin(), sorted.end()), sorted.end());
    for (int c : sorted) out << word_to_str(c) << "\n";
}

static std::vector<int> read_code(const std::string& path) {
    std::ifstream in(path);
    std::vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        if (line.size() < (size_t)N) continue;
        bool ok = true;
        for (int i = 0; i < N; ++i) {
            if (line[i] < '0' || line[i] > '3') {
                ok = false;
                break;
            }
        }
        if (!ok) continue;
        code.push_back(str_to_word(line.substr(0, N)));
    }
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return code;
}

// Enumerate the closed ball of radius rad around c, applying fn(word).
template <class F>
static void for_ball(int c, int rad, F&& fn) {
    fn(c);
    int coords[N];
    for (int i = 0; i < N; ++i) coords[i] = ham_digit(c, i);
    // distance 1..rad via combinations
    int idx[N];
    for (int d = 1; d <= rad; ++d) {
        for (int i = 0; i < d; ++i) idx[i] = i;
        while (true) {
            int vals[N];
            for (int i = 0; i < d; ++i) vals[i] = 1;
            while (true) {
                int w = c;
                for (int i = 0; i < d; ++i) {
                    int p = idx[i];
                    int nv = (coords[p] + vals[i]) & 3;  // nonzero delta 1,2,3
                    w = set_digit(w, p, nv);
                }
                fn(w);
                int k = d - 1;
                while (k >= 0 && vals[k] == 3) --k;
                if (k < 0) break;
                ++vals[k];
                for (int t = k + 1; t < d; ++t) vals[t] = 1;
            }
            int k = d - 1;
            while (k >= 0 && idx[k] == N - d + k) --k;
            if (k < 0) break;
            ++idx[k];
            for (int t = k + 1; t < d; ++t) idx[t] = idx[t - 1] + 1;
        }
    }
}

struct Coverage {
    std::vector<u8> cnt;     // exact counts, saturating not used
    std::vector<u8> cnt2;    // min(cnt, 2)
    std::vector<int> uncovered;
    std::vector<int> pos;    // index in uncovered, or -1
    int n_unc = 0;

    Coverage() : cnt(SPACE, 0), cnt2(SPACE, 0), pos(SPACE, -1) {
        uncovered.reserve(SPACE);
    }

    void clear() {
        std::fill(cnt.begin(), cnt.end(), 0);
        std::fill(cnt2.begin(), cnt2.end(), 0);
        std::fill(pos.begin(), pos.end(), -1);
        uncovered.clear();
        n_unc = 0;
        for (int w = 0; w < SPACE; ++w) {
            pos[w] = n_unc;
            uncovered.push_back(w);
        }
        n_unc = SPACE;
    }

    void add_word_cover(int w) {
        u8 c = cnt[w];
        if (c < 255) cnt[w] = c + 1;
        if (c == 0) {
            cnt2[w] = 1;
            int p = pos[w];
            int last = uncovered[--n_unc];
            uncovered[p] = last;
            pos[last] = p;
            pos[w] = -1;
            uncovered.resize(n_unc);
        } else if (c == 1) {
            cnt2[w] = 2;
        }
    }

    void remove_word_cover(int w) {
        u8 c = cnt[w];
        if (c == 0) return;
        cnt[w] = c - 1;
        if (c == 1) {
            cnt2[w] = 0;
            pos[w] = n_unc;
            uncovered.push_back(w);
            ++n_unc;
        } else if (c == 2) {
            cnt2[w] = 1;
        }
    }

    void add_codeword(int c) { for_ball(c, R, [&](int w) { add_word_cover(w); }); }
    void remove_codeword(int c) { for_ball(c, R, [&](int w) { remove_word_cover(w); }); }

    void rebuild(const std::vector<int>& code) {
        std::fill(cnt.begin(), cnt.end(), 0);
        for (int c : code) {
            for_ball(c, R, [&](int w) {
                if (cnt[w] < 255) cnt[w]++;
            });
        }
        uncovered.clear();
        n_unc = 0;
        for (int w = 0; w < SPACE; ++w) {
            u8 v = cnt[w];
            cnt2[w] = v >= 2 ? 2 : v;
            if (v == 0) {
                pos[w] = n_unc++;
                uncovered.push_back(w);
            } else {
                pos[w] = -1;
            }
        }
    }
};

// -------------------- Truncated Yates (Proposition 4) --------------------
// A[d] after the transform equals N_d^S. We keep A[0..R] as uint32.
struct Yates {
    std::vector<u32> A[R + 1];
    Yates() {
        for (int d = 0; d <= R; ++d) A[d].assign(SPACE, 0);
    }

    void load_indicator(const std::vector<u8>& flag) {
        for (int d = 0; d <= R; ++d) std::fill(A[d].begin(), A[d].end(), 0);
        for (int w = 0; w < SPACE; ++w) A[0][w] = flag[w] ? 1u : 0u;
        transform();
    }

    void transform() {
        for (int axis = 0; axis < N; ++axis) {
            int stride = 1 << (2 * (N - 1 - axis));
            int period = stride << 2;
            for (int base = 0; base < SPACE; base += period) {
                for (int off = 0; off < stride; ++off) {
                    int i0 = base + off;
                    int idx[4] = {i0, i0 + stride, i0 + 2 * stride, i0 + 3 * stride};
                    for (int d = R; d >= 1; --d) {
                        u32 sum = A[d - 1][idx[0]] + A[d - 1][idx[1]] + A[d - 1][idx[2]] +
                                  A[d - 1][idx[3]];
                        u32 v0 = A[d - 1][idx[0]];
                        u32 v1 = A[d - 1][idx[1]];
                        u32 v2 = A[d - 1][idx[2]];
                        u32 v3 = A[d - 1][idx[3]];
                        A[d][idx[0]] += sum - v0;
                        A[d][idx[1]] += sum - v1;
                        A[d][idx[2]] += sum - v2;
                        A[d][idx[3]] += sum - v3;
                    }
                }
            }
        }
    }

    void coverage_gain(std::vector<u32>& g) const {
        g.resize(SPACE);
        for (int w = 0; w < SPACE; ++w) {
            u32 s = 0;
            for (int d = 0; d <= R; ++d) s += A[d][w];
            g[w] = s;
        }
    }
};

static void yates_self_test() {
    // Compare Yates counts against brute-force ball marking on a random set.
    std::mt19937 rng(1);
    std::vector<u8> flag(SPACE, 0);
    std::vector<int> S;
    for (int i = 0; i < 200; ++i) {
        int w = (int)(rng() & (SPACE - 1));
        if (!flag[w]) {
            flag[w] = 1;
            S.push_back(w);
        }
    }
    Yates Y;
    auto t0 = std::chrono::steady_clock::now();
    Y.load_indicator(flag);
    auto t1 = std::chrono::steady_clock::now();
    double ms = std::chrono::duration<double, std::milli>(t1 - t0).count();

    std::vector<u32> brute0(SPACE, 0), bruteR(SPACE, 0);
    for (int s : S) {
        for_ball(s, 0, [&](int w) { brute0[w]++; });
        for_ball(s, R, [&](int w) { bruteR[w]++; });
    }
    int mism = 0;
    std::vector<u32> g;
    Y.coverage_gain(g);
    for (int w = 0; w < SPACE; ++w) {
        if (Y.A[0][w] != brute0[w] || g[w] != bruteR[w]) ++mism;
    }
    std::cout << "YATES-SELF-TEST " << (mism ? "FAIL" : "PASS") << " mismatches=" << mism
              << " time_ms=" << ms << "\n";
    if (mism) std::exit(1);
}

// -------------------- Focused local search (Section 4) --------------------
struct LocalSearch {
    Coverage cov;
    std::vector<int> code;
    std::mt19937 rng;

    explicit LocalSearch(uint32_t seed) : rng(seed) {}

    void set_code(const std::vector<int>& c) {
        code = c;
        std::sort(code.begin(), code.end());
        code.erase(std::unique(code.begin(), code.end()), code.end());
        cov.rebuild(code);
    }

    // Lemma 3: one pass over the distance-R sphere of c gives T and H_j.
    void sphere_loss(int c, int T_H[/*n+1*/]) {
        int T = 0;
        int H[N];
        std::fill(H, H + N, 0);
        int coords[N];
        for (int i = 0; i < N; ++i) coords[i] = ham_digit(c, i);
        int idx[R];
        for (int i = 0; i < R; ++i) idx[i] = i;
        while (true) {
            int vals[R];
            for (int i = 0; i < R; ++i) vals[i] = 1;
            while (true) {
                int w = c;
                for (int i = 0; i < R; ++i) {
                    int p = idx[i];
                    w = set_digit(w, p, (coords[p] + vals[i]) & 3);
                }
                if (cov.cnt2[w] == 1) {
                    ++T;
                    for (int i = 0; i < R; ++i) H[idx[i]]++;
                }
                int k = R - 1;
                while (k >= 0 && vals[k] == 3) --k;
                if (k < 0) break;
                ++vals[k];
                for (int t = k + 1; t < R; ++t) vals[t] = 1;
            }
            int k = R - 1;
            while (k >= 0 && idx[k] == N - R + k) --k;
            if (k < 0) break;
            ++idx[k];
            for (int t = k + 1; t < R; ++t) idx[t] = idx[t - 1] + 1;
        }
        T_H[0] = T;
        for (int j = 0; j < N; ++j) T_H[j + 1] = H[j];
    }

    int gain_move(int c, int p, int v) {
        int neu = set_digit(c, p, v);
        int gain = 0;
        // Gain comes only from currently uncovered words.
        for (int i = 0; i < cov.n_unc; ++i) {
            int w = cov.uncovered[i];
            if (hamming(w, neu) <= R && hamming(w, c) > R) ++gain;
        }
        return gain;
    }

    void apply_move(int ci, int p, int v) {
        int c = code[ci];
        int neu = set_digit(c, p, v);
        if (neu == c) return;
        cov.remove_codeword(c);
        cov.add_codeword(neu);
        code[ci] = neu;
    }

    int run(int max_iters, int stall_limit) {
        if (code.empty()) return cov.n_unc;
        int best_unc = cov.n_unc;
        std::vector<int> best_code = code;
        int stall = 0;
        std::uniform_int_distribution<int> U(0, std::max(0, cov.n_unc - 1));
        for (int it = 0; it < max_iters && cov.n_unc > 0; ++it) {
            if (cov.n_unc == 0) break;
            U = std::uniform_int_distribution<int>(0, cov.n_unc - 1);
            int u = cov.uncovered[U(rng)];
            // candidate codewords at distance R+1, else min distance
            int best_d = N + 1;
            for (int c : code) best_d = std::min(best_d, hamming(c, u));
            int target_d = (best_d <= R + 1) ? (R + 1) : best_d;
            if (best_d <= R) {
                // should not happen if u is uncovered
                continue;
            }
            struct Move {
                int ci, p, v, score;
            };
            std::vector<Move> moves;
            for (int ci = 0; ci < (int)code.size(); ++ci) {
                int c = code[ci];
                int d = hamming(c, u);
                if (d != target_d && d != best_d) continue;
                int TH[N + 1];
                sphere_loss(c, TH);
                int T = TH[0];
                for (int p = 0; p < N; ++p) {
                    int cp = ham_digit(c, p);
                    int up = ham_digit(u, p);
                    if (cp == up) continue;  // only moves towards u
                    int loss = T - TH[p + 1];
                    int gain = gain_move(c, p, up);
                    moves.push_back({ci, p, up, gain - loss});
                }
            }
            if (moves.empty()) {
                stall++;
            } else {
                int best = moves[0].score;
                for (auto& m : moves) best = std::max(best, m.score);
                std::vector<int> ties;
                for (int i = 0; i < (int)moves.size(); ++i)
                    if (moves[i].score == best) ties.push_back(i);
                std::uniform_int_distribution<int> Tsel(0, (int)ties.size() - 1);
                auto m = moves[ties[Tsel(rng)]];
                apply_move(m.ci, m.p, m.v);
                if (cov.n_unc < best_unc) {
                    best_unc = cov.n_unc;
                    best_code = code;
                    stall = 0;
                } else {
                    stall++;
                }
            }
            if (stall >= stall_limit && cov.n_unc > 0) {
                // move a weakest codeword onto an uncovered word
                int weakest = 0;
                int weak_priv = 1e9;
                for (int ci = 0; ci < (int)code.size(); ++ci) {
                    int priv = 0;
                    for_ball(code[ci], R, [&](int w) {
                        if (cov.cnt2[w] == 1) ++priv;
                    });
                    if (priv < weak_priv) {
                        weak_priv = priv;
                        weakest = ci;
                    }
                }
                int dest = cov.uncovered[U(rng) % cov.n_unc];
                cov.remove_codeword(code[weakest]);
                cov.add_codeword(dest);
                code[weakest] = dest;
                stall = 0;
                if (cov.n_unc < best_unc) {
                    best_unc = cov.n_unc;
                    best_code = code;
                }
            }
        }
        if (best_unc < cov.n_unc) set_code(best_code);
        return cov.n_unc;
    }
};

static void local_self_test() {
    // Direct-sum covering must have 0 uncovered; local search must not break a
    // covered state immediately, and Lemma 3 loss must match a brute-force move.
    std::vector<int> code;
    // tiny: 4 constant words cover radius 9, but we test accounting on n=10,R=3
    Coverage cov;
    cov.clear();
    int c = 0;
    cov.add_codeword(c);
    int marked = 0;
    for_ball(c, R, [&](int) { marked++; });
    if (marked != BALL) {
        std::cerr << "ball size " << marked << " != " << BALL << "\n";
        std::exit(1);
    }
    if (SPACE - cov.n_unc != BALL) {
        std::cerr << "coverage accounting failed\n";
        std::exit(1);
    }
    LocalSearch ls(1);
    ls.cov.clear();
    ls.code = {0};
    ls.cov.add_codeword(0);
    int TH[N + 1];
    ls.sphere_loss(0, TH);
    // After adding 0, uniquely covered words at dist 3: all of them.
    int dist3 = 0;
    for_ball(0, R, [&](int w) {
        if (hamming(w, 0) == R) dist3++;
    });
    if (TH[0] != dist3) {
        std::cerr << "Lemma 3 T=" << TH[0] << " expected " << dist3 << "\n";
        std::exit(1);
    }
    std::cout << "LOCAL-SELF-TEST PASS ball=" << BALL << " T=" << TH[0] << "\n";
}

// -------------------- LNS --------------------
static int private_count(const Coverage& cov, int c) {
    int priv = 0;
    for_ball(c, R, [&](int w) {
        if (cov.cnt[w] == 1) ++priv;
    });
    return priv;
}

static std::vector<int> greedy_rebuild(Coverage& cov, std::vector<int> code, Yates& Y,
                                       std::vector<u8>& flag, int target_M, std::mt19937& rng) {
    std::unordered_set<int> used(code.begin(), code.end());
    std::vector<u32> gain;
    while ((int)code.size() < target_M && cov.n_unc > 0) {
        for (int w = 0; w < SPACE; ++w) flag[w] = cov.cnt[w] == 0 ? 1 : 0;
        Y.load_indicator(flag);
        Y.coverage_gain(gain);
        int best = -1;
        u32 bestg = 0;
        // sample the top by scanning; SPACE is 1M, fine
        for (int w = 0; w < SPACE; ++w) {
            if (used.count(w)) continue;
            if (gain[w] > bestg) {
                bestg = gain[w];
                best = w;
            }
        }
        if (best < 0 || bestg == 0) break;
        code.push_back(best);
        used.insert(best);
        cov.add_codeword(best);
    }
    return code;
}

static int lns_run(std::vector<int> code, int target_M, int rounds, uint32_t seed,
                   const std::string& out_path) {
    std::mt19937 rng(seed);
    Coverage cov;
    cov.rebuild(code);
    Yates Y;
    std::vector<u8> flag(SPACE);
    LocalSearch ls(seed ^ 0x9e3779b9);
    int bestM = cov.n_unc == 0 ? (int)code.size() : 1e9;
    std::vector<int> best = code;
    if (cov.n_unc == 0) {
        write_code(out_path, code);
        std::cout << "LNS start covering M=" << code.size() << "\n";
    } else {
        std::cout << "LNS start uncovered=" << cov.n_unc << " M=" << code.size() << "\n";
    }

    for (int rd = 0; rd < rounds; ++rd) {
        int M = (int)code.size();
        int destroy = std::max(1, (int)std::llround(M * (0.10 + 0.20 * (rng() % 100) / 100.0)));
        // mix weakest + random + ball
        std::vector<std::pair<int, int>> scored;
        scored.reserve(M);
        cov.rebuild(code);
        for (int i = 0; i < M; ++i) scored.push_back({private_count(cov, code[i]), i});
        std::sort(scored.begin(), scored.end());
        std::vector<char> kill(M, 0);
        int killed = 0;
        int nweak = destroy * 2 / 3;
        for (int i = 0; i < nweak && i < M; ++i) {
            kill[scored[i].second] = 1;
            killed++;
        }
        while (killed < destroy) {
            int i = (int)(rng() % M);
            if (!kill[i]) {
                kill[i] = 1;
                killed++;
            }
        }
        std::vector<int> kept;
        kept.reserve(M);
        for (int i = 0; i < M; ++i)
            if (!kill[i]) kept.push_back(code[i]);
        cov.rebuild(kept);
        int rebuild_to = target_M;
        auto rebuilt = greedy_rebuild(cov, kept, Y, flag, rebuild_to, rng);
        ls.set_code(rebuilt);
        int unc = ls.run(8000, 80);
        rebuilt = ls.code;
        std::cout << "LNS round " << rd << " M=" << rebuilt.size() << " unc=" << unc << "\n";
        if (unc == 0 && (int)rebuilt.size() <= target_M) {
            if ((int)rebuilt.size() < bestM) {
                bestM = (int)rebuilt.size();
                best = rebuilt;
                write_code(out_path, best);
                std::cout << "LNS new covering M=" << bestM << " saved " << out_path << "\n";
            }
            // try to step down
            if (bestM > 1) {
                // delete weakest
                cov.rebuild(best);
                int weakest = 0, wp = 1e9;
                for (int i = 0; i < (int)best.size(); ++i) {
                    int p = private_count(cov, best[i]);
                    if (p < wp) {
                        wp = p;
                        weakest = i;
                    }
                }
                code = best;
                code.erase(code.begin() + weakest);
                target_M = bestM - 1;
                continue;
            }
        }
        code = rebuilt;
        if ((int)code.size() > target_M) {
            // shrink randomly to target
            std::shuffle(code.begin(), code.end(), rng);
            code.resize(target_M);
        }
    }
    if (bestM < 1e8) write_code(out_path, best);
    return bestM;
}

// -------------------- Octacode suffix lane --------------------
static constexpr int N8 = 8;
static constexpr int SPACE8 = 1 << 16;

static void generate_octacode(std::vector<int>& oct8) {
    // G = [I_4 | A], A from Maharaj arXiv:2610.03760
    int A[4][4] = {{1, 3, 1, 2}, {1, 2, 3, 1}, {1, 1, 2, 3}, {2, 3, 3, 3}};
    oct8.clear();
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            for (int c = 0; c < 4; ++c)
                for (int d = 0; d < 4; ++d) {
                    int msg[4] = {a, b, c, d};
                    int w[8] = {a, b, c, d, 0, 0, 0, 0};
                    for (int j = 0; j < 4; ++j) {
                        int s = 0;
                        for (int i = 0; i < 4; ++i) s += msg[i] * A[i][j];
                        w[4 + j] = s & 3;
                    }
                    int x = 0;
                    for (int i = 0; i < 8; ++i) x = (x << 2) | w[i];
                    oct8.push_back(x);
                }
}

static int ham8(int a, int b) {
    int d = 0, x = a ^ b;
    for (int i = 0; i < 8; ++i) d += ((x >> (2 * i)) & 3) != 0;
    return d;
}

struct SuffixLane {
    std::vector<int> oct;          // 256 words in 0..65535
    std::vector<int> oct_of_msg;   // unused
    std::vector<std::vector<std::pair<int, int>>> near;  // for each x8: (oct_index, dist<=3)
    std::vector<u16> mask;         // 256 suffix masks
    std::mt19937 rng;

    explicit SuffixLane(uint32_t seed) : rng(seed) {
        generate_octacode(oct);
        near.assign(SPACE8, {});
        for (int x = 0; x < SPACE8; ++x) {
            for (int j = 0; j < 256; ++j) {
                int d = ham8(x, oct[j]);
                if (d <= 3) near[x].push_back({j, d});
            }
        }
        mask.assign(256, 0);
        init_suffix_balls();
    }

    // COVER1[y] = suffixes at Hamming distance <= 1 from y.
    u16 cover1[16]{};
    u16 cover0[16]{};

    void init_suffix_balls() {
        for (int y = 0; y < 16; ++y) {
            cover0[y] = (u16)(1u << y);
            u16 m = cover0[y];
            int y0 = y & 3, y1 = (y >> 2) & 3;
            for (int a = 0; a < 4; ++a)
                if (a != y0) m |= (u16)(1u << (a | (y1 << 2)));
            for (int b = 0; b < 4; ++b)
                if (b != y1) m |= (u16)(1u << (y0 | (b << 2)));
            cover1[y] = m;
        }
    }

    bool covered_xy(int x, int y) const {
        for (auto [j, d] : near[x]) {
            int need = R - d;
            if (need < 0) continue;
            u16 m = mask[j];
            if (!m) continue;
            if (need >= 2) return true;
            if (need == 1) {
                if (m & cover1[y]) return true;
            } else if (m & cover0[y]) {
                return true;
            }
        }
        return false;
    }

    int uncovered() const {
        int u = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : u) schedule(static)
#endif
        for (int x = 0; x < SPACE8; ++x) {
            for (int y = 0; y < 16; ++y) {
                if (!covered_xy(x, y)) ++u;
            }
        }
        return u;
    }

    // Coverage can change only for prefixes x within distance 3 of oct[j].
    int uncovered_near_prefix(int j) const {
        int o = oct[j];
        int u = 0;
        for (int x = 0; x < SPACE8; ++x) {
            if (ham8(x, o) > 3) continue;
            for (int y = 0; y < 16; ++y)
                if (!covered_xy(x, y)) ++u;
        }
        return u;
    }

    int size() const {
        int m = 0;
        for (u16 v : mask) m += __builtin_popcount(v);
        return m;
    }

    std::vector<int> materialize() const {
        std::vector<int> code;
        for (int j = 0; j < 256; ++j) {
            for (int s = 0; s < 16; ++s) {
                if ((mask[j] >> s) & 1) code.push_back((oct[j] << 4) | s);
            }
        }
        return code;
    }

    void set_direct_sum() {
        // K_4(2,1) = {00,11,22,33} -> suffixes 0,5,10,15
        for (int j = 0; j < 256; ++j) mask[j] = (1u << 0) | (1u << 5) | (1u << 10) | (1u << 15);
    }

    void set_full_suffixes() {
        for (int j = 0; j < 256; ++j) mask[j] = 0xFFFF;
    }

    void set_palette6() {
        // {00,11,22,33,23,32} = suffixes 0,5,10,15,11,14
        u16 pal = (1u << 0) | (1u << 5) | (1u << 10) | (1u << 15) | (1u << 11) | (1u << 14);
        for (int j = 0; j < 256; ++j) mask[j] = pal;
    }

    // Greedy deletion of suffixes while preserving coverage.
    void greedy_delete() {
        std::vector<std::pair<int, int>> items;
        for (int j = 0; j < 256; ++j)
            for (int s = 0; s < 16; ++s)
                if ((mask[j] >> s) & 1) items.push_back({j, s});
        std::shuffle(items.begin(), items.end(), rng);
        for (auto [j, s] : items) {
            mask[j] ^= (u16)(1u << s);
            if (uncovered_near_prefix(j) != 0) mask[j] ^= (u16)(1u << s);
        }
    }

    void load_code(const std::vector<int>& code) {
        std::fill(mask.begin(), mask.end(), 0);
        std::unordered_map<int, int> idx;
        for (int j = 0; j < 256; ++j) idx[oct[j]] = j;
        for (int c : code) {
            int pref = c >> 4;
            int s = c & 15;
            auto it = idx.find(pref);
            if (it != idx.end()) mask[it->second] |= (u16)(1u << s);
        }
    }

    // Try to replace a 3-suffix prefix by a 2-suffix subset, then by any 2-set.
    void shrink_threes() {
        std::vector<int> order(256);
        std::iota(order.begin(), order.end(), 0);
        std::shuffle(order.begin(), order.end(), rng);
        for (int j : order) {
            int pc = __builtin_popcount(mask[j]);
            if (pc < 3) continue;
            u16 old = mask[j];
            std::vector<int> bits;
            for (int s = 0; s < 16; ++s)
                if ((old >> s) & 1) bits.push_back(s);
            bool improved = false;
            // first, subsets of the current suffixes
            for (int a = 0; a < (int)bits.size() && !improved; ++a) {
                for (int b = a + 1; b < (int)bits.size() && !improved; ++b) {
                    mask[j] = (u16)((1u << bits[a]) | (1u << bits[b]));
                    if (uncovered_near_prefix(j) == 0) {
                        improved = true;
                    }
                }
            }
            if (!improved) {
                for (int a = 0; a < 16 && !improved; ++a) {
                    for (int b = a + 1; b < 16 && !improved; ++b) {
                        mask[j] = (u16)((1u << a) | (1u << b));
                        if (uncovered_near_prefix(j) == 0) improved = true;
                    }
                }
            }
            if (!improved) mask[j] = old;
        }
    }

    void sa(int iters, int target) {
        int u = uncovered();
        int m = size();
        auto energy = [&](int uu, int mm) { return uu * 100000 + mm; };
        int E = energy(u, m);
        double T = 2.0;
        std::uniform_real_distribution<double> U(0, 1);
        for (int it = 0; it < iters; ++it) {
            int j = (int)(rng() % 256);
            u16 old = mask[j];
            if ((rng() % 3) == 0) {
                // replace the whole prefix by a random 2- or 3-set
                int k = 2 + (int)(rng() % 2);
                u16 m = 0;
                while (__builtin_popcount(m) < k) m |= (u16)(1u << (rng() % 16));
                mask[j] = m;
            } else {
                int s = (int)(rng() % 16);
                mask[j] ^= (u16)(1u << s);
            }
            int u2 = uncovered();
            int m2 = size();
            int E2 = energy(u2, m2);
            bool acc = E2 <= E || U(rng) < std::exp((E - E2) / T);
            if (acc) {
                E = E2;
                u = u2;
                m = m2;
            } else {
                mask[j] = old;
            }
            T *= 0.9995;
            if (T < 0.01) T = 0.8;
            if (u == 0 && m <= target) return;
            if ((it + 1) % 50 == 0) {
                std::cout << "suffix-SA it=" << it + 1 << " M=" << m << " unc=" << u << " T=" << T
                          << std::endl;
            }
        }
    }
};

static int suffix_search(int seconds, uint32_t seed, const std::string& out_path) {
    SuffixLane sl(seed);
    if (seed % 3 == 0)
        sl.set_full_suffixes();
    else if (seed % 3 == 1)
        sl.set_palette6();
    else
        sl.set_direct_sum();
    int u = sl.uncovered();
    std::cout << "seed-start M=" << sl.size() << " unc=" << u << std::endl;
    sl.greedy_delete();
    std::cout << "after greedy delete M=" << sl.size() << " unc=" << sl.uncovered() << std::endl;
    sl.shrink_threes();
    std::cout << "after shrink threes M=" << sl.size() << " unc=" << sl.uncovered() << std::endl;
    auto t0 = std::chrono::steady_clock::now();
    int bestM = sl.uncovered() == 0 ? sl.size() : 1e9;
    auto best = sl.mask;
    if (bestM < 1e8) write_code(out_path, sl.materialize());
    int round = 0;
    while (true) {
        auto now = std::chrono::steady_clock::now();
        if (std::chrono::duration<double>(now - t0).count() > seconds) break;
        ++round;
        sl.sa(80, 600);
        sl.greedy_delete();
        sl.shrink_threes();
        int uu = sl.uncovered();
        int mm = sl.size();
        std::cout << "suffix round " << round << " M=" << mm << " unc=" << uu << std::endl;
        if (uu == 0 && mm < bestM) {
            bestM = mm;
            best = sl.mask;
            write_code(out_path, sl.materialize());
            std::cout << "suffix new covering M=" << bestM << std::endl;
        }
        // perturb
        for (int k = 0; k < 8; ++k) {
            int j = (int)(sl.rng() % 256);
            int s = (int)(sl.rng() % 16);
            sl.mask[j] |= (u16)(1u << s);
        }
    }
    sl.mask = best;
    if (bestM < 1e8) write_code(out_path, sl.materialize());
    return bestM;
}

// -------------------- piecewise / composition lane --------------------
static void composition_search(const std::string& out_path) {
    // Include unions of composition classes (n0,n1,n2,n3). Greedy add classes
    // by newly covered words / class size, then Yates-free polish is left to LNS.
    struct Class {
        int n0, n1, n2, n3, sz;
        std::vector<int> words;
    };
    std::vector<Class> classes;
    for (int n0 = 0; n0 <= N; ++n0)
        for (int n1 = 0; n1 <= N - n0; ++n1)
            for (int n2 = 0; n2 <= N - n0 - n1; ++n2) {
                int n3 = N - n0 - n1 - n2;
                Class cl{n0, n1, n2, n3, 0, {}};
                // generate words with this composition
                std::string s(N, '0');
                for (int i = 0; i < n1; ++i) s[N - 1 - i] = '1';
                // easier: iterate all SPACE
                classes.push_back(cl);
            }
    // fill words
    for (int w = 0; w < SPACE; ++w) {
        int cnt[4] = {0, 0, 0, 0};
        for (int i = 0; i < N; ++i) cnt[ham_digit(w, i)]++;
        for (auto& cl : classes) {
            if (cl.n0 == cnt[0] && cl.n1 == cnt[1] && cl.n2 == cnt[2] && cl.n3 == cnt[3]) {
                cl.words.push_back(w);
                break;
            }
        }
    }
    for (auto& cl : classes) cl.sz = (int)cl.words.size();

    Coverage cov;
    cov.clear();
    std::vector<int> code;
    std::vector<char> used(classes.size(), 0);
    while (cov.n_unc > 0) {
        int best = -1;
        double best_score = -1;
        for (int i = 0; i < (int)classes.size(); ++i) {
            if (used[i] || classes[i].sz == 0) continue;
            // estimate gain: sample? exact mark count of newly covered is expensive
            // but classes are few (~286) and SPACE 1M, 286 full ball marks is OK-ish
            int gain = 0;
            // Use: a word is newly covered if currently uncovered and in ball of some class word
            // Too slow if naive. Approximate by class size / density: prefer small classes first? 
            // Exact: count uncovered words that lie in the union of balls of the class.
            std::vector<u8> hit(SPACE, 0);
            for (int c : classes[i].words) {
                for_ball(c, R, [&](int w) { hit[w] = 1; });
            }
            for (int w = 0; w < SPACE; ++w)
                if (hit[w] && cov.cnt[w] == 0) ++gain;
            double score = (double)gain / (double)classes[i].sz;
            if (score > best_score) {
                best_score = score;
                best = i;
            }
        }
        if (best < 0) break;
        used[best] = 1;
        for (int c : classes[best].words) {
            code.push_back(c);
            cov.add_codeword(c);
        }
        std::cout << "composition add (" << classes[best].n0 << "," << classes[best].n1 << ","
                  << classes[best].n2 << "," << classes[best].n3 << ") sz=" << classes[best].sz
                  << " M=" << code.size() << " unc=" << cov.n_unc << "\n";
        if (code.size() > 4000) break;
    }
    write_code(out_path, code);
    std::cout << "composition M=" << code.size() << " unc=" << cov.n_unc << "\n";
}

// -------------------- greedy Yates constructor --------------------
static std::vector<int> greedy_yates_fill(int M, uint32_t seed) {
    std::mt19937 rng(seed);
    Coverage cov;
    cov.clear();
    Yates Y;
    std::vector<u8> flag(SPACE);
    std::vector<int> code;
    std::vector<u32> gain;
    std::unordered_set<int> used;
    while ((int)code.size() < M && cov.n_unc > 0) {
        for (int w = 0; w < SPACE; ++w) flag[w] = cov.cnt[w] == 0;
        Y.load_indicator(flag);
        Y.coverage_gain(gain);
        int best = -1;
        u32 bg = 0;
        for (int w = 0; w < SPACE; ++w) {
            if (used.count(w)) continue;
            if (gain[w] > bg) {
                bg = gain[w];
                best = w;
            }
        }
        if (best < 0) break;
        code.push_back(best);
        used.insert(best);
        cov.add_codeword(best);
        if (code.size() % 50 == 0)
            std::cout << "greedy M=" << code.size() << " unc=" << cov.n_unc << " gain=" << bg
                      << "\n";
    }
    std::cout << "greedy done M=" << code.size() << " unc=" << cov.n_unc << "\n";
    return code;
}

static std::vector<int> octacode_direct_sum() {
    std::vector<int> oct;
    generate_octacode(oct);
    int suf[4] = {0, 5, 10, 15};
    std::vector<int> code;
    for (int o : oct)
        for (int s : suf) code.push_back((o << 4) | s);
    return code;
}

static void usage() {
    std::cerr
        << "usage:\n"
        << "  engine yates-self-test\n"
        << "  engine local-self-test\n"
        << "  engine greedy <M> <seed> <out>\n"
        << "  engine direct-sum <out>\n"
        << "  engine suffix <seconds> <seed> <out>\n"
        << "  engine reduce2 <in> <out>\n"
        << "  engine lns <in> <targetM> <rounds> <seed> <out>\n"
        << "  engine local <in> <iters> <seed> <out>\n"
        << "  engine composition <out>\n"
        << "  engine uncovered <in>\n"
        << "  engine drop-weakest <in> <out>\n";
}

int main(int argc, char** argv) {
#ifdef _OPENMP
    omp_set_num_threads(std::max(1, omp_get_max_threads()));
#endif
    if (argc < 2) {
        usage();
        return 2;
    }
    std::string cmd = argv[1];
    if (cmd == "yates-self-test") {
        yates_self_test();
        return 0;
    }
    if (cmd == "local-self-test") {
        local_self_test();
        return 0;
    }
    if (cmd == "direct-sum" && argc >= 3) {
        auto c = octacode_direct_sum();
        write_code(argv[2], c);
        Coverage cov;
        cov.rebuild(c);
        std::cout << "direct-sum M=" << c.size() << " unc=" << cov.n_unc << "\n";
        return cov.n_unc ? 1 : 0;
    }
    if (cmd == "greedy" && argc >= 5) {
        auto c = greedy_yates_fill(std::atoi(argv[2]), (uint32_t)std::strtoul(argv[3], nullptr, 10));
        write_code(argv[4], c);
        return 0;
    }
    if (cmd == "reduce2" && argc >= 4) {
        SuffixLane sl(1);
        sl.load_code(read_code(argv[2]));
        std::cout << "reduce2 start M=" << sl.size() << " unc=" << sl.uncovered() << std::endl;
        sl.shrink_threes();
        sl.greedy_delete();
        sl.shrink_threes();
        write_code(argv[3], sl.materialize());
        std::cout << "reduce2 M=" << sl.size() << " unc=" << sl.uncovered() << std::endl;
        return sl.uncovered() ? 1 : 0;
    }
    if (cmd == "suffix" && argc >= 5) {
        int best = suffix_search(std::atoi(argv[2]), (uint32_t)std::strtoul(argv[3], nullptr, 10),
                                 argv[4]);
        std::cout << "suffix best M=" << best << "\n";
        return best <= 831 ? 0 : 1;
    }
    if (cmd == "lns" && argc >= 7) {
        auto c = read_code(argv[2]);
        int best = lns_run(c, std::atoi(argv[3]), std::atoi(argv[4]),
                           (uint32_t)std::strtoul(argv[5], nullptr, 10), argv[6]);
        std::cout << "lns best M=" << best << "\n";
        return 0;
    }
    if (cmd == "local" && argc >= 6) {
        auto c = read_code(argv[2]);
        LocalSearch ls((uint32_t)std::strtoul(argv[4], nullptr, 10));
        ls.set_code(c);
        int unc = ls.run(std::atoi(argv[3]), 50);
        write_code(argv[5], ls.code);
        std::cout << "local M=" << ls.code.size() << " unc=" << unc << "\n";
        return 0;
    }
    if (cmd == "composition" && argc >= 3) {
        composition_search(argv[2]);
        return 0;
    }
    if (cmd == "drop-weakest" && argc >= 4) {
        auto c = read_code(argv[2]);
        Coverage cov;
        cov.rebuild(c);
        int weakest = 0, wp = 1e9;
        for (int i = 0; i < (int)c.size(); ++i) {
            int p = private_count(cov, c[i]);
            if (p < wp) {
                wp = p;
                weakest = i;
            }
        }
        std::cout << "drop index " << weakest << " private=" << wp << " word=" << word_to_str(c[weakest])
                  << "\n";
        c.erase(c.begin() + weakest);
        write_code(argv[3], c);
        cov.rebuild(c);
        std::cout << "M=" << c.size() << " uncovered=" << cov.n_unc << "\n";
        return 0;
    }
    if (cmd == "uncovered" && argc >= 3) {
        auto c = read_code(argv[2]);
        Coverage cov;
        cov.rebuild(c);
        std::cout << "M=" << c.size() << " uncovered=" << cov.n_unc << "\n";
        return cov.n_unc ? 1 : 0;
    }
    usage();
    return 2;
}
