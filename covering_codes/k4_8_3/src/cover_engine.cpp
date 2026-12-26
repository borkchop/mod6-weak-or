// High-speed search engine for quaternary covering codes, specialised to
// K_4(8,3) but parameterised by n <= 8 and R.
//
// Implements:
//   * Marosi, arXiv:2608.19872v3, Section 4 focused local search
//     (2-bit-style saturating counts, Lemma 3 sphere loss, uncovered-list gain,
//     Metropolis / tabu escape).
//   * Section 5 truncated-Yates LNS (Proposition 4 exact g(x) and l(c)).
//   * Four search lanes: PSL_2(7) orbit unions, octacode-derived seeds,
//     direct focused search + Yates LNS, small-orbit hybrids.
//
// Compile: g++ -O3 -march=native -std=c++17 -pthread

#include <algorithm>
#include <array>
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
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using std::vector;
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i32 = int32_t;

static constexpr int Q = 4;

struct Clock {
    std::chrono::steady_clock::time_point t0 = std::chrono::steady_clock::now();
    double elapsed() const {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0)
            .count();
    }
};

struct Rng {
    std::mt19937_64 gen;
    explicit Rng(u64 seed) : gen(seed) {}
    u64 next() { return gen(); }
    int operator()(int n) { return std::uniform_int_distribution<int>(0, n - 1)(gen); }
    double uniform() { return std::uniform_real_distribution<double>(0.0, 1.0)(gen); }
    template <class T>
    void shuffle(vector<T>& v) {
        std::shuffle(v.begin(), v.end(), gen);
    }
};

struct Geom {
    int n = 8;
    int R = 3;
    int qn = 65536;
    int pow4[9]{};
    vector<u8> digit;  // qn * n
    vector<u8> distmat_ready;
    vector<vector<int>> ball;       // ball[c] unused; enumerate on the fly
    vector<int> ball_size_at;       // unused

    void init(int n_, int R_) {
        n = n_;
        R = R_;
        qn = 1;
        pow4[0] = 1;
        for (int i = 0; i < n; ++i) {
            pow4[i + 1] = pow4[i] * Q;
            qn *= Q;
        }
        digit.assign(qn * n, 0);
        for (int w = 0; w < qn; ++w) {
            int x = w;
            for (int i = 0; i < n; ++i) {
                digit[w * n + i] = static_cast<u8>(x % Q);
                x /= Q;
            }
        }
    }

    inline int dig(int w, int i) const { return digit[w * n + i]; }

    inline int setd(int w, int i, int v) const {
        int cur = dig(w, i);
        return w + (v - cur) * pow4[i];
    }

    inline int hamming(int a, int b) const {
        int d = 0;
        const u8* pa = &digit[a * n];
        const u8* pb = &digit[b * n];
        for (int i = 0; i < n; ++i) d += pa[i] != pb[i];
        return d;
    }

    // Enumerate words at exact distance `dist` from c. Callback(w).
    template <class F>
    void for_sphere(int c, int dist, F&& fn) const {
        if (dist == 0) {
            fn(c);
            return;
        }
        int idx[8];
        int choose[8];
        // combinations of `dist` coordinates
        for (int i = 0; i < dist; ++i) choose[i] = i;
        while (true) {
            // iterate nonzero deltas
            int deltas[8];
            for (int i = 0; i < dist; ++i) deltas[i] = 1;
            while (true) {
                int w = c;
                for (int i = 0; i < dist; ++i) {
                    int p = choose[i];
                    int v = (dig(c, p) + deltas[i]) % Q;
                    w = setd(w, p, v);
                }
                fn(w);
                int k = dist - 1;
                while (k >= 0 && deltas[k] == 3) {
                    deltas[k] = 1;
                    --k;
                }
                if (k < 0) break;
                ++deltas[k];
            }
            int k = dist - 1;
            while (k >= 0 && choose[k] == n - dist + k) --k;
            if (k < 0) break;
            ++choose[k];
            for (int i = k + 1; i < dist; ++i) choose[i] = choose[i - 1] + 1;
        }
        (void)idx;
    }

    template <class F>
    void for_ball(int c, int rad, F&& fn) const {
        for (int d = 0; d <= rad; ++d) for_sphere(c, d, fn);
    }

    int ball_volume(int rad) const {
        int vol = 0;
        int binom = 1;
        int qp = 1;
        for (int d = 0; d <= rad; ++d) {
            vol += binom * qp;
            binom = binom * (n - d) / (d + 1);
            qp *= (Q - 1);
        }
        return vol;
    }
};

static std::string word_to_string(const Geom& g, int w) {
    std::string s(g.n, '0');
    for (int i = 0; i < g.n; ++i) s[i] = static_cast<char>('0' + g.dig(w, i));
    return s;
}

static int string_to_word(const Geom& g, const std::string& s) {
    int w = 0;
    for (int i = 0; i < g.n; ++i) w += (s[i] - '0') * g.pow4[i];
    return w;
}

static void save_code(const Geom& g, const vector<int>& code, const std::string& path) {
    std::ofstream out(path);
    for (int c : code) out << word_to_string(g, c) << "\n";
}

static vector<int> load_code(const Geom& g, const std::string& path) {
    std::ifstream in(path);
    vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::string s;
        for (char ch : line)
            if (ch >= '0' && ch <= '3') s.push_back(ch);
        if ((int)s.size() != g.n) continue;
        code.push_back(string_to_word(g, s));
    }
    return code;
}

// Truncated Yates transform, Proposition 4.
// uncovered[x] in {0,1}; writes g[x] = number of uncovered words in B_R(x).
static void yates_gain(const Geom& g, const vector<u8>& uncovered, vector<i32>& gain) {
    const int qn = g.qn, n = g.n, R = g.R;
    vector<i32> A((R + 1) * qn, 0);
    for (int x = 0; x < qn; ++x) A[x] = uncovered[x] ? 1 : 0;  // grade 0
    auto at = [&](int d, int x) -> i32& { return A[d * qn + x]; };

    for (int j = 0; j < n; ++j) {
        int stride = g.pow4[j];
        int block = stride * Q;
        for (int base = 0; base < qn; base += block) {
            for (int k = 0; k < stride; ++k) {
                int fib[4] = {base + k, base + k + stride, base + k + 2 * stride,
                              base + k + 3 * stride};
                for (int d = R; d >= 1; --d) {
                    i32 v0 = at(d - 1, fib[0]);
                    i32 v1 = at(d - 1, fib[1]);
                    i32 v2 = at(d - 1, fib[2]);
                    i32 v3 = at(d - 1, fib[3]);
                    i32 sum = v0 + v1 + v2 + v3;
                    at(d, fib[0]) += sum - v0;
                    at(d, fib[1]) += sum - v1;
                    at(d, fib[2]) += sum - v2;
                    at(d, fib[3]) += sum - v3;
                }
            }
        }
    }
    gain.assign(qn, 0);
    for (int x = 0; x < qn; ++x) {
        i32 s = 0;
        for (int d = 0; d <= R; ++d) s += at(d, x);
        gain[x] = s;
    }
}

struct CoverState {
    const Geom* gp = nullptr;
    vector<int> code;
    vector<u8> cnt;          // full coverage counts, saturating not used for updates
    vector<u8> uncovered;    // 1 if cnt==0
    vector<int> ulist;       // uncovered words
    vector<int> upos;        // position in ulist or -1
    int uncovered_count = 0;

    void init(const Geom& g, const vector<int>& c0) {
        gp = &g;
        code = c0;
        cnt.assign(g.qn, 0);
        uncovered.assign(g.qn, 1);
        upos.assign(g.qn, -1);
        ulist.clear();
        ulist.reserve(g.qn);
        for (int w = 0; w < g.qn; ++w) {
            upos[w] = (int)ulist.size();
            ulist.push_back(w);
        }
        uncovered_count = g.qn;
        for (int c : code) add_ball(c, +1);
    }

    void add_uncovered(int w) {
        if (upos[w] != -1) return;
        upos[w] = (int)ulist.size();
        ulist.push_back(w);
        uncovered[w] = 1;
        ++uncovered_count;
    }
    void remove_uncovered(int w) {
        int p = upos[w];
        if (p < 0) return;
        int last = ulist.back();
        ulist[p] = last;
        upos[last] = p;
        ulist.pop_back();
        upos[w] = -1;
        uncovered[w] = 0;
        --uncovered_count;
    }

    void add_ball(int c, int delta) {
        const Geom& g = *gp;
        g.for_ball(c, g.R, [&](int w) {
            int before = cnt[w];
            int after = before + delta;
            cnt[w] = static_cast<u8>(after);
            if (before == 0 && after > 0) remove_uncovered(w);
            if (before > 0 && after == 0) add_uncovered(w);
        });
    }

    void rebuild(const vector<int>& c0) { init(*gp, c0); }

    int sole_loss_bruteforce(int c) const {
        int loss = 0;
        gp->for_ball(c, gp->R, [&](int w) {
            if (cnt[w] == 1) ++loss;
        });
        return loss;
    }
};

// Lemma 3: loss of moving coordinate p of codeword c, independent of new value.
static void lemma3_losses(const CoverState& st, int c, vector<int>& loss_p, int& T) {
    const Geom& g = *st.gp;
    vector<int> H(g.n, 0);
    T = 0;
    g.for_sphere(c, g.R, [&](int w) {
        if (st.cnt[w] != 1) return;
        ++T;
        for (int j = 0; j < g.n; ++j)
            if (g.dig(w, j) != g.dig(c, j)) ++H[j];
    });
    loss_p.resize(g.n);
    for (int p = 0; p < g.n; ++p) loss_p[p] = T - H[p];
}

static int gain_of_move(const CoverState& st, int c_new) {
    const Geom& g = *st.gp;
    int gain = 0;
    for (int u : st.ulist) {
        if (g.hamming(u, c_new) <= g.R) ++gain;
    }
    return gain;
}

static bool code_contains(const vector<int>& code, int w, int skip = -1) {
    for (int i = 0; i < (int)code.size(); ++i)
        if (i != skip && code[i] == w) return true;
    return false;
}

struct SearchStats {
    int best_uncovered = 1e9;
    int best_M = 0;
    vector<int> best_code;
    double seconds = 0;
    long long iterations = 0;
};

static void repair_walk(CoverState& st, Rng& rng, int max_steps);

static bool exhaustive_relocate_sweep(CoverState& st) {
    const Geom& g = *st.gp;
    vector<i32> gain;
    bool improved = false;
    for (int i = 0; i < (int)st.code.size() && st.uncovered_count > 0; ++i) {
        int old = st.code[i];
        int before = st.uncovered_count;
        st.add_ball(old, -1);
        yates_gain(g, st.uncovered, gain);
        int bestx = old, bestg = -1;
        for (int x = 0; x < g.qn; ++x) {
            if (code_contains(st.code, x, i)) continue;
            if (gain[x] > bestg) {
                bestg = gain[x];
                bestx = x;
            }
        }
        st.code[i] = bestx;
        st.add_ball(bestx, +1);
        if (st.uncovered_count > before) {
            st.add_ball(bestx, -1);
            st.code[i] = old;
            st.add_ball(old, +1);
        } else if (st.uncovered_count < before) {
            improved = true;
        }
    }
    return improved;
}

static void hole_repair(CoverState& st, Rng& rng, int rounds) {
    const Geom& g = *st.gp;
    vector<i32> gain;
    for (int r = 0; r < rounds && st.uncovered_count > 0; ++r) {
        int before = st.uncovered_count;
        // Relocate each weak codeword to a Yates-best position.
        yates_gain(g, st.uncovered, gain);
        vector<int> order(st.code.size());
        std::iota(order.begin(), order.end(), 0);
        rng.shuffle(order);
        int tried = 0;
        for (int i : order) {
            if (tried++ > 24) break;
            int bestx = -1, bestg = -1;
            // Sample high-gain positions rather than scanning all 65536 every time.
            for (int s = 0; s < 400; ++s) {
                int x = rng(g.qn);
                if (code_contains(st.code, x, i)) continue;
                if (gain[x] > bestg) {
                    bestg = gain[x];
                    bestx = x;
                }
            }
            // Also consider current holes themselves.
            if (st.uncovered_count > 0) {
                int x = st.ulist[rng(st.ulist.size())];
                if (!code_contains(st.code, x, i) && gain[x] >= bestg) {
                    bestg = gain[x];
                    bestx = x;
                }
            }
            if (bestx < 0) continue;
            int old = st.code[i];
            int u0 = st.uncovered_count;
            st.add_ball(old, -1);
            st.code[i] = bestx;
            st.add_ball(bestx, +1);
            if (st.uncovered_count > u0) {
                st.add_ball(bestx, -1);
                st.code[i] = old;
                st.add_ball(old, +1);
            } else {
                yates_gain(g, st.uncovered, gain);
            }
        }
        repair_walk(st, rng, 100);
        if (st.uncovered_count >= before) {
            // Random kick to escape.
            int i = rng((int)st.code.size());
            int dest = st.uncovered_count ? st.ulist[rng(st.ulist.size())] : rng(g.qn);
            if (!code_contains(st.code, dest, i)) {
                st.add_ball(st.code[i], -1);
                st.code[i] = dest;
                st.add_ball(dest, +1);
            }
        }
    }
}

static void repair_walk(CoverState& st, Rng& rng, int max_steps) {
    const Geom& g = *st.gp;
    for (int s = 0; s < max_steps && st.uncovered_count > 0; ++s) {
        int u = st.ulist[rng(st.ulist.size())];
        int best_i = 0, best_d = g.n + 1;
        for (int i = 0; i < (int)st.code.size(); ++i) {
            int d = g.hamming(st.code[i], u);
            if (d < best_d) {
                best_d = d;
                best_i = i;
            }
        }
        int c = st.code[best_i];
        vector<int> diffs;
        for (int p = 0; p < g.n; ++p)
            if (g.dig(c, p) != g.dig(u, p)) diffs.push_back(p);
        if (diffs.empty()) continue;
        int p = diffs[rng((int)diffs.size())];
        int c_new = g.setd(c, p, g.dig(u, p));
        if (code_contains(st.code, c_new, best_i)) continue;
        int before = st.uncovered_count;
        st.add_ball(c, -1);
        st.code[best_i] = c_new;
        st.add_ball(c_new, +1);
        if (st.uncovered_count > before + 2 && rng.uniform() < 0.7) {
            st.add_ball(c_new, -1);
            st.code[best_i] = c;
            st.add_ball(c, +1);
        }
    }
}

static void consider_best(SearchStats& st, const CoverState& cs) {
    if (cs.uncovered_count < st.best_uncovered ||
        (cs.uncovered_count == st.best_uncovered && (int)cs.code.size() < st.best_M)) {
        st.best_uncovered = cs.uncovered_count;
        st.best_M = (int)cs.code.size();
        st.best_code = cs.code;
    }
}

static vector<int> greedy_yates(const Geom& g, int M_limit, Rng& rng, int topk,
                               const vector<int>* seed_code = nullptr) {
    vector<u8> uncovered(g.qn, 1);
    vector<int> code;
    vector<i32> gain;
    auto mark = [&](int c) {
        g.for_ball(c, g.R, [&](int w) { uncovered[w] = 0; });
        code.push_back(c);
    };
    if (seed_code) {
        for (int c : *seed_code) {
            if ((int)code.size() >= M_limit) break;
            if (!code_contains(code, c)) mark(c);
        }
    }
    while ((int)code.size() < M_limit) {
        bool any = false;
        for (u8 u : uncovered)
            if (u) {
                any = true;
                break;
            }
        if (!any) break;
        yates_gain(g, uncovered, gain);
        int best = -1;
        vector<int> cand;
        for (int x = 0; x < g.qn; ++x) {
            if (code_contains(code, x)) continue;
            if (gain[x] > best) {
                best = gain[x];
                cand.clear();
                cand.push_back(x);
            } else if (gain[x] == best) {
                cand.push_back(x);
            }
        }
        if (cand.empty() || best <= 0) break;
        int pick;
        if (topk <= 1) {
            pick = cand[rng(cand.size())];
        } else {
            // randomised among near-best
            vector<std::pair<int, int>> scored;
            scored.reserve(g.qn);
            for (int x = 0; x < g.qn; ++x)
                if (!code_contains(code, x)) scored.push_back({gain[x], x});
            int k = std::min(topk, (int)scored.size());
            std::nth_element(scored.begin(), scored.begin() + (scored.size() - k),
                             scored.end());
            pick = scored[scored.size() - 1 - rng(k)].second;
        }
        mark(pick);
    }
    return code;
}

static int uncovered_of(const Geom& g, const vector<int>& code) {
    CoverState st;
    st.init(g, code);
    return st.uncovered_count;
}

// Focused local search, Section 4, with Metropolis and tabu escape.
static void focused_search(CoverState& st, Rng& rng, double seconds, SearchStats& stats,
                           int tabu_tenure = 7) {
    const Geom& g = *st.gp;
    Clock clk;
    const int M = (int)st.code.size();
    vector<int> tabu_until(M * g.n, 0);
    int iter = 0;
    int last_improve = 0;
    int best_u = st.uncovered_count;
    consider_best(stats, st);
    double T0 = 1.5;

    vector<int> loss_p;
    while (clk.elapsed() < seconds && st.uncovered_count > 0) {
        ++iter;
        stats.iterations++;
        int u = st.ulist[rng(st.ulist.size())];

        // Candidate codewords: those at distance R+1 from u, else nearest.
        vector<int> cand_idx;
        int mind = g.n + 1;
        for (int i = 0; i < M; ++i) mind = std::min(mind, g.hamming(st.code[i], u));
        int target_d = (mind <= g.R + 1) ? (g.R + 1) : mind;
        for (int i = 0; i < M; ++i)
            if (g.hamming(st.code[i], u) == target_d) cand_idx.push_back(i);
        if (cand_idx.empty()) {
            for (int i = 0; i < M; ++i) cand_idx.push_back(i);
        }

        int best_delta = 1e9;
        int best_i = -1, best_p = -1, best_v = -1;
        vector<int> ties_i, ties_p, ties_v;

        for (int i : cand_idx) {
            int c = st.code[i];
            int T = 0;
            lemma3_losses(st, c, loss_p, T);
            for (int p = 0; p < g.n; ++p) {
                int toward = g.dig(u, p);
                // Evaluate all alternative symbols, but prefer the move toward u.
                for (int v = 0; v < Q; ++v) {
                    if (v == g.dig(c, p)) continue;
                    if (iter < tabu_until[i * g.n + p] && v != toward) continue;
                    int c_new = g.setd(c, p, v);
                    if (code_contains(st.code, c_new, i)) continue;
                    int gain = gain_of_move(st, c_new);
                    int delta = loss_p[p] - gain;  // change in uncovered
                    if (delta < best_delta) {
                        best_delta = delta;
                        ties_i = {i};
                        ties_p = {p};
                        ties_v = {v};
                    } else if (delta == best_delta) {
                        ties_i.push_back(i);
                        ties_p.push_back(p);
                        ties_v.push_back(v);
                    }
                }
            }
        }

        bool apply = false;
        if (!ties_i.empty()) {
            int t = rng((int)ties_i.size());
            best_i = ties_i[t];
            best_p = ties_p[t];
            best_v = ties_v[t];
            if (best_delta <= 0) apply = true;
            else if (st.uncovered_count > 24) {
                double temp = T0 * (1.0 - clk.elapsed() / std::max(seconds, 1e-9));
                if (temp < 0.05) temp = 0.05;
                if (rng.uniform() < std::exp(-best_delta / temp)) apply = true;
            }
        }

        if (apply && best_i >= 0) {
            int c = st.code[best_i];
            int c_new = g.setd(c, best_p, best_v);
            st.add_ball(c, -1);
            st.code[best_i] = c_new;
            st.add_ball(c_new, +1);
            tabu_until[best_i * g.n + best_p] = iter + tabu_tenure;
        }

        if (st.uncovered_count < best_u) {
            best_u = st.uncovered_count;
            last_improve = iter;
            consider_best(stats, st);
        }

        // Escape: relocate a weak codeword onto an uncovered word.
        if (iter - last_improve > 400) {
            int weak = 0;
            int weak_loss = 1e9;
            for (int i = 0; i < M; ++i) {
                int L = st.sole_loss_bruteforce(st.code[i]);
                if (L < weak_loss) {
                    weak_loss = L;
                    weak = i;
                }
            }
            int dest = st.ulist[rng(st.ulist.size())];
            if (!code_contains(st.code, dest, weak)) {
                st.add_ball(st.code[weak], -1);
                st.code[weak] = dest;
                st.add_ball(dest, +1);
            }
            last_improve = iter;
            consider_best(stats, st);
        }
    }
    consider_best(stats, st);
}

enum class DestroyKind { WeakestRandom, Ball, Orbit };

static void yates_lns(CoverState& st, Rng& rng, double seconds, SearchStats& stats,
                      const vector<vector<int>>* orbits_of_code = nullptr) {
    const Geom& g = *st.gp;
    Clock clk;
    consider_best(stats, st);
    vector<i32> gain, lossmap;
    int round = 0;
    while (clk.elapsed() < seconds && st.uncovered_count > 0) {
        ++round;
        int M = (int)st.code.size();
        // sole-coverer losses via Yates on {w: cnt==1}
        vector<u8> sole(g.qn, 0);
        for (int w = 0; w < g.qn; ++w) sole[w] = (st.cnt[w] == 1);
        yates_gain(g, sole, lossmap);  // lossmap[x] = # sole-covered in B_R(x)
        vector<int> order(M);
        std::iota(order.begin(), order.end(), 0);
        std::sort(order.begin(), order.end(), [&](int a, int b) {
            return lossmap[st.code[a]] < lossmap[st.code[b]];
        });

        int k = 2 + rng(4);  // destroy 2..5 words
        if (k >= M) k = std::max(1, M / 4);
        vector<int> destroy;
        DestroyKind kind = static_cast<DestroyKind>(round % 3);
        if (kind == DestroyKind::WeakestRandom) {
            int weak_take = std::max(1, k / 2);
            for (int i = 0; i < weak_take && i < M; ++i) destroy.push_back(order[i]);
            while ((int)destroy.size() < k) {
                int i = rng(M);
                if (std::find(destroy.begin(), destroy.end(), i) == destroy.end())
                    destroy.push_back(i);
            }
        } else if (kind == DestroyKind::Ball) {
            int center = st.uncovered_count ? st.ulist[rng(st.ulist.size())] : rng(g.qn);
            vector<std::pair<int, int>> near;
            for (int i = 0; i < M; ++i)
                near.push_back({g.hamming(st.code[i], center), i});
            std::sort(near.begin(), near.end());
            for (int i = 0; i < k && i < M; ++i) destroy.push_back(near[i].second);
        } else {
            // Orbit destroy: delete a cluster of mutually close codewords.
            int seed = order[0];
            vector<std::pair<int, int>> near;
            for (int i = 0; i < M; ++i)
                near.push_back({g.hamming(st.code[i], st.code[seed]), i});
            std::sort(near.begin(), near.end());
            for (int i = 0; i < k && i < M; ++i) destroy.push_back(near[i].second);
        }
        (void)orbits_of_code;

        vector<int> kept;
        vector<char> killed(M, 0);
        for (int i : destroy) killed[i] = 1;
        for (int i = 0; i < M; ++i)
            if (!killed[i]) kept.push_back(st.code[i]);

        // Rebuild greedily with Yates until original size.
        CoverState rebuilt;
        rebuilt.init(g, kept);
        while ((int)rebuilt.code.size() < M && rebuilt.uncovered_count > 0) {
            yates_gain(g, rebuilt.uncovered, gain);
            int bestx = -1, bestg = -1;
            for (int x = 0; x < g.qn; ++x) {
                if (code_contains(rebuilt.code, x)) continue;
                if (gain[x] > bestg) {
                    bestg = gain[x];
                    bestx = x;
                }
            }
            if (bestx < 0 || bestg <= 0) break;
            rebuilt.code.push_back(bestx);
            rebuilt.add_ball(bestx, +1);
        }
        // If still short, fill randomly / by gain.
        while ((int)rebuilt.code.size() < M) {
            yates_gain(g, rebuilt.uncovered, gain);
            int bestx = rng(g.qn);
            int bestg = -1;
            for (int x = 0; x < g.qn; ++x) {
                if (code_contains(rebuilt.code, x)) continue;
                if (gain[x] > bestg) {
                    bestg = gain[x];
                    bestx = x;
                }
            }
            rebuilt.code.push_back(bestx);
            rebuilt.add_ball(bestx, +1);
        }

        if (rebuilt.uncovered_count <= st.uncovered_count) {
            st = std::move(rebuilt);
            consider_best(stats, st);
        } else {
            // Metropolis acceptance of worse rebuilds.
            int delta = rebuilt.uncovered_count - st.uncovered_count;
            if (rng.uniform() < std::exp(-delta / 8.0)) {
                st = std::move(rebuilt);
            }
        }

        // Short focused polish.
        focused_search(st, rng, std::min(0.15, seconds - clk.elapsed()), stats);
        consider_best(stats, st);
    }
}

static vector<int> unique_code(vector<int> code) {
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return code;
}

static int weakest_index(CoverState& st) {
    vector<i32> lossmap;
    vector<u8> sole(st.gp->qn, 0);
    for (int w = 0; w < st.gp->qn; ++w) sole[w] = (st.cnt[w] == 1);
    yates_gain(*st.gp, sole, lossmap);
    int weak = 0, best = 1e9;
    for (int i = 0; i < (int)st.code.size(); ++i) {
        int L = lossmap[st.code[i]];
        if (L < best) {
            best = L;
            weak = i;
        }
    }
    return weak;
}

static void anneal_search(CoverState& st, Rng& rng, double seconds, SearchStats& stats) {
    const Geom& g = *st.gp;
    Clock clk;
    consider_best(stats, st);
    int best_u = st.uncovered_count;
    vector<int> best_code = st.code;
    double T = 2.5;
    long long it = 0;
    while (clk.elapsed() < seconds && st.uncovered_count > 0) {
        ++it;
        stats.iterations++;
        int i = rng((int)st.code.size());
        int c = st.code[i];
        int p = rng(g.n);
        int v = rng(Q - 1);
        if (v >= g.dig(c, p)) ++v;
        int c_new = g.setd(c, p, v);
        if (code_contains(st.code, c_new, i)) continue;
        int before = st.uncovered_count;
        st.add_ball(c, -1);
        st.code[i] = c_new;
        st.add_ball(c_new, +1);
        int delta = st.uncovered_count - before;
        bool accept = delta <= 0 || rng.uniform() < std::exp(-delta / std::max(T, 0.05));
        if (!accept) {
            st.add_ball(c_new, -1);
            st.code[i] = c;
            st.add_ball(c, +1);
        } else if (st.uncovered_count < best_u) {
            best_u = st.uncovered_count;
            best_code = st.code;
            consider_best(stats, st);
        }
        if ((it & 2047) == 0) {
            T *= 0.97;
            if (T < 0.08) T = 0.6;  // reheat
            if (st.uncovered_count > best_u + 30) {
                st.rebuild(best_code);
            }
        }
        // Occasional relocation onto an uncovered word.
        if (st.uncovered_count > 0 && (it & 4095) == 0) {
            int u = st.ulist[rng(st.ulist.size())];
            int weak = rng((int)st.code.size());
            if (!code_contains(st.code, u, weak)) {
                st.add_ball(st.code[weak], -1);
                st.code[weak] = u;
                st.add_ball(u, +1);
            }
        }
    }
    if (best_u < st.uncovered_count) st.rebuild(best_code);
    consider_best(stats, st);
}

static void step_down_search(const Geom& g, vector<int> code, int target_M, Rng& rng,
                             double seconds, SearchStats& stats, const std::string& out_path) {
    Clock clk;
    code = unique_code(code);
    CoverState st;
    st.init(g, code);
    consider_best(stats, st);
    std::cerr << "start M=" << st.code.size() << " uncovered=" << st.uncovered_count
              << "\n";

    while (clk.elapsed() < seconds) {
        double remain = seconds - clk.elapsed();
        if (st.uncovered_count > 0) {
            repair_walk(st, rng, 200);
            if (st.uncovered_count > 0 && st.uncovered_count <= 40)
                hole_repair(st, rng, 8);
        }
        focused_search(st, rng, std::min(remain, std::max(0.4, remain * 0.20)), stats);
        remain = seconds - clk.elapsed();
        if (remain <= 0) break;
        anneal_search(st, rng, std::min(remain, std::max(0.3, remain * 0.20)), stats);
        remain = seconds - clk.elapsed();
        if (remain <= 0) break;
        yates_lns(st, rng, std::min(remain, std::max(0.4, remain * 0.30)), stats);
        consider_best(stats, st);
        std::cerr << "progress M=" << st.code.size() << " unc=" << st.uncovered_count
                  << " bestM=" << stats.best_M << " best_unc=" << stats.best_uncovered
                  << " t=" << clk.elapsed() << "\n";

        // Restore the best state of this size and kick when search wanders.
        if (stats.best_uncovered > 0 && st.uncovered_count > stats.best_uncovered + 4 &&
            (int)stats.best_code.size() == (int)st.code.size()) {
            st.rebuild(stats.best_code);
        }
        if (st.uncovered_count > 0 && rng.uniform() < 0.35) {
            int kicks = 1 + rng(4);
            for (int k = 0; k < kicks && st.uncovered_count > 0; ++k) {
                int i = rng((int)st.code.size());
                int dest = (rng.uniform() < 0.7) ? st.ulist[rng(st.ulist.size())] : rng(g.qn);
                if (!code_contains(st.code, dest, i)) {
                    st.add_ball(st.code[i], -1);
                    st.code[i] = dest;
                    st.add_ball(dest, +1);
                }
            }
        }

        if (st.uncovered_count == 0) {
            std::cerr << "COVER M=" << st.code.size() << " t=" << clk.elapsed() << "s\n";
            if (!out_path.empty()) save_code(g, st.code, out_path);
            stats.best_code = st.code;
            stats.best_M = (int)st.code.size();
            stats.best_uncovered = 0;
            if ((int)st.code.size() <= target_M) break;
            int w = weakest_index(st);
            st.add_ball(st.code[w], -1);
            st.code.erase(st.code.begin() + w);
            std::cerr << "step down to M=" << st.code.size()
                      << " uncovered=" << st.uncovered_count << "\n";
            repair_walk(st, rng, 400);
        } else if ((int)st.code.size() > target_M && clk.elapsed() > seconds * 0.15) {
            // If stuck above target with a cover nearby, keep searching.
        }

        // Occasional restart from greedy of current size.
        if (st.uncovered_count > 0 && rng.uniform() < 0.08) {
            auto fresh = greedy_yates(g, (int)st.code.size(), rng, 6);
            CoverState alt;
            alt.init(g, fresh);
            if (alt.uncovered_count < st.uncovered_count) st = std::move(alt);
        }

        // If stuck after a deletion, try deleting a different word from the last cover.
        if (st.uncovered_count > 0 && stats.best_uncovered == 0 &&
            (int)stats.best_code.size() == (int)st.code.size() + 1 && rng.uniform() < 0.25) {
            CoverState alt;
            alt.init(g, stats.best_code);
            int drop = rng((int)alt.code.size());
            alt.add_ball(alt.code[drop], -1);
            alt.code.erase(alt.code.begin() + drop);
            repair_walk(alt, rng, 300);
            anneal_search(alt, rng, std::min(1.5, seconds - clk.elapsed()), stats);
            if (alt.uncovered_count < st.uncovered_count) st = std::move(alt);
        }
    }
    consider_best(stats, st);
    stats.seconds = clk.elapsed();
}

// -------------------- octacode and related seeds --------------------

static vector<int> build_octacode(const Geom& g) {
    // Generator [I_4 | A] from Maharaj.
    int A[4][4] = {{1, 3, 1, 2}, {1, 2, 3, 1}, {1, 1, 2, 3}, {2, 3, 3, 3}};
    int rows[4][8] = {};
    for (int i = 0; i < 4; ++i) {
        rows[i][i] = 1;
        for (int j = 0; j < 4; ++j) rows[i][4 + j] = A[i][j];
    }
    vector<int> code;
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b)
            for (int c = 0; c < 4; ++c)
                for (int d = 0; d < 4; ++d) {
                    int msg[4] = {a, b, c, d};
                    int acc[8] = {};
                    for (int r = 0; r < 4; ++r)
                        for (int k = 0; k < 8; ++k)
                            acc[k] = (acc[k] + msg[r] * rows[r][k]) % 4;
                    int w = 0;
                    for (int k = 0; k < 8; ++k) w += acc[k] * g.pow4[k];
                    code.push_back(w);
                }
    return unique_code(code);
}

static int hamming_weight(const Geom& g, int w) {
    int t = 0;
    for (int i = 0; i < g.n; ++i) t += g.dig(w, i) != 0;
    return t;
}

static vector<int> octacode_weight_class(const Geom& g, const vector<int>& octa,
                                         const vector<int>& weights) {
    vector<int> out;
    for (int c : octa) {
        int wt = hamming_weight(g, c);
        if (std::find(weights.begin(), weights.end(), wt) != weights.end()) out.push_back(c);
    }
    return out;
}

static vector<int> puncture_code(const Geom& g, const vector<int>& code, int coord) {
    // Drop one coordinate; used only when caller re-inits a Geom of length n-1.
    vector<int> out;
    int n2 = g.n - 1;
    int pow_[9];
    pow_[0] = 1;
    for (int i = 0; i < n2; ++i) pow_[i + 1] = pow_[i] * 4;
    for (int c : code) {
        int w = 0, j = 0;
        for (int i = 0; i < g.n; ++i) {
            if (i == coord) continue;
            w += g.dig(c, i) * pow_[j++];
        }
        out.push_back(w);
    }
    return unique_code(out);
}

static vector<int> lift_repeat_last(const Geom& g7, const Geom& g8, const vector<int>& code7) {
    // Direct sum with Z_4: each word becomes 4 words. Size *4.
    vector<int> out;
    for (int c : code7) {
        for (int a = 0; a < 4; ++a) {
            int w = 0;
            for (int i = 0; i < 7; ++i) w += g7.dig(c, i) * g8.pow4[i];
            w += a * g8.pow4[7];
            out.push_back(w);
        }
    }
    return out;
}

static vector<int> piecewise_constant_seed(const Geom& g, Rng& rng, int M) {
    // Words constant on coordinate blocks, plus random completion to size M.
    vector<int> seed;
    // constant words
    for (int a = 0; a < 4; ++a) {
        int w = 0;
        for (int i = 0; i < g.n; ++i) w += a * g.pow4[i];
        seed.push_back(w);
    }
    // two-block constants
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b) {
            int w = 0;
            for (int i = 0; i < g.n; ++i) w += (i < g.n / 2 ? a : b) * g.pow4[i];
            seed.push_back(w);
        }
    seed = unique_code(seed);
    return greedy_yates(g, M, rng, 4, &seed);
}

// -------------------- PSL_2(7) and orbits --------------------

struct GroupElem {
    int cperm[8];
    int sperm[4];
};

static int mod7(int x) {
    x %= 7;
    if (x < 0) x += 7;
    return x;
}

static vector<std::array<int, 8>> psl27_perms() {
    // Points of PG(1,7): 0..6 and 7 = infinity.
    vector<std::array<int, 8>> perms;
    std::unordered_set<u64> seen;
    auto pack = [&](const std::array<int, 8>& p) {
        u64 k = 0;
        for (int i = 0; i < 8; ++i) k = k * 8 + p[i];
        return k;
    };
    for (int a = 0; a < 7; ++a)
        for (int b = 0; b < 7; ++b)
            for (int c = 0; c < 7; ++c)
                for (int d = 0; d < 7; ++d) {
                    if (mod7(a * d - b * c) != 1) continue;
                    std::array<int, 8> p{};
                    for (int x = 0; x < 7; ++x) {
                        int num = mod7(a * x + b);
                        int den = mod7(c * x + d);
                        if (den == 0) p[x] = 7;
                        else {
                            // inv den
                            int inv = 1;
                            for (int t = 1; t < 7; ++t)
                                if (mod7(den * t) == 1) inv = t;
                            p[x] = mod7(num * inv);
                        }
                    }
                    if (c == 0) p[7] = 7;
                    else {
                        int inv = 1;
                        for (int t = 1; t < 7; ++t)
                            if (mod7(c * t) == 1) inv = t;
                        p[7] = mod7(a * inv);
                    }
                    u64 k = pack(p);
                    if (seen.insert(k).second) perms.push_back(p);
                }
    return perms;
}

static vector<std::array<int, 4>> all_s4() {
    vector<std::array<int, 4>> out;
    std::array<int, 4> p{0, 1, 2, 3};
    do {
        out.push_back(p);
    } while (std::next_permutation(p.begin(), p.end()));
    return out;
}

static int apply_elem(const Geom& g, const GroupElem& e, int w) {
    int out = 0;
    for (int i = 0; i < g.n; ++i) {
        int src = e.cperm[i];
        int v = e.sperm[g.dig(w, src)];
        out += v * g.pow4[i];
    }
    return out;
}

static GroupElem compose(const GroupElem& a, const GroupElem& b) {
    // apply b first, then a: (a∘b)(w)
    GroupElem c{};
    for (int i = 0; i < 8; ++i) c.cperm[i] = b.cperm[a.cperm[i]];
    for (int v = 0; v < 4; ++v) c.sperm[v] = a.sperm[b.sperm[v]];
    return c;
}

static u64 elem_key(const GroupElem& e) {
    u64 k = 0;
    for (int i = 0; i < 8; ++i) k = k * 8 + e.cperm[i];
    for (int v = 0; v < 4; ++v) k = k * 4 + e.sperm[v];
    return k;
}

static vector<GroupElem> close_group(const vector<GroupElem>& gens) {
    vector<GroupElem> G;
    std::unordered_set<u64> seen;
    GroupElem id{};
    for (int i = 0; i < 8; ++i) id.cperm[i] = i;
    for (int v = 0; v < 4; ++v) id.sperm[v] = v;
    G.push_back(id);
    seen.insert(elem_key(id));
    for (size_t i = 0; i < G.size(); ++i) {
        for (const auto& gen : gens) {
            GroupElem h = compose(gen, G[i]);
            u64 k = elem_key(h);
            if (seen.insert(k).second) G.push_back(h);
            if (G.size() > 20000) return G;
        }
    }
    return G;
}

static GroupElem make_elem(const std::array<int, 8>& cp, const std::array<int, 4>& sp) {
    GroupElem e{};
    for (int i = 0; i < 8; ++i) e.cperm[i] = cp[i];
    for (int v = 0; v < 4; ++v) e.sperm[v] = sp[v];
    return e;
}

static vector<GroupElem> subgroup_of_order(const vector<GroupElem>& G, int order, Rng& rng) {
    if ((int)G.size() % order != 0 && order != (int)G.size()) return {};
    // Try cyclic subgroups and closures of 2 generators.
    for (int attempt = 0; attempt < 400; ++attempt) {
        vector<GroupElem> gens;
        gens.push_back(G[rng((int)G.size())]);
        if (attempt % 2) gens.push_back(G[rng((int)G.size())]);
        auto H = close_group(gens);
        if ((int)H.size() == order) return H;
    }
    // deterministic scan of cyclic groups
    for (const auto& g : G) {
        auto H = close_group({g});
        if ((int)H.size() == order) return H;
    }
    return {};
}

static vector<vector<int>> enumerate_orbits(const Geom& g, const vector<GroupElem>& G) {
    vector<char> vis(g.qn, 0);
    vector<vector<int>> orbits;
    for (int w = 0; w < g.qn; ++w) {
        if (vis[w]) continue;
        vector<int> orb;
        for (const auto& e : G) {
            int x = apply_elem(g, e, w);
            if (!vis[x]) {
                vis[x] = 1;
                orb.push_back(x);
            }
        }
        orbits.push_back(std::move(orb));
    }
    return orbits;
}

static vector<u64> orbit_cover_bits(const Geom& g, const vector<int>& orb) {
    int nwords = (g.qn + 63) / 64;
    vector<u64> bits(nwords, 0);
    vector<u8> cov(g.qn, 0);
    for (int c : orb) {
        g.for_ball(c, g.R, [&](int w) { cov[w] = 1; });
    }
    for (int w = 0; w < g.qn; ++w)
        if (cov[w]) bits[w >> 6] |= 1ULL << (w & 63);
    return bits;
}

static int popcount_uncovered(const vector<u64>& covered, int qn) {
    int unc = 0;
    for (int w = 0; w < qn; ++w)
        if (((covered[w >> 6] >> (w & 63)) & 1ULL) == 0) ++unc;
    return unc;
}

static vector<int> flatten_orbits(const vector<vector<int>>& orbits, const vector<int>& pick) {
    vector<int> code;
    for (int i : pick)
        for (int w : orbits[i]) code.push_back(w);
    return unique_code(code);
}

static void orbit_lane(const Geom& g, Rng& rng, double seconds, SearchStats& stats,
                       const std::string& out_path, bool small_only, bool patch,
                       int target_M) {
    Clock clk;
    auto psl = psl27_perms();
    std::cerr << "PSL_2(7) permutations: " << psl.size() << "\n";
    auto S4 = all_s4();
    std::array<int, 4> idsp{0, 1, 2, 3};
    std::array<int, 8> idcp{0, 1, 2, 3, 4, 5, 6, 7};

    vector<GroupElem> full;
    for (auto& cp : psl) full.push_back(make_elem(cp, idsp));

    vector<int> orders = {8, 12, 14, 16, 21, 24, 32, 48};
    // Build a menu of groups: coordinate subgroup, optionally times a symbol subgroup.
    vector<vector<GroupElem>> groups;
    groups.push_back(full);

    auto add_product = [&](const vector<GroupElem>& Hcoord, int sym_order) {
        vector<GroupElem> gens = Hcoord;
        // add a symbol generator of suitable order: cycle (0123) order 4, transposition, 3-cycle
        std::array<int, 4> sp = idsp;
        if (sym_order == 2) sp = {1, 0, 2, 3};
        else if (sym_order == 3) sp = {1, 2, 0, 3};
        else if (sym_order == 4) sp = {1, 2, 3, 0};
        else if (sym_order == 6) {
            // S3 on {0,1,2}
            GroupElem e1 = make_elem(idcp, std::array<int, 4>{1, 0, 2, 3});
            GroupElem e2 = make_elem(idcp, std::array<int, 4>{1, 2, 0, 3});
            gens.push_back(e1);
            gens.push_back(e2);
            groups.push_back(close_group(gens));
            return;
        } else if (sym_order == 24) {
            gens.push_back(make_elem(idcp, std::array<int, 4>{1, 0, 2, 3}));
            gens.push_back(make_elem(idcp, std::array<int, 4>{1, 2, 3, 0}));
            groups.push_back(close_group(gens));
            return;
        } else
            return;
        gens.push_back(make_elem(idcp, sp));
        groups.push_back(close_group(gens));
    };

    for (int ord : orders) {
        vector<GroupElem> H;
        if (ord <= (int)full.size() && (int)full.size() % ord == 0)
            H = subgroup_of_order(full, ord, rng);
        if (!H.empty()) {
            groups.push_back(H);
            add_product(H, 2);
            if (ord * 4 <= 192) add_product(H, 4);
        } else {
            // obtain order by product with symbols
            for (int base : {8, 12, 14, 21, 24}) {
                if (ord % base) continue;
                auto B = subgroup_of_order(full, base, rng);
                if (B.empty()) continue;
                add_product(B, ord / base);
            }
        }
    }

    // Also translation-by-constant symbol maps (F_4 additive action), order 4.
    {
        vector<GroupElem> gens;
        GroupElem t{};
        for (int i = 0; i < 8; ++i) t.cperm[i] = i;
        t.sperm[0] = 1;
        t.sperm[1] = 2;
        t.sperm[2] = 3;
        t.sperm[3] = 0;
        gens.push_back(t);
        groups.push_back(close_group(gens));
        auto H8 = subgroup_of_order(full, 8, rng);
        if (!H8.empty()) {
            H8.push_back(t);
            groups.push_back(close_group(H8));
        }
    }

    int best_cover_M = 1e9;
    vector<int> best_cover;

    for (size_t gi = 0; gi < groups.size() && clk.elapsed() < seconds; ++gi) {
        auto& G = groups[gi];
        if (G.size() < 2) continue;
        auto orbits = enumerate_orbits(g, G);
        if (small_only) {
            bool ok = true;
            for (auto& o : orbits)
                if ((int)o.size() > 16) {
                    ok = false;
                    break;
                }
            if (!ok && (int)G.size() > 16) continue;
        }
        std::cerr << "group " << gi << " |G|=" << G.size() << " orbits=" << orbits.size()
                  << " t=" << clk.elapsed() << "\n";

        vector<vector<u64>> covbits(orbits.size());
        vector<int> osz(orbits.size());
        for (size_t i = 0; i < orbits.size(); ++i) {
            covbits[i] = orbit_cover_bits(g, orbits[i]);
            osz[i] = (int)orbits[i].size();
        }

        // Greedy orbit set cover, several randomised restarts.
        int nbits = (g.qn + 63) / 64;
        for (int restart = 0; restart < 8 && clk.elapsed() < seconds; ++restart) {
            vector<u64> covered(nbits, 0);
            vector<char> used(orbits.size(), 0);
            vector<int> pick;
            int M = 0;
            int unc = g.qn;
            while (unc > 0 && M <= 160) {
                int best_i = -1;
                double best_score = -1;
                int sample = std::min((int)orbits.size(), 400);
                for (int s = 0; s < sample; ++s) {
                    int i = rng((int)orbits.size());
                    if (used[i]) continue;
                    int newly = 0;
                    for (int b = 0; b < nbits; ++b) {
                        u64 add = covbits[i][b] & ~covered[b];
                        newly += __builtin_popcountll(add);
                    }
                    if (newly <= 0) continue;
                    double score = (double)newly / (double)osz[i];
                    if (restart) score *= 0.85 + 0.3 * rng.uniform();
                    if (score > best_score) {
                        best_score = score;
                        best_i = i;
                    }
                }
                if (best_i < 0) {
                    // fallback scan
                    for (int i = 0; i < (int)orbits.size(); ++i) {
                        if (used[i]) continue;
                        int newly = 0;
                        for (int b = 0; b < nbits; ++b)
                            newly += __builtin_popcountll(covbits[i][b] & ~covered[b]);
                        double score = (double)newly / (double)osz[i];
                        if (newly > 0 && score > best_score) {
                            best_score = score;
                            best_i = i;
                        }
                    }
                }
                if (best_i < 0) break;
                used[best_i] = 1;
                pick.push_back(best_i);
                M += osz[best_i];
                for (int b = 0; b < nbits; ++b) covered[b] |= covbits[best_i][b];
                unc = popcount_uncovered(covered, g.qn);
            }
            auto code = flatten_orbits(orbits, pick);
            int u = uncovered_of(g, code);
            std::cerr << "  restart " << restart << " M=" << code.size() << " uncovered=" << u
                      << "\n";
            if (u == 0 && (int)code.size() < best_cover_M) {
                best_cover_M = (int)code.size();
                best_cover = code;
                stats.best_uncovered = 0;
                stats.best_M = best_cover_M;
                stats.best_code = best_cover;
                if (!out_path.empty() && best_cover_M <= target_M + 1)
                    save_code(g, best_cover, out_path);
            } else if (u < stats.best_uncovered) {
                stats.best_uncovered = u;
                stats.best_M = (int)code.size();
                stats.best_code = code;
            }

            // SA on orbit selection near the greedy solution.
            if (clk.elapsed() < seconds) {
                vector<char> sel = used;
                vector<int> cur_pick = pick;
                int curM = M;
                int curU = u;
                for (int it = 0; it < 200 && clk.elapsed() < seconds; ++it) {
                    int i = rng((int)orbits.size());
                    sel[i] ^= 1;
                    int newM = curM + (sel[i] ? osz[i] : -osz[i]);
                    if (newM <= 0 || newM > 140) {
                        sel[i] ^= 1;
                        continue;
                    }
                    vector<u64> cov(nbits, 0);
                    for (int j = 0; j < (int)orbits.size(); ++j)
                        if (sel[j])
                            for (int b = 0; b < nbits; ++b) cov[b] |= covbits[j][b];
                    int newU = popcount_uncovered(cov, g.qn);
                    int dU = newU - curU;
                    int dM = newM - curM;
                    bool accept = false;
                    if (newU == 0 && (curU > 0 || newM < curM)) accept = true;
                    else if (dU < 0) accept = true;
                    else if (rng.uniform() < std::exp(-(dU + 3 * std::max(0, dM)) / 6.0))
                        accept = true;
                    if (accept) {
                        curU = newU;
                        curM = newM;
                    } else
                        sel[i] ^= 1;
                }
                vector<int> pk;
                for (int j = 0; j < (int)orbits.size(); ++j)
                    if (sel[j]) pk.push_back(j);
                auto scode = flatten_orbits(orbits, pk);
                int su = uncovered_of(g, scode);
                if (su == 0 && (int)scode.size() < best_cover_M) {
                    best_cover_M = (int)scode.size();
                    best_cover = scode;
                    stats.best_uncovered = 0;
                    stats.best_M = best_cover_M;
                    stats.best_code = best_cover;
                }
            }
        }

        // Destroy/repair whole orbits with Yates LNS, then free polish.
        if (!best_cover.empty() && clk.elapsed() < seconds) {
            CoverState st;
            st.init(g, best_cover);
            yates_lns(st, rng, std::min(2.0, seconds - clk.elapsed()), stats);
            focused_search(st, rng, std::min(2.0, seconds - clk.elapsed()), stats);
            if (st.uncovered_count == 0 && (int)st.code.size() <= best_cover_M) {
                best_cover = st.code;
                best_cover_M = (int)st.code.size();
            }
        }

        if (patch && clk.elapsed() < seconds) {
            // Small-orbit hybrid: take a partial orbit union of size <= 80, then
            // greedy Yates patches up to target 96, then free-word polish.
            vector<int> partial;
            int M = 0;
            vector<int> idx(orbits.size());
            std::iota(idx.begin(), idx.end(), 0);
            rng.shuffle(idx);
            for (int i : idx) {
                if ((int)orbits[i].size() > 16) continue;
                if (M + (int)orbits[i].size() > 80) continue;
                for (int w : orbits[i]) partial.push_back(w);
                M += (int)orbits[i].size();
            }
            partial = unique_code(partial);
            auto filled = greedy_yates(g, target_M + 1, rng, 5, &partial);
            CoverState st;
            st.init(g, filled);
            focused_search(st, rng, std::min(3.0, seconds - clk.elapsed()), stats);
            yates_lns(st, rng, std::min(3.0, seconds - clk.elapsed()), stats);
            if (st.uncovered_count == 0 && (int)st.code.size() < best_cover_M) {
                best_cover_M = (int)st.code.size();
                best_cover = st.code;
            }
        }
    }

    if (!best_cover.empty()) {
        // Free-word polish / step-down toward 95.
        double remain = seconds - clk.elapsed();
        if (remain > 0.5) {
            step_down_search(g, best_cover, target_M, rng, remain, stats, out_path);
        }
        if (stats.best_uncovered == 0 && !out_path.empty())
            save_code(g, stats.best_code, out_path);
    } else {
        // Fall back to unrestricted search if no orbit cover was found.
        auto seed = greedy_yates(g, 110, rng, 5);
        step_down_search(g, seed, target_M, rng, seconds - clk.elapsed(), stats, out_path);
    }
    stats.seconds = clk.elapsed();
}

static void lane_octacode(const Geom& g, Rng& rng, double seconds, SearchStats& stats,
                          const std::string& out_path, int target_M) {
    Clock clk;
    auto octa = build_octacode(g);
    std::cerr << "octacode M=" << octa.size() << " uncoveredR3=" << uncovered_of(g, octa)
              << "\n";
    stats.best_code = octa;
    stats.best_M = (int)octa.size();
    stats.best_uncovered = uncovered_of(g, octa);

    vector<vector<int>> seeds;
    seeds.push_back(octacode_weight_class(g, octa, {0, 4, 8}));
    seeds.push_back(octacode_weight_class(g, octa, {5}));
    seeds.push_back(octacode_weight_class(g, octa, {7}));
    seeds.push_back(octacode_weight_class(g, octa, {4, 5}));
    seeds.push_back(octacode_weight_class(g, octa, {0, 5, 7}));
    // random 96-subsets
    for (int t = 0; t < 6; ++t) {
        auto tmp = octa;
        rng.shuffle(tmp);
        tmp.resize(std::min((int)tmp.size(), target_M + 1));
        seeds.push_back(tmp);
    }
    // greedy completion from weight-class cores down toward 96
    for (auto& s : seeds) {
        if (clk.elapsed() >= seconds) break;
        vector<int> start = s;
        int M0 = std::max(target_M + 1, std::min(target_M + 32, (int)start.size() + 16));
        if ((int)start.size() > target_M + 32) {
            rng.shuffle(start);
            start.resize(target_M + 1);
        }
        auto filled = greedy_yates(g, std::max(M0, target_M + 1), rng, 5, &start);
        CoverState st;
        st.init(g, filled);
        std::cerr << "octa seed M=" << st.code.size() << " unc=" << st.uncovered_count
                  << "\n";
        double slice = std::max(0.5, (seconds - clk.elapsed()) / 8.0);
        focused_search(st, rng, slice * 0.5, stats);
        yates_lns(st, rng, slice * 0.5, stats);
        if (st.uncovered_count == 0) {
            step_down_search(g, st.code, target_M, rng, std::max(0.5, seconds - clk.elapsed()),
                             stats, out_path);
        }
    }

    // Punctured octacode -> n=7 seed, search, lift by direct sum if small.
    if (clk.elapsed() < seconds) {
        Geom g7;
        g7.init(7, 3);
        auto punc = puncture_code(g, octa, 7);
        std::cerr << "punctured octacode n=7 M=" << punc.size()
                  << " unc=" << uncovered_of(g7, punc) << "\n";
        SearchStats st7;
        auto seed7 = greedy_yates(g7, 32, rng, 5);
        int n7_target = std::max(1, target_M / 4);
        step_down_search(g7, seed7, n7_target, rng, std::min(8.0, seconds - clk.elapsed()), st7, "");
        if (st7.best_uncovered == 0) {
            std::cerr << "n=7 cover M=" << st7.best_M << "\n";
            auto lifted = lift_repeat_last(g7, g, st7.best_code);
            std::cerr << "lifted n=8 M=" << lifted.size()
                      << " unc=" << uncovered_of(g, lifted) << "\n";
            if (uncovered_of(g, lifted) == 0) {
                step_down_search(g, lifted, target_M, rng, std::max(0.5, seconds - clk.elapsed()),
                                 stats, out_path);
            }
        }
    }

    // Piecewise-constant seeds.
    while (clk.elapsed() < seconds) {
        auto seed = piecewise_constant_seed(g, rng, target_M + 8);
        step_down_search(g, seed, target_M, rng, std::min(6.0, seconds - clk.elapsed()), stats,
                         out_path);
        if (stats.best_uncovered == 0 && stats.best_M <= target_M) break;
    }
    stats.seconds = clk.elapsed();
}

static vector<int> greedy_until_cover(const Geom& g, Rng& rng, int topk, int cap = 400) {
    auto code = greedy_yates(g, cap, rng, topk);
    // greedy_yates stops when the space is covered or the cap is reached.
    return code;
}

static void lane_direct(const Geom& g, Rng& rng, double seconds, SearchStats& stats,
                        const std::string& out_path, int target_M) {
    Clock clk;
    auto seed = greedy_until_cover(g, rng, 4);
    std::cerr << "direct greedy cover M=" << seed.size()
              << " unc=" << uncovered_of(g, seed) << "\n";
    if (uncovered_of(g, seed) != 0) {
        CoverState st;
        st.init(g, seed);
        focused_search(st, rng, std::min(5.0, seconds * 0.2), stats);
        seed = st.code;
    }
    step_down_search(g, seed, target_M, rng, std::max(0.2, seconds - clk.elapsed()), stats,
                     out_path);

    // Extra multi-starts at the target sizes if time remains.
    while (clk.elapsed() < seconds) {
        int M = target_M + 1 + rng(8);
        auto s = greedy_yates(g, M, rng, 8);
        CoverState st;
        st.init(g, s);
        double slice = std::min(8.0, seconds - clk.elapsed());
        if (slice < 0.3) break;
        focused_search(st, rng, slice * 0.4, stats);
        anneal_search(st, rng, slice * 0.3, stats);
        yates_lns(st, rng, slice * 0.3, stats);
        std::cerr << "direct restart M=" << M << " unc=" << st.uncovered_count
                  << " best_unc=" << stats.best_uncovered << " t=" << clk.elapsed()
                  << "\n";
        if (st.uncovered_count == 0 && (int)st.code.size() <= target_M + 1) {
            step_down_search(g, st.code, target_M, rng, std::max(0.2, seconds - clk.elapsed()),
                             stats, out_path);
        }
    }
    stats.seconds = clk.elapsed();
}

static bool self_test(const Geom& g) {
    std::cerr << "self-test n=" << g.n << " R=" << g.R << " qn=" << g.qn << "\n";
    // Yates vs brute force on a random uncovered set.
    Rng rng(1);
    vector<u8> unc(g.qn, 0);
    for (int i = 0; i < 200; ++i) unc[rng(g.qn)] = 1;
    vector<i32> gain;
    yates_gain(g, unc, gain);
    for (int trial = 0; trial < 50; ++trial) {
        int x = rng(g.qn);
        int brute = 0;
        for (int w = 0; w < g.qn; ++w)
            if (unc[w] && g.hamming(w, x) <= g.R) ++brute;
        if (brute != gain[x]) {
            std::cerr << "Yates mismatch at " << x << " brute=" << brute
                      << " yates=" << gain[x] << "\n";
            return false;
        }
    }
    // Ball volume
    int vol = 0;
    g.for_ball(0, g.R, [&](int) { ++vol; });
    if (vol != g.ball_volume(g.R)) {
        std::cerr << "ball volume mismatch " << vol << " vs " << g.ball_volume(g.R) << "\n";
        return false;
    }
    // Octacode size if n=8
    if (g.n == 8) {
        Geom g2 = g;
        g2.R = 2;
        auto octa = build_octacode(g2);
        if ((int)octa.size() != 256) {
            std::cerr << "octacode size " << octa.size() << "\n";
            return false;
        }
        int u = uncovered_of(g2, octa);
        if (u != 0) {
            std::cerr << "octacode does not cover R=2, unc=" << u << "\n";
            return false;
        }
        auto psl = psl27_perms();
        if ((int)psl.size() != 168) {
            std::cerr << "PSL size " << psl.size() << "\n";
            return false;
        }
    }
    // Lemma 3 vs explicit move evaluation
    {
        auto seed = greedy_yates(g, 20, rng, 1);
        CoverState st;
        st.init(g, seed);
        int c = st.code[0];
        vector<int> loss_p;
        int T = 0;
        lemma3_losses(st, c, loss_p, T);
        int p = 0;
        int v = (g.dig(c, p) + 1) % 4;
        int c_new = g.setd(c, p, v);
        // explicit uncovered delta
        CoverState st2 = st;
        int before = st2.uncovered_count;
        st2.add_ball(c, -1);
        st2.code[0] = c_new;
        st2.add_ball(c_new, +1);
        int explicit_delta = st2.uncovered_count - before;
        int gain = gain_of_move(st, c_new);
        int lemma_delta = loss_p[p] - gain;
        if (explicit_delta != lemma_delta) {
            std::cerr << "Lemma 3 mismatch explicit=" << explicit_delta
                      << " lemma=" << lemma_delta << "\n";
            return false;
        }
    }
    std::cerr << "self-test OK\n";
    return true;
}

static void usage() {
    std::cerr
        << "usage: cover_engine [--n N] [--R R] [--lane 1|2|3|4] [--M M] [--seconds S]\n"
        << "                    [--seed X] [--out path] [--self-test] [--in code.txt]\n";
}

int main(int argc, char** argv) {
    int n = 8, R = 3, lane = 3, M = 96, seed = 1;
    double seconds = 30;
    std::string out_path, in_path;
    bool do_self = false;
    bool do_exhaust = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&](const char* name) {
            if (i + 1 >= argc) {
                std::cerr << "missing value for " << name << "\n";
                std::exit(2);
            }
            return std::string(argv[++i]);
        };
        if (a == "--n") n = std::stoi(need("--n"));
        else if (a == "--R") R = std::stoi(need("--R"));
        else if (a == "--lane") lane = std::stoi(need("--lane"));
        else if (a == "--M") M = std::stoi(need("--M"));
        else if (a == "--seconds") seconds = std::stod(need("--seconds"));
        else if (a == "--seed") seed = std::stoi(need("--seed"));
        else if (a == "--out") out_path = need("--out");
        else if (a == "--in") in_path = need("--in");
        else if (a == "--self-test") do_self = true;
        else if (a == "--exhaust") do_exhaust = true;
        else if (a == "--help") {
            usage();
            return 0;
        } else {
            std::cerr << "unknown arg " << a << "\n";
            usage();
            return 2;
        }
    }
    if (n < 1 || n > 8) {
        std::cerr << "n must be in 1..8\n";
        return 2;
    }
    Geom g;
    g.init(n, R);
    if (do_self) return self_test(g) ? 0 : 1;

    Rng rng(seed);
    SearchStats stats;
    stats.best_M = 1e9;
    Clock clk;

    if (do_exhaust && !in_path.empty()) {
        auto code = load_code(g, in_path);
        CoverState st;
        st.init(g, code);
        std::cerr << "exhaust start M=" << st.code.size() << " unc=" << st.uncovered_count
                  << "\n";
        for (int s = 0; s < 20 && st.uncovered_count > 0; ++s) {
            int before = st.uncovered_count;
            exhaustive_relocate_sweep(st);
            std::cerr << "sweep " << s << " unc=" << st.uncovered_count << "\n";
            if (st.uncovered_count >= before) break;
        }
        // Pair relocate: remove two words and greedily replace both.
        if (st.uncovered_count > 0) {
            vector<i32> gain;
            int M = (int)st.code.size();
            bool found = false;
            for (int i = 0; i < M && !found; ++i) {
                for (int j = i + 1; j < M && !found; ++j) {
                    int a = st.code[i], b = st.code[j];
                    int before = st.uncovered_count;
                    st.add_ball(a, -1);
                    st.add_ball(b, -1);
                    yates_gain(g, st.uncovered, gain);
                    int x1 = 0, g1 = -1;
                    for (int x = 0; x < g.qn; ++x)
                        if (gain[x] > g1) {
                            g1 = gain[x];
                            x1 = x;
                        }
                    st.code[i] = x1;
                    st.add_ball(x1, +1);
                    yates_gain(g, st.uncovered, gain);
                    int x2 = 0, g2 = -1;
                    for (int x = 0; x < g.qn; ++x)
                        if (x != x1 && gain[x] > g2) {
                            g2 = gain[x];
                            x2 = x;
                        }
                    st.code[j] = x2;
                    st.add_ball(x2, +1);
                    if (st.uncovered_count < before) {
                        std::cerr << "pair " << i << "," << j << " unc " << before << "->"
                                  << st.uncovered_count << "\n";
                        found = st.uncovered_count == 0;
                        // keep improvement and restart pair scan
                        i = -1;
                        break;
                    }
                    st.add_ball(x2, -1);
                    st.add_ball(x1, -1);
                    st.code[i] = a;
                    st.code[j] = b;
                    st.add_ball(a, +1);
                    st.add_ball(b, +1);
                }
            }
        }
        stats.best_code = st.code;
        stats.best_M = (int)st.code.size();
        stats.best_uncovered = st.uncovered_count;
        if (!out_path.empty()) save_code(g, st.code, out_path);
        std::cout << "RESULT lane=exhaust seed=" << seed << " M=" << stats.best_M
                  << " uncovered=" << stats.best_uncovered << " seconds=0 iterations=0\n";
        return 0;
    } else if (!in_path.empty()) {
        auto code = load_code(g, in_path);
        step_down_search(g, code, M, rng, seconds, stats, out_path);
    } else if (lane == 1) {
        orbit_lane(g, rng, seconds, stats, out_path, false, false, M);
    } else if (lane == 2) {
        lane_octacode(g, rng, seconds, stats, out_path, M);
    } else if (lane == 3) {
        lane_direct(g, rng, seconds, stats, out_path, M);
    } else if (lane == 4) {
        orbit_lane(g, rng, seconds, stats, out_path, true, true, M);
    } else {
        std::cerr << "lane must be 1..4\n";
        return 2;
    }

    stats.seconds = clk.elapsed();
    std::cout << "RESULT lane=" << lane << " seed=" << seed << " M=" << stats.best_M
              << " uncovered=" << stats.best_uncovered << " seconds=" << stats.seconds
              << " iterations=" << stats.iterations << "\n";
    if (!stats.best_code.empty() && !out_path.empty())
        save_code(g, unique_code(stats.best_code), out_path);
    return 0;
}
