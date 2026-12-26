// Bit-packed search for binary covering codes of length 14 and radius 2.
// Target: M <= 247, beating the 2006 upper bound 248.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_set>
#include <vector>

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;

static constexpr int NCOORD = 14;
static constexpr int SPACE = 1 << NCOORD;
static constexpr int RADIUS = 2;
static constexpr int BALL = 1 + NCOORD + (NCOORD * (NCOORD - 1)) / 2;  // 106

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    u64 next() {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        return s * 0x2545F4914F6CDD1DULL;
    }
    u32 below(u32 n) { return n ? (u32)(next() % n) : 0; }
    double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

static int BALLS[SPACE][BALL];
static u16 WT[SPACE];

static void precompute() {
    for (int x = 0; x < SPACE; ++x) WT[x] = (u16)__builtin_popcount((unsigned)x);
    for (int c = 0; c < SPACE; ++c) {
        int t = 0;
        BALLS[c][t++] = c;
        for (int i = 0; i < NCOORD; ++i) BALLS[c][t++] = c ^ (1 << i);
        for (int i = 0; i < NCOORD; ++i)
            for (int j = i + 1; j < NCOORD; ++j) BALLS[c][t++] = c ^ (1 << i) ^ (1 << j);
    }
}

static bool parse_word(const std::string& s, int& out) {
    if (s.size() == (size_t)NCOORD && s.find_first_not_of("01") == std::string::npos) {
        int v = 0;
        for (char ch : s) v = (v << 1) | (ch - '0');
        out = v;
        return true;
    }
    try {
        size_t idx = 0;
        int v = std::stoi(s, &idx, 0);
        if (idx != s.size() || v < 0 || v >= SPACE) return false;
        out = v;
        return true;
    } catch (...) {
        return false;
    }
}

static std::vector<int> load_code(const std::string& path) {
    std::ifstream in(path);
    if (!in) {
        std::cerr << "cannot open " << path << "\n";
        std::exit(2);
    }
    std::vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
        if (line.empty()) continue;
        int w;
        if (!parse_word(line, w)) {
            std::cerr << "bad word " << line << "\n";
            std::exit(2);
        }
        code.push_back(w);
    }
    return code;
}

static void save_code(const std::string& path, const std::vector<int>& code) {
    std::ofstream out(path);
    std::vector<int> s = code;
    std::sort(s.begin(), s.end());
    s.erase(std::unique(s.begin(), s.end()), s.end());
    for (int c : s) {
        for (int i = NCOORD - 1; i >= 0; --i) out << ((c >> i) & 1);
        out << "\n";
    }
}

struct Cover {
    std::vector<int> code;
    std::vector<u8> incode;
    std::vector<u8> cnt;
    std::vector<int> holes;
    std::vector<int> hole_pos;
    int nholes = 0;

    Cover() : incode(SPACE, 0), cnt(SPACE, 0), hole_pos(SPACE, -1) {
        holes.reserve(SPACE);
        for (int x = 0; x < SPACE; ++x) add_hole(x);
    }

    void add_hole(int x) {
        if (hole_pos[x] != -1) return;
        hole_pos[x] = (int)holes.size();
        holes.push_back(x);
        nholes++;
    }
    void remove_hole(int x) {
        int p = hole_pos[x];
        if (p < 0) return;
        int last = holes.back();
        holes[p] = last;
        hole_pos[last] = p;
        holes.pop_back();
        hole_pos[x] = -1;
        nholes--;
    }

    void add_word(int c) {
        if (incode[c]) return;
        incode[c] = 1;
        code.push_back(c);
        for (int t = 0; t < BALL; ++t) {
            int w = BALLS[c][t];
            if (cnt[w] == 0) remove_hole(w);
            cnt[w]++;
        }
    }

    void remove_word_at(int idx) {
        int c = code[idx];
        incode[c] = 0;
        code[idx] = code.back();
        code.pop_back();
        for (int t = 0; t < BALL; ++t) {
            int w = BALLS[c][t];
            cnt[w]--;
            if (cnt[w] == 0) add_hole(w);
        }
    }

    int find_index(int c) const {
        for (int i = 0; i < (int)code.size(); ++i)
            if (code[i] == c) return i;
        return -1;
    }

    int holes_after_replace(int idx, int neu) const {
        int old = code[idx];
        if (old == neu) return nholes;
        int delta = 0;
        for (int t = 0; t < BALL; ++t) {
            int w = BALLS[old][t];
            if (cnt[w] == 1 && WT[w ^ neu] > RADIUS) delta++;
        }
        for (int t = 0; t < BALL; ++t) {
            int w = BALLS[neu][t];
            if (cnt[w] == 0 && WT[w ^ old] > RADIUS) delta--;
        }
        return nholes + delta;
    }

    void replace_at(int idx, int neu) {
        int old = code[idx];
        if (old == neu || incode[neu]) return;
        incode[old] = 0;
        incode[neu] = 1;
        code[idx] = neu;
        for (int t = 0; t < BALL; ++t) {
            int w = BALLS[old][t];
            cnt[w]--;
            if (cnt[w] == 0) add_hole(w);
        }
        for (int t = 0; t < BALL; ++t) {
            int w = BALLS[neu][t];
            if (cnt[w] == 0) remove_hole(w);
            cnt[w]++;
        }
    }

    int unique_of(int c) const {
        int u = 0;
        for (int t = 0; t < BALL; ++t)
            if (cnt[BALLS[c][t]] == 1) u++;
        return u;
    }

    int cover_gain(int c) const {
        int g = 0;
        for (int t = 0; t < BALL; ++t)
            if (cnt[BALLS[c][t]] == 0) g++;
        return g;
    }
};

static Cover cover_from_code(const std::vector<int>& code) {
    Cover cov;
    for (int c : code) cov.add_word(c);
    return cov;
}

static int eval_holes(const std::vector<int>& code) { return cover_from_code(code).nholes; }

static std::vector<int> greedy_code(int m, Rng& rng, bool randomized) {
    Cover cov;
    while ((int)cov.code.size() < m && cov.nholes > 0) {
        int best = -1, bestc = 0;
        if (!randomized) {
            for (int c = 0; c < SPACE; ++c) {
                if (cov.incode[c]) continue;
                int g = cov.cover_gain(c);
                if (g > best) {
                    best = g;
                    bestc = c;
                }
            }
        } else {
            std::unordered_set<int> cand;
            for (int s = 0; s < 200; ++s) {
                int c = (int)rng.below(SPACE);
                if (!cov.incode[c]) cand.insert(c);
            }
            int take = std::min(cov.nholes, 48);
            for (int i = 0; i < take; ++i) {
                int h = cov.holes[rng.below((u32)cov.nholes)];
                for (int t = 0; t < BALL; ++t) {
                    int c = BALLS[h][t];
                    if (!cov.incode[c]) cand.insert(c);
                }
            }
            for (int c : cand) {
                int g = cov.cover_gain(c);
                if (g > best || (g == best && rng.below(2) == 0)) {
                    best = g;
                    bestc = c;
                }
            }
        }
        cov.add_word(bestc);
    }
    while ((int)cov.code.size() < m) {
        int c = (int)rng.below(SPACE);
        if (!cov.incode[c]) cov.add_word(c);
    }
    return cov.code;
}

static std::vector<int> hamming74() {
    std::vector<int> H;
    for (int x = 0; x < 128; ++x) {
        int s = 0;
        for (int i = 0; i < 7; ++i)
            if ((x >> i) & 1) s ^= (i + 1);
        if (s == 0) H.push_back(x);
    }
    return H;
}

static std::vector<int> direct_sum_hamming() {
    auto H = hamming74();
    std::vector<int> C;
    for (int a : H)
        for (int b : H) C.push_back(a | (b << 7));
    return C;
}

static std::vector<int> twisted_hamming(int twist) {
    // Piecewise 7+7: second block is Hamming word XOR twist depending on first block.
    auto H = hamming74();
    std::vector<int> C;
    for (int a : H)
        for (int b : H) {
            int bb = b ^ ((a * twist) & 127);
            C.push_back(a | (bb << 7));
        }
    return C;
}

static std::vector<int> seed_248() {
    static const int S[] = {4, 74, 188, 231, 322, 377, 401, 428, 553, 599, 655, 738, 783, 820, 986, 993,
                            1055, 1138, 1194, 1236, 1313, 1468, 1487, 1562, 1601, 1719, 1785, 1879, 1900,
                            1922, 2097, 2114, 2220, 2271, 2330, 2343, 2505, 2546, 2575, 2684, 2706, 2791,
                            2897, 2922, 2948, 3007, 3183, 3201, 3258, 3338, 3346, 3420, 3556, 3575, 3620,
                            3665, 3788, 3903, 3905, 3993, 4015, 4082};
    int cols[14];
    for (int i = 0; i < 12; ++i) cols[i] = 1 << i;
    cols[12] = 6;
    cols[13] = 7;
    std::vector<char> inS(1 << 12, 0);
    for (int s : S) inS[s] = 1;
    std::vector<int> B;
    for (int x = 0; x < SPACE; ++x) {
        int syn = 0;
        for (int i = 0; i < 14; ++i)
            if ((x >> i) & 1) syn ^= cols[i];
        if (inS[syn]) B.push_back(x);
    }
    return B;
}

static std::vector<int> shortened_hamming() {
    std::vector<int> C;
    for (int x = 0; x < (1 << 15); ++x) {
        if ((x >> 14) & 1) continue;
        int s = 0;
        for (int i = 0; i < 15; ++i)
            if ((x >> i) & 1) s ^= (i + 1);
        if (s == 0) C.push_back(x & (SPACE - 1));
    }
    return C;
}

static std::vector<int> shrink_seed(std::vector<int> seed, int m, Rng& rng) {
    Cover cov = cover_from_code(seed);
    while ((int)cov.code.size() > m) {
        int best_i = 0, best_u = 1e9;
        for (int i = 0; i < (int)cov.code.size(); ++i) {
            int u = cov.unique_of(cov.code[i]);
            if (u < best_u || (u == best_u && rng.below(3) == 0)) {
                best_u = u;
                best_i = i;
            }
        }
        cov.remove_word_at(best_i);
    }
    while ((int)cov.code.size() < m) {
        int c = (int)rng.below(SPACE);
        if (!cov.incode[c]) cov.add_word(c);
    }
    return cov.code;
}

static void greedy_refill(Cover& cov, int m, Rng& rng) {
    while ((int)cov.code.size() < m) {
        int best = -1, bestc = -1;
        if (cov.nholes > 0) {
            std::unordered_set<int> cand;
            int take = std::min(cov.nholes, 64);
            for (int i = 0; i < take; ++i) {
                int h = cov.holes[rng.below((u32)cov.nholes)];
                for (int t = 0; t < BALL; ++t) {
                    int c = BALLS[h][t];
                    if (!cov.incode[c]) cand.insert(c);
                }
            }
            for (int c : cand) {
                int g = cov.cover_gain(c);
                if (g > best) {
                    best = g;
                    bestc = c;
                }
            }
        }
        if (bestc < 0) {
            int c = (int)rng.below(SPACE);
            if (!cov.incode[c]) cov.add_word(c);
        } else {
            cov.add_word(bestc);
        }
    }
}

struct SearchBest {
    std::vector<int> code;
    int holes = SPACE;
};

static void consider(SearchBest& best, const Cover& cov, const std::string& save, const char* tag,
                     double t) {
    if (cov.nholes < best.holes) {
        best.holes = cov.nholes;
        best.code = cov.code;
        if (!save.empty()) save_code(save, best.code);
        std::cerr << tag << " holes=" << best.holes << " t=" << t << " size=" << cov.code.size() << "\n";
    }
}

static SearchBest local_search(std::vector<int> init, int m, double seconds, Rng& rng,
                               const std::string& save_path) {
    Cover cov = cover_from_code(init);
    while ((int)cov.code.size() > m) cov.remove_word_at((int)rng.below((u32)cov.code.size()));
    greedy_refill(cov, m, rng);

    SearchBest best;
    best.code = cov.code;
    best.holes = cov.nholes;
    consider(best, cov, save_path, "init", 0);

    auto t0 = std::chrono::steady_clock::now();
    auto deadline = t0 + std::chrono::duration<double>(seconds);
    auto now_sec = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    };

    double T = 1.8;
    long long it = 0;
    int stall = 0;
    std::vector<int> hole_weight(SPACE, 1);

    while (std::chrono::steady_clock::now() < deadline && best.holes > 0) {
        it++;
        int idx = (int)rng.below((u32)cov.code.size());
        if (rng.below(5) == 0) {
            int bu = 1e9, bi = idx;
            for (int k = 0; k < 10; ++k) {
                int j = (int)rng.below((u32)cov.code.size());
                int u = cov.unique_of(cov.code[j]);
                if (u < bu) {
                    bu = u;
                    bi = j;
                }
            }
            idx = bi;
        }

        int neu;
        int r = (int)rng.below(100);
        if (cov.nholes > 0 && r < 78) {
            int h = cov.holes[rng.below((u32)cov.nholes)];
            if (rng.below(3) == 0) {
                int bw = hole_weight[h];
                for (int k = 0; k < 8; ++k) {
                    int hh = cov.holes[rng.below((u32)cov.nholes)];
                    if (hole_weight[hh] >= bw) {
                        bw = hole_weight[hh];
                        h = hh;
                    }
                }
            }
            neu = BALLS[h][rng.below(BALL)];
        } else if (r < 92) {
            int old = cov.code[idx];
            neu = old;
            int d = 1 + (int)rng.below(3);
            for (int k = 0; k < d; ++k) neu ^= 1 << rng.below(NCOORD);
        } else {
            neu = (int)rng.below(SPACE);
        }
        if (cov.incode[neu]) continue;

        int new_holes = cov.holes_after_replace(idx, neu);
        int delta = new_holes - cov.nholes;
        bool accept = delta <= 0 || rng.uniform() < std::exp(-delta / std::max(T, 1e-6));
        if (accept) {
            cov.replace_at(idx, neu);
            stall = 0;
            consider(best, cov, save_path, "sa", now_sec());
        } else {
            stall++;
        }

        if ((it & 2047) == 0) {
            T *= 0.9993;
            if (T < 0.04) T = 0.04;
        }

        // Destroy-repair every so often, or on stall.
        if (stall > 12000 || (it % 20000 == 0 && cov.nholes > 0)) {
            int k = 3 + (int)rng.below(10);  // 3..12
            if (k > (int)cov.code.size()) k = (int)cov.code.size();
            std::vector<int> removed;
            for (int z = 0; z < k; ++z) {
                int j;
                if (cov.nholes > 0 && rng.below(2) == 0) {
                    // remove a low-unique word
                    int bu = 1e9, bi = 0;
                    for (int t = 0; t < 12; ++t) {
                        int jj = (int)rng.below((u32)cov.code.size());
                        int u = cov.unique_of(cov.code[jj]);
                        if (u < bu) {
                            bu = u;
                            bi = jj;
                        }
                    }
                    j = bi;
                } else {
                    j = (int)rng.below((u32)cov.code.size());
                }
                removed.push_back(cov.code[j]);
                cov.remove_word_at(j);
            }
            greedy_refill(cov, m, rng);
            stall = 0;
            T = 1.2;
            consider(best, cov, save_path, "lns", now_sec());
            if (cov.nholes > best.holes + 40) {
                // revert to best
                cov = cover_from_code(best.code);
            }
            if (cov.nholes > 0)
                for (int h : cov.holes) hole_weight[h]++;
        }
    }
    if (cov.nholes < best.holes) {
        best.holes = cov.nholes;
        best.code = cov.code;
    }
    std::cerr << "done iters=" << it << " best=" << best.holes << "\n";
    return best;
}

// -------------------- matrix method with incremental counts --------------------
static void matrix_balls(int k, const std::vector<int>& cols, std::vector<std::vector<int>>& balls) {
    int S = 1 << k;
    std::vector<int> deltas;
    deltas.push_back(0);
    for (int i = 0; i < 14; ++i) deltas.push_back(cols[i]);
    for (int i = 0; i < 14; ++i)
        for (int j = i + 1; j < 14; ++j) deltas.push_back(cols[i] ^ cols[j]);
    std::sort(deltas.begin(), deltas.end());
    deltas.erase(std::unique(deltas.begin(), deltas.end()), deltas.end());
    balls.assign(S, {});
    for (int s = 0; s < S; ++s) {
        balls[s].resize(deltas.size());
        for (size_t t = 0; t < deltas.size(); ++t) balls[s][t] = s ^ deltas[t];
    }
}

static int matrix_recount(const std::vector<std::vector<int>>& balls, const std::vector<int>& Sset,
                          std::vector<int>& cnt) {
    std::fill(cnt.begin(), cnt.end(), 0);
    for (int s : Sset)
        for (int y : balls[s]) cnt[y]++;
    int holes = 0;
    for (int v : cnt)
        if (!v) holes++;
    return holes;
}

static void matrix_add(const std::vector<int>& ball, std::vector<int>& cnt, int& holes, int sgn) {
    if (sgn > 0) {
        for (int y : ball) {
            if (cnt[y] == 0) holes--;
            cnt[y]++;
        }
    } else {
        for (int y : ball) {
            cnt[y]--;
            if (cnt[y] == 0) holes++;
        }
    }
}

// Clean matrix SA
static std::vector<int> matrix_sa(int k, int m, double seconds, Rng& rng, const std::string& save_path,
                                 bool known_k12) {
    int S = 1 << k;
    std::vector<int> cols(14, 0);
    for (int i = 0; i < k && i < 14; ++i) cols[i] = 1 << i;
    if (known_k12 && k == 12) {
        cols[12] = 6;
        cols[13] = 7;
    } else {
        for (int i = k; i < 14; ++i) cols[i] = (S <= 1) ? 0 : 1 + (int)rng.below((u32)(S - 1));
    }
    std::vector<std::vector<int>> balls;
    matrix_balls(k, cols, balls);
    std::vector<int> Sset, inS(S, 0), cnt(S, 0);
    {
        std::vector<char> covered(S, 0);
        int uncovered = S;
        while ((int)Sset.size() < m && uncovered > 0) {
            int bestg = -1, bs = 0;
            for (int s = 0; s < S; ++s) {
                if (inS[s]) continue;
                int g = 0;
                for (int y : balls[s])
                    if (!covered[y]) g++;
                if (g > bestg) {
                    bestg = g;
                    bs = s;
                }
            }
            inS[bs] = 1;
            Sset.push_back(bs);
            for (int y : balls[bs]) {
                if (!covered[y]) {
                    covered[y] = 1;
                    uncovered--;
                }
            }
        }
        while ((int)Sset.size() < m) {
            int s = (int)rng.below((u32)S);
            if (!inS[s]) {
                inS[s] = 1;
                Sset.push_back(s);
            }
        }
    }
    int holes = matrix_recount(balls, Sset, cnt);
    int best_holes = holes;
    auto best_cols = cols, best_S = Sset;
    std::cerr << "matrix start k=" << k << " |S|=" << m << " holes=" << holes << " M=" << (m << (14 - k))
              << "\n";

    auto t0 = std::chrono::steady_clock::now();
    auto deadline = t0 + std::chrono::duration<double>(seconds);
    double T = 1.5;
    long long it = 0;
    int stall = 0;
    int restarts = 0;

    while (std::chrono::steady_clock::now() < deadline && best_holes > 0) {
        it++;
        if (k < 14 && rng.below(100) < 7) {
            int ei = k + (int)rng.below((u32)(14 - k));
            int oldc = cols[ei];
            int neu = (int)rng.below((u32)S);
            if (neu == oldc) continue;
            int prev = holes;
            cols[ei] = neu;
            matrix_balls(k, cols, balls);
            holes = matrix_recount(balls, Sset, cnt);
            int delta = holes - prev;
            if (!(delta <= 0 || rng.uniform() < std::exp(-std::max(delta, 0) / T))) {
                cols[ei] = oldc;
                matrix_balls(k, cols, balls);
                holes = matrix_recount(balls, Sset, cnt);
                stall++;
            } else
                stall = 0;
        } else {
            int idx = (int)rng.below((u32)m);
            int old = Sset[idx];
            int neu;
            if (holes > 0 && rng.below(100) < 82) {
                int h = (int)rng.below((u32)S);
                for (int t = 0; t < S; ++t) {
                    int y = (h + t) & (S - 1);
                    if (!cnt[y]) {
                        h = y;
                        break;
                    }
                }
                neu = balls[h][rng.below((u32)balls[h].size())];
            } else
                neu = (int)rng.below((u32)S);
            if (inS[neu]) continue;
            int prev = holes;
            matrix_add(balls[old], cnt, holes, -1);
            matrix_add(balls[neu], cnt, holes, +1);
            int delta = holes - prev;
            if (delta <= 0 || rng.uniform() < std::exp(-std::max(delta, 0) / T)) {
                inS[old] = 0;
                inS[neu] = 1;
                Sset[idx] = neu;
                stall = 0;
            } else {
                matrix_add(balls[neu], cnt, holes, -1);
                matrix_add(balls[old], cnt, holes, +1);
                stall++;
            }
        }
        if (holes < best_holes) {
            best_holes = holes;
            best_cols = cols;
            best_S = Sset;
            std::cerr << "matrix k=" << k << " |S|=" << m << " holes=" << best_holes
                      << " M=" << (m << (14 - k)) << " it=" << it << "\n";
        }
        if ((it & 2047) == 0) {
            T *= 0.9992;
            if (T < 0.05) T = 0.05;
        }
        if (stall > 20000) {
            restarts++;
            stall = 0;
            T = 1.4;
            if (!known_k12) {
                for (int i = k; i < 14; ++i) cols[i] = (S <= 1) ? 0 : (int)rng.below((u32)S);
                matrix_balls(k, cols, balls);
            }
            // rebuild greedily rather than purely at random
            std::fill(inS.begin(), inS.end(), 0);
            Sset.clear();
            std::vector<char> covered(S, 0);
            int uncovered = S;
            while ((int)Sset.size() < m && uncovered > 0) {
                int bestg = -1, bs = 0;
                for (int s = 0; s < S; ++s) {
                    if (inS[s]) continue;
                    int g = 0;
                    for (int y : balls[s])
                        if (!covered[y]) g++;
                    if (g > bestg || (g == bestg && rng.below(4) == 0)) {
                        bestg = g;
                        bs = s;
                    }
                }
                inS[bs] = 1;
                Sset.push_back(bs);
                for (int y : balls[bs]) {
                    if (!covered[y]) {
                        covered[y] = 1;
                        uncovered--;
                    }
                }
            }
            while ((int)Sset.size() < m) {
                int s = (int)rng.below((u32)S);
                if (!inS[s]) {
                    inS[s] = 1;
                    Sset.push_back(s);
                }
            }
            holes = matrix_recount(balls, Sset, cnt);
        }
    }

    std::vector<int> code;
    std::cerr << "matrix best holes=" << best_holes << " restarts=" << restarts << "\n";
    if (best_holes == 0) {
        std::vector<char> inBest(S, 0);
        for (int s : best_S) inBest[s] = 1;
        for (int x = 0; x < SPACE; ++x) {
            int syn = 0;
            for (int i = 0; i < 14; ++i)
                if ((x >> i) & 1) syn ^= best_cols[i];
            if (inBest[syn]) code.push_back(x);
        }
        if (!save_path.empty()) save_code(save_path, code);
        std::cerr << "matrix FOUND M=" << code.size() << " cols";
        for (int c : best_cols) std::cerr << " " << c;
        std::cerr << "\n";
    }
    return code;
}

static void usage() {
    std::cerr << "usage: search eval|seeds|greedy|sa|matrix ...\n";
}

int main(int argc, char** argv) {
    precompute();
    if (argc < 2) {
        usage();
        return 2;
    }
    std::string mode = argv[1];
    if (mode == "eval") {
        auto code = load_code(argv[2]);
        int h = eval_holes(code);
        std::cout << "size " << code.size() << " holes " << h << "\n";
        return h ? 1 : 0;
    }
    if (mode == "seeds") {
        auto c248 = seed_248();
        auto ds = direct_sum_hamming();
        auto sh = shortened_hamming();
        std::cout << "c248 size " << c248.size() << " holes " << eval_holes(c248) << "\n";
        std::cout << "ds256 size " << ds.size() << " holes " << eval_holes(ds) << "\n";
        std::cout << "short size " << sh.size() << " holes " << eval_holes(sh) << "\n";
        save_code("data/seed_248.txt", c248);
        save_code("data/seed_ds256.txt", ds);
        save_code("data/seed_short1024.txt", sh);
        for (int tw : {1, 3, 7, 15}) {
            auto twc = twisted_hamming(tw);
            std::cout << "twist" << tw << " size " << twc.size() << " holes " << eval_holes(twc) << "\n";
        }
        return 0;
    }
    if (mode == "greedy") {
        int m = argc >= 3 ? std::atoi(argv[2]) : 247;
        u64 seed = argc >= 4 ? std::strtoull(argv[3], nullptr, 10) : 1;
        Rng rng(seed);
        auto code = greedy_code(m, rng, false);
        std::cout << "greedy size " << code.size() << " holes " << eval_holes(code) << "\n";
        save_code("data/greedy.txt", code);
        return 0;
    }
    if (mode == "sa") {
        int m = 247;
        double seconds = 30;
        u64 seed = 1;
        std::string init = "greedy-det";
        std::string save;
        for (int i = 2; i < argc; ++i) {
            std::string a = argv[i];
            if (a == "--m" && i + 1 < argc) m = std::atoi(argv[++i]);
            else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
            else if (a == "--seed" && i + 1 < argc) seed = std::strtoull(argv[++i], nullptr, 10);
            else if (a == "--init" && i + 1 < argc) init = argv[++i];
            else if (a == "--save" && i + 1 < argc) save = argv[++i];
        }
        Rng rng(seed);
        std::vector<int> start;
        if (init == "random") {
            Cover cov;
            while ((int)cov.code.size() < m) {
                int c = (int)rng.below(SPACE);
                if (!cov.incode[c]) cov.add_word(c);
            }
            start = cov.code;
        } else if (init == "greedy") {
            start = greedy_code(m, rng, true);
        } else if (init == "greedy-det") {
            start = greedy_code(m, rng, false);
        } else if (init == "ds") {
            start = shrink_seed(direct_sum_hamming(), m, rng);
        } else if (init == "c248") {
            start = shrink_seed(seed_248(), m, rng);
        } else if (init == "short") {
            start = shrink_seed(shortened_hamming(), m, rng);
        } else if (init.rfind("twist", 0) == 0) {
            int tw = std::atoi(init.c_str() + 5);
            start = shrink_seed(twisted_hamming(tw), m, rng);
        } else if (init.rfind("file:", 0) == 0) {
            start = load_code(init.substr(5));
        } else {
            std::cerr << "unknown init\n";
            return 2;
        }
        std::cerr << "init size " << start.size() << " holes " << eval_holes(start) << "\n";
        auto res = local_search(start, m, seconds, rng, save);
        std::cout << "sa best holes " << res.holes << " size " << res.code.size() << "\n";
        if (!save.empty()) save_code(save, res.code);
        return res.holes ? 1 : 0;
    }
    if (mode == "matrix") {
        int k = 11, m = 31;
        double seconds = 30;
        u64 seed = 1;
        bool known = false;
        std::string save;
        for (int i = 2; i < argc; ++i) {
            std::string a = argv[i];
            if (a == "--k" && i + 1 < argc) k = std::atoi(argv[++i]);
            else if (a == "--m" && i + 1 < argc) m = std::atoi(argv[++i]);
            else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
            else if (a == "--seed" && i + 1 < argc) seed = std::strtoull(argv[++i], nullptr, 10);
            else if (a == "--save" && i + 1 < argc) save = argv[++i];
            else if (a == "--known-k12") known = true;
        }
        Rng rng(seed);
        auto code = matrix_sa(k, m, seconds, rng, save, known);
        if (code.empty()) return 1;
        std::cout << "matrix covering size " << code.size() << " holes " << eval_holes(code) << "\n";
        return 0;
    }
    usage();
    return 2;
}
