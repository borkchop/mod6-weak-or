// Incremental covering-code search for K_3(12,5).
// Tracks uint8 coverage counts over {0,1,2}^12 and supports SA, tabu,
// ILS, scalar-orbit moves, matrix-method coset unions, piecewise-constant
// block codes, ADS seeds, and drop-and-repair from the known 54-word code.

#include "k3_common.hpp"

#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_set>

using Clock = std::chrono::steady_clock;

static double now_sec() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

struct Cover {
    std::vector<uint8_t> cov;
    std::vector<uint32_t> code;
    int uncovered = SPACE;

    Cover() : cov(SPACE, 0) {}

    void clear() {
        std::fill(cov.begin(), cov.end(), 0);
        code.clear();
        uncovered = SPACE;
    }

    void add(uint32_t c) {
        code.push_back(c);
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            if (v == 0) --uncovered;
            if (v < 255) ++v;
        }
    }

    void remove_at(int idx) {
        uint32_t c = code[idx];
        code[idx] = code.back();
        code.pop_back();
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            --v;
            if (v == 0) ++uncovered;
        }
    }

    int find(uint32_t c) const {
        for (int i = 0; i < (int)code.size(); ++i) if (code[i] == c) return i;
        return -1;
    }

    bool contains(uint32_t c) const { return find(c) >= 0; }

    int gain_if_added(uint32_t c) const {
        int g = 0;
        for (int k = 0; k < BALL_VOL; ++k) g += cov[ball_point(c, k)] == 0;
        return g;
    }

    int private_of(uint32_t c) const {
        int p = 0;
        for (int k = 0; k < BALL_VOL; ++k) p += cov[ball_point(c, k)] == 1;
        return p;
    }

    void rebuild() {
        std::fill(cov.begin(), cov.end(), 0);
        uncovered = SPACE;
        auto tmp = code;
        code.clear();
        for (auto c : tmp) add(c);
    }

    uint32_t random_hole(std::mt19937_64& rng) const {
        if (uncovered <= 0) return 0;
        std::uniform_int_distribution<int> dist(0, SPACE - 1);
        for (int t = 0; t < 10000; ++t) {
            uint32_t x = (uint32_t)dist(rng);
            if (!cov[x]) return x;
        }
        for (int x = 0; x < SPACE; ++x) if (!cov[x]) return (uint32_t)x;
        return 0;
    }

    uint32_t random_ball_point(uint32_t center, std::mt19937_64& rng) const {
        std::uniform_int_distribution<int> dist(0, BALL_VOL - 1);
        return ball_point(center, dist(rng));
    }
};

static uint32_t rand_word(std::mt19937_64& rng) {
    std::uniform_int_distribution<int> d(0, SPACE - 1);
    return (uint32_t)d(rng);
}

static uint32_t flip_coords(uint32_t w, int nflips, std::mt19937_64& rng) {
    uint8_t d[N];
    for (int i = 0; i < N; ++i) d[i] = DIG[w][i];
    std::uniform_int_distribution<int> pos(0, N - 1);
    std::uniform_int_distribution<int> sym(1, 2);
    for (int t = 0; t < nflips; ++t) {
        int p = pos(rng);
        d[p] = MOD3[d[p] + sym(rng)];
    }
    return pack_digits(d);
}

static std::vector<uint32_t> known54() {
    std::vector<std::string> seeds = {"001122220000", "100221020000"};
    std::vector<std::string> gens = {"200121112100", "111101021010", "021112122001"};
    std::vector<uint32_t> G;
    for (auto& g : gens) G.push_back(parse_word(g));
    std::vector<uint32_t> code;
    for (auto& s : seeds) {
        uint32_t seed = parse_word(s);
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                for (int c = 0; c < 3; ++c) {
                    uint32_t w = seed;
                    w = add_words(w, scale_word(G[0], a));
                    w = add_words(w, scale_word(G[1], b));
                    w = add_words(w, scale_word(G[2], c));
                    code.push_back(w);
                }
    }
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return code;
}

// Extended ternary Golay [12,6,6] generator (standard form).
static std::vector<uint32_t> golay_words() {
    uint8_t G[6][12] = {
        {1,0,0,0,0,0, 0,1,1,1,1,1},
        {0,1,0,0,0,0, 1,0,1,2,2,1},
        {0,0,1,0,0,0, 1,1,0,1,2,2},
        {0,0,0,1,0,0, 1,2,1,0,1,2},
        {0,0,0,0,1,0, 1,2,2,1,0,1},
        {0,0,0,0,0,1, 1,1,2,2,1,0},
    };
    std::vector<uint32_t> words;
    words.reserve(729);
    for (int mask = 0; mask < 729; ++mask) {
        int t = mask;
        uint8_t d[N] = {0};
        for (int r = 0; r < 6; ++r) {
            int c = t % 3; t /= 3;
            if (!c) continue;
            for (int i = 0; i < N; ++i) d[i] = MOD3[d[i] + (G[r][i] * c) % 3];
        }
        words.push_back(pack_digits(d));
    }
    return words;
}

static void greedy_fill(Cover& C, int M, std::mt19937_64& rng, int samples = 4000) {
    while ((int)C.code.size() < M) {
        uint32_t best = 0;
        int bestg = -1;
        if (C.uncovered > 0) {
            uint32_t hole = C.random_hole(rng);
            for (int k = 0; k < BALL_VOL; k += std::max(1, BALL_VOL / samples)) {
                uint32_t cand = ball_point(hole, k);
                if (C.contains(cand)) continue;
                int g = C.gain_if_added(cand);
                if (g > bestg) { bestg = g; best = cand; }
            }
            // also try the hole itself
            if (!C.contains(hole)) {
                int g = C.gain_if_added(hole);
                if (g > bestg) { bestg = g; best = hole; }
            }
        }
        if (bestg < 0) {
            for (int s = 0; s < samples; ++s) {
                uint32_t cand = rand_word(rng);
                if (C.contains(cand)) continue;
                int g = C.gain_if_added(cand);
                if (g > bestg) { bestg = g; best = cand; }
            }
        }
        C.add(best);
    }
}

static void report(const char* tag, int M, int unc, int best, double t0) {
    std::printf("%s M=%d uncovered=%d best=%d t=%.2fs\n", tag, M, unc, best, now_sec() - t0);
    std::fflush(stdout);
}

static bool bank_if_solved(Cover& C, const std::string& out, int& best) {
    if (C.uncovered < best) best = C.uncovered;
    if (C.uncovered == 0) {
        save_code(out, C.code);
        std::printf("FOUND M=%d uncovered=0 wrote %s\n", (int)C.code.size(), out.c_str());
        std::fflush(stdout);
        return true;
    }
    return false;
}

// Unrestricted simulated annealing / tabu hybrid.
static int search_sa(int M, uint64_t seed, double seconds, const std::string& out,
                     const std::vector<uint32_t>& seed_code, bool orbit_mode) {
    std::mt19937_64 rng(seed);
    Cover C;
    if (!seed_code.empty()) {
        for (auto w : seed_code) {
            if ((int)C.code.size() >= M) break;
            if (!C.contains(w)) C.add(w);
            if (orbit_mode) {
                uint32_t nw = neg_word(w);
                if (nw != w && !C.contains(nw) && (int)C.code.size() < M) C.add(nw);
            }
        }
    }
    if (orbit_mode) {
        while ((int)C.code.size() + 1 < M) {
            uint32_t w = rand_word(rng);
            uint32_t nw = neg_word(w);
            if (C.contains(w) || C.contains(nw)) continue;
            C.add(w);
            if (nw != w && (int)C.code.size() < M) C.add(nw);
        }
        if ((int)C.code.size() < M && !C.contains(0)) C.add(0);
        while ((int)C.code.size() < M) {
            uint32_t w = rand_word(rng);
            if (!C.contains(w)) C.add(w);
        }
    } else {
        greedy_fill(C, M, rng);
    }

    int best = C.uncovered;
    auto best_code = C.code;
    double t0 = now_sec();
    double t_end = t0 + seconds;
    long long steps = 0;
    double T = 8.0;
    std::vector<int> tabu_until(SPACE, 0);
    int iter = 0;
    report("sa_start", M, C.uncovered, best, t0);

    while (now_sec() < t_end) {
        ++steps; ++iter;
        if (C.uncovered == 0) break;
        if ((steps & 4095) == 0) {
            T *= 0.999;
            if (T < 0.05) T = 0.05;
            if (C.uncovered > best + 40) {
                C.clear();
                for (auto w : best_code) C.add(w);
                T = 2.0;
            }
        }

        uint32_t hole = C.random_hole(rng);
        int idx = (int)(rng() % C.code.size());
        uint32_t old = C.code[idx];
        uint32_t neu;
        int move = (int)(rng() % 10);
        if (move < 6) {
            neu = C.random_ball_point(hole, rng);
        } else if (move < 8) {
            neu = flip_coords(old, 1 + (int)(rng() % 3), rng);
        } else {
            neu = rand_word(rng);
        }
        if (neu == old || C.contains(neu)) continue;
        if (tabu_until[old] > iter && C.uncovered <= best + 5) continue;

        int before = C.uncovered;
        if (orbit_mode) {
            uint32_t old2 = neg_word(old);
            int idx2 = C.find(old2);
            C.remove_at(idx);
            if (idx2 >= 0 && old2 != old) {
                if (idx2 == (int)C.code.size()) {
                    // old was last and swapped; old2 index unchanged unless idx2==idx
                }
                idx2 = C.find(old2);
                if (idx2 >= 0) C.remove_at(idx2);
            }
            uint32_t neu2 = neg_word(neu);
            if (!C.contains(neu)) C.add(neu);
            if (neu2 != neu && !C.contains(neu2) && (int)C.code.size() < M) C.add(neu2);
            while ((int)C.code.size() < M) {
                uint32_t w = rand_word(rng);
                if (!C.contains(w)) C.add(w);
            }
            while ((int)C.code.size() > M) C.remove_at((int)C.code.size() - 1);
        } else {
            C.remove_at(idx);
            C.add(neu);
        }
        int after = C.uncovered;
        int delta = after - before;
        bool accept = delta <= 0;
        if (!accept) {
            double p = std::exp(-delta / T);
            accept = std::uniform_real_distribution<double>(0, 1)(rng) < p;
        }
        if (!accept) {
            C.clear();
            // restore from previous code list: reconstruct from `old` snapshot
            // We mutated C.code; recover from best-effort rebuild using stored copy.
            // Simpler: keep a snapshot.
        }
        if (accept) {
            tabu_until[neu] = iter + 7;
            if (after < best) {
                best = after;
                best_code = C.code;
                report("sa", M, after, best, t0);
                if (bank_if_solved(C, out, best)) return 0;
            }
        } else {
            // revert by rebuilding from snapshot taken... we didn't snapshot.
            // Rebuild from code before move is hard; instead snapshot always.
        }
    }
    // The accept/reject path above is incomplete without snapshots. Use the
    // snapshot-based loop instead: this function is replaced below.
    (void)best_code;
    return best;
}

// Snapshot-based SA that correctly reverts rejected moves.
static int search_sa_snap(int M, uint64_t seed, double seconds, const std::string& out,
                          std::vector<uint32_t> seed_code, bool orbit_mode) {
    std::mt19937_64 rng(seed);
    Cover C;
    auto complete = [&](Cover& X) {
        if (orbit_mode) {
            auto cur = X.code;
            X.clear();
            for (auto w : cur) {
                if ((int)X.code.size() >= M) break;
                if (!X.contains(w)) X.add(w);
                uint32_t nw = neg_word(w);
                if (nw != w && !X.contains(nw) && (int)X.code.size() < M) X.add(nw);
            }
            if ((int)X.code.size() < M && !X.contains(0) && (M % 2 == 1)) X.add(0);
            while ((int)X.code.size() + 1 < M) {
                uint32_t w = rand_word(rng);
                uint32_t nw = neg_word(w);
                if (X.contains(w) || (nw != w && X.contains(nw))) continue;
                X.add(w);
                if (nw != w && (int)X.code.size() < M) X.add(nw);
            }
            while ((int)X.code.size() < M) {
                uint32_t w = rand_word(rng);
                if (!X.contains(w)) X.add(w);
            }
        } else {
            greedy_fill(X, M, rng);
        }
    };

    if (!seed_code.empty()) {
        for (auto w : seed_code) if (!C.contains(w) && (int)C.code.size() < M) C.add(w);
    }
    complete(C);

    int best = C.uncovered;
    auto best_code = C.code;
    double t0 = now_sec();
    report(orbit_mode ? "orbit_start" : "sa_start", M, C.uncovered, best, t0);
    double T = 6.0;
    long long steps = 0;
    int stall = 0;

    long long accepted = 0;
    double last_log = t0;
    while (now_sec() < t0 + seconds) {
        ++steps;
        if (C.uncovered == 0) break;
        if (now_sec() - last_log > 2.0) {
            std::printf("%s heartbeat steps=%lld acc=%lld unc=%d best=%d T=%.3f t=%.1fs\n",
                        orbit_mode ? "orbit" : "sa", steps, accepted, C.uncovered, best, T, now_sec() - t0);
            std::fflush(stdout);
            last_log = now_sec();
        }
        if ((steps & 2047) == 0) {
            T *= 0.9985;
            if (T < 0.04) T = 1.5;  // reheat
            ++stall;
            if (stall > 8 && C.uncovered > best) {
                C.clear();
                for (auto w : best_code) C.add(w);
                // kick
                int kicks = 1 + (int)(rng() % 3);
                for (int k = 0; k < kicks && !C.code.empty(); ++k) {
                    int idx = (int)(rng() % C.code.size());
                    C.remove_at(idx);
                }
                complete(C);
                T = 3.0;
                stall = 0;
            }
        }

        auto snap = C.code;
        int before = C.uncovered;
        uint32_t hole = C.uncovered ? C.random_hole(rng) : 0;
        int idx = (int)(rng() % C.code.size());
        uint32_t old = C.code[idx];
        uint32_t neu;
        int move = (int)(rng() % 12);
        if (C.uncovered && move < 7) neu = C.random_ball_point(hole, rng);
        else if (move < 10) neu = flip_coords(old, 1 + (int)(rng() % 4), rng);
        else neu = rand_word(rng);
        if (neu == old || C.contains(neu)) continue;

        if (orbit_mode) {
            uint32_t old2 = neg_word(old);
            C.remove_at(idx);
            int idx2 = C.find(old2);
            if (idx2 >= 0 && old2 != old) C.remove_at(idx2);
            if (!C.contains(neu)) C.add(neu);
            uint32_t neu2 = neg_word(neu);
            if (neu2 != neu && !C.contains(neu2) && (int)C.code.size() < M) C.add(neu2);
            while ((int)C.code.size() < (int)snap.size()) {
                uint32_t w = rand_word(rng);
                if (!C.contains(w)) C.add(w);
            }
        } else {
            C.remove_at(idx);
            C.add(neu);
        }

        int after = C.uncovered;
        int delta = after - before;
        bool accept = delta <= 0 ||
            std::uniform_real_distribution<double>(0, 1)(rng) < std::exp(-delta / T);
        if (accept) {
            ++accepted;
            if (after < best) {
                best = after;
                best_code = C.code;
                stall = 0;
                report(orbit_mode ? "orbit" : "sa", M, after, best, t0);
                if (bank_if_solved(C, out, best)) return 0;
            }
        } else {
            C.clear();
            for (auto w : snap) C.add(w);
        }
    }
    save_code(out + ".best", best_code);
    report(orbit_mode ? "orbit_end" : "sa_end", M, C.uncovered, best, t0);
    if (best == 0) {
        save_code(out, best_code);
        return 0;
    }
    return best;
}

// Drop-and-repair: start from 54, delete words, SA back to target M.
static int search_drop(int M, uint64_t seed, double seconds, const std::string& out) {
    std::mt19937_64 rng(seed);
    auto base = known54();
    Cover C0;
    for (auto w : base) C0.add(w);
    std::printf("known54 M=%d uncovered=%d\n", (int)base.size(), C0.uncovered);

    // Rank words by private coverage: drop the least private first, with jitter.
    std::vector<std::pair<int, uint32_t>> rank;
    for (auto w : base) rank.push_back({C0.private_of(w), w});
    std::shuffle(rank.begin(), rank.end(), rng);
    std::stable_sort(rank.begin(), rank.end(),
                     [](auto& a, auto& b) { return a.first < b.first; });

    std::vector<uint32_t> seed_code;
    for (int i = 0; i < (int)rank.size() && (int)seed_code.size() < M; ++i) {
        seed_code.push_back(rank[i].second);
    }
    // If M < 54 we kept M words with smallest private counts after shuffle-stable;
    // actually we want to KEEP high-private words. Reverse.
    seed_code.clear();
    for (int i = (int)rank.size() - 1; i >= 0 && (int)seed_code.size() < M; --i)
        seed_code.push_back(rank[i].second);

    Cover C;
    for (auto w : seed_code) C.add(w);
    std::printf("drop_seed M=%d uncovered=%d\n", M, C.uncovered);
    return search_sa_snap(M, seed ^ 0x9e3779b97f4a7c15ULL, seconds, out, seed_code, false);
}

// Matrix method: union of Ms cosets of a linear [12, 12-r] code.
struct MatrixState {
    int r = 9;
    int n = 12;
    int R = 5;
    int Ms = 2;
    int Qr = 1;
    std::vector<uint8_t> H;  // r * n, column-major: H[c*r + row]
    std::vector<int> leaders;  // Ms syndrome leaders
    std::vector<uint8_t> dist;  // Qr distances from 0 with current H
    std::vector<uint8_t> covered;
    int uncovered = 0;

    int synd_of_colcombo() const { return 0; }

    void set_r(int rr) {
        r = rr;
        Qr = 1;
        for (int i = 0; i < r; ++i) Qr *= 3;
        H.assign(r * n, 0);
        dist.assign(Qr, 255);
        covered.assign(Qr, 0);
    }

    int pack_syn(const uint8_t* s) const {
        int x = 0;
        for (int i = r - 1; i >= 0; --i) x = x * 3 + s[i];
        return x;
    }

    void unpack_syn(int x, uint8_t* s) const {
        for (int i = 0; i < r; ++i) { s[i] = (uint8_t)(x % 3); x /= 3; }
    }

    void add_col(uint8_t* s, int col, int mult) const {
        if (!mult) return;
        for (int i = 0; i < r; ++i) s[i] = MOD3[s[i] + (H[col * r + i] * mult) % 3];
    }

    void recompute_dist() {
        std::fill(dist.begin(), dist.end(), 255);
        dist[0] = 0;
        // BFS by weight using columns.
        std::vector<int> frontier = {0};
        std::vector<int> next;
        for (int w = 0; w < R; ++w) {
            next.clear();
            for (int s : frontier) {
                uint8_t base[16];
                unpack_syn(s, base);
                for (int col = 0; col < n; ++col) {
                    for (int m = 1; m <= 2; ++m) {
                        uint8_t t[16];
                        for (int i = 0; i < r; ++i) t[i] = base[i];
                        add_col(t, col, m);
                        int ns = pack_syn(t);
                        if (dist[ns] == 255) {
                            dist[ns] = (uint8_t)(w + 1);
                            next.push_back(ns);
                        }
                    }
                }
            }
            frontier.swap(next);
            if (frontier.empty()) break;
        }
        // Also mark remaining reachable at distance <= R already done.
        // Words of weight <= R may reuse columns; BFS on syndrome graph with
        // column steps is exact for covering radius of linear codes because
        // each step changes one coordinate (possibly from 0). Starting from 0
        // and taking <= R steps visits every syndrome of a weight-<=R word
        // only if we allow leaving a coordinate and... actually a weight-w
        // word uses w distinct coordinates. BFS that can add a multiple of a
        // column already used would correspond to changing that coordinate
        // again, which can reduce weight. For covering radius we need
        // existence of SOME word of weight <= R with that syndrome, which is
        // equivalent to being able to reach the syndrome in <= R column-steps
        // where each step picks a column and a nonzero multiple, and columns
        // may be reused only if we allow intermediate overweight words.
        // Reusing a column is safe for "exists weight <= R" because the
        // minimum-weight representative is what matters: if a syndrome is
        // reached in k steps with reuse, there is a representation with
        // weight <= k. Yes: each step increases support size by at most 1.
        // Reuse does not increase support. So BFS depth = min weight. Good.
    }

    void recompute_cover() {
        std::fill(covered.begin(), covered.end(), 0);
        uncovered = 0;
        std::vector<uint8_t> ball;
        ball.reserve(Qr);
        for (int s = 0; s < Qr; ++s) if (dist[s] <= R) ball.push_back((uint8_t)0), ball.back() = 0;
        // collect ball syndromes
        std::vector<int> B;
        B.reserve(Qr);
        for (int s = 0; s < Qr; ++s) if (dist[s] <= (uint8_t)R) B.push_back(s);
        for (int L : leaders) {
            uint8_t ld[16];
            unpack_syn(L, ld);
            for (int b : B) {
                uint8_t t[16], bb[16];
                unpack_syn(b, bb);
                for (int i = 0; i < r; ++i) t[i] = MOD3[ld[i] + bb[i]];
                covered[pack_syn(t)] = 1;
            }
        }
        for (int s = 0; s < Qr; ++s) uncovered += !covered[s];
    }

    void randomize(std::mt19937_64& rng) {
        std::uniform_int_distribution<int> d3(0, 2);
        // Put identity in the first r rows/cols if r <= n.
        std::fill(H.begin(), H.end(), 0);
        for (int i = 0; i < r && i < n; ++i) H[i * r + i] = 1;
        for (int col = r; col < n; ++col)
            for (int row = 0; row < r; ++row) H[col * r + row] = (uint8_t)d3(rng);
        leaders.resize(Ms);
        std::uniform_int_distribution<int> ds(0, Qr - 1);
        for (int i = 0; i < Ms; ++i) leaders[i] = ds(rng);
        recompute_dist();
        recompute_cover();
    }
};

static std::vector<uint32_t> expand_cosets(const MatrixState& S) {
    // Linear code L = {x : H x = 0}. Cosets with syndromes = leaders.
    // Enumerate all SPACE words; keep those whose syndrome is a leader.
    // H is r x n, word digits.
    std::vector<uint32_t> code;
    std::unordered_set<int> want(S.leaders.begin(), S.leaders.end());
    for (int x = 0; x < SPACE; ++x) {
        uint8_t syn[16] = {0};
        for (int col = 0; col < N; ++col) {
            int m = DIG[x][col];
            if (!m) continue;
            for (int i = 0; i < S.r; ++i)
                syn[i] = MOD3[syn[i] + (S.H[col * S.r + i] * m) % 3];
        }
        int ps = S.pack_syn(syn);
        if (want.count(ps)) code.push_back((uint32_t)x);
    }
    return code;
}

static int search_matrix(int r, int Ms, uint64_t seed, double seconds, const std::string& out) {
    std::mt19937_64 rng(seed);
    MatrixState S;
    S.set_r(r);
    S.Ms = Ms;
    S.randomize(rng);
    int best = S.uncovered;
    auto bestH = S.H;
    auto bestL = S.leaders;
    double t0 = now_sec();
    int Mwords = Ms;
    for (int i = 0; i < 12 - r; ++i) Mwords *= 3;
    std::printf("matrix_start r=%d Ms=%d Mwords=%d synd_uncov=%d Qr=%d\n",
                r, Ms, Mwords, S.uncovered, S.Qr);
    std::fflush(stdout);
    double T = 4.0;
    long long steps = 0;
    std::uniform_int_distribution<int> d3(0, 2);
    std::uniform_real_distribution<double> U(0, 1);

    while (now_sec() < t0 + seconds) {
        ++steps;
        if (S.uncovered == 0) break;
        if ((steps & 1023) == 0) {
            T *= 0.997;
            if (T < 0.05) T = 2.0;
        }
        auto oldH = S.H;
        auto oldL = S.leaders;
        int before = S.uncovered;
        if ((rng() & 1) && !S.leaders.empty()) {
            int i = (int)(rng() % S.leaders.size());
            S.leaders[i] = (int)(rng() % S.Qr);
        } else {
            int col = (int)(rng() % N);
            int row = (int)(rng() % r);
            S.H[col * r + row] = (uint8_t)d3(rng);
            S.recompute_dist();
        }
        S.recompute_cover();
        int delta = S.uncovered - before;
        bool accept = delta <= 0 || U(rng) < std::exp(-delta / T);
        if (accept) {
            if (S.uncovered < best) {
                best = S.uncovered;
                bestH = S.H;
                bestL = S.leaders;
                std::printf("matrix r=%d Ms=%d synd_uncov=%d best=%d t=%.2fs\n",
                            r, Ms, S.uncovered, best, now_sec() - t0);
                std::fflush(stdout);
                if (best == 0) {
                    S.H = bestH; S.leaders = bestL;
                    S.recompute_dist(); S.recompute_cover();
                    auto code = expand_cosets(S);
                    save_code(out, code);
                    std::printf("FOUND matrix M=%d wrote %s\n", (int)code.size(), out.c_str());
                    return 0;
                }
            }
        } else {
            S.H = oldH;
            S.leaders = oldL;
            S.recompute_dist();
            S.recompute_cover();
        }
    }
    S.H = bestH; S.leaders = bestL;
    S.recompute_dist(); S.recompute_cover();
    auto code = expand_cosets(S);
    save_code(out + ".best", code);
    std::printf("matrix_end r=%d Ms=%d best_synd_uncov=%d M=%d\n",
                r, Ms, best, (int)code.size());
    return best;
}

// Piecewise-constant / block-constant codes.
static int search_piecewise(int M, uint64_t seed, double seconds, const std::string& out,
                            const std::vector<int>& blocks) {
    std::mt19937_64 rng(seed);
    int t = (int)blocks.size();
    int ncode = 1;
    for (int i = 0; i < t; ++i) ncode *= 3;
    // Map block-symbol tuple -> length-12 word
    auto realize = [&](int id) {
        uint8_t d[N];
        int tmp = id;
        int pos = 0;
        for (int b = 0; b < t; ++b) {
            int sym = tmp % 3; tmp /= 3;
            for (int k = 0; k < blocks[b]; ++k) d[pos++] = (uint8_t)sym;
        }
        return pack_digits(d);
    };
    std::vector<uint32_t> universe(ncode);
    for (int i = 0; i < ncode; ++i) universe[i] = realize(i);

    Cover C;
    std::vector<int> chosen;
    std::vector<char> used(ncode, 0);
    while ((int)chosen.size() < M && (int)chosen.size() < ncode) {
        int besti = -1, bestg = -1;
        for (int s = 0; s < ncode; ++s) {
            if (used[s]) continue;
            int g = C.gain_if_added(universe[s]);
            if (g > bestg) { bestg = g; besti = s; }
        }
        if (besti < 0) break;
        used[besti] = 1;
        chosen.push_back(besti);
        C.add(universe[besti]);
    }
    int best = C.uncovered;
    auto best_code = C.code;
    double t0 = now_sec();
    std::printf("piece_start blocks=");
    for (int b : blocks) std::printf("%d", b);
    std::printf(" M=%d universe=%d uncovered=%d\n", M, ncode, C.uncovered);
    double T = 5.0;
    long long steps = 0;
    while (now_sec() < t0 + seconds) {
        ++steps;
        if (C.uncovered == 0) break;
        if ((steps & 1023) == 0) { T *= 0.997; if (T < 0.05) T = 2.5; }
        int a = (int)(rng() % chosen.size());
        int b = (int)(rng() % ncode);
        if (used[b]) continue;
        int old = chosen[a];
        auto snap = C.code;
        int before = C.uncovered;
        int idx = C.find(universe[old]);
        C.remove_at(idx);
        C.add(universe[b]);
        int after = C.uncovered;
        int delta = after - before;
        bool accept = delta <= 0 ||
            std::uniform_real_distribution<double>(0, 1)(rng) < std::exp(-delta / T);
        if (accept) {
            used[old] = 0; used[b] = 1; chosen[a] = b;
            if (after < best) {
                best = after; best_code = C.code;
                std::printf("piece M=%d uncovered=%d best=%d t=%.2fs\n",
                            M, after, best, now_sec() - t0);
                std::fflush(stdout);
                if (best == 0) {
                    save_code(out, C.code);
                    std::printf("FOUND piecewise M=%d\n", M);
                    return 0;
                }
            }
        } else {
            C.clear();
            for (auto w : snap) C.add(w);
        }
    }
    save_code(out + ".best", best_code);
    std::printf("piece_end best=%d\n", best);
    return best;
}

// ADS of two explicit codes. n1 + n2 - 1 = 12.
static std::vector<uint32_t> ads_join(const std::vector<std::string>& C1, int n1,
                                     const std::vector<std::string>& C2, int n2,
                                     int coord1, int coord2) {
    // Identify C1[coord1] with C2[coord2]. Remaining coords concatenated.
    std::vector<uint32_t> out;
    for (auto& a : C1) {
        for (auto& b : C2) {
            if (a[coord1] != b[coord2]) continue;
            uint8_t d[N];
            int p = 0;
            for (int i = 0; i < n1; ++i) if (i != coord1) d[p++] = (uint8_t)(a[i] - '0');
            d[p++] = (uint8_t)(a[coord1] - '0');
            for (int i = 0; i < n2; ++i) if (i != coord2) d[p++] = (uint8_t)(b[i] - '0');
            if (p != N) continue;
            out.push_back(pack_digits(d));
        }
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

static std::vector<std::string> hamming4() {
    // Ternary Hamming [4,2] : K3(4,1)=9. Parity checks.
    std::vector<std::string> C;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b) {
            // generator rows 1011, 0112? Standard Hamming:
            // columns nonzero projective: 10, 01, 11, 12
            // codewords: (x,y, x+y, x+2y)
            int x = a, y = b;
            int z = (x + y) % 3;
            int w = (x + 2 * y) % 3;
            std::string s = "0000";
            s[0] = char('0' + x); s[1] = char('0' + y);
            s[2] = char('0' + z); s[3] = char('0' + w);
            C.push_back(s);
        }
    return C;
}

static void write_seed_codes() {
    save_code("seeds/k3_6_2.txt", {
        parse_word("000120"), parse_word("001011"), parse_word("011121"),
        parse_word("012210"), parse_word("020010"), parse_word("022202"),
        parse_word("101220"), parse_word("102111"), parse_word("110002"),
        parse_word("112221"), parse_word("120021"), parse_word("121110"),
        parse_word("201122"), parse_word("210212"), parse_word("212000"),
        parse_word("220201"), parse_word("222022")
    });
}

static int eval_and_maybe_repair(std::vector<uint32_t> code, int Mtarget, uint64_t seed,
                                 double seconds, const std::string& out, const char* tag) {
    Cover C;
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    for (auto w : code) C.add(w);
    std::printf("%s seed M=%d uncovered=%d\n", tag, (int)C.code.size(), C.uncovered);
    std::fflush(stdout);
    if (C.uncovered == 0 && (int)C.code.size() <= Mtarget) {
        save_code(out, C.code);
        std::printf("FOUND %s M=%d\n", tag, (int)C.code.size());
        return 0;
    }
    if (seconds <= 0) return C.uncovered;
    // If too many words, drop to Mtarget by private coverage.
    if ((int)C.code.size() > Mtarget) {
        std::mt19937_64 rng(seed);
        while ((int)C.code.size() > Mtarget) {
            int worst = 0, wp = 1e9;
            for (int i = 0; i < (int)C.code.size(); ++i) {
                int p = C.private_of(C.code[i]);
                if (p < wp) { wp = p; worst = i; }
            }
            C.remove_at(worst);
        }
    }
    return search_sa_snap(Mtarget, seed, seconds, out, C.code, false);
}

static void usage() {
    std::cerr <<
        "usage:\n"
        "  search sa M seed seconds out [code.txt]\n"
        "  search orbit M seed seconds out [code.txt]\n"
        "  search drop M seed seconds out\n"
        "  search matrix r Ms seed seconds out\n"
        "  search piece M seed seconds out b1 b2 ...\n"
        "  search ads seed seconds out\n"
        "  search golay M seed seconds out\n"
        "  search eval code.txt\n"
        "  search known54 out\n";
}

int main(int argc, char** argv) {
    k3_init();
    build_ball_offsets();
    if (argc < 2) { usage(); return 2; }
    std::string mode = argv[1];
    try {
        if (mode == "known54") {
            auto c = known54();
            int unc = count_uncovered(c);
            std::printf("known54 M=%zu uncovered=%d\n", c.size(), unc);
            if (argc >= 3) save_code(argv[2], c);
            return unc == 0 ? 0 : 1;
        }
        if (mode == "eval") {
            auto c = load_code(argv[2]);
            int unc = count_uncovered(c);
            std::printf("eval M=%zu uncovered=%d\n", c.size(), unc);
            return 0;
        }
        if (mode == "sa" || mode == "orbit") {
            int M = std::atoi(argv[2]);
            uint64_t seed = std::strtoull(argv[3], nullptr, 10);
            double seconds = std::atof(argv[4]);
            std::string out = argv[5];
            std::vector<uint32_t> seed_code;
            if (argc >= 7) seed_code = load_code(argv[6]);
            int best = search_sa_snap(M, seed, seconds, out, seed_code, mode == "orbit");
            return best == 0 ? 0 : 1;
        }
        if (mode == "drop") {
            int M = std::atoi(argv[2]);
            uint64_t seed = std::strtoull(argv[3], nullptr, 10);
            double seconds = std::atof(argv[4]);
            return search_drop(M, seed, seconds, argv[5]) == 0 ? 0 : 1;
        }
        if (mode == "matrix") {
            int r = std::atoi(argv[2]);
            int Ms = std::atoi(argv[3]);
            uint64_t seed = std::strtoull(argv[4], nullptr, 10);
            double seconds = std::atof(argv[5]);
            return search_matrix(r, Ms, seed, seconds, argv[6]) == 0 ? 0 : 1;
        }
        if (mode == "piece") {
            int M = std::atoi(argv[2]);
            uint64_t seed = std::strtoull(argv[3], nullptr, 10);
            double seconds = std::atof(argv[4]);
            std::string out = argv[5];
            std::vector<int> blocks;
            int sum = 0;
            for (int i = 6; i < argc; ++i) { blocks.push_back(std::atoi(argv[i])); sum += blocks.back(); }
            if (sum != 12) { std::cerr << "blocks must sum to 12\n"; return 2; }
            return search_piecewise(M, seed, seconds, out, blocks) == 0 ? 0 : 1;
        }
        if (mode == "golay") {
            int M = std::atoi(argv[2]);
            uint64_t seed = std::strtoull(argv[3], nullptr, 10);
            double seconds = std::atof(argv[4]);
            auto G = golay_words();
            // Prefer weight-6 and scalar-orbit representatives.
            std::mt19937_64 rng(seed);
            std::shuffle(G.begin(), G.end(), rng);
            std::vector<uint32_t> seed_code;
            std::unordered_set<uint32_t> used;
            for (auto w : G) {
                if ((int)seed_code.size() >= M) break;
                if (used.count(w)) continue;
                seed_code.push_back(w); used.insert(w);
                uint32_t nw = neg_word(w);
                if (nw != w && !used.count(nw) && (int)seed_code.size() < M) {
                    seed_code.push_back(nw); used.insert(nw);
                }
            }
            return eval_and_maybe_repair(seed_code, M, seed, seconds, argv[5], "golay");
        }
        if (mode == "ads") {
            uint64_t seed = std::strtoull(argv[2], nullptr, 10);
            double seconds = std::atof(argv[3]);
            std::string out = argv[4];
            // Load length-9 [from expanded linear] would need extra files.
            // Hamming(4,1) ADS with a length-9 code needs the length-9 words.
            // We try Hamming ADS only after reading optional files; otherwise
            // fall back to product-like concatenations of 6+6 seeds.
            std::vector<std::string> C6_2 = {
                "000120","001011","011121","012210","020010","022202","101220",
                "102111","110002","112221","120021","121110","201122","210212",
                "212000","220201","222022"};
            std::vector<std::string> C6_3 = {
                "020012","022020","101101","210220","212210","212222"};
            int best = SPACE;
            std::vector<uint32_t> best_code;
            // Direct sum C6_2 x C6_3 has radius 2+3=5 and size 102. Too big,
            // but a subset / ADS may shrink. Try ADS on every coordinate pair.
            for (int i = 0; i < 6; ++i) {
                for (int j = 0; j < 6; ++j) {
                    auto code = ads_join(C6_2, 6, C6_3, 6, i, j);
                    int unc = count_uncovered(code);
                    std::printf("ads 6+6 coords %d,%d M=%zu uncovered=%d\n",
                                i, j, code.size(), unc);
                    if (unc < best) { best = unc; best_code = code; }
                    if (unc == 0 && (int)code.size() <= 53) {
                        save_code(out, code);
                        std::printf("FOUND ads M=%zu\n", code.size());
                        return 0;
                    }
                }
            }
            // Also try Hamming [4,2] ADS with a dummy: skip if no 9-code file.
            if (argc >= 6) {
                // optional length-9 code file, one word per line of length 9
                std::ifstream in(argv[5]);
                std::vector<std::string> C9;
                std::string tok;
                while (in >> tok) if (tok.size() == 9) C9.push_back(tok);
                auto H = hamming4();
                for (int i = 0; i < 9; ++i) for (int j = 0; j < 4; ++j) {
                    auto code = ads_join(C9, 9, H, 4, i, j);
                    int unc = count_uncovered(code);
                    std::printf("ads 9+4 coords %d,%d M=%zu uncovered=%d\n",
                                i, j, code.size(), unc);
                    if (unc < best) { best = unc; best_code = code; }
                    if (unc == 0 && (int)code.size() <= 53) {
                        save_code(out, code);
                        return 0;
                    }
                }
            }
            save_code(out + ".best", best_code);
            std::printf("ads_end best_uncov=%d M=%zu\n", best, best_code.size());
            if (seconds > 0 && !best_code.empty()) {
                int Mt = std::min(53, (int)best_code.size());
                return eval_and_maybe_repair(best_code, Mt, seed, seconds, out, "ads_repair") == 0 ? 0 : 1;
            }
            return 1;
        }
        if (mode == "drop_stats") {
            auto base = known54();
            Cover C;
            for (auto w : base) C.add(w);
            std::printf("known54 uncovered=%d\n", C.uncovered);
            int min_priv = 1e9, max_priv = 0;
            for (auto w : base) {
                int p = C.private_of(w);
                min_priv = std::min(min_priv, p);
                max_priv = std::max(max_priv, p);
            }
            std::printf("private min=%d max=%d\n", min_priv, max_priv);
            // drop each word
            int best_drop = SPACE;
            for (int i = 0; i < (int)base.size(); ++i) {
                Cover D;
                for (int j = 0; j < (int)base.size(); ++j) if (j != i) D.add(base[j]);
                best_drop = std::min(best_drop, D.uncovered);
                std::printf("drop %s private=%d uncovered=%d\n",
                            format_word(base[i]).c_str(), C.private_of(base[i]), D.uncovered);
            }
            std::printf("best_drop_uncovered=%d\n", best_drop);
            return 0;
        }
    } catch (const std::exception& e) {
        std::cerr << "error: " << e.what() << "\n";
        return 2;
    }
    usage();
    return 2;
}
