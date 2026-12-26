// Fast covering-code search engine for K_4(9,4).
// Alphabet {0,1,2,3}, length 9, covering radius 4, space 4^9 = 262144.
// Words packed as 18-bit integers, two bits per coordinate. Hamming balls
// are enumerated by XOR with the precomputed ball of the origin.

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
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;

static constexpr int Q = 4;
static constexpr int N = 9;
static constexpr int R = 4;
static constexpr int SPACE = 1 << 18;  // 262144
static constexpr int BALL_CAP = 20000;

struct Engine {
    std::vector<u32> ball0;
    std::vector<u8> weight;

    Engine() {
        weight.assign(SPACE, 0);
        ball0.reserve(BALL_CAP);
        for (int x = 0; x < SPACE; ++x) {
            int w = 0;
            for (int i = 0; i < N; ++i) w += ((x >> (2 * i)) & 3) != 0;
            weight[x] = static_cast<u8>(w);
            if (w <= R) ball0.push_back(static_cast<u32>(x));
        }
    }

    int ball_size() const { return static_cast<int>(ball0.size()); }

    static u32 pack_digits(const int d[N]) {
        u32 x = 0;
        for (int i = 0; i < N; ++i) x |= (u32(d[i]) & 3u) << (2 * i);
        return x;
    }

    static void unpack_digits(u32 x, int d[N]) {
        for (int i = 0; i < N; ++i) d[i] = int((x >> (2 * i)) & 3u);
    }

    static std::string word_str(u32 x) {
        std::string s(N, '0');
        for (int i = 0; i < N; ++i) s[i] = char('0' + ((x >> (2 * i)) & 3u));
        return s;
    }

    static bool parse_word(const std::string& s, u32& out) {
        if (int(s.size()) != N) return false;
        u32 x = 0;
        for (int i = 0; i < N; ++i) {
            if (s[i] < '0' || s[i] > '3') return false;
            x |= u32(s[i] - '0') << (2 * i);
        }
        out = x;
        return true;
    }
};

static Engine G;

struct State {
    int M = 0;
    std::vector<u32> code;
    std::vector<u8> cov;          // coverage count, saturates at 255
    std::vector<int> holes;       // list of uncovered words
    std::vector<int> hole_pos;    // SPACE, -1 if covered
    int uncovered = 0;
    std::unordered_set<u32> used;

    State() : cov(SPACE, 0), hole_pos(SPACE, -1) {}

    void clear_code() {
        std::fill(cov.begin(), cov.end(), 0);
        holes.clear();
        holes.reserve(SPACE);
        for (int x = 0; x < SPACE; ++x) {
            holes.push_back(x);
            hole_pos[x] = x;
        }
        uncovered = SPACE;
        code.clear();
        used.clear();
        M = 0;
    }

    void add_hole(int x) {
        if (hole_pos[x] != -1) return;
        hole_pos[x] = int(holes.size());
        holes.push_back(x);
        uncovered++;
    }

    void remove_hole(int x) {
        int p = hole_pos[x];
        if (p < 0) return;
        int last = holes.back();
        holes[p] = last;
        hole_pos[last] = p;
        holes.pop_back();
        hole_pos[x] = -1;
        uncovered--;
    }

    void mark_ball(u32 center, int delta) {
        const auto& B = G.ball0;
        const int bs = int(B.size());
        if (delta > 0) {
            for (int i = 0; i < bs; ++i) {
                u32 x = center ^ B[i];
                u8 c = cov[x];
                if (c == 0) remove_hole(int(x));
                if (c < 255) cov[x] = u8(c + 1);
            }
        } else {
            for (int i = 0; i < bs; ++i) {
                u32 x = center ^ B[i];
                u8 c = cov[x];
                if (c == 0) continue;
                u8 nc = u8(c - 1);
                cov[x] = nc;
                if (nc == 0) add_hole(int(x));
            }
        }
    }

    bool add_codeword(u32 w) {
        if (used.count(w)) return false;
        used.insert(w);
        code.push_back(w);
        M = int(code.size());
        mark_ball(w, +1);
        return true;
    }

    void rebuild_from_code() {
        std::vector<u32> words = code;
        clear_code();
        for (u32 w : words) add_codeword(w);
    }

    int unique_coverage(u32 center) const {
        int u = 0;
        const auto& B = G.ball0;
        for (u32 off : B) {
            if (cov[center ^ off] == 1) ++u;
        }
        return u;
    }

    int gain_if_added(u32 center) const {
        int g = 0;
        const auto& B = G.ball0;
        for (u32 off : B) {
            if (cov[center ^ off] == 0) ++g;
        }
        return g;
    }

    // Evaluate replacing code[idx] by cand. Does not mutate.
    // Returns uncovered count after the swap.
    int eval_replace(int idx, u32 cand, int* out_gain = nullptr, int* out_loss = nullptr) {
        u32 old = code[idx];
        if (cand == old) return uncovered;
        const auto& B = G.ball0;
        const int bs = int(B.size());
        int loss = 0;
        // Count unique points of old that are NOT covered by cand.
        for (int i = 0; i < bs; ++i) {
            u32 x = old ^ B[i];
            if (cov[x] == 1) {
                // still covered if cand covers x, i.e. wt(x xor cand) <= R
                if (G.weight[x ^ cand] > R) ++loss;
            }
        }
        int gain = 0;
        for (int i = 0; i < bs; ++i) {
            u32 x = cand ^ B[i];
            if (cov[x] == 0) ++gain;
            else if (cov[x] == 1 && G.weight[x ^ old] <= R) {
                // currently unique to old, will stay covered by cand: already
                // excluded from loss. No extra gain.
            }
        }
        if (out_gain) *out_gain = gain;
        if (out_loss) *out_loss = loss;
        return uncovered + loss - gain;
    }

    void apply_replace(int idx, u32 cand) {
        u32 old = code[idx];
        if (old == cand) return;
        mark_ball(old, -1);
        used.erase(old);
        used.insert(cand);
        code[idx] = cand;
        mark_ball(cand, +1);
    }

    int min_unique_index(std::mt19937& rng) const {
        int best = 0;
        int best_u = unique_coverage(code[0]);
        int ties = 1;
        for (int i = 1; i < M; ++i) {
            int u = unique_coverage(code[i]);
            if (u < best_u) {
                best_u = u;
                best = i;
                ties = 1;
            } else if (u == best_u) {
                ++ties;
                if (int(rng() % ties) == 0) best = i;
            }
        }
        return best;
    }

    std::vector<int> unique_sorted() const {
        std::vector<int> idx(M);
        std::iota(idx.begin(), idx.end(), 0);
        std::vector<int> u(M);
        for (int i = 0; i < M; ++i) u[i] = unique_coverage(code[i]);
        std::sort(idx.begin(), idx.end(), [&](int a, int b) { return u[a] < u[b]; });
        return idx;
    }
};

static bool load_code(const std::string& path, std::vector<u32>& out) {
    std::ifstream in(path);
    if (!in) return false;
    out.clear();
    std::string tok;
    while (in >> tok) {
        if (tok.empty() || tok[0] == '#') {
            std::string rest;
            std::getline(in, rest);
            continue;
        }
        u32 w;
        if (!Engine::parse_word(tok, w)) {
            std::cerr << "bad word: " << tok << "\n";
            return false;
        }
        out.push_back(w);
    }
    return !out.empty();
}

static bool save_code(const std::string& path, const std::vector<u32>& code) {
    std::ofstream out(path);
    if (!out) return false;
    std::vector<u32> sorted = code;
    std::sort(sorted.begin(), sorted.end());
    for (u32 w : sorted) out << Engine::word_str(w) << "\n";
    return true;
}

static int verify_ball_mark(const std::vector<u32>& code, int* max_mult = nullptr) {
    std::vector<u8> cov(SPACE, 0);
    std::unordered_set<u32> seen;
    for (u32 c : code) {
        if (!seen.insert(c).second) return -2;  // duplicate
        for (u32 off : G.ball0) {
            u32 x = c ^ off;
            if (cov[x] < 255) cov[x]++;
        }
    }
    int unc = 0, mx = 0;
    for (int x = 0; x < SPACE; ++x) {
        if (cov[x] == 0) ++unc;
        if (cov[x] > mx) mx = cov[x];
    }
    if (max_mult) *max_mult = mx;
    return unc;
}

static int covering_radius_exact(const std::vector<u32>& code) {
    int rad = 0;
    for (int x = 0; x < SPACE; ++x) {
        int best = N + 1;
        for (u32 c : code) {
            int d = G.weight[u32(x) ^ c];
            if (d < best) best = d;
            if (best == 0) break;
        }
        if (best > rad) rad = best;
    }
    return rad;
}

// Exact gain of every center: number of currently uncovered words it would cover.
static void all_center_gains(const State& st, std::vector<u16>& gain) {
    gain.assign(SPACE, 0);
    const auto& B = G.ball0;
    const int bs = int(B.size());
    for (int h : st.holes) {
        u32 hh = u32(h);
        for (int i = 0; i < bs; ++i) {
            u16& g = gain[hh ^ B[i]];
            if (g < 65535) ++g;
        }
    }
}

static u32 best_gain_center(const State& st, const std::vector<u16>& gain, std::mt19937& rng,
                            bool avoid_used) {
    u16 best = 0;
    int ties = 0;
    u32 chosen = 0;
    for (int x = 0; x < SPACE; ++x) {
        if (avoid_used && st.used.count(u32(x))) continue;
        u16 g = gain[x];
        if (g > best) {
            best = g;
            chosen = u32(x);
            ties = 1;
        } else if (g == best && g > 0) {
            ++ties;
            if (int(rng() % ties) == 0) chosen = u32(x);
        }
    }
    return chosen;
}

static void greedy_fill(State& st, int target_M, std::mt19937& rng, bool verbose) {
    std::vector<u16> gain;
    while (st.M < target_M) {
        u32 c;
        if (st.uncovered == 0) {
            // fill remaining slots with unused random words
            do {
                c = rng() & (SPACE - 1);
            } while (st.used.count(c));
        } else if (st.uncovered <= 8000) {
            all_center_gains(st, gain);
            c = best_gain_center(st, gain, rng, true);
        } else {
            // Sample candidate centers: holes themselves plus random words.
            int best_g = -1;
            c = 0;
            int samples = 2500;
            for (int s = 0; s < samples; ++s) {
                u32 cand;
                if (s < samples / 2 && !st.holes.empty()) {
                    cand = u32(st.holes[rng() % st.holes.size()]);
                } else {
                    cand = rng() & (SPACE - 1);
                }
                if (st.used.count(cand)) continue;
                int g = st.gain_if_added(cand);
                if (g > best_g) {
                    best_g = g;
                    c = cand;
                }
            }
            // Also try translating a hole by a few ball offsets for diversity.
            if (!st.holes.empty()) {
                u32 h = u32(st.holes[rng() % st.holes.size()]);
                for (int t = 0; t < 64; ++t) {
                    u32 cand = h ^ G.ball0[rng() % G.ball0.size()];
                    if (st.used.count(cand)) continue;
                    int g = st.gain_if_added(cand);
                    if (g > best_g) {
                        best_g = g;
                        c = cand;
                    }
                }
            }
        }
        st.add_codeword(c);
        if (verbose) {
            std::fprintf(stderr, "greedy M=%d uncovered=%d\n", st.M, st.uncovered);
        }
    }
}

static void random_fill(State& st, int target_M, std::mt19937& rng) {
    while (st.M < target_M) {
        u32 c = rng() & (SPACE - 1);
        st.add_codeword(c);
    }
}

// GF(4) arithmetic with encoding 0,1,w,w+1 as 0,1,2,3; addition is XOR.
static inline int gf4_mul(int a, int b) {
    static const int T[4][4] = {
        {0, 0, 0, 0},
        {0, 1, 2, 3},
        {0, 2, 3, 1},
        {0, 3, 1, 2},
    };
    return T[a][b];
}

static u32 gf4_lincomb(const std::vector<u32>& gens, const int* coeff) {
    u32 x = 0;
    for (int i = 0; i < int(gens.size()); ++i) {
        int a = coeff[i];
        if (!a) continue;
        u32 g = gens[i];
        u32 scaled = 0;
        for (int k = 0; k < N; ++k) {
            int d = int((g >> (2 * k)) & 3u);
            scaled |= u32(gf4_mul(a, d)) << (2 * k);
        }
        x ^= scaled;
    }
    return x;
}

static std::vector<u32> gf4_linear_span(const std::vector<u32>& gens) {
    int k = int(gens.size());
    int total = 1;
    for (int i = 0; i < k; ++i) total *= 4;
    std::vector<u32> out;
    out.reserve(total);
    std::vector<int> coeff(k, 0);
    for (int t = 0; t < total; ++t) {
        int v = t;
        for (int i = 0; i < k; ++i) {
            coeff[i] = v & 3;
            v >>= 2;
        }
        out.push_back(gf4_lincomb(gens, coeff.data()));
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

// Z4 addition of packed words.
static u32 z4_add(u32 a, u32 b) {
    u32 r = 0;
    for (int i = 0; i < N; ++i) {
        u32 da = (a >> (2 * i)) & 3u;
        u32 db = (b >> (2 * i)) & 3u;
        r |= ((da + db) & 3u) << (2 * i);
    }
    return r;
}

static u32 z4_scale(u32 a, int s) {
    u32 r = 0;
    for (int i = 0; i < N; ++i) {
        u32 da = (a >> (2 * i)) & 3u;
        r |= ((da * u32(s)) & 3u) << (2 * i);
    }
    return r;
}

static std::vector<u32> z4_span(const std::vector<u32>& gens) {
    // Enumerate all Z4-linear combinations. |gens| small.
    int k = int(gens.size());
    int total = 1;
    for (int i = 0; i < k; ++i) total *= 4;
    std::vector<u32> out;
    out.reserve(total);
    for (int t = 0; t < total; ++t) {
        u32 x = 0;
        int v = t;
        for (int i = 0; i < k; ++i) {
            int a = v & 3;
            v >>= 2;
            if (a) x = z4_add(x, z4_scale(gens[i], a));
        }
        out.push_back(x);
    }
    std::sort(out.begin(), out.end());
    out.erase(std::unique(out.begin(), out.end()), out.end());
    return out;
}

static u32 digits_word(std::initializer_list<int> ds) {
    int d[N] = {0};
    int i = 0;
    for (int v : ds) d[i++] = v;
    return Engine::pack_digits(d);
}

// Octacode generators over Z4, length 8, plus a 9th coordinate.
static std::vector<u32> octacode_length8() {
    std::vector<u32> gens8;
    auto pack8 = [](std::initializer_list<int> ds) {
        u32 x = 0;
        int i = 0;
        for (int v : ds) {
            x |= (u32(v) & 3u) << (2 * i);
            ++i;
        }
        return x;
    };
    // Standard octacode generator (Z4):
    // 1 0 0 0 3 1 2 1
    // 0 1 0 0 1 2 3 1
    // 0 0 1 0 3 3 3 2
    // 0 0 0 1 2 3 1 1
    std::vector<std::array<int, 8>> rows = {
        {{1, 0, 0, 0, 3, 1, 2, 1}},
        {{0, 1, 0, 0, 1, 2, 3, 1}},
        {{0, 0, 1, 0, 3, 3, 3, 2}},
        {{0, 0, 0, 1, 2, 3, 1, 1}},
    };
    // Build length-9 span by trying several embeddings of the 8 coordinates
    // into 9 positions, with the leftover coordinate set by a linear form
    // or by a free Z4 symbol on a subcode.
    (void)pack8;
    (void)gens8;
    std::vector<u32> dummy;
    return dummy;
}

static std::vector<u32> embed_octacode_with_coord(int free_pos, int mode) {
    // mode 0: extra coord = 0
    // mode 1: extra coord = sum of coords mod 4 (Z4 parity)
    // mode 2: extra coord = first information symbol
    std::array<std::array<int, 8>, 4> rows = {{
        {{1, 0, 0, 0, 3, 1, 2, 1}},
        {{0, 1, 0, 0, 1, 2, 3, 1}},
        {{0, 0, 1, 0, 3, 3, 3, 2}},
        {{0, 0, 0, 1, 2, 3, 1, 1}},
    }};
    std::vector<u32> gens;
    for (int r = 0; r < 4; ++r) {
        int d[N];
        int p = 0;
        int sum = 0;
        for (int i = 0; i < N; ++i) {
            if (i == free_pos) {
                d[i] = 0;
            } else {
                d[i] = rows[r][p++];
                sum = (sum + d[i]) & 3;
            }
        }
        if (mode == 1) d[free_pos] = sum;
        else if (mode == 2) d[free_pos] = rows[r][0];
        else d[free_pos] = 0;
        gens.push_back(Engine::pack_digits(d));
    }
    return z4_span(gens);
}

struct SearchConfig {
    int M = 63;
    int seconds = 60;
    u64 seed = 1;
    int threads = 0;
    std::string start_path;
    std::string out_path = "best.txt";
    std::string log_path;
    bool verbose = true;
};

struct SearchResult {
    int best_uncovered = SPACE;
    std::vector<u32> best_code;
    u64 steps = 0;
};

static std::mutex g_best_mu;
static SearchResult g_best;
static std::atomic<bool> g_found{false};

static void consider_best(const State& st, const std::string& out_path, bool verbose) {
    std::lock_guard<std::mutex> lock(g_best_mu);
    if (st.uncovered < g_best.best_uncovered ||
        (st.uncovered == g_best.best_uncovered && st.M < int(g_best.best_code.size()))) {
        g_best.best_uncovered = st.uncovered;
        g_best.best_code = st.code;
        if (!out_path.empty()) save_code(out_path, st.code);
        if (verbose) {
            std::fprintf(stderr, "NEW BEST uncovered=%d M=%d\n", st.uncovered, st.M);
        }
        if (st.uncovered == 0) g_found.store(true);
    }
}

static u32 random_ball_point(u32 center, std::mt19937& rng) {
    return center ^ G.ball0[rng() % G.ball0.size()];
}

static void focused_step(State& st, std::mt19937& rng, double temperature,
                         std::vector<u32>& tabu_word, std::vector<int>& tabu_until, int step,
                         int cand_samples) {
    if (st.uncovered == 0 || st.M == 0) return;
    u32 hole = u32(st.holes[rng() % st.holes.size()]);

    // Choose a codeword: mostly low unique coverage, sometimes random, sometimes nearest.
    int idx;
    int pick = int(rng() % 10);
    if (pick < 6) {
        idx = st.min_unique_index(rng);
        // occasionally pick among the 8 lowest
        if (rng() % 3 == 0) {
            auto order = st.unique_sorted();
            idx = order[rng() % std::min(8, st.M)];
        }
    } else if (pick < 8) {
        idx = int(rng() % st.M);
    } else {
        int best_d = N + 1;
        idx = 0;
        for (int i = 0; i < st.M; ++i) {
            int d = G.weight[st.code[i] ^ hole];
            if (d < best_d) {
                best_d = d;
                idx = i;
            }
        }
    }
    if (tabu_until[idx] > step && rng() % 5 != 0) {
        idx = int(rng() % st.M);
    }

    u32 old = st.code[idx];
    u32 best_cand = old;
    int best_unc = st.uncovered;
    int evals = 0;

    auto consider = [&](u32 cand) {
        if (cand == old) return;
        if (st.used.count(cand)) return;
        int unc = st.eval_replace(idx, cand);
        ++evals;
        if (unc < best_unc || (unc == best_unc && (rng() & 1))) {
            best_unc = unc;
            best_cand = cand;
        }
    };

    // Always include the hole itself and a sample of its ball.
    consider(hole);
    int samples = cand_samples;
    if (st.uncovered <= 40) samples = std::max(samples, 4000);
    if (st.uncovered <= 12) samples = G.ball_size();  // full ball of the hole
    for (int s = 0; s < samples; ++s) {
        consider(random_ball_point(hole, rng));
    }
    // Coordinate mutations of the current word, biased toward the hole.
    int d_old[N], d_hole[N];
    Engine::unpack_digits(old, d_old);
    Engine::unpack_digits(hole, d_hole);
    for (int i = 0; i < N; ++i) {
        for (int a = 0; a < Q; ++a) {
            if (a == d_old[i]) continue;
            int d[N];
            std::memcpy(d, d_old, sizeof(d));
            d[i] = a;
            consider(Engine::pack_digits(d));
        }
        // pull coordinate i toward the hole
        if (d_old[i] != d_hole[i]) {
            int d[N];
            std::memcpy(d, d_old, sizeof(d));
            d[i] = d_hole[i];
            consider(Engine::pack_digits(d));
        }
    }

    if (best_cand == old) return;
    int delta = best_unc - st.uncovered;
    bool accept = false;
    if (delta <= 0) accept = true;
    else if (temperature > 1e-9) {
        double p = std::exp(-double(delta) / temperature);
        std::uniform_real_distribution<double> U(0.0, 1.0);
        accept = U(rng) < p;
    }
    if (accept) {
        st.apply_replace(idx, best_cand);
        tabu_word[idx] = old;
        tabu_until[idx] = step + 7 + int(rng() % 11);
    }
}

static void ruin_recreate(State& st, std::mt19937& rng, int k) {
    if (st.M <= k) return;
    auto order = st.unique_sorted();
    std::vector<u32> keep;
    std::unordered_set<int> drop;
    for (int i = 0; i < k; ++i) drop.insert(order[i]);
    // sometimes drop random words instead
    if (rng() % 3 == 0) {
        drop.clear();
        while (int(drop.size()) < k) drop.insert(int(rng() % st.M));
    }
    for (int i = 0; i < st.M; ++i) if (!drop.count(i)) keep.push_back(st.code[i]);
    int target = st.M;
    st.clear_code();
    for (u32 w : keep) st.add_codeword(w);
    greedy_fill(st, target, rng, false);
}

static void local_search_worker(SearchConfig cfg, int worker_id, SearchResult* local_out) {
    std::mt19937 rng(u32(cfg.seed + 0x9e3779b9u * u32(worker_id + 1)));
    auto t0 = std::chrono::steady_clock::now();
    auto deadline = t0 + std::chrono::seconds(cfg.seconds);

    State st;
    int restart = 0;
    u64 steps = 0;
    int local_best = SPACE;
    std::vector<u32> local_best_code;

    auto timed_out = [&]() {
        return std::chrono::steady_clock::now() >= deadline || g_found.load();
    };

    while (!timed_out()) {
        st.clear_code();
        int mode = (restart + worker_id) % 6;
        if (!cfg.start_path.empty() && restart == 0 && worker_id == 0) {
            std::vector<u32> seed;
            if (load_code(cfg.start_path, seed)) {
                for (u32 w : seed) {
                    if (st.M < cfg.M) st.add_codeword(w);
                }
                while (st.M > cfg.M) {
                    // drop a max-unique word? drop last
                    int idx = st.min_unique_index(rng);
                    u32 w = st.code[idx];
                    st.mark_ball(w, -1);
                    st.used.erase(w);
                    st.code[idx] = st.code.back();
                    st.code.pop_back();
                    st.M--;
                }
                if (st.M < cfg.M) greedy_fill(st, cfg.M, rng, false);
            } else {
                greedy_fill(st, cfg.M, rng, false);
            }
        } else if (mode == 0) {
            greedy_fill(st, cfg.M, rng, false);
        } else if (mode == 1) {
            random_fill(st, cfg.M, rng);
        } else if (mode == 2) {
            // delete-one repair from linear64 seed file if present
            std::vector<u32> seed;
            if (load_code(cfg.start_path.empty() ? "seeds/linear64.txt" : cfg.start_path, seed) &&
                int(seed.size()) >= cfg.M) {
                // delete a random word, keep M
                std::shuffle(seed.begin(), seed.end(), rng);
                seed.resize(cfg.M);
                for (u32 w : seed) st.add_codeword(w);
            } else {
                greedy_fill(st, cfg.M, rng, false);
            }
        } else if (mode == 3) {
            // octacode-derived seed, then shrink/repair to M
            int free_pos = int(rng() % N);
            int mode_emb = int(rng() % 3);
            auto span = embed_octacode_with_coord(free_pos, mode_emb);
            std::shuffle(span.begin(), span.end(), rng);
            // take a greedy subset of the octacode orbit/span
            st.clear_code();
            // score by gain
            std::vector<u32> pool = span;
            while (st.M < cfg.M && !pool.empty()) {
                int best_i = 0, best_g = -1;
                int lim = std::min(int(pool.size()), 80);
                for (int i = 0; i < lim; ++i) {
                    int g = st.gain_if_added(pool[i]);
                    if (g > best_g) {
                        best_g = g;
                        best_i = i;
                    }
                }
                st.add_codeword(pool[best_i]);
                pool[best_i] = pool.back();
                pool.pop_back();
            }
            if (st.M < cfg.M) greedy_fill(st, cfg.M, rng, false);
        } else if (mode == 4) {
            // random GF(4) linear [9,3] code (64 words), delete one, keep 63
            std::vector<u32> gens(3);
            for (int i = 0; i < 3; ++i) gens[i] = rng() & (SPACE - 1);
            auto span = gf4_linear_span(gens);
            if (int(span.size()) == 64) {
                std::shuffle(span.begin(), span.end(), rng);
                for (int i = 0; i < cfg.M; ++i) st.add_codeword(span[i]);
            } else {
                greedy_fill(st, cfg.M, rng, false);
            }
        } else {
            // product-like seed: all words with 6 coordinates free? 4^3 = 64
            // Take all words whose last 6 coordinates are 0, then randomly
            // translate / permute? That covering radius is huge. Instead:
            // 4^3 product: coordinates 0,1,2 free, others determined? 
            // Use the known linear64 if available, else greedy.
            std::vector<u32> seed;
            if (load_code("seeds/linear64.txt", seed) && int(seed.size()) == 64) {
                int drop = int(rng() % 64);
                for (int i = 0; i < 64; ++i) if (i != drop && st.M < cfg.M) st.add_codeword(seed[i]);
            } else {
                greedy_fill(st, cfg.M, rng, false);
            }
        }

        consider_best(st, cfg.out_path, cfg.verbose && worker_id == 0);
        if (st.uncovered < local_best) {
            local_best = st.uncovered;
            local_best_code = st.code;
        }

        std::vector<u32> tabu_word(cfg.M, 0);
        std::vector<int> tabu_until(cfg.M, 0);
        int no_improve = 0;
        int plateau_best = st.uncovered;
        double T0 = 8.0;
        int step = 0;
        int max_steps_this_restart = 20000;

        while (!timed_out() && step < max_steps_this_restart && st.uncovered > 0) {
            double frac = double(step) / double(max_steps_this_restart);
            double temperature = T0 * (1.0 - frac) * (1.0 - frac);
            int samples = 48;
            if (st.uncovered < 200) samples = 128;
            if (st.uncovered < 50) samples = 512;
            focused_step(st, rng, temperature, tabu_word, tabu_until, step, samples);
            ++step;
            ++steps;

            if (st.uncovered < plateau_best) {
                plateau_best = st.uncovered;
                no_improve = 0;
                if (st.uncovered < local_best) {
                    local_best = st.uncovered;
                    local_best_code = st.code;
                }
                consider_best(st, cfg.out_path, cfg.verbose);
            } else {
                ++no_improve;
            }

            if (no_improve > 400) {
                // ruin and recreate 2..5 words
                int k = 2 + int(rng() % 4);
                State backup = st;  // copy
                ruin_recreate(st, rng, k);
                if (st.uncovered > backup.uncovered + 30 && rng() % 2 == 0) {
                    st = backup;
                }
                no_improve = 0;
                plateau_best = st.uncovered;
                consider_best(st, cfg.out_path, cfg.verbose);
            }

            // occasional exact greedy relocation of the worst unique word
            if (st.uncovered > 0 && st.uncovered <= 1500 && (step % 50 == 0)) {
                std::vector<u16> gain;
                all_center_gains(st, gain);
                int idx = st.min_unique_index(rng);
                u32 old = st.code[idx];
                st.mark_ball(old, -1);
                st.used.erase(old);
                // temporarily codeword removed from coverage; holes updated
                u32 bestc = old;
                u16 bestg = 0;
                int ties = 0;
                for (int x = 0; x < SPACE; ++x) {
                    if (st.used.count(u32(x))) continue;
                    u16 g = gain[x];  // gain vs OLD holes, approximate after removal
                    // recompute exact gain after removal for top candidates only later
                    if (g > bestg) {
                        bestg = g;
                        bestc = u32(x);
                        ties = 1;
                    } else if (g == bestg && g > 0) {
                        ++ties;
                        if (int(rng() % std::max(1, ties)) == 0) bestc = u32(x);
                    }
                }
                // exact gain after removal
                int gexact = st.gain_if_added(bestc);
                int gold = st.gain_if_added(old);
                if (gexact >= gold) {
                    st.used.insert(bestc);
                    st.code[idx] = bestc;
                    st.mark_ball(bestc, +1);
                } else {
                    st.used.insert(old);
                    st.code[idx] = old;
                    st.mark_ball(old, +1);
                }
                consider_best(st, cfg.out_path, cfg.verbose);
            }
        }

        if (cfg.verbose && worker_id == 0) {
            auto now = std::chrono::steady_clock::now();
            double sec = std::chrono::duration<double>(now - t0).count();
            std::fprintf(stderr,
                         "[w%d r%d] uncovered=%d local_best=%d global_best=%d steps=%llu t=%.1fs\n",
                         worker_id, restart, st.uncovered, local_best, g_best.best_uncovered,
                         (unsigned long long)steps, sec);
        }
        ++restart;
    }

    if (local_out) {
        local_out->best_uncovered = local_best;
        local_out->best_code = local_best_code;
        local_out->steps = steps;
    }
}

static int cmd_verify(const std::string& path) {
    std::vector<u32> code;
    if (!load_code(path, code)) {
        std::fprintf(stderr, "failed to load %s\n", path.c_str());
        return 2;
    }
    int mx = 0;
    int unc = verify_ball_mark(code, &mx);
    int rad = covering_radius_exact(code);
    std::printf("n=%d R=%d M=%zu space=%d\n", N, R, code.size(), SPACE);
    std::printf("ball-marking: uncovered=%d max_multiplicity=%d\n", unc, mx);
    std::printf("exact-distance: covering_radius=%d\n", rad);
    bool pass = (unc == 0 && rad <= R && int(code.size()) == int(std::unordered_set<u32>(code.begin(), code.end()).size()));
    std::printf("%s\n", pass ? "PASS" : "FAIL");
    return pass ? 0 : 1;
}

static int cmd_self_test() {
    std::printf("ball size R=4: %d (expect 12826)\n", G.ball_size());
    if (G.ball_size() != 12826) {
        std::printf("FAIL ball size\n");
        return 1;
    }
    std::vector<u32> code;
    if (!load_code("seeds/linear64.txt", code)) {
        std::printf("FAIL load linear64\n");
        return 1;
    }
    int unc = verify_ball_mark(code);
    int rad = covering_radius_exact(code);
    std::printf("linear64 M=%zu uncovered=%d radius=%d\n", code.size(), unc, rad);
    if (unc != 0 || rad != 4) {
        std::printf("FAIL linear64 covering\n");
        return 1;
    }
    // deletion sensitivity: every single deletion should uncover words
    int min_holes = SPACE;
    for (size_t i = 0; i < code.size(); ++i) {
        std::vector<u32> sub;
        for (size_t j = 0; j < code.size(); ++j) if (j != i) sub.push_back(code[j]);
        int h = verify_ball_mark(sub);
        if (h < min_holes) min_holes = h;
        if (h <= 0) {
            std::printf("FAIL deletion of word %zu left uncovered=%d\n", i, h);
            return 1;
        }
    }
    std::printf("deletion sensitivity: min holes after 1-word deletion = %d\n", min_holes);
    std::printf("SELF-TEST PASS\n");
    return 0;
}

static void usage() {
    std::fprintf(stderr,
                 "usage:\n"
                 "  cover_engine --self-test\n"
                 "  cover_engine --verify CODE.txt\n"
                 "  cover_engine --search --M 63 --seconds 300 --seed 1 --threads 4 --start seeds/linear64.txt --out best.txt\n");
}

int main(int argc, char** argv) {
    std::string cmd;
    SearchConfig cfg;
    std::string verify_path;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto need = [&](const char* name) -> std::string {
            if (i + 1 >= argc) {
                std::fprintf(stderr, "missing value for %s\n", name);
                std::exit(2);
            }
            return argv[++i];
        };
        if (a == "--self-test") cmd = "self-test";
        else if (a == "--verify") {
            cmd = "verify";
            verify_path = need("--verify");
        } else if (a == "--search") cmd = "search";
        else if (a == "--M") cfg.M = std::stoi(need("--M"));
        else if (a == "--seconds") cfg.seconds = std::stoi(need("--seconds"));
        else if (a == "--seed") cfg.seed = std::stoull(need("--seed"));
        else if (a == "--threads") cfg.threads = std::stoi(need("--threads"));
        else if (a == "--start") cfg.start_path = need("--start");
        else if (a == "--out") cfg.out_path = need("--out");
        else if (a == "--quiet") cfg.verbose = false;
        else {
            std::fprintf(stderr, "unknown arg %s\n", a.c_str());
            usage();
            return 2;
        }
    }
    if (cmd == "self-test") return cmd_self_test();
    if (cmd == "verify") return cmd_verify(verify_path);
    if (cmd != "search") {
        usage();
        return 2;
    }

    int threads = cfg.threads;
    if (threads <= 0) {
#ifdef _OPENMP
        threads = omp_get_max_threads();
#else
        threads = int(std::thread::hardware_concurrency());
#endif
        if (threads <= 0) threads = 1;
    }
    g_best = SearchResult{};
    g_found.store(false);
    std::fprintf(stderr, "search M=%d seconds=%d threads=%d seed=%llu ball=%d\n",
                 cfg.M, cfg.seconds, threads, (unsigned long long)cfg.seed, G.ball_size());

    std::vector<std::thread> pool;
    std::vector<SearchResult> locals(threads);
    for (int t = 0; t < threads; ++t) {
        pool.emplace_back(local_search_worker, cfg, t, &locals[t]);
    }
    for (auto& th : pool) th.join();

    std::printf("BEST uncovered=%d M=%zu\n", g_best.best_uncovered, g_best.best_code.size());
    if (!g_best.best_code.empty() && !cfg.out_path.empty()) save_code(cfg.out_path, g_best.best_code);
    return g_best.best_uncovered == 0 ? 0 : 1;
}
