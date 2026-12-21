// Wave 26D scanner: F2 zero-set structure and F3 origin degree.
// g++ -O3 -std=c++17 scan.cpp -o scan
#include <algorithm>
#include <cmath>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

using u32 = uint32_t;
using u64 = uint64_t;

static inline int pc(u32 x) { return __builtin_popcount(x); }

static double now_sec(const std::chrono::steady_clock::time_point& t0) {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

struct Poly {
    int N = 0, deg = 0;
    std::vector<u32> mons;
};

static int eval2(const Poly& q, u32 x) {
    int v = 0;
    for (u32 m : q.mons)
        if ((x & m) == m) v ^= 1;
    return v;
}

static Poly random_poly(int N, int d, std::mt19937& rng) {
    Poly q; q.N = N; q.deg = d;
    std::bernoulli_distribution bit(0.5);
    for (u32 m = 1; m < (1u << N); ++m)
        if (pc(m) <= d && bit(rng)) q.mons.push_back(m);
    return q;
}

static Poly repo_matching(int pairs) {
    // q = sum x_i + sum pair products, the repo witness matchingQ.
    Poly q; q.N = 2 * pairs; q.deg = 2;
    for (int i = 0; i < q.N; ++i) q.mons.push_back(1u << i);
    for (int i = 0; i < pairs; ++i) q.mons.push_back((1u << (2 * i)) | (1u << (2 * i + 1)));
    return q;
}

static Poly two_block(int half) {
    Poly q; q.N = 2 * half; q.deg = 2;
    std::vector<int> c(1u << q.N, 0);
    auto add = [&](u32 m) { c[m] ^= 1; };
    for (int i = 0; i < half; ++i) add(1u << i);
    for (int j = 0; j < half; ++j) add(1u << (half + j));
    for (int i = 0; i < half; ++i)
        for (int j = 0; j < half; ++j)
            add((1u << i) | (1u << (half + j)));
    for (u32 m = 1; m < (1u << q.N); ++m) if (c[m]) q.mons.push_back(m);
    return q;
}

static Poly e123(int N) {
    Poly q; q.N = N; q.deg = 3;
    for (u32 m = 1; m < (1u << N); ++m)
        if (pc(m) >= 1 && pc(m) <= 3) q.mons.push_back(m);
    return q;
}

static Poly ed(int N, int d) {
    Poly q; q.N = N; q.deg = d;
    for (u32 m = 1; m < (1u << N); ++m) if (pc(m) == d) q.mons.push_back(m);
    return q;
}

struct Zeros {
    int N = 0;
    u32 U = 0;
    std::vector<uint8_t> inZ;
    std::vector<u32> pts;
};

static Zeros zeros_of(const Poly& q) {
    Zeros Z; Z.N = q.N; Z.U = 1u << q.N;
    Z.inZ.assign(Z.U, 0);
    for (u32 x = 0; x < Z.U; ++x) if (eval2(q, x) == 0) {
        Z.inZ[x] = 1; Z.pts.push_back(x);
    }
    return Z;
}

static int binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return (int)r;
}

static int ct_sum(int d, int k) {
    int s = 0;
    for (int j = 0; j < d; ++j) s += (d - j) * binom(k, j);
    return s;
}
static int ct_dim(int N, int d) {
    for (int m = 0; m <= N; ++m) if (N <= m + ct_sum(d, m)) return m;
    return N;
}
static int tb_budget(int d, int k) {
    int s = k;
    for (int i = 1; i <= d; ++i) s += (d + 1 - i) * binom(k, i);
    return s;
}
static int tb_k(int N, int d) {
    int best = 0;
    for (int k = 1; k <= N; ++k) {
        if (tb_budget(d, k) <= N) best = k; else break;
    }
    return best;
}

static bool span_closed(const Zeros& Z, const std::vector<u32>& span, u32 v) {
    for (u32 s : span) if (!Z.inZ[s ^ v]) return false;
    return true;
}

static int greedy_subspace(const Zeros& Z, int restarts, std::mt19937& rng) {
    int best = 0;
    std::vector<u32> cand = Z.pts;
    for (int r = 0; r < restarts; ++r) {
        std::shuffle(cand.begin(), cand.end(), rng);
        std::vector<u32> span{0};
        std::vector<uint8_t> seen(Z.U, 0); seen[0] = 1;
        int dim = 0;
        for (u32 v : cand) {
            if (!v || seen[v]) continue;
            if (!span_closed(Z, span, v)) continue;
            size_t old = span.size();
            for (size_t i = 0; i < old; ++i) {
                u32 y = span[i] ^ v;
                span.push_back(y); seen[y] = 1;
            }
            ++dim;
        }
        best = std::max(best, dim);
    }
    return best;
}

static int exact_subspace(const Zeros& Z, u64 node_limit, bool& exhausted) {
    int best = 0; u64 nodes = 0; exhausted = true;
    std::vector<u32> pts;
    for (u32 x : Z.pts) if (x) pts.push_back(x);
    std::vector<u32> span{0};
    std::vector<uint8_t> inspan(Z.U, 0); inspan[0] = 1;
    auto dfs = [&](auto&& self, int start, int dim) -> void {
        if (nodes >= node_limit) { exhausted = false; return; }
        ++nodes;
        best = std::max(best, dim);
        for (int i = start; i < (int)pts.size(); ++i) {
            u32 v = pts[i];
            if (inspan[v]) continue;
            if (!span_closed(Z, span, v)) continue;
            size_t old = span.size();
            for (size_t t = 0; t < old; ++t) {
                u32 y = span[t] ^ v;
                span.push_back(y); inspan[y] = 1;
            }
            self(self, i + 1, dim + 1);
            for (size_t t = old; t < span.size(); ++t) inspan[span[t]] = 0;
            span.resize(old);
            if (!exhausted) return;
        }
    };
    dfs(dfs, 0, 0);
    return best;
}

static bool block_ok(const Zeros& Z, const std::vector<u32>& blocks, u32 nxt) {
    int k = (int)blocks.size();
    for (u32 s = 0; s < (1u << k); ++s) {
        u32 x = nxt;
        for (int i = 0; i < k; ++i) if (s & (1u << i)) x |= blocks[i];
        if (!Z.inZ[x]) return false;
    }
    return true;
}

static int greedy_blocks(const Zeros& Z, int restarts, std::mt19937& rng) {
    int best = 0;
    std::vector<int> coords(Z.N);
    std::iota(coords.begin(), coords.end(), 0);
    for (int r = 0; r < restarts; ++r) {
        std::shuffle(coords.begin(), coords.end(), rng);
        std::vector<u32> blocks;
        u32 used = 0;
        bool moved = true;
        while (moved) {
            moved = false;
            std::vector<int> free;
            for (int c : coords) if (((used >> c) & 1) == 0) free.push_back(c);
            int maxsz = std::min<int>((int)free.size(), 6);
            bool found = false;
            for (int sz = 1; sz <= maxsz && !found; ++sz) {
                std::vector<int> idx(sz);
                std::iota(idx.begin(), idx.end(), 0);
                while (true) {
                    u32 mask = 0;
                    for (int t = 0; t < sz; ++t) mask |= 1u << free[idx[t]];
                    if (block_ok(Z, blocks, mask)) {
                        blocks.push_back(mask); used |= mask;
                        found = moved = true; break;
                    }
                    int p = sz - 1;
                    while (p >= 0 && idx[p] == (int)free.size() - sz + p) --p;
                    if (p < 0) break;
                    ++idx[p];
                    for (int t = p + 1; t < sz; ++t) idx[t] = idx[t - 1] + 1;
                }
            }
        }
        best = std::max(best, (int)blocks.size());
    }
    return best;
}

static int exact_blocks(const Zeros& Z, u64 node_limit, bool& exhausted) {
    int best = 0; u64 nodes = 0; exhausted = true;
    std::vector<u32> blocks;
    auto dfs = [&](auto&& self, u32 used) -> void {
        if (nodes >= node_limit) { exhausted = false; return; }
        ++nodes;
        best = std::max(best, (int)blocks.size());
        std::vector<int> free;
        for (int i = 0; i < Z.N; ++i) if (((used >> i) & 1) == 0) free.push_back(i);
        u32 min_mask = blocks.empty() ? 0 : blocks.back();
        int F = (int)free.size();
        for (int sz = 1; sz <= F; ++sz) {
            std::vector<int> idx(sz);
            std::iota(idx.begin(), idx.end(), 0);
            while (true) {
                u32 mask = 0;
                for (int t = 0; t < sz; ++t) mask |= 1u << free[idx[t]];
                if (mask > min_mask && block_ok(Z, blocks, mask)) {
                    blocks.push_back(mask);
                    self(self, used | mask);
                    blocks.pop_back();
                    if (!exhausted) return;
                }
                int p = sz - 1;
                while (p >= 0 && idx[p] == F - sz + p) --p;
                if (p < 0) break;
                ++idx[p];
                for (int t = p + 1; t < sz; ++t) idx[t] = idx[t - 1] + 1;
            }
        }
    };
    dfs(dfs, 0);
    return best;
}

static int greedy_sunflower(const Zeros& Z) {
    int best = 0;
    std::vector<u32> cores{0};
    for (u32 x : Z.pts) {
        if (cores.size() >= 48) break;
        if (x) cores.push_back(x);
    }
    for (u32 C : cores) {
        u32 used = 0; int petals = 0;
        for (u32 x : Z.pts) {
            if ((x & C) != C) continue;
            u32 p = x ^ C;
            if (!p || (p & C) || (p & used)) continue;
            ++petals; used |= p;
        }
        best = std::max(best, petals);
    }
    return best;
}

// Origin degree over F3 by dual elimination:
// exists mu on Z with mu(0)=1 and all monomial moments of degree <= K zero
// iff origin degree > K.
static int origin_degree(const Zeros& Z, int maxK) {
    const int P = (int)Z.pts.size();
    // Build moment matrix incrementally by degree. Rows = monomials, cols = points.
    // We Gaussian-eliminate the dual system: M mu = 0, mu(origin)=1.
    // Equivalent primal test is expensive; dual is: the origin column is not
    // in the span of the other constraints... Standard:
    // origin degree <= K iff the target vector e_0 is in the row-span of
    // monomial evaluation rows of degree <= K.
    std::vector<int> piv_row(P, -1);
    std::vector<std::vector<uint8_t>> basis;
    auto reduce = [&](std::vector<uint8_t>& row) {
        for (int col = 0; col < P; ++col) {
            uint8_t f = row[col];
            if (!f) continue;
            int pr = piv_row[col];
            if (pr < 0) continue;
            const auto& b = basis[pr];
            if (f == 1) {
                for (int j = col; j < P; ++j) if (b[j]) row[j] = (uint8_t)((row[j] + 3 - b[j]) % 3);
            } else {
                for (int j = col; j < P; ++j) if (b[j]) row[j] = (uint8_t)((row[j] + b[j]) % 3);
            }
        }
    };
    int origin = -1;
    for (int i = 0; i < P; ++i) if (Z.pts[i] == 0) origin = i;
    auto target_in_span = [&]() {
        std::vector<uint8_t> t(P, 0); t[origin] = 1;
        reduce(t);
        for (uint8_t v : t) if (v) return false;
        return true;
    };
    for (int K = 0; K <= maxK; ++K) {
        u32 lim = Z.U;
        for (u32 m = 0; m < lim; ++m) {
            if (pc(m) != K) continue;
            std::vector<uint8_t> row(P);
            for (int i = 0; i < P; ++i) row[i] = ((Z.pts[i] & m) == m) ? 1 : 0;
            reduce(row);
            int piv = -1;
            for (int j = 0; j < P; ++j) if (row[j]) { piv = j; break; }
            if (piv >= 0) {
                if (row[piv] == 2) for (int j = piv; j < P; ++j) row[j] = (uint8_t)((2 * row[j]) % 3);
                piv_row[piv] = (int)basis.size();
                basis.push_back(std::move(row));
            }
        }
        if (target_in_span()) return K;
    }
    return maxK + 1;
}

static int eval_matchingF(u32 x) {
    int s = 0;
    for (int i = 0; i < 10; ++i) if (x & (1u << i)) s += 1;
    for (int i = 0; i < 5; ++i) if ((x & (1u << (2 * i))) && (x & (1u << (2 * i + 1)))) s += 2;
    return s % 3;
}
static int eval_twoblockF(u32 x) {
    auto w2 = [&](u32 mask) {
        int w = pc(x & mask); return (w * w) % 3;
    };
    return (w2(0x1F) + w2(0x3E0)) % 3;
}
static int eval_e123F(int N, u32 x) {
    // F = 2 e2 + e3. On weight w: 2*C(w,2) + C(w,3) mod 3.
    int w = pc(x);
    long long e2 = 1LL * w * (w - 1) / 2;
    long long e3 = 1LL * w * (w - 1) * (w - 2) / 6;
    int v = (int)((2 * e2 + e3) % 3);
    if (v < 0) v += 3;
    (void)N;
    return v;
}

static bool weak_or_F(const Zeros& Z, int (*F)(u32)) {
    for (u32 x : Z.pts) if (x && F(x) == 0) return false;
    return Z.inZ[0];
}

// Search for a degree-<=2 polynomial image of an m-cube inside Z.
// phi_i(y) = linear form, optionally plus a small set of quadratic terms.
// We only test coordinate-linear embeddings and quadratic perturbations of
// the form y_a y_b added onto unused coordinates. Returns largest m found.
static int quadratic_image_dim(const Zeros& Z, const Poly& q) {
    int best = 0;
    // Linear embeddings: pick m independent coordinate images = standard basis,
    // already covered by coordinate cubes. Here test maps
    // y |-> (y, quad(y)) style graphs of degree 2, dimension m, ambient N.
    for (int m = 1; m <= std::min(Z.N - 1, 6); ++m) {
        // Graph of one quadratic monomial: extra coordinate = y0*y1, others = yi.
        if (m + 1 > Z.N) break;
        bool ok = true;
        for (u32 y = 0; y < (1u << m); ++y) {
            u32 x = y; // low m bits
            if (m >= 2 && (y & 1u) && (y & 2u)) x |= 1u << m;
            if (!Z.inZ[x]) { ok = false; break; }
        }
        if (ok) best = std::max(best, m);
        // Also the full parity graph: extra bit = parity of y, degree 1, skip.
    }
    (void)q;
    return best;
}

struct Row {
    std::string name;
    int N, d, z, sub, sub_ex, blk, blk_ex, sun, odeg, qimg, ct, tbk;
};

static void emit(const Row& r) {
    std::printf("ROW name=%s N=%d d=%d z=%d sub=%d subex=%d blk=%d blkex=%d sun=%d odeg=%d qimg=%d ct=%d tbk=%d\n",
                r.name.c_str(), r.N, r.d, r.z, r.sub, r.sub_ex, r.blk, r.blk_ex,
                r.sun, r.odeg, r.qimg, r.ct, r.tbk);
    std::fflush(stdout);
}

int main() {
    auto t0 = std::chrono::steady_clock::now();
    const double CAP = 165.0;
    std::mt19937 rng(20261221);
    std::printf("WAVE26D_SCAN begin\n");

    auto scan = [&](const std::string& name, const Poly& q, bool ex_sub, bool ex_blk, bool odeg) {
        if (now_sec(t0) > CAP) { std::printf("TIME_CAP %s\n", name.c_str()); return; }
        Zeros Z = zeros_of(q);
        Row r;
        r.name = name; r.N = q.N; r.d = q.deg; r.z = (int)Z.pts.size();
        r.sub = greedy_subspace(Z, 16, rng);
        r.blk = greedy_blocks(Z, 12, rng);
        r.sun = greedy_sunflower(Z);
        r.qimg = quadratic_image_dim(Z, q);
        r.ct = ct_dim(q.N, q.deg);
        r.tbk = tb_k(q.N, q.deg);
        r.sub_ex = -1; r.blk_ex = -1; r.odeg = -1;
        if (ex_sub && q.N <= 10) {
            bool exh = false;
            r.sub_ex = exact_subspace(Z, 4000000, exh);
            if (!exh) r.sub_ex = -2; // incomplete
            else r.sub = std::max(r.sub, r.sub_ex);
        }
        if (ex_blk && q.N <= 12) {
            bool exh = false;
            r.blk_ex = exact_blocks(Z, 800000, exh);
            if (!exh) r.blk_ex = -2;
            else r.blk = std::max(r.blk, r.blk_ex);
        }
        if (odeg && q.N <= 12 && (int)Z.pts.size() <= 2200) {
            r.odeg = origin_degree(Z, std::min(q.N, 8));
        }
        emit(r);
    };

    // Witness integrity.
    {
        Poly q = repo_matching(5);
        Zeros Z = zeros_of(q);
        bool ok = true;
        for (u32 x : Z.pts) if (x && eval_matchingF(x) == 0) ok = false;
        std::printf("WITNESS matchingQ N=10 weakOR=%d z=%zu\n", (int)ok, Z.pts.size());
        if (!ok) return 1;
    }
    {
        Poly q = two_block(5);
        Zeros Z = zeros_of(q);
        bool ok = true;
        for (u32 x : Z.pts) if (x && eval_twoblockF(x) == 0) ok = false;
        std::printf("WITNESS twoblock N=10 weakOR=%d z=%zu\n", (int)ok, Z.pts.size());
        if (!ok) return 1;
    }
    {
        Poly q = e123(27);
        // weight formula check plus partner
        int z = 0; bool ok = true;
        for (u32 x = 0; x < (1u << 27); ++x) {
            int w = pc(x);
            int qv = (w + binom(w, 2) + binom(w, 3)) & 1;
            // e1+e2+e3 evaluation equals that only if every monomial of size<=3 has coeff 1.
            // Direct ANF is too heavy here; verify formula against ANF on random points.
            if (qv == 0) ++z;
            if (x && qv == 0 && eval_e123F(27, x) == 0) ok = false;
        }
        // Spot-check ANF vs formula.
        Poly qq = e123(12);
        for (u32 x = 0; x < (1u << 12); ++x) {
            int w = pc(x);
            int qv = (w + binom(w, 2) + binom(w, 3)) & 1;
            if (eval2(qq, x) != qv) { std::printf("FAIL e123 formula\n"); return 1; }
        }
        std::printf("WITNESS e123 N=27 weakOR=%d z=%d\n", (int)ok, z);
        if (!ok) return 1;
    }

    scan("matching10", repo_matching(5), true, true, true);
    scan("twoblock10", two_block(5), true, true, true);
    scan("e2_10", ed(10, 2), true, true, true);
    scan("e3_10", ed(10, 3), true, true, true);
    scan("e123_10", e123(10), true, true, true);
    scan("e123_12", e123(12), false, true, true);
    scan("e123_16", e123(16), false, false, false);

    for (int N : {8, 9, 10}) {
        for (int d : {2, 3}) {
            int samples = (N == 10 ? 8 : 6);
            for (int s = 0; s < samples; ++s) {
                Poly q = random_poly(N, d, rng);
                if (q.mons.empty()) { --s; continue; }
                char buf[64];
                std::snprintf(buf, sizeof(buf), "rand_N%d_d%d_s%d", N, d, s);
                scan(buf, q, N <= 10, true, true);
            }
        }
    }
    for (int d : {2, 3, 4}) {
        for (int s = 0; s < 4; ++s) {
            Poly q = random_poly(12, d, rng);
            char buf[64];
            std::snprintf(buf, sizeof(buf), "rand_N12_d%d_s%d", d, s);
            scan(buf, q, false, true, true);
        }
    }
    for (int N : {14, 16}) {
        for (int d : {3, 4}) {
            Poly q = random_poly(N, d, rng);
            char buf[64];
            std::snprintf(buf, sizeof(buf), "rand_N%d_d%d", N, d);
            scan(buf, q, false, N <= 12, false);
        }
    }

    // N=27 symmetric structure, greedy only, sampled candidates for subspace.
    if (now_sec(t0) < CAP) {
        Zeros Z; Z.N = 27; Z.U = 1u << 27; Z.inZ.assign(Z.U, 0);
        for (u32 x = 0; x < Z.U; ++x) {
            int w = pc(x);
            if (((w + binom(w, 2) + binom(w, 3)) & 1) == 0) {
                Z.inZ[x] = 1; Z.pts.push_back(x);
            }
        }
        // Subspace greedy on a shuffled prefix of zeros to stay in time.
        std::mt19937 rng2(7);
        std::vector<u32> cand = Z.pts;
        std::shuffle(cand.begin(), cand.end(), rng2);
        if (cand.size() > 20000) cand.resize(20000);
        int sub = 0;
        {
            std::vector<u32> span{0};
            std::unordered_set<u32> seen; seen.insert(0);
            for (u32 v : cand) {
                if (!v || seen.count(v)) continue;
                bool ok = true;
                for (u32 s : span) if (!Z.inZ[s ^ v]) { ok = false; break; }
                if (!ok) continue;
                size_t old = span.size();
                for (size_t i = 0; i < old; ++i) {
                    u32 y = span[i] ^ v;
                    span.push_back(y); seen.insert(y);
                }
                ++sub;
                if (sub >= 16) break;
            }
        }
        int blk = greedy_blocks(Z, 4, rng2);
        int sun = 0;
        {
            u32 used = 0; 
            for (u32 x : cand) {
                if (!x || (x & used)) continue;
                ++sun; used |= x;
            }
        }
        // 4-divisible weights: seven disjoint 4-blocks exist at N=28, at N=27 six.
        int coord = 0;
        for (int m = 1; m <= 8; ++m) {
            bool ok = true;
            for (u32 s = 0; s < (1u << m); ++s) {
                int w = pc(s);
                if (((w + binom(w, 2) + binom(w, 3)) & 1) != 0) { ok = false; break; }
            }
            if (ok) coord = m; else break;
        }
        std::printf("SYM27 z=%zu sub_lb_sample=%d blk_lb=%d sun_sample=%d coord_prefix=%d ct=%d tbk=%d\n",
                    Z.pts.size(), sub, blk, sun, coord, ct_dim(27, 3), tb_k(27, 3));
    }

    std::printf("SCALE_TABLE\n");
    for (int d = 2; d <= 10; ++d) {
        long long N = 1LL * d * (1 << d);
        int ct = ct_dim((int)N, d);
        int tk = tb_k((int)std::min<long long>(N, 30), d); // tb_k loops to N; cap display for large N
        // recompute tb_k carefully for N up to 10240: budget uses binom(k,i), k~d small
        tk = 0;
        for (int k = 1; k <= 40; ++k) {
            // tb_budget may overflow int binom for large k; k<=40 ok for these d
            long long s = k;
            for (int i = 1; i <= d; ++i) {
                // binom(k,i)
                long long c = 1;
                for (int t = 1; t <= i; ++t) c = c * (k - i + t) / t;
                s += 1LL * (d + 1 - i) * c;
            }
            if (s <= N) tk = k; else break;
        }
        // counting threshold
        long double rhs = 0;
        for (int j = 0; j <= 2 * d; ++j) {
            long double c = 1;
            for (int t = 1; t <= j; ++t) c = c * (long double)(N - j + t) / t;
            rhs += c;
        }
        int need = 0;
        if (rhs > 0) need = (int)std::floor(std::log2(rhs)) + 1;
        std::printf("SCALE d=%d N=%lld ct_dim=%d tb_k=%d count_need_m=%d two_d=%d\n",
                    d, N, ct, tk, need, 2 * d);
    }

    std::printf("ELAPSED %.3f\n", now_sec(t0));
    std::printf("WAVE26D_SCAN end\n");
    return 0;
}
