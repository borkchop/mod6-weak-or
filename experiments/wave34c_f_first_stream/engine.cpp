/* Wave 34C: structured F-first streaming F_2 elimination.
 *
 * For a fixed ternary polynomial F of degree <= d with F(0)=0, stream
 * every nonzero Boolean zero x of F into an incremental F_2 row-echelon
 * basis whose columns are the degree-1..d monomials.  Each zero demands
 * q(x)=1.  Early-abort on 0=1 and extract a minimal odd dual subset.
 *
 * Build: g++ -O3 -march=native -std=c++17 -o engine engine.cpp
 */
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <utility>
#include <vector>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

using u32 = uint32_t;
using u64 = uint64_t;
using Clock = std::chrono::steady_clock;

static int gN = 0, gD = 0, gM = 0, gWords = 0;
static int gC[8];          /* C(N,k) */
static int gOff[8];        /* column offset of degree k */
static std::vector<u32> gMono; /* monomial masks, length gM */
static int gPair[40][40];
static int gTrip[40][40][40];
static std::vector<int> gQuad; /* 40^4 */

static Clock::time_point gDeadline;
static bool timed_out() { return Clock::now() >= gDeadline; }

static int popc(u32 x) { return __builtin_popcount(x); }
static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

/* colex rank of a k-subset given as sorted bits b[0]<...<b[k-1] */
static int colex_rank(const int *b, int k) {
    int r = 0;
    for (int i = 0; i < k; i++) r += binom(b[i], i + 1);
    return r;
}

static void build_monomials(int N, int D) {
    gN = N;
    gD = D;
    gOff[0] = 0;
    gC[0] = 1;
    for (int k = 1; k <= D; k++) {
        gC[k] = binom(N, k);
        gOff[k] = gOff[k - 1] + (k == 1 ? 0 : gC[k - 1]);
    }
    /* Offsets: degree 1 starts at 0. */
    gOff[1] = 0;
    for (int k = 2; k <= D; k++) gOff[k] = gOff[k - 1] + gC[k - 1];
    gM = 0;
    for (int k = 1; k <= D; k++) gM += gC[k];
    gWords = (gM + 63) / 64;
    gMono.assign(gM, 0);
    /* enumerate combinations in colex order so rank matches index */
    std::vector<int> b(D);
    for (int k = 1; k <= D; k++) {
        for (int i = 0; i < k; i++) b[i] = i;
        for (;;) {
            u32 mask = 0;
            for (int i = 0; i < k; i++) mask |= 1u << b[i];
            int idx = gOff[k] + colex_rank(b.data(), k);
            gMono[idx] = mask;
            if (k == 2) gPair[b[0]][b[1]] = gPair[b[1]][b[0]] = idx;
            if (k == 3) {
                int p[3] = {b[0], b[1], b[2]};
                do {
                    gTrip[p[0]][p[1]][p[2]] = idx;
                } while (std::next_permutation(p, p + 3));
            }
            if (k == 4) {
                if (gQuad.empty()) gQuad.assign(40 * 40 * 40 * 40, -1);
                int p[4] = {b[0], b[1], b[2], b[3]};
                do {
                    gQuad[((p[0] * 40 + p[1]) * 40 + p[2]) * 40 + p[3]] = idx;
                } while (std::next_permutation(p, p + 4));
            }
            int t = k - 1;
            while (t >= 0 && b[t] == N - k + t) t--;
            if (t < 0) break;
            b[t]++;
            for (int i = t + 1; i < k; i++) b[i] = b[i - 1] + 1;
        }
    }
}

struct PolyF3 {
    int N = 0, D = 0;
    std::vector<int> lin, quad, cub, quart; /* colex, values 0,1,2 */
    void init(int n, int d) {
        N = n;
        D = d;
        lin.assign(n, 0);
        quad.assign(binom(n, 2), 0);
        cub.assign(d >= 3 ? binom(n, 3) : 0, 0);
        quart.assign(d >= 4 ? binom(n, 4) : 0, 0);
    }
    int &Q(int i, int j) {
        if (i > j) std::swap(i, j);
        int b[2] = {i, j};
        return quad[colex_rank(b, 2)];
    }
    int &C3(int i, int j, int k) {
        int b[3] = {i, j, k};
        std::sort(b, b + 3);
        return cub[colex_rank(b, 3)];
    }
    int &C4(int i, int j, int k, int l) {
        int b[4] = {i, j, k, l};
        std::sort(b, b + 4);
        return quart[colex_rank(b, 4)];
    }
    int eval_mask(u32 x) const {
        int s = 0;
        u32 y = x;
        while (y) {
            int i = __builtin_ctz(y);
            y &= y - 1;
            s += lin[i];
        }
        if (D >= 2) {
            for (int i = 0; i < N; i++) if ((x >> i) & 1)
                for (int j = i + 1; j < N; j++) if ((x >> j) & 1)
                    s += Qconst(i, j);
        }
        if (D >= 3) {
            for (int i = 0; i < N; i++) if ((x >> i) & 1)
                for (int j = i + 1; j < N; j++) if ((x >> j) & 1)
                    for (int k = j + 1; k < N; k++) if ((x >> k) & 1)
                        s += C3const(i, j, k);
        }
        if (D >= 4) {
            for (int i = 0; i < N; i++) if ((x >> i) & 1)
                for (int j = i + 1; j < N; j++) if ((x >> j) & 1)
                    for (int k = j + 1; k < N; k++) if ((x >> k) & 1)
                        for (int l = k + 1; l < N; l++) if ((x >> l) & 1)
                            s += C4const(i, j, k, l);
        }
        return mod3(s);
    }
    int Qconst(int i, int j) const {
        if (i > j) std::swap(i, j);
        int b[2] = {i, j};
        return quad[colex_rank(b, 2)];
    }
    int C3const(int i, int j, int k) const {
        int b[3] = {i, j, k};
        std::sort(b, b + 3);
        return cub[colex_rank(b, 3)];
    }
    int C4const(int i, int j, int k, int l) const {
        int b[4] = {i, j, k, l};
        std::sort(b, b + 4);
        return quart[colex_rank(b, 4)];
    }
    bool is_zero() const {
        for (int v : lin) if (v) return false;
        for (int v : quad) if (v) return false;
        for (int v : cub) if (v) return false;
        for (int v : quart) if (v) return false;
        return true;
    }
    bool is_symmetric() const {
        auto same = [](const std::vector<int> &a) {
            for (size_t i = 1; i < a.size(); i++) if (a[i] != a[0]) return false;
            return true;
        };
        if (!same(lin) || !same(quad)) return false;
        if (D >= 3 && !same(cub)) return false;
        if (D >= 4 && !same(quart)) return false;
        return true;
    }
};

struct Bits {
    std::vector<u64> w;
    u32 rhs = 0;
    void init(int words) {
        w.assign(words, 0);
        rhs = 0;
    }
    void clear() {
        std::fill(w.begin(), w.end(), 0);
        rhs = 0;
    }
    void set(int i) { w[i >> 6] |= 1ull << (i & 63); }
    int get(int i) const { return (int)((w[i >> 6] >> (i & 63)) & 1ull); }
    bool empty_left() const {
        for (u64 x : w) if (x) return false;
        return true;
    }
    int lowest() const {
        for (int i = 0; i < (int)w.size(); i++)
            if (w[i]) return (i << 6) + __builtin_ctzll(w[i]);
        return -1;
    }
    void xor_with(const Bits &o) {
        size_t n = w.size();
        size_t i = 0;
#if defined(__AVX2__)
        for (; i + 4 <= n; i += 4) {
            __m256i a = _mm256_loadu_si256((const __m256i *)&w[i]);
            __m256i b = _mm256_loadu_si256((const __m256i *)&o.w[i]);
            _mm256_storeu_si256((__m256i *)&w[i], _mm256_xor_si256(a, b));
        }
#endif
        for (; i < n; i++) w[i] ^= o.w[i];
        rhs ^= o.rhs;
    }
};

static void fill_eval_row(u32 x, Bits &row) {
    row.clear();
    row.rhs = 1;
    /* degree 1 */
    u32 y = x;
    int bits[64];
    int wt = 0;
    while (y) {
        bits[wt++] = __builtin_ctz(y);
        y &= y - 1;
    }
    for (int a = 0; a < wt; a++) row.set(gOff[1] + bits[a]);
    if (gD >= 2) {
        for (int a = 0; a < wt; a++)
            for (int b = a + 1; b < wt; b++) row.set(gPair[bits[a]][bits[b]]);
    }
    if (gD >= 3) {
        for (int a = 0; a < wt; a++)
            for (int b = a + 1; b < wt; b++)
                for (int c = b + 1; c < wt; c++)
                    row.set(gTrip[bits[a]][bits[b]][bits[c]]);
    }
    if (gD >= 4) {
        for (int a = 0; a < wt; a++)
            for (int b = a + 1; b < wt; b++)
                for (int c = b + 1; c < wt; c++)
                    for (int d = c + 1; d < wt; d++)
                        row.set(gQuad[((bits[a] * 40 + bits[b]) * 40 + bits[c]) * 40 + bits[d]]);
    }
}

struct Basis {
    int words = 0, m = 0, rank = 0;
    std::vector<Bits> row;
    std::vector<int> piv;     /* pivot column -> basis index, or -1 */
    std::vector<int> pivcol;  /* basis index -> pivot column */
    /* combination tracking: optional */
    bool track = false;
    int tracked = 0; /* number of original equations seen */
    std::vector<std::vector<u64>> comb; /* comb[basis][word] */
    std::vector<u64> last_comb;         /* combination that produced 0=1 */
    Bits tmp;
    static const int BK = 8;
    std::vector<u64> blk; /* flat [block][mask][word] */
    std::vector<u32> blk_rhs;

    void init(int M, int W, bool tr) {
        m = M;
        words = W;
        rank = 0;
        track = tr;
        tracked = 0;
        row.clear();
        piv.assign(M, -1);
        pivcol.clear();
        comb.clear();
        last_comb.clear();
        tmp.init(W);
        blk.clear();
        blk_rhs.clear();
    }

    u64 *blk_ptr(int b, int mask) {
        return &blk[((size_t)b * (1 << BK) + mask) * words];
    }

    void xor_ptr(Bits &v, const u64 *src, u32 rhs) {
        size_t n = (size_t)words;
        size_t i = 0;
#if defined(__AVX2__)
        for (; i + 4 <= n; i += 4) {
            __m256i a = _mm256_loadu_si256((const __m256i *)&v.w[i]);
            __m256i b = _mm256_loadu_si256((const __m256i *)&src[i]);
            _mm256_storeu_si256((__m256i *)&v.w[i], _mm256_xor_si256(a, b));
        }
#endif
        for (; i < n; i++) v.w[i] ^= src[i];
        v.rhs ^= rhs;
    }

    void rebuild_block(int b) {
        int base = b * BK;
        int lim = std::min(BK, rank - base);
        u64 *z = blk_ptr(b, 0);
        std::memset(z, 0, (size_t)words * 8);
        blk_rhs[b * (1 << BK)] = 0;
        for (int mask = 1; mask < (1 << lim); mask++) {
            int bit = __builtin_ctz(mask);
            u64 *dst = blk_ptr(b, mask);
            u64 *src = blk_ptr(b, mask ^ (1 << bit));
            const Bits &rw = row[base + bit];
            for (int w = 0; w < words; w++) dst[w] = src[w] ^ rw.w[w];
            blk_rhs[b * (1 << BK) + mask] = blk_rhs[b * (1 << BK) + (mask ^ (1 << bit))] ^ rw.rhs;
        }
        for (int mask = (1 << lim); mask < (1 << BK); mask++) {
            std::memset(blk_ptr(b, mask), 0, (size_t)words * 8);
            blk_rhs[b * (1 << BK) + mask] = 0;
        }
    }

    void ensure_blocks() {
        if (track) return;
        int nb = (rank + BK - 1) / BK;
        size_t need = (size_t)nb * (1 << BK) * words;
        if (blk.size() < need) {
            blk.resize(need, 0);
            blk_rhs.resize((size_t)nb * (1 << BK), 0);
        }
    }

    void rebuild_blocks() {
        if (track) return;
        ensure_blocks();
        int nb = (rank + BK - 1) / BK;
        for (int b = 0; b < nb; b++) rebuild_block(b);
    }

    /* After basis row `idx` is XORed with `delta`, patch that block's combos. */
    void patch_block_row(int idx, const Bits &delta) {
        if (track || blk.empty()) return;
        int b = idx / BK;
        int bit = idx % BK;
        for (int mask = 0; mask < (1 << BK); mask++) if (mask & (1 << bit)) {
            u64 *dst = blk_ptr(b, mask);
            for (int w = 0; w < words; w++) dst[w] ^= delta.w[w];
            blk_rhs[b * (1 << BK) + mask] ^= delta.rhs;
        }
    }

    void reduce_row(Bits &v, std::vector<u64> *c) {
        if (!track && rank >= BK && !blk.empty()) {
            int nb = (rank + BK - 1) / BK;
            for (int b = 0; b < nb; b++) {
                int base = b * BK;
                int lim = std::min(BK, rank - base);
                int mask = 0;
                for (int j = 0; j < lim; j++)
                    if (v.get(pivcol[base + j])) mask |= 1 << j;
                if (mask) xor_ptr(v, blk_ptr(b, mask), blk_rhs[b * (1 << BK) + mask]);
            }
            return;
        }
        for (int i = 0; i < rank; i++) {
            int p = pivcol[i];
            if (v.get(p)) {
                v.xor_with(row[i]);
                if (c) comb_xor(*c, comb[i]);
            }
        }
    }

    void comb_xor(std::vector<u64> &a, const std::vector<u64> &b) {
        if (a.size() < b.size()) a.resize(b.size(), 0);
        for (size_t i = 0; i < b.size(); i++) a[i] ^= b[i];
    }
    void comb_set(std::vector<u64> &a, int i) {
        int w = i >> 6;
        if ((int)a.size() <= w) a.resize(w + 1, 0);
        a[w] |= 1ull << (i & 63);
    }

    /* returns 1 if inserted, 0 if redundant consistent, -1 if 0=1. */
    int insert(const Bits &in, int eq_id) {
        tmp = in;
        std::vector<u64> c;
        if (track) comb_set(c, eq_id);
        /* RREF: pivot decisions depend only on the current bits. */
        reduce_row(tmp, track ? &c : nullptr);
        if (tmp.empty_left()) {
            if (track) last_comb.swap(c);
            if (tmp.rhs) return -1;
            return 0;
        }
        int p = tmp.lowest();
        for (int i = 0; i < rank; i++) {
            if (row[i].get(p)) {
                row[i].xor_with(tmp);
                if (track) comb_xor(comb[i], c);
                else patch_block_row(i, tmp);
            }
        }
        piv[p] = rank;
        pivcol.push_back(p);
        row.push_back(tmp);
        if (track) comb.push_back(std::move(c));
        rank++;
        if (!track) {
            ensure_blocks();
            rebuild_block((rank - 1) / BK);
        }
        return 1;
    }

    /* Fresh RREF of the basis, then back-substitute free variables = 0. */
    void solve(std::vector<int> &q) const {
        std::vector<Bits> r;
        std::vector<int> pc;
        Bits t;
        t.init(words);
        for (int s = 0; s < rank; s++) {
            t = row[s];
            for (int i = 0; i < (int)r.size(); i++)
                if (t.get(pc[i])) t.xor_with(r[i]);
            if (t.empty_left()) continue;
            int p = t.lowest();
            for (int i = 0; i < (int)r.size(); i++)
                if (r[i].get(p)) r[i].xor_with(t);
            pc.push_back(p);
            r.push_back(t);
        }
        q.assign(m, 0);
        for (int i = 0; i < (int)r.size(); i++) {
            int p = pc[i];
            int s = r[i].rhs;
            for (int j = 0; j < m; j++)
                if (j != p && r[i].get(j)) s ^= q[j];
            q[p] = s;
        }
    }
};

static bool verify_capture_table(const PolyF3 &F, const std::vector<uint8_t> &tab,
                                 const std::vector<int> &q);

static int q_eval(const std::vector<int> &q, u32 x) {
    int bits[64];
    int wt = 0;
    u32 y = x;
    while (y) {
        bits[wt++] = __builtin_ctz(y);
        y &= y - 1;
    }
    int s = 0;
    for (int a = 0; a < wt; a++) s ^= q[gOff[1] + bits[a]];
    if (gD >= 2) {
        for (int a = 0; a < wt; a++)
            for (int b = a + 1; b < wt; b++) s ^= q[gPair[bits[a]][bits[b]]];
    }
    if (gD >= 3) {
        for (int a = 0; a < wt; a++)
            for (int b = a + 1; b < wt; b++)
                for (int c = b + 1; c < wt; c++)
                    s ^= q[gTrip[bits[a]][bits[b]][bits[c]]];
    }
    if (gD >= 4) {
        for (int a = 0; a < wt; a++)
            for (int b = a + 1; b < wt; b++)
                for (int c = b + 1; c < wt; c++)
                    for (int d = c + 1; d < wt; d++)
                        s ^= q[gQuad[((bits[a] * 40 + bits[b]) * 40 + bits[c]) * 40 + bits[d]]];
    }
    return s;
}

/* ---------- zeta transform evaluation table for N <= 28 ---------- */

static bool fill_zeta_table(const PolyF3 &F, std::vector<uint8_t> &tab) {
    if (F.N > 28) return false;
    u32 U = 1u << F.N;
    tab.assign(U, 0);
    for (int i = 0; i < F.N; i++) tab[1u << i] = (uint8_t)F.lin[i];
    if (F.D >= 2) {
        for (int i = 0; i < F.N; i++)
            for (int j = i + 1; j < F.N; j++)
                tab[(1u << i) | (1u << j)] = (uint8_t)F.Qconst(i, j);
    }
    if (F.D >= 3) {
        for (int i = 0; i < F.N; i++)
            for (int j = i + 1; j < F.N; j++)
                for (int k = j + 1; k < F.N; k++)
                    tab[(1u << i) | (1u << j) | (1u << k)] =
                        (uint8_t)F.C3const(i, j, k);
    }
    if (F.D >= 4) {
        for (int i = 0; i < F.N; i++)
            for (int j = i + 1; j < F.N; j++)
                for (int k = j + 1; k < F.N; k++)
                    for (int l = k + 1; l < F.N; l++)
                        tab[(1u << i) | (1u << j) | (1u << k) | (1u << l)] =
                            (uint8_t)F.C4const(i, j, k, l);
    }
    for (int b = 0; b < F.N; b++) {
        u32 bit = 1u << b;
        for (u32 m = 0; m < U; m++) {
            if (m & bit) {
                int v = tab[m] + tab[m ^ bit];
                tab[m] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
        }
        if ((b & 7) == 7 && timed_out()) return false;
    }
    return true;
}

/* Recursive Gray-style enumeration with derivative tower.
 * Used for N > 28, and as a cross-check.  Visits every point exactly once.
 * Callback: bool f(mask, Fvalue) -> false to abort walk.
 */
struct Tower {
    const PolyF3 *F;
    int N, D;
    int val;
    std::vector<int> d1;          /* N */
    std::vector<int> d2;          /* N*N, only i<j */
    std::vector<int> d3;          /* colex triples, current numeric 3rd diffs */
    /* For degree 4 we keep current 3rd mixed differences on triples. */
    int d2at(int i, int j) const {
        if (i > j) std::swap(i, j);
        return d2[i * N + j];
    }
    void d2set(int i, int j, int v) {
        if (i > j) std::swap(i, j);
        d2[i * N + j] = v;
    }
    int d3at(int i, int j, int k) const {
        int b[3] = {i, j, k};
        std::sort(b, b + 3);
        return d3[colex_rank(b, 3)];
    }
    void d3set(int i, int j, int k, int v) {
        int b[3] = {i, j, k};
        std::sort(b, b + 3);
        d3[colex_rank(b, 3)] = v;
    }
};

static void tower_init(Tower &T, const PolyF3 &F) {
    T.F = &F;
    T.N = F.N;
    T.D = F.D;
    T.val = 0;
    T.d1 = F.lin;
    T.d2.assign(F.N * F.N, 0);
    if (F.D >= 2) {
        for (int i = 0; i < F.N; i++)
            for (int j = i + 1; j < F.N; j++)
                T.d2[i * F.N + j] = F.Qconst(i, j);
    }
    T.d3.assign(F.D >= 3 ? binom(F.N, 3) : 0, 0);
    if (F.D >= 3) {
        for (int i = 0; i < F.N; i++)
            for (int j = i + 1; j < F.N; j++)
                for (int k = j + 1; k < F.N; k++)
                    T.d3set(i, j, k, F.C3const(i, j, k));
    }
}

/* Flip bit b at current point x (x is the value BEFORE the flip).
 * dir = +1 if 0->1, dir = -1 if 1->0.  Over F_3, -1 = 2.
 */
static void tower_flip(Tower &T, u32 x, int b) {
    int dir = ((x >> b) & 1) ? 2 : 1; /* multiply delta by 1 or 2 */
    auto addm = [&](int a, int delta) { return mod3(a + dir * delta); };
    T.val = addm(T.val, T.d1[b]);
    int N = T.N;
    if (T.D >= 2) {
        for (int i = 0; i < N; i++) if (i != b)
            T.d1[i] = addm(T.d1[i], T.d2at(i, b));
    }
    if (T.D >= 3) {
        for (int i = 0; i < N; i++) if (i != b)
            for (int j = i + 1; j < N; j++) if (j != b)
                T.d2set(i, j, addm(T.d2at(i, j), T.d3at(i, j, b)));
    }
    if (T.D >= 4) {
        /* third differences change by the constant quartic coefficients */
        for (int i = 0; i < N; i++) if (i != b)
            for (int j = i + 1; j < N; j++) if (j != b)
                for (int k = j + 1; k < N; k++) if (k != b)
                    T.d3set(i, j, k, addm(T.d3at(i, j, k), T.F->C4const(i, j, k, b)));
    }
}

template <class Fn>
static bool walk_gray(const PolyF3 &F, Fn fn, u64 max_points) {
    Tower T;
    tower_init(T, F);
    u32 x = 0;
    if (!fn(0, 0)) return true;
    u64 U = (F.N == 32) ? 0xffffffffull + 1 : (1ull << F.N); /* N<=37 */
    if (F.N >= 32) U = 1ull << F.N;
    u64 limit = U;
    if (max_points && max_points < limit) limit = max_points;
    for (u64 step = 1; step < limit; step++) {
        int b = __builtin_ctzll(step);
        tower_flip(T, x, b);
        x ^= 1u << b;
        if (!fn(x, T.val)) return true;
        if ((step & 0xfffff) == 0 && timed_out()) return false;
    }
    return limit == U;
}

/* ---------- dual extraction ---------- */

static void comb_to_ids(const std::vector<u64> &c, int M, std::vector<int> &ids) {
    ids.clear();
    for (int i = 0; i < M; i++) {
        int w = i >> 6;
        if (w < (int)c.size() && ((c[w] >> (i & 63)) & 1ull)) ids.push_back(i);
    }
}

static bool dual_ok(const PolyF3 &F, const std::vector<u32> &S) {
    if (S.size() % 2 == 0) return false;
    for (u32 x : S) {
        if (x == 0) return false;
        if (F.eval_mask(x) != 0) return false;
    }
    std::vector<int> par(gM, 0);
    Bits row;
    row.init(gWords);
    for (u32 x : S) {
        fill_eval_row(x, row);
        for (int i = 0; i < gM; i++) par[i] ^= row.get(i);
    }
    for (int i = 0; i < gM; i++) if (par[i]) return false;
    return true;
}

/* Extract a minimal odd dual: an odd circuit in the evaluation matroid. */
static std::vector<u32> minimize_dual(const PolyF3 &F, const std::vector<u32> &zeros,
                                     const std::vector<int> &ids) {
    std::vector<u32> S;
    for (int id : ids)
        if (id >= 0 && id < (int)zeros.size()) S.push_back(zeros[id]);
    if (!dual_ok(F, S)) return S;

    std::vector<u32> remain = S;
    for (int guard = 0; guard < 128 && remain.size() >= 3; guard++) {
        Basis B;
        B.init(gM, gWords, true);
        Bits row;
        row.init(gWords);
        std::vector<int> circuit_ids;
        int found = -1;
        for (int i = 0; i < (int)remain.size(); i++) {
            fill_eval_row(remain[i], row);
            row.rhs = 0; /* left-kernel dependence among evaluation vectors */
            int r = B.insert(row, i);
            if (r == 0) {
                comb_to_ids(B.last_comb, i + 1, circuit_ids);
                found = i;
                break;
            }
        }
        if (found < 0 || circuit_ids.empty()) break;

        std::vector<char> inC(remain.size(), 0);
        std::vector<u32> C;
        for (int id : circuit_ids) {
            if (id < 0 || id >= (int)remain.size()) continue;
            inC[id] = 1;
            C.push_back(remain[id]);
        }
        if ((int)C.size() % 2 == 1 && dual_ok(F, C)) return C;

        std::vector<u32> next;
        for (int i = 0; i < (int)remain.size(); i++)
            if (!inC[i]) next.push_back(remain[i]);
        if (next.size() == remain.size() || next.empty()) break;
        remain.swap(next);
        if ((int)remain.size() % 2 == 1 && dual_ok(F, remain)) S = remain;
        else break;
    }
    return S;
}

/* ---------- streaming elimination of one F ---------- */

enum { ST_CAPTURE = 1, ST_DUAL = 2, ST_TIMEOUT = 3, ST_INCOMPLETE = 4, ST_SKIP = 5 };

struct Result {
    int status = ST_SKIP;
    u64 zeros = 0;
    int rank = 0;
    std::vector<int> q;
    std::vector<u32> dual;
    std::string note;
};

static Result eliminate_table(const PolyF3 &F, const std::vector<uint8_t> &tab,
                              bool complete_expected) {
    Result R;
    u32 U = 1u << F.N;
    Basis B;
    B.init(gM, gWords, false);
    Bits row;
    row.init(gWords);
    std::vector<u32> zeros;
    zeros.reserve(1 << 16);
    bool contrad = false;
    u32 fail_x = 0;
    std::vector<int> qsol;
    bool have_q = false;

    for (u32 x = 1; x < U; x++) {
        if (tab[x] == 0) zeros.push_back(x);
        if ((x & 0x3fffff) == 0 && timed_out()) {
            R.status = ST_TIMEOUT;
            R.note = "timeout collecting zeros";
            return R;
        }
    }
    R.zeros = zeros.size();

    /* Optimistic candidate: most zeros are checked by evaluating q, and a zero
       is inserted into the F_2 basis only when the current candidate misses it. */
    int passes = 0;
    std::vector<u32> inserted;
    inserted.reserve(gM + 8);
    while (true) {
        passes++;
        bool changed = false;
        for (u32 x : zeros) {
            if (have_q && q_eval(qsol, x) == 1) continue;
            fill_eval_row(x, row);
            int r = B.insert(row, 0);
            inserted.push_back(x);
            if (r < 0) {
                contrad = true;
                fail_x = x;
                break;
            }
            B.solve(qsol);
            have_q = true;
            changed = true;
        }
        if (contrad) break;
        if (!changed) break;
        if (timed_out()) {
            std::fprintf(stderr, "progress passes=%d rank=%d zeros=%llu\n",
                         passes, B.rank, (unsigned long long)R.zeros);
            R.status = ST_TIMEOUT;
            R.rank = B.rank;
            R.note = "timeout during streaming";
            return R;
        }
        if (passes > 20000) {
            R.status = ST_INCOMPLETE;
            R.note = "too many candidate repairs";
            return R;
        }
    }
    std::fprintf(stderr, "elim passes=%d rank=%d zeros=%llu contrad=%d\n",
                 passes, B.rank, (unsigned long long)R.zeros, (int)contrad);
    R.rank = B.rank;
    if (!complete_expected && !contrad) {
        R.status = ST_INCOMPLETE;
        R.note = "scan incomplete";
        return R;
    }
    if (!contrad) {
        if (!have_q) B.solve(qsol);
        if (!verify_capture_table(F, tab, qsol)) {
            R.status = ST_INCOMPLETE;
            R.note = "candidate q failed full-cube check";
            R.q = qsol;
            return R;
        }
        R.q = qsol;
        R.status = ST_CAPTURE;
        R.note = "consistent over all streamed zeros";
        return R;
    }
    /* Track combinations only on the inserted equations, not the full zero set. */
    Basis T;
    T.init(gM, gWords, true);
    int fail_id = -1;
    for (int i = 0; i < (int)inserted.size(); i++) {
        if (timed_out()) {
            R.status = ST_TIMEOUT;
            R.note = "timeout during dual extraction";
            return R;
        }
        fill_eval_row(inserted[i], row);
        int r = T.insert(row, i);
        if (r < 0) {
            fail_id = i;
            break;
        }
    }
    std::vector<int> ids;
    if (fail_id >= 0) comb_to_ids(T.last_comb, fail_id + 1, ids);
    if (ids.empty()) {
        for (int i = 0; i < (int)inserted.size(); i++) ids.push_back(i);
    }
    R.dual = minimize_dual(F, inserted, ids);
    if (!dual_ok(F, R.dual)) {
        std::vector<u32> raw;
        for (int id : ids) raw.push_back(inserted[id]);
        if (dual_ok(F, raw)) R.dual.swap(raw);
    }
    if (!dual_ok(F, R.dual)) {
        R.status = ST_INCOMPLETE;
        R.note = "contradiction flagged but dual extraction failed";
        R.rank = T.rank;
        return R;
    }
    R.status = ST_DUAL;
    R.rank = T.rank;
    R.note = "early abort 0=1";
    return R;
}

static bool verify_capture_table(const PolyF3 &F, const std::vector<uint8_t> &tab,
                                 const std::vector<int> &q) {
    u32 U = 1u << F.N;
    if (q_eval(q, 0) != 0) return false;
    for (u32 x = 1; x < U; x++) {
        if (tab[x] == 0 && q_eval(q, x) == 0) return false;
        if ((x & 0xfffff) == 0 && timed_out()) return false;
    }
    return true;
}

static Result eliminate_gray(const PolyF3 &F, u64 max_points) {
    Result R;
    Basis B;
    B.init(gM, gWords, false);
    Bits row;
    row.init(gWords);
    std::vector<u32> zeros;
    bool contrad = false;
    std::vector<int> qsol;
    bool have_q = false;
    bool complete = false;

    complete = walk_gray(F, [&](u32 x, int fv) -> bool {
        if (x == 0 || fv != 0) return true;
        R.zeros++;
        zeros.push_back(x);
        if (!have_q) {
            fill_eval_row(x, row);
            int r = B.insert(row, (int)zeros.size() - 1);
            if (r < 0) {
                contrad = true;
                return false;
            }
            if (B.rank == gM) {
                B.solve(qsol);
                have_q = true;
            }
        } else if (q_eval(qsol, x) != 1) {
            contrad = true;
            return false;
        }
        if (timed_out()) return false;
        return true;
    }, max_points);

    R.rank = B.rank;
    if (timed_out() && !contrad) {
        R.status = ST_TIMEOUT;
        R.note = "timeout";
        return R;
    }
    if (!contrad) {
        if (!complete) {
            R.status = ST_INCOMPLETE;
            R.note = "gray scan incomplete, system still consistent";
            return R;
        }
        if (!have_q) B.solve(qsol);
        R.q = qsol;
        R.status = ST_CAPTURE;
        return R;
    }
    Basis T;
    T.init(gM, gWords, true);
    int fail_id = -1;
    for (int i = 0; i < (int)zeros.size(); i++) {
        fill_eval_row(zeros[i], row);
        int r = T.insert(row, i);
        if (r < 0) {
            fail_id = i;
            break;
        }
    }
    std::vector<int> ids;
    if (fail_id >= 0) comb_to_ids(T.last_comb, fail_id + 1, ids);
    if (ids.empty())
        for (int i = 0; i < (int)zeros.size(); i++) ids.push_back(i);
    R.dual = minimize_dual(F, zeros, ids);
    if (!dual_ok(F, R.dual)) {
        std::vector<u32> raw;
        for (int id : ids) raw.push_back(zeros[id]);
        if (dual_ok(F, raw)) R.dual.swap(raw);
    }
    if (!dual_ok(F, R.dual)) {
        R.status = ST_INCOMPLETE;
        R.note = "contradiction flagged but dual extraction failed";
        return R;
    }
    R.status = ST_DUAL;
    return R;
}

static Result run_F(const PolyF3 &F) {
    Result R;
    if (F.is_zero()) {
        R.status = ST_SKIP;
        R.note = "zero polynomial";
        return R;
    }
    if (F.N <= 28) {
        std::vector<uint8_t> tab;
        if (!fill_zeta_table(F, tab)) {
            R.status = ST_TIMEOUT;
            R.note = "timeout in zeta";
            return R;
        }
        if (tab[0] != 0) {
            R.status = ST_SKIP;
            R.note = "F(0) != 0";
            return R;
        }
        return eliminate_table(F, tab, true);
    }
    return eliminate_gray(F, 0);
}

/* ---------- structured families (non-symmetric) ---------- */

static int wrap(int i, int N) {
    i %= N;
    if (i < 0) i += N;
    return i;
}

static PolyF3 fam_symmetric_d3(int N) {
    PolyF3 F;
    F.init(N, 3);
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) {
            F.Q(i, j) = 2;
            for (int k = j + 1; k < N; k++) F.C3(i, j, k) = 1;
        }
    return F;
}

static PolyF3 fam_symmetric_d4(int N) {
    PolyF3 F;
    F.init(N, 4);
    /* F = e2 + e3 + e4 */
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) {
            F.Q(i, j) = 1;
            for (int k = j + 1; k < N; k++) {
                F.C3(i, j, k) = 1;
                if (F.D >= 4)
                    for (int l = k + 1; l < N; l++) F.C4(i, j, k, l) = 1;
            }
        }
    return F;
}

static PolyF3 fam_cyclic_cubic(int N, int a, int b, int lin_c, int quad_s) {
    PolyF3 F;
    F.init(N, 3);
    a = wrap(a, N);
    b = wrap(b, N);
    if (a == 0) a = 1;
    if (b == 0 || b == a) b = wrap(a + 1, N);
    for (int i = 0; i < N; i++) {
        int x = i, y = wrap(i + a, N), z = wrap(i + b, N);
        if (x == y || x == z || y == z) continue;
        F.C3(x, y, z) = mod3(F.C3const(x, y, z) + 1);
        if (quad_s) F.Q(x, y) = mod3(F.Qconst(x, y) + quad_s);
        if (lin_c) F.lin[x] = mod3(F.lin[x] + lin_c);
    }
    return F;
}

static PolyF3 fam_cyclic_quad_cubic(int N, int qstep, int a, int b) {
    PolyF3 F;
    F.init(N, 3);
    for (int i = 0; i < N; i++) {
        F.Q(i, wrap(i + qstep, N)) = mod3(F.Qconst(i, wrap(i + qstep, N)) + 1);
        int x = i, y = wrap(i + a, N), z = wrap(i + b, N);
        if (x != y && x != z && y != z) F.C3(x, y, z) = mod3(F.C3const(x, y, z) + 1);
    }
    return F;
}

static bool is_qr_mod(int p, int v) {
    v %= p;
    if (v < 0) v += p;
    if (v == 0) return false;
    for (int i = 1; i < p; i++) if ((i * i) % p == v) return true;
    return false;
}

static PolyF3 fam_paley(int N, int p, int cubic) {
    /* Coordinates 0..N-1 identified with residues 1..N, p = N+1 prime. */
    PolyF3 F;
    F.init(N, cubic ? 3 : 2);
    for (int i = 0; i < N; i++) {
        int ri = i + 1;
        for (int j = i + 1; j < N; j++) {
            int rj = j + 1;
            int diff = mod3(0); /* dummy */
            (void)diff;
            int d = (rj - ri) % p;
            if (d < 0) d += p;
            if (is_qr_mod(p, d) || is_qr_mod(p, p - d)) F.Q(i, j) = 1;
        }
    }
    if (cubic) {
        for (int i = 0; i < N; i++)
            for (int a = 1; a < N; a++)
                for (int b = a + 1; b < N; b++) {
                    int d1 = a, d2 = b;
                    if (is_qr_mod(p, d1) && is_qr_mod(p, d2)) {
                        int x = i, y = wrap(i + a, N), z = wrap(i + b, N);
                        if (x != y && x != z && y != z)
                            F.C3(x, y, z) = mod3(F.C3const(x, y, z) + 1);
                    }
                }
    }
    return F;
}

static PolyF3 fam_twisted_blocks(int N, int cut, int twist) {
    PolyF3 F;
    F.init(N, 3);
    /* Block A = [0,cut): cyclic cubic step (1,3).
       Block B = [cut,N): all pairs coefficient 2.
       Cross: x_i y_{i mod |B|} with coefficient twist, plus one cubic bridge. */
    int nb = N - cut;
    for (int i = 0; i < cut; i++) {
        int y = (i + 1) % cut, z = (i + 3) % cut;
        if (y != i && z != i && y != z) F.C3(i, y, z) = mod3(F.C3const(i, y, z) + 1);
        F.Q(i, y) = mod3(F.Qconst(i, y) + 1);
    }
    for (int i = cut; i < N; i++)
        for (int j = i + 1; j < N; j++) F.Q(i, j) = 2;
    for (int i = 0; i < cut; i++) {
        int j = cut + (i % nb);
        F.Q(i, j) = mod3(F.Qconst(i, j) + twist);
        int k = cut + ((i + 1) % nb);
        if (j != k) F.C3(i, j, k) = mod3(F.C3const(i, j, k) + 1);
    }
    F.lin[0] = 1;
    F.lin[cut] = 2;
    return F;
}

static PolyF3 fam_bilinear_tensor(int N, int twist) {
    PolyF3 F;
    F.init(N, 3);
    int h = N / 2;
    /* Circulant bilinear form between halves, plus skewed cubic x_i x_{i+1} y_i. */
    for (int i = 0; i < h; i++)
        for (int j = 0; j < N - h; j++) {
            int coef = ((i - j) % 3 + 3) % 3; /* 0,1,2 circulant */
            if (coef) F.Q(i, h + j) = coef;
        }
    for (int i = 0; i < h; i++) {
        int a = i, b = (i + 1) % h, c = h + (i % (N - h));
        if (a != b && a != c && b != c)
            F.C3(a, b, c) = mod3(F.C3const(a, b, c) + 1 + (twist & 1));
        F.lin[i] = (i % 2);
    }
    F.lin[h] = 2;
    return F;
}

static PolyF3 fam_dihedral(int N, int chord, int cubic_off) {
    PolyF3 F;
    F.init(N, 3);
    for (int i = 0; i < N; i++) {
        int j = wrap(i + chord, N);
        F.Q(i, j) = 1;
        int k = wrap(i + cubic_off, N);
        int r = wrap(-i, N); /* reflection */
        if (i != k && i != r && k != r) F.C3(i, k, r) = mod3(F.C3const(i, k, r) + 1);
        F.lin[i] = (i < N / 3) ? 1 : 0; /* breaks full symmetry */
    }
    return F;
}

/* Identify first 3^k coordinates with F_3^k via base-3 digits; extra bits twisted. */
static void digits3(int v, int k, int *d) {
    for (int i = 0; i < k; i++) {
        d[i] = v % 3;
        v /= 3;
    }
}

static PolyF3 fam_affine_f3(int N, int k) {
    /* k=3 => 27 points of F_3^3.  Cubic: product of three coordinates in F_3,
       pulled back by the digit functions, which are not multilinear in bits
       unless we expand.  We encode each F_3 coordinate by a pair of bits? 
       Simpler: take N bits, interpret index as vector in F_2^something.
       Affine-invariant over F_3: F = sum_{linear forms} L^3, but L^3 = L on F_3,
       degree 1.  Use L1*L2*L3 for triples of linear forms on bit indicators. */
    PolyF3 F;
    F.init(N, 3);
    (void)k;
    /* Three linear forms over F_3 on the first min(N,9) bits, tiled. */
    for (int base = 0; base + 2 < N; base += 3) {
        int i = base, j = base + 1, l = base + 2;
        /* (x_i + x_j)(x_j + x_l)(x_l + 2 x_i) expanded multilinearly over F_3 */
        /* Expand by brute force on the 3 bits. */
        for (int mask = 1; mask < 8; mask++) {
            int xi = mask & 1, xj = (mask >> 1) & 1, xl = (mask >> 2) & 1;
            int L1 = mod3(xi + xj);
            int L2 = mod3(xj + xl);
            int L3 = mod3(xl + 2 * xi);
            int val = mod3(L1 * L2 * L3);
            if (!val) continue;
            int pc = xi + xj + xl;
            if (pc == 1) {
                int bit = xi ? i : (xj ? j : l);
                F.lin[bit] = mod3(F.lin[bit] + val);
            } else if (pc == 2) {
                int a = xi ? i : j;
                int b = xl && !(xi && xj) ? l : (xj ? j : l);
                if (xi && xj) {
                    a = i;
                    b = j;
                } else if (xi && xl) {
                    a = i;
                    b = l;
                } else {
                    a = j;
                    b = l;
                }
                F.Q(a, b) = mod3(F.Qconst(a, b) + val);
            } else {
                F.C3(i, j, l) = mod3(F.C3const(i, j, l) + val);
            }
        }
    }
    if (N > 27) {
        F.lin[N - 1] = 1;
        F.Q(0, N - 1) = 2;
        F.C3(0, 1, N - 1) = 1;
    } else if (N == 28) {
        F.lin[27] = 2;
        F.Q(3, 27) = 1;
        F.C3(1, 4, 27) = 2;
    }
    return F;
}

static PolyF3 fam_dickson_like(int N, int a) {
    /* Dickson D_3(t,a) = t^3 - 3 a t = t^3 on F_3.  Use t = sum of a window. */
    PolyF3 F;
    F.init(N, 3);
    int w = 5;
    for (int i = 0; i < N; i++) {
        int idx[5];
        for (int t = 0; t < w; t++) idx[t] = wrap(i + t, N);
        /* multilinear expansion of (sum_{t=0}^{w-1} x_idx[t])^3 over F_3,
           restricted to Boolean: use direct evaluation on 2^w assignments. */
        for (int mask = 1; mask < (1 << w); mask++) {
            int sum = 0, pc = 0;
            for (int t = 0; t < w; t++) if ((mask >> t) & 1) {
                sum++;
                pc++;
            }
            int tval = mod3(sum);
            int d3 = mod3(tval * tval * tval + 2 * a * tval); /* t^3 - a t, -1=2 */
            /* Möbius inversion on the w-cube to get ANF over F_3 is messy;
               add the function's value as... we need coefficients, not values.
               Use inclusion: coefficient of a squarefree monomial equals
               alternating sum.  Over F_3 the multilinear coefficient is
               sum_{S subset T} (-1)^{|T-S|} f(S), with -1=2. */
            int coef = 0;
            for (int sub = mask;; sub = (sub - 1) & mask) {
                int ssum = 0, spc = 0;
                for (int t = 0; t < w; t++) if ((sub >> t) & 1) {
                    ssum++;
                    spc++;
                }
                int st = mod3(ssum);
                int f = mod3(st * st * st + 2 * a * st);
                int sign = ((pc - spc) & 1) ? 2 : 1;
                coef = mod3(coef + sign * f);
                if (sub == 0) break;
            }
            if (!coef) continue;
            int bits[5], nb = 0;
            for (int t = 0; t < w; t++) if ((mask >> t) & 1) bits[nb++] = idx[t];
            std::sort(bits, bits + nb);
            /* windows wrap, bits may repeat if N < w; skip repeats */
            bool rep = false;
            for (int t = 1; t < nb; t++) if (bits[t] == bits[t - 1]) rep = true;
            if (rep) continue;
            if (nb == 1) F.lin[bits[0]] = mod3(F.lin[bits[0]] + coef);
            else if (nb == 2) F.Q(bits[0], bits[1]) = mod3(F.Qconst(bits[0], bits[1]) + coef);
            else if (nb == 3) F.C3(bits[0], bits[1], bits[2]) = mod3(F.C3const(bits[0], bits[1], bits[2]) + coef);
            /* degree > 3 discarded: Dickson window of 5 can produce degree 5;
               we keep only degree <= 3, a structured truncation. */
        }
    }
    return F;
}

static PolyF3 fam_norm_trace(int N) {
    /*  For N=28, use 27 coordinates as F_3^3 and one extra bit.
        Trace of cube: Tr(u^3) on F_27, with u assembled from 3 trit groups.
        Trits from bits: t = x_{3i} + 2 x_{3i+1} in F_3, ignoring third? 
        Use 9 trits from 18 bits, pad. Simpler structured form:
        F = sum_{blocks of 3} (x+y+z + xyz) + cross trace between blocks. */
    PolyF3 F;
    F.init(N, 3);
    int blocks = N / 3;
    for (int b = 0; b < blocks; b++) {
        int i = 3 * b, j = i + 1, k = i + 2;
        F.lin[i] = mod3(F.lin[i] + 1);
        F.lin[j] = mod3(F.lin[j] + 1);
        F.lin[k] = mod3(F.lin[k] + 1);
        F.C3(i, j, k) = mod3(F.C3const(i, j, k) + 1);
        int b2 = (b + 1) % blocks;
        int i2 = 3 * b2;
        F.Q(i, i2) = mod3(F.Qconst(i, i2) + 2);
        F.Q(j, i2 + 1) = mod3(F.Qconst(j, i2 + 1) + 1);
    }
    if (N % 3) {
        for (int i = 3 * blocks; i < N; i++) {
            F.lin[i] = 2;
            F.Q(0, i) = 1;
            if (N > 3) F.C3(0, 1, i) = 1;
        }
    }
    return F;
}

static PolyF3 fam_projective(int N) {
    /* Two copies of PG(2,3) (13 points) plus leftover bits.
       Points of PG(2,3): nonzero vectors in F_3^3 up to scale, 13 points.
       Incidence cubic: for each line (4 points), product-like elementary. */
    PolyF3 F;
    F.init(N, 3);
    auto pid = [](int a, int b, int c) {
        /* normalize projective triple */
        int v[3] = {mod3(a), mod3(b), mod3(c)};
        for (int i = 0; i < 3; i++) if (v[i]) {
            if (v[i] == 2) {
                v[0] = mod3(2 * v[0]);
                v[1] = mod3(2 * v[1]);
                v[2] = mod3(2 * v[2]);
            }
            break;
        }
        return v[0] * 9 + v[1] * 3 + v[2];
    };
    std::vector<int> pts;
    for (int a = 0; a < 3; a++)
        for (int b = 0; b < 3; b++)
            for (int c = 0; c < 3; c++) {
                if (!a && !b && !c) continue;
                int id = pid(a, b, c);
                if (std::find(pts.begin(), pts.end(), id) == pts.end()) pts.push_back(id);
            }
    /* map first 13 coordinates to points, next 13 to a second copy */
    int copies = N >= 26 ? 2 : 1;
    for (int cp = 0; cp < copies; cp++) {
        int off = cp * 13;
        if (off + 13 > N) break;
        /* each line: 4 points. Generate lines as kernels of linear forms. */
        for (int a = 0; a < 3; a++)
            for (int b = 0; b < 3; b++)
                for (int c = 0; c < 3; c++) {
                    if (!a && !b && !c) continue;
                    int form = pid(a, b, c);
                    (void)form;
                    std::vector<int> line;
                    for (int p = 0; p < 13; p++) {
                        /* decode point p from pts[p] */
                        int id = pts[p];
                        int x = id / 9, y = (id / 3) % 3, z = id % 3;
                        if (mod3(a * x + b * y + c * z) == 0) line.push_back(off + p);
                    }
                    if ((int)line.size() != 4) continue;
                    /* only use each line once: require form normalized pid */
                    if (pid(a, b, c) != a * 9 + b * 3 + c) continue;
                    for (int i = 0; i < 4; i++)
                        for (int j = i + 1; j < 4; j++) {
                            F.Q(line[i], line[j]) = mod3(F.Qconst(line[i], line[j]) + 1);
                            for (int k = j + 1; k < 4; k++)
                                F.C3(line[i], line[j], line[k]) =
                                    mod3(F.C3const(line[i], line[j], line[k]) + 1);
                        }
                }
        F.lin[off] = mod3(F.lin[off] + 1 + cp);
    }
    for (int i = copies * 13; i < N; i++) {
        F.lin[i] = 1;
        if (i) F.Q(i - 1, i) = 2;
    }
    return F;
}

static PolyF3 fam_skew_qc(int N, int alpha, int beta) {
    /* Skewed quadratic-plus-cubic: quadratic upper triangle weighted by
       (i+alpha j) mod 3, cubic by (i+j+k+beta) mod 3, plus linear drift. */
    PolyF3 F;
    F.init(N, 3);
    for (int i = 0; i < N; i++) {
        F.lin[i] = mod3(i * alpha + beta);
        for (int j = i + 1; j < N; j++) {
            F.Q(i, j) = mod3(i + alpha * j + 1);
            if (F.D >= 3)
                for (int k = j + 1; k < N; k++)
                    F.C3(i, j, k) = mod3(i + j + k + beta);
        }
    }
    return F;
}

/* Degree-4 analogues */
static PolyF3 fam_cyclic_quartic(int N, int a, int b, int c) {
    PolyF3 F;
    F.init(N, 4);
    for (int i = 0; i < N; i++) {
        int p = i, q = wrap(i + a, N), r = wrap(i + b, N), s = wrap(i + c, N);
        int bits[4] = {p, q, r, s};
        std::sort(bits, bits + 4);
        if (bits[0] == bits[1] || bits[1] == bits[2] || bits[2] == bits[3]) continue;
        F.C4(bits[0], bits[1], bits[2], bits[3]) =
            mod3(F.C4const(bits[0], bits[1], bits[2], bits[3]) + 1);
        F.C3(bits[0], bits[1], bits[2]) = mod3(F.C3const(bits[0], bits[1], bits[2]) + 1);
        F.Q(bits[0], bits[3]) = mod3(F.Qconst(bits[0], bits[3]) + 2);
    }
    F.lin[0] = 1;
    F.lin[1] = 2;
    return F;
}

static PolyF3 fam_twisted_blocks_d4(int N, int cut) {
    PolyF3 F;
    F.init(N, 4);
    int nb = N - cut;
    for (int i = 0; i < cut; i++) {
        int j = (i + 1) % cut, k = (i + 2) % cut, l = (i + 4) % cut;
        int b[4] = {i, j, k, l};
        std::sort(b, b + 4);
        if (b[0] != b[1] && b[1] != b[2] && b[2] != b[3])
            F.C4(b[0], b[1], b[2], b[3]) = mod3(F.C4const(b[0], b[1], b[2], b[3]) + 1);
        F.Q(i, j) = 1;
    }
    for (int i = cut; i < N; i++)
        for (int j = i + 1; j < N; j++) F.Q(i, j) = mod3(F.Qconst(i, j) + 1);
    for (int i = 0; i < cut; i++) {
        int u = cut + (i % nb);
        int v = cut + ((i + 2) % nb);
        F.Q(i, u) = mod3(F.Qconst(i, u) + 2);
        if (u != v) F.C3(i, u, v) = mod3(F.C3const(i, u, v) + 1);
        int w = (i + 1) % cut;
        if (u != v) F.C4(i, w, u, v) = mod3(F.C4const(i, w, u, v) + 1);
    }
    F.lin[0] = 2;
    F.lin[cut] = 1;
    return F;
}

static PolyF3 fam_bilinear_d4(int N) {
    PolyF3 F = fam_bilinear_tensor(N, 1);
    F.D = 4;
    F.quart.assign(binom(N, 4), 0);
    int h = N / 2;
    for (int i = 0; i < h; i++) {
        int a = i, b = (i + 1) % h, c = h + i % (N - h), d = h + (i + 3) % (N - h);
        int s[4] = {a, b, c, d};
        std::sort(s, s + 4);
        if (s[0] != s[1] && s[1] != s[2] && s[2] != s[3])
            F.C4(s[0], s[1], s[2], s[3]) = 1;
    }
    return F;
}

static PolyF3 fam_skew_d4(int N, int alpha) {
    PolyF3 F;
    F.init(N, 4);
    for (int i = 0; i < N; i++) {
        F.lin[i] = i % 3;
        for (int j = i + 1; j < N; j++) {
            F.Q(i, j) = mod3(alpha * i + j);
            for (int k = j + 1; k < N; k++) {
                F.C3(i, j, k) = mod3(i + 2 * j + k);
                for (int l = k + 1; l < N; l++)
                    F.C4(i, j, k, l) = mod3(i + j + alpha * k + l);
            }
        }
    }
    return F;
}

/* ---------- I/O ---------- */

static void write_poly_f3(std::ostream &o, const PolyF3 &F) {
    o << "F_LIN";
    for (int v : F.lin) o << " " << v;
    o << "\nF_QUAD";
    for (int v : F.quad) o << " " << v;
    o << "\n";
    if (F.D >= 3) {
        o << "F_CUB";
        for (int v : F.cub) o << " " << v;
        o << "\n";
    }
    if (F.D >= 4) {
        o << "F_QUART";
        for (int v : F.quart) o << " " << v;
        o << "\n";
    }
}

static void write_q(std::ostream &o, const std::vector<int> &q) {
    o << "Q";
    for (int v : q) o << " " << v;
    o << "\n";
}

static void save_dual(const std::string &path, const std::string &family,
                      const PolyF3 &F, const Result &R) {
    std::ofstream o(path);
    o << "TYPE dual\nD " << F.D << "\nN " << F.N << "\nFAMILY " << family << "\n";
    o << "ZEROS_SEEN " << R.zeros << "\nRANK " << R.rank << "\n";
    write_poly_f3(o, F);
    o << "S_SIZE " << R.dual.size() << "\nS";
    for (u32 x : R.dual) o << " " << x;
    o << "\n";
}

static void save_capture(const std::string &path, const std::string &family,
                         const PolyF3 &F, const Result &R) {
    std::ofstream o(path);
    o << "TYPE capture\nD " << F.D << "\nN " << F.N << "\nFAMILY " << family << "\n";
    o << "ZEROS_SEEN " << R.zeros << "\nRANK " << R.rank << "\n";
    write_poly_f3(o, F);
    write_q(o, R.q);
}

struct Job {
    std::string name;
    PolyF3 F;
    bool control = false;
};

static void add_d3_jobs(std::vector<Job> &jobs, int N, bool controls) {
    if (controls) {
        jobs.push_back({"control_sym_d3", fam_symmetric_d3(N), true});
    }
    const int offs[][2] = {{1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 5}, {2, 7},
                           {3, 7}, {3, 8}, {4, 9}, {1, 7}, {2, 3}, {4, 7}};
    for (auto &ab : offs) {
        char buf[80];
        std::snprintf(buf, sizeof(buf), "cyclic_cubic_%d_%d", ab[0], ab[1]);
        jobs.push_back({buf, fam_cyclic_cubic(N, ab[0], ab[1], 0, 0), false});
        std::snprintf(buf, sizeof(buf), "cyclic_qc_%d_%d", ab[0], ab[1]);
        jobs.push_back({buf, fam_cyclic_cubic(N, ab[0], ab[1], 1, 2), false});
    }
    jobs.push_back({"cyclic_quad1_cub13", fam_cyclic_quad_cubic(N, 1, 1, 3), false});
    jobs.push_back({"cyclic_quad2_cub15", fam_cyclic_quad_cubic(N, 2, 1, 5), false});
    jobs.push_back({"cyclic_quad3_cub27", fam_cyclic_quad_cubic(N, 3, 2, 7), false});
    if (N == 28) {
        jobs.push_back({"paley29_quad", fam_paley(N, 29, 0), false});
        jobs.push_back({"paley29_cubic", fam_paley(N, 29, 1), false});
    }
    if (N == 27) {
        /* 28 is not prime; skip Paley-29 at 27 */
    }
    jobs.push_back({"twisted_blocks_13", fam_twisted_blocks(N, N / 2 - 1, 1), false});
    jobs.push_back({"twisted_blocks_15", fam_twisted_blocks(N, N / 2 + 1, 2), false});
    jobs.push_back({"bilinear_tensor", fam_bilinear_tensor(N, 1), false});
    jobs.push_back({"dihedral_chord3", fam_dihedral(N, 3, 5), false});
    jobs.push_back({"dihedral_chord5", fam_dihedral(N, 5, 2), false});
    jobs.push_back({"affine_f3_tiles", fam_affine_f3(N, 3), false});
    {
        PolyF3 D0 = fam_dickson_like(N, 0);
        D0.lin[0] = mod3(D0.lin[0] + 1);
        D0.Q(0, 1) = mod3(D0.Qconst(0, 1) + 2);
        jobs.push_back({"dickson_a0", D0, false});
        PolyF3 D1 = fam_dickson_like(N, 1);
        D1.lin[1] = mod3(D1.lin[1] + 2);
        D1.C3(0, 1, 2) = mod3(D1.C3const(0, 1, 2) + 1);
        jobs.push_back({"dickson_a1", D1, false});
    }
    jobs.push_back({"norm_trace_blocks", fam_norm_trace(N), false});
    {
        PolyF3 P = fam_projective(N);
        P.lin[0] = mod3(P.lin[0] + 1);
        if (N > 3) P.C3(0, 1, 2) = mod3(P.C3const(0, 1, 2) + 2);
        jobs.push_back({"projective_pg23", P, false});
    }
    jobs.push_back({"skew_qc_1_0", fam_skew_qc(N, 1, 0), false});
    jobs.push_back({"skew_qc_2_1", fam_skew_qc(N, 2, 1), false});
    jobs.push_back({"skew_qc_1_2", fam_skew_qc(N, 1, 2), false});
}

static void add_d4_jobs(std::vector<Job> &jobs, int N, bool controls) {
    if (controls) jobs.push_back({"control_sym_d4", fam_symmetric_d4(N), true});
    const int offs[][3] = {{1, 2, 3}, {1, 2, 5}, {1, 3, 7}, {1, 4, 6},
                           {2, 5, 9}, {1, 6, 11}, {3, 7, 12}, {2, 3, 8}};
    for (auto &abc : offs) {
        char buf[80];
        std::snprintf(buf, sizeof(buf), "cyclic_quartic_%d_%d_%d", abc[0], abc[1], abc[2]);
        jobs.push_back({buf, fam_cyclic_quartic(N, abc[0], abc[1], abc[2]), false});
    }
    jobs.push_back({"twisted_blocks_d4_a", fam_twisted_blocks_d4(N, N / 2 - 1), false});
    jobs.push_back({"twisted_blocks_d4_b", fam_twisted_blocks_d4(N, N / 2 + 2), false});
    jobs.push_back({"bilinear_d4", fam_bilinear_d4(N), false});
    jobs.push_back({"skew_d4_1", fam_skew_d4(N, 1), false});
    jobs.push_back({"skew_d4_2", fam_skew_d4(N, 2), false});
    jobs.push_back({"projective_pg23_d4", fam_projective(N), false});
    jobs.back().F.D = 4;
    jobs.back().F.quart.assign(binom(N, 4), 0);
    /* lift projective cubic by a cyclic quartic */
    PolyF3 extra = fam_cyclic_quartic(N, 1, 3, 8);
    for (size_t i = 0; i < jobs.back().F.quart.size(); i++)
        jobs.back().F.quart[i] = extra.quart[i];
    jobs.push_back({"norm_trace_d4", fam_norm_trace(N), false});
    jobs.back().F.D = 4;
    jobs.back().F.quart.assign(binom(N, 4), 0);
    extra = fam_cyclic_quartic(N, 2, 5, 9);
    for (size_t i = 0; i < jobs.back().F.quart.size(); i++)
        jobs.back().F.quart[i] = extra.quart[i];
}

static int selftest() {
    /* Direct eval vs zeta on a small cyclic cubic. */
    build_monomials(8, 3);
    PolyF3 F = fam_cyclic_cubic(8, 1, 3, 1, 2);
    std::vector<uint8_t> tab;
    gDeadline = Clock::now() + std::chrono::seconds(30);
    if (!fill_zeta_table(F, tab)) return 1;
    for (u32 x = 0; x < (1u << 8); x++) {
        if (tab[x] != F.eval_mask(x)) {
            std::fprintf(stderr, "zeta mismatch at %u\n", x);
            return 1;
        }
    }
    /* Gray tower vs direct */
    bool ok = true;
    walk_gray(F, [&](u32 x, int fv) {
        if (fv != F.eval_mask(x)) ok = false;
        return ok;
    }, 0);
    if (!ok) {
        std::fprintf(stderr, "tower mismatch\n");
        return 1;
    }
    /* d=4 N=9 tower */
    build_monomials(9, 4);
    PolyF3 G = fam_cyclic_quartic(9, 1, 2, 4);
    ok = true;
    walk_gray(G, [&](u32 x, int fv) {
        if (fv != G.eval_mask(x)) ok = false;
        return ok;
    }, 0);
    if (!ok) {
        std::fprintf(stderr, "d4 tower mismatch\n");
        return 1;
    }
    std::printf("SELFTEST_OK\n");
    return 0;
}

int main(int argc, char **argv) {
    int D = 3, N = 28;
    int budget_ms = 170000;
    std::string batch = "d3n28";
    std::string outdir = "experiments/wave34c_f_first_stream/certificates";
    bool controls = true;
    bool controls_only = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--d" && i + 1 < argc) D = std::atoi(argv[++i]);
        else if (a == "--n" && i + 1 < argc) N = std::atoi(argv[++i]);
        else if (a == "--budget-ms" && i + 1 < argc) budget_ms = std::atoi(argv[++i]);
        else if (a == "--batch" && i + 1 < argc) batch = argv[++i];
        else if (a == "--outdir" && i + 1 < argc) outdir = argv[++i];
        else if (a == "--no-controls") controls = false;
        else if (a == "--controls-only") controls_only = true;
        else if (a == "--selftest") return selftest();
        else if (a == "--help") {
            std::printf("engine --selftest | --batch d3n27|d3n28|d4n36|d4n37|small --d D --n N\n");
            return 0;
        }
    }
    if (batch == "d3n27") { D = 3; N = 27; }
    if (batch == "d3n28") { D = 3; N = 28; }
    if (batch == "d4n36") { D = 4; N = 36; }
    if (batch == "d4n37") { D = 4; N = 37; }
    if (batch == "small") { D = 3; N = 10; }

    gDeadline = Clock::now() + std::chrono::milliseconds(budget_ms);
    build_monomials(N, D);
    std::printf("ENGINE d=%d N=%d qvars=%d words=%d batch=%s\n", D, N, gM, gWords, batch.c_str());
    if (D == 3 && N == 28 && (gM != 3682 || gWords != 58)) {
        std::fprintf(stderr, "unexpected q-variable count\n");
        return 1;
    }
    if (D == 4 && N == 37 && gM != 74518) {
        std::fprintf(stderr, "unexpected q-variable count %d\n", gM);
        return 1;
    }

    std::vector<Job> jobs;
    if (D == 3) add_d3_jobs(jobs, N, controls);
    else add_d4_jobs(jobs, N, controls);

    int n_cap = 0, n_dual = 0, n_to = 0, n_inc = 0, n_skip = 0;
    std::ofstream summary(outdir + "/summary_" + batch + ".tsv");
    summary << "family\tcontrol\tsymmetric\tstatus\tzeros\trank\tdual_size\tnote\n";

    std::ofstream dual_index(outdir + "/duals_" + batch + ".txt");
    std::ofstream cap_index(outdir + "/captures_" + batch + ".txt");

    for (Job &J : jobs) {
        if (timed_out()) {
            std::printf("BUDGET_EXCEEDED remaining families skipped\n");
            break;
        }
        if (controls_only && !J.control) continue;
        if (J.F.is_symmetric() && !J.control) {
            std::printf("SKIP symmetric non-control %s\n", J.name.c_str());
            n_skip++;
            continue;
        }
        if (!J.control && J.F.is_symmetric()) continue;
        auto t0 = Clock::now();
        Result R = run_F(J.F);
        double sec = std::chrono::duration<double>(Clock::now() - t0).count();
        const char *st = R.status == ST_CAPTURE ? "CAPTURE"
                         : R.status == ST_DUAL    ? "DUAL"
                         : R.status == ST_TIMEOUT ? "TIMEOUT"
                         : R.status == ST_INCOMPLETE ? "INCOMPLETE"
                                                    : "SKIP";
        std::printf("%s control=%d sym=%d status=%s zeros=%llu rank=%d dual=%zu time=%.3f %s\n",
                    J.name.c_str(), (int)J.control, (int)J.F.is_symmetric(), st,
                    (unsigned long long)R.zeros, R.rank, R.dual.size(), sec, R.note.c_str());
        summary << J.name << "\t" << J.control << "\t" << J.F.is_symmetric() << "\t" << st
                << "\t" << R.zeros << "\t" << R.rank << "\t" << R.dual.size() << "\t" << R.note
                << "\n";
        if (R.status == ST_CAPTURE) {
            n_cap++;
            std::string path = outdir + "/capture_" + batch + "_" + J.name + ".txt";
            save_capture(path, J.name, J.F, R);
            cap_index << path << "\n";
        } else if (R.status == ST_DUAL) {
            n_dual++;
            std::string path = outdir + "/dual_" + batch + "_" + J.name + ".txt";
            save_dual(path, J.name, J.F, R);
            dual_index << path << "\n";
        } else if (R.status == ST_TIMEOUT) n_to++;
        else if (R.status == ST_INCOMPLETE) n_inc++;
        else n_skip++;
    }
    std::printf("SUMMARY batch=%s captures=%d duals=%d timeout=%d incomplete=%d skip=%d\n",
                batch.c_str(), n_cap, n_dual, n_to, n_inc, n_skip);
    return 0;
}
