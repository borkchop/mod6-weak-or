/*
 * cover_search.cpp -- multivariate CRT binomial covering pairs, r = 2, 3, 4.
 *
 * A point is an integer weight vector s in N^r.  The binomial monomial of
 * multi-index alpha is B_alpha(s) = prod_i binom(s_i, alpha_i).  Polynomials
 * P2, P3 are F2- and F3-linear combinations of these monomials, with the
 * constant term fixed to 0.  Binomial evaluation sees residues modulo 2^a and
 * 3^b (Lucas digits), which is the higher-order CRT content; reduction of s
 * modulo 6 is only the first-order shadow in (Z/6Z)^r.
 *
 * Covering a box [0, W1] x ... x [0, Wr] means P2(0) = P3(0) = 0 and every
 * nonzero point of the box has P2 nonzero or P3 nonzero.  The box is the
 * region of blockwise difference vectors produced by a product of Johnson
 * slices, so a covered box is the input required by the matching-vector map.
 *
 * Monomial budgets M2, M3 count every binomial monomial inside the degree
 * rectangle, including the constant.  The tensor growth constant is
 *     lambda = (|S| / (M2 * M3))^(1/r),    |S| = prod_i (W_i + 1).
 * It equals the univariate constant (W+1)/((d2+1)(d3+1)) when r = 1, and it
 * is unchanged by taking a product of covering pairs.  The exact test
 *     lambda > 2    iff    |S| > 2^r * M2 * M3
 * uses integer arithmetic only.
 *
 * For a fixed P3 the complementary polynomial P2 is solved by incremental
 * Gaussian elimination over F2: at every P3-zero in the candidate box, P2
 * must equal 1.  usage: cover_search [seconds] [out.json]
 */
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = unsigned __int128;

static const int LCAP = 96;
static const int MAXR = 4;
static const int MAXM = 64; /* free P2 coefficients, constant excluded; fits in u64 */
static const int MAXM3 = 4096; /* P3 monomial budget, constant included */

struct Clock {
    chrono::steady_clock::time_point t0;
    double limit;
    Clock(double sec) : t0(chrono::steady_clock::now()), limit(sec) {}
    double elapsed() const {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    }
    bool up() const { return elapsed() >= limit; }
};

static int R = 2;
static int bin2[LCAP + 1][LCAP + 1];
static int bin3[LCAP + 1][LCAP + 1];

static void build_binom() {
    memset(bin2, 0, sizeof bin2);
    memset(bin3, 0, sizeof bin3);
    for (int s = 0; s <= LCAP; s++) {
        bin2[s][0] = 1;
        bin3[s][0] = 1;
        for (int k = 1; k <= s; k++) {
            bin2[s][k] = (bin2[s - 1][k - 1] + bin2[s - 1][k]) & 1;
            bin3[s][k] = (bin3[s - 1][k - 1] + bin3[s - 1][k]) % 3;
        }
    }
}

/* mixed-radix monomials with 0 <= alpha_i <= deg_i */
struct Mono {
    int r = 0;
    int deg[MAXR]{};
    int m = 0; /* includes constant */
};

static void decode_mono(const Mono &M, int idx, int *alpha) {
    for (int i = 0; i < M.r; i++) {
        int base = M.deg[i] + 1;
        alpha[i] = idx % base;
        idx /= base;
    }
}

static Mono make_mono(int r, const int *deg) {
    Mono M;
    M.r = r;
    M.m = 1;
    for (int i = 0; i < r; i++) {
        M.deg[i] = deg[i];
        M.m *= (deg[i] + 1);
    }
    return M;
}

static int mono_index(const Mono &M, const int *alpha) {
    int idx = 0, stride = 1;
    for (int i = 0; i < M.r; i++) {
        idx += alpha[i] * stride;
        stride *= (M.deg[i] + 1);
    }
    return idx;
}

static int eval_mono(const Mono &M, int idx, const int *s, int p) {
    int alpha[MAXR];
    decode_mono(M, idx, alpha);
    int v = 1;
    for (int i = 0; i < M.r; i++) {
        int a = alpha[i];
        if (a > s[i]) return 0;
        int b = (p == 2) ? bin2[s[i]][a] : bin3[s[i]][a];
        v *= b;
        if (p == 2) v &= 1;
        else v %= 3;
        if (!v) return 0;
    }
    return v;
}

/* point index in a box of side lengths side[i] = W_i+1, row-major */
static int point_count(int r, const int *W) {
    int n = 1;
    for (int i = 0; i < r; i++) n *= (W[i] + 1);
    return n;
}

struct Best {
    int r = 0;
    int W[MAXR]{};
    int deg2[MAXR]{};
    int deg3[MAXR]{};
    int M2 = 1, M3 = 1;
    u128 S = 0;
    u128 denom = 0; /* 2^r * M2 * M3 */
    vector<int> c2, c3; /* coefficients, index 0 unused / constant 0 */
    string tag;
    bool have = false;
};

static u128 ipow_u128(u128 a, int e) {
    u128 v = 1;
    while (e--) v *= a;
    return v;
}

static bool better(const Best &a, const Best &b) {
    /* compare lambda_a > lambda_b by cross powers:
       (Sa / (M2a M3a))^(1/ra) > (Sb / (M2b M3b))^(1/rb)
       For equal r: Sa * denb > Sb * dena, with den = M2*M3.
       Cross-r comparison is unnecessary: we keep a global best per equal
       normalization and also track the best ratio Sa/(M2 M3) separately.
       Here both candidates share the same r. */
    if (!b.have) return a.have;
    if (!a.have) return false;
    u128 left = a.S * (u128)b.M2 * (u128)b.M3;
    u128 right = b.S * (u128)a.M2 * (u128)a.M3;
    if (left != right) return left > right;
    return a.S > b.S;
}

static void print_u128(u128 x, char *buf) {
    if (x == 0) { buf[0] = '0'; buf[1] = 0; return; }
    char tmp[64];
    int n = 0;
    while (x) { tmp[n++] = char('0' + (int)(x % 10)); x /= 10; }
    for (int i = 0; i < n; i++) buf[i] = tmp[n - 1 - i];
    buf[n] = 0;
}

/* F2 row basis. free monomials are 1..M2-1, stored in bits 0..M2-2. */
struct Basis2 {
    int cols = 0;
    u64 row[MAXM]{};
    u64 rhs[MAXM]{};
    u64 have = 0;
    bool bad = false;
    void reset(int free_cols) {
        cols = free_cols;
        have = 0;
        bad = false;
    }
    /* add equation <rowbits, c> = bit. return false if inconsistent */
    bool add(u64 rowbits, int bit) {
        if (bad) return false;
        u64 r = rowbits;
        u64 b = bit & 1;
        while (r) {
            int h = 63 - __builtin_clzll(r);
            if ((have >> h) & 1ULL) {
                r ^= row[h];
                b ^= rhs[h];
            } else {
                row[h] = r;
                rhs[h] = b;
                have |= 1ULL << h;
                return true;
            }
        }
        if (b) { bad = true; return false; }
        return true;
    }
    void extract(int M2, vector<int> &c) const {
        /* Highest-bit pivots: row h has no bits above h. Solve low pivots first.
           Free variables are set to 0. */
        c.assign(M2, 0);
        for (int h = 0; h < cols; h++) {
            if (((have >> h) & 1ULL) == 0) continue;
            u64 v = rhs[h] & 1ULL;
            u64 bits = row[h] & ((h == 0) ? 0ULL : ((1ULL << h) - 1ULL));
            while (bits) {
                int j = __builtin_ctzll(bits);
                bits &= bits - 1;
                v ^= (u64)c[j + 1];
            }
            c[h + 1] = (int)(v & 1ULL);
        }
    }
};

static u64 row_of_point(const Mono &M2, const int *s) {
    u64 bits = 0;
    for (int idx = 1; idx < M2.m; idx++) {
        if (eval_mono(M2, idx, s, 2)) bits |= 1ULL << (idx - 1);
    }
    return bits;
}

static int eval_poly(const Mono &M, const vector<int> &c, const int *s, int p) {
    int v = 0;
    for (int idx = 1; idx < M.m; idx++) {
        if (!c[idx]) continue;
        int term = c[idx] * eval_mono(M, idx, s, p);
        v += term;
        if (p == 2) v &= 1;
        else v %= 3;
    }
    return v;
}

/* Decode a mixed-radix point id in the full scan box of sides L+1. */
static void decode_point(int r, int L, int id, int *s) {
    int base = L + 1;
    for (int i = 0; i < r; i++) {
        s[i] = id % base;
        id /= base;
    }
}

static int encode_point(int r, int L, const int *s) {
    int id = 0, stride = 1;
    int base = L + 1;
    for (int i = 0; i < r; i++) {
        id += s[i] * stride;
        stride *= base;
    }
    return id;
}

/*
 * Given P3 values on the scan box [0,L]^r, and a degree rectangle for P2,
 * find the covered box of maximum |S| for which some P2 of that rectangle
 * covers every P3-zero.  Side lengths range over 1..L+1 (so W_i in 0..L).
 */
static bool best_box_for_p3(const Mono &M2, const Mono &M3, const vector<int> &c3,
                            int L, int *bestW, vector<int> &bestc2, u128 &bestS,
                            const Clock &clk) {
    int r = M2.r;
    int base = L + 1;
    int npts = 1;
    for (int i = 0; i < r; i++) npts *= base;
    vector<uint8_t> p3zero(npts);
    int s[MAXR];
    for (int id = 0; id < npts; id++) {
        decode_point(r, L, id, s);
        p3zero[id] = eval_poly(M3, c3, s, 3) == 0;
    }
    /* origin must be a P3 zero; constant term is 0 so this holds */
    bestS = 0;
    bool found = false;

    /* Enumerate side tuples. Count is (L+1)^r. For each, rebuild the F2 system.
       For r<=4 and L modest this is acceptable when the caller limits L and
       the number of P3 candidates. Early abort if even the full product of
       sides cannot beat bestS — handled by the caller via degree budgets. */
    int sides[MAXR];
    auto consider = [&](const int *W) -> bool {
        Basis2 B;
        B.reset(M2.m - 1);
        int pt[MAXR];
        /* iterate box */
        int n = point_count(r, W);
        for (int t = 0; t < n; t++) {
            int u = t;
            bool zero = true;
            for (int i = 0; i < r; i++) {
                pt[i] = u % (W[i] + 1);
                u /= (W[i] + 1);
                if (pt[i]) zero = false;
            }
            if (zero) continue;
            int id = encode_point(r, L, pt);
            if (!p3zero[id]) continue;
            if (!B.add(row_of_point(M2, pt), 1)) return false;
        }
        B.extract(M2.m, bestc2);
        return true;
    };

    /* recursive enumeration of W */
    int W[MAXR];
    auto rec = [&](auto &&self, int i) -> void {
        if (clk.up()) return;
        if (i == r) {
            u128 S = 1;
            int used = 0;
            for (int k = 0; k < r; k++) {
                S *= (u128)(W[k] + 1);
                if (W[k] > 0) used++;
            }
            /* A genuine r-variable box must use every coordinate. */
            if (used < r) return;
            if (S <= bestS) return;
            vector<int> coeff;
            if (!consider(W)) return;
            bestS = S;
            for (int k = 0; k < r; k++) bestW[k] = W[k];
            found = true;
            return;
        }
        for (int w = 0; w <= L; w++) {
            W[i] = w;
            self(self, i + 1);
            if (clk.up()) return;
        }
    };
    rec(rec, 0);
    return found;
}

/* Faster r=2 search: for each W1, grow W2 with incremental elimination. */
static bool best_box_r2(const Mono &M2, const vector<uint8_t> &p3zero, int L,
                        int *bestW, vector<int> &bestc2, u128 &bestS) {
    bestS = 0;
    bool found = false;
    for (int W1 = 0; W1 <= L; W1++) {
        Basis2 B;
        B.reset(M2.m - 1);
        bool alive = true;
        for (int W2 = 0; W2 <= L && alive; W2++) {
            /* add the new column s1=0..W1, s2=W2, skipping origin */
            for (int s1 = 0; s1 <= W1; s1++) {
                if (s1 == 0 && W2 == 0) continue;
                int s[2] = {s1, W2};
                int id = s1 + (L + 1) * W2;
                if (!p3zero[id]) continue;
                if (!B.add(row_of_point(M2, s), 1)) { alive = false; break; }
            }
            if (!alive) break;
            /* the rectangle [0,W1] x [0,W2] is feasible only if every smaller
               W2 was feasible, which incremental growth guarantees */
            u128 S = (u128)(W1 + 1) * (u128)(W2 + 1);
            if (W1 > 0 && W2 > 0 && S > bestS) {
                bestS = S;
                bestW[0] = W1;
                bestW[1] = W2;
                B.extract(M2.m, bestc2);
                found = true;
            }
        }
    }
    return found;
}

static void fill_p3zero_box(const Mono &M3, const vector<int> &c3, int L, vector<uint8_t> &z) {
    int r = M3.r;
    int base = L + 1;
    int npts = 1;
    for (int i = 0; i < r; i++) npts *= base;
    z.assign(npts, 0);
    int s[MAXR];
    for (int id = 0; id < npts; id++) {
        decode_point(r, L, id, s);
        z[id] = eval_poly(M3, c3, s, 3) == 0;
    }
}

/* r=3: for each (W1,W2), grow W3 incrementally. */
static bool best_box_r3(const Mono &M2, const vector<uint8_t> &p3zero, int L,
                        int *bestW, vector<int> &bestc2, u128 &bestS, const Clock &clk) {
    bestS = 0;
    bool found = false;
    int base = L + 1;
    for (int W1 = 0; W1 <= L; W1++) {
        for (int W2 = 0; W2 <= L; W2++) {
            if (clk.up()) return found;
            Basis2 B;
            B.reset(M2.m - 1);
            bool alive = true;
            for (int W3 = 0; W3 <= L && alive; W3++) {
                for (int s1 = 0; s1 <= W1 && alive; s1++) {
                    for (int s2 = 0; s2 <= W2 && alive; s2++) {
                        if (s1 == 0 && s2 == 0 && W3 == 0) continue;
                        int s[3] = {s1, s2, W3};
                        int id = s1 + base * (s2 + base * W3);
                        if (!p3zero[id]) continue;
                        if (!B.add(row_of_point(M2, s), 1)) alive = false;
                    }
                }
                if (!alive) break;
                u128 S = (u128)(W1 + 1) * (u128)(W2 + 1) * (u128)(W3 + 1);
                if (W1 > 0 && W2 > 0 && W3 > 0 && S > bestS) {
                    bestS = S;
                    bestW[0] = W1; bestW[1] = W2; bestW[2] = W3;
                    B.extract(M2.m, bestc2);
                    found = true;
                }
            }
        }
    }
    return found;
}

/* r=4: enumerate W1..W3, grow W4. L is kept small by the caller. */
static bool best_box_r4(const Mono &M2, const vector<uint8_t> &p3zero, int L,
                        int *bestW, vector<int> &bestc2, u128 &bestS, const Clock &clk) {
    bestS = 0;
    bool found = false;
    int base = L + 1;
    for (int W1 = 0; W1 <= L; W1++) {
        for (int W2 = 0; W2 <= L; W2++) {
            for (int W3 = 0; W3 <= L; W3++) {
                if (clk.up()) return found;
                Basis2 B;
                B.reset(M2.m - 1);
                bool alive = true;
                for (int W4 = 0; W4 <= L && alive; W4++) {
                    for (int s1 = 0; s1 <= W1 && alive; s1++)
                    for (int s2 = 0; s2 <= W2 && alive; s2++)
                    for (int s3 = 0; s3 <= W3 && alive; s3++) {
                        if (!s1 && !s2 && !s3 && !W4) continue;
                        int s[4] = {s1, s2, s3, W4};
                        int id = s1 + base * (s2 + base * (s3 + base * W4));
                        if (!p3zero[id]) continue;
                        if (!B.add(row_of_point(M2, s), 1)) alive = false;
                    }
                    if (!alive) break;
                    u128 S = (u128)(W1 + 1) * (W2 + 1) * (W3 + 1) * (W4 + 1);
                    if (W1 > 0 && W2 > 0 && W3 > 0 && W4 > 0 && S > bestS) {
                        bestS = S;
                        bestW[0] = W1; bestW[1] = W2; bestW[2] = W3; bestW[3] = W4;
                        B.extract(M2.m, bestc2);
                        found = true;
                    }
                }
            }
        }
    }
    return found;
}

static void consider_pair(Best &best, int r, const Mono &M2, const Mono &M3,
                          const vector<int> &c2, const vector<int> &c3,
                          const int *W, u128 S, const string &tag) {
    Best cur;
    cur.r = r;
    cur.M2 = M2.m;
    cur.M3 = M3.m;
    cur.S = S;
    cur.denom = ipow_u128(2, r) * (u128)M2.m * (u128)M3.m;
    cur.c2 = c2;
    cur.c3 = c3;
    cur.tag = tag;
    cur.have = true;
    for (int i = 0; i < r; i++) {
        cur.W[i] = W[i];
        cur.deg2[i] = M2.deg[i];
        cur.deg3[i] = M3.deg[i];
    }
    if (better(cur, best)) best = cur;
}

/* Verify a candidate covers its box; used as a safety check before recording. */
static bool covers_box(const Mono &M2, const Mono &M3, const vector<int> &c2,
                       const vector<int> &c3, const int *W) {
    int r = M2.r;
    int s0[MAXR] = {0, 0, 0, 0};
    if (eval_poly(M2, c2, s0, 2) || eval_poly(M3, c3, s0, 3)) return false;
    int n = point_count(r, W);
    int s[MAXR];
    for (int t = 1; t < n; t++) {
        int u = t;
        for (int i = 0; i < r; i++) {
            s[i] = u % (W[i] + 1);
            u /= (W[i] + 1);
        }
        if (eval_poly(M2, c2, s, 2) == 0 && eval_poly(M3, c3, s, 3) == 0) return false;
    }
    return true;
}

/* ---------- univariate seeds, used as building blocks ---------- */

static void seed_alt(int d, vector<int> &c3) {
    /* binomial coefficients c[1..d], c[0]=0; alternating 1,2,1,2,... */
    c3.assign(d + 1, 0);
    for (int k = 1; k <= d; k++) c3[k] = (k % 2) ? 1 : 2;
}

static int first_zero_univariate_p3(const vector<int> &c3, int limit) {
    int d = (int)c3.size() - 1;
    for (int s = 1; s <= limit; s++) {
        int v = 0;
        for (int k = 1; k <= d && k <= s; k++) v = (v + c3[k] * bin3[s][k]) % 3;
        if (v == 0) return s;
    }
    return limit + 1;
}

/* Build a multivariate P3 that applies a univariate binomial polynomial to
   coordinate `axis`, with the given individual degree rectangle (degree d on
   that axis, degree 0 elsewhere). */
static void lift_axis_p3(int r, int axis, const vector<int> &uni, Mono &M, vector<int> &c) {
    int deg[MAXR] = {0, 0, 0, 0};
    int d = (int)uni.size() - 1;
    deg[axis] = d;
    M = make_mono(r, deg);
    c.assign(M.m, 0);
    for (int k = 0; k <= d; k++) {
        int alpha[MAXR] = {0, 0, 0, 0};
        alpha[axis] = k;
        c[mono_index(M, alpha)] = uni[k];
    }
}

/* P3(s) = uni(sum_i a_i s_i) is NOT a binomial polynomial of low individual
   degree in general, so linear forms are realized by substituting the
   univariate binomial expansion only when the form is a single scaled
   coordinate.  Scaled coordinates s_i -> alpha * s_i are handled by the
   caller through precomposition tables when needed.  Here we also support
   the product of two axis seeds and the sum of two axis seeds, both of which
   stay inside the binomial rectangle. */

static void product_axes_p3(int r, int ax, int ay, const vector<int> &u,
                            const vector<int> &v, Mono &M, vector<int> &c) {
    int deg[MAXR] = {0, 0, 0, 0};
    deg[ax] = (int)u.size() - 1;
    deg[ay] = max(deg[ay], (int)v.size() - 1);
    if (ax == ay) deg[ax] = (int)u.size() + (int)v.size() - 2;
    M = make_mono(r, deg);
    c.assign(M.m, 0);
    /* (sum_k u_k binom(s_ax,k)) * (sum_l v_l binom(s_ay,l)).
       Product of binomials in the SAME variable is not a single binomial, so
       this helper requires ax != ay. */
    for (int k = 0; k < (int)u.size(); k++) {
        for (int l = 0; l < (int)v.size(); l++) {
            if (!u[k] || !v[l]) continue;
            int alpha[MAXR] = {0, 0, 0, 0};
            alpha[ax] = k;
            alpha[ay] += l;
            int idx = mono_index(M, alpha);
            c[idx] = (c[idx] + u[k] * v[l]) % 3;
        }
    }
}

static void sum_axes_p3(int r, int ax, int ay, const vector<int> &u,
                        const vector<int> &v, Mono &M, vector<int> &c) {
    int deg[MAXR] = {0, 0, 0, 0};
    deg[ax] = max(deg[ax], (int)u.size() - 1);
    deg[ay] = max(deg[ay], (int)v.size() - 1);
    M = make_mono(r, deg);
    c.assign(M.m, 0);
    for (int k = 1; k < (int)u.size(); k++) {
        int alpha[MAXR] = {0, 0, 0, 0};
        alpha[ax] = k;
        int idx = mono_index(M, alpha);
        c[idx] = (c[idx] + u[k]) % 3;
    }
    for (int l = 1; l < (int)v.size(); l++) {
        int alpha[MAXR] = {0, 0, 0, 0};
        alpha[ay] = l;
        int idx = mono_index(M, alpha);
        c[idx] = (c[idx] + v[l]) % 3;
    }
}

/* Evaluate one P3 candidate against several P2 degree rectangles. */
static void scan_p3(Best &best, int r, int L, const Mono &M3, const vector<int> &c3,
                    const vector<Mono> &p2monos, const Clock &clk, const string &tag) {
    vector<uint8_t> z;
    fill_p3zero_box(M3, c3, L, z);
    for (const Mono &M2 : p2monos) {
        if (clk.up()) return;
        if (M2.m - 1 > MAXM || M3.m > MAXM3) continue;
        int W[MAXR] = {0, 0, 0, 0};
        vector<int> c2;
        u128 S = 0;
        bool ok = false;
        if (r == 2) ok = best_box_r2(M2, z, L, W, c2, S);
        else if (r == 3) ok = best_box_r3(M2, z, L, W, c2, S, clk);
        else ok = best_box_r4(M2, z, L, W, c2, S, clk);
        if (!ok) continue;
        if (!covers_box(M2, M3, c2, c3, W)) {
            fprintf(stderr, "internal cover check failed for %s\n", tag.c_str());
            continue;
        }
        consider_pair(best, r, M2, M3, c2, c3, W, S, tag);
    }
}

static vector<Mono> p2_rectangles(int r, int maxdeg, int maxm) {
    vector<Mono> out;
    int deg[MAXR];
    auto rec = [&](auto &&self, int i) -> void {
        if (i == r) {
            Mono M = make_mono(r, deg);
            if (M.m <= maxm && M.m - 1 <= MAXM) out.push_back(M);
            return;
        }
        for (int d = 0; d <= maxdeg; d++) {
            deg[i] = d;
            self(self, i + 1);
        }
    };
    rec(rec, 0);
    return out;
}

/* exhaustive P3 for tiny rectangles */
static void exhaustive_p3(Best &best, int r, int L, const Mono &M3,
                          const vector<Mono> &p2monos, const Clock &clk) {
    int free = M3.m - 1;
    if (free > 8) return; /* 3^8 = 6561 */
    long total = 1;
    for (int i = 0; i < free; i++) total *= 3;
    vector<int> c3(M3.m, 0);
    for (long code = 0; code < total; code++) {
        if (clk.up()) return;
        long t = code;
        for (int i = 1; i < M3.m; i++) { c3[i] = (int)(t % 3); t /= 3; }
        scan_p3(best, r, L, M3, c3, p2monos, clk, "exhaustive");
    }
}

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t rnd() {
    rng_state ^= rng_state >> 12;
    rng_state ^= rng_state << 25;
    rng_state ^= rng_state >> 27;
    return rng_state * 0x2545F4914F6CDD1DULL;
}

static void random_search(Best &best, int r, int L, int trials, const Clock &clk) {
    int maxdeg3 = (r == 2 ? 6 : (r == 3 ? 3 : 2));
    int maxdeg2 = (r == 2 ? 5 : (r == 3 ? 2 : 1));
    auto p2s_all = p2_rectangles(r, maxdeg2, MAXM + 1);
    for (int t = 0; t < trials; t++) {
        if (clk.up()) return;
        int deg[MAXR];
        int m = 1;
        for (int i = 0; i < r; i++) {
            deg[i] = (int)(rnd() % (maxdeg3 + 1));
            m *= (deg[i] + 1);
        }
        if (m > MAXM3) continue;
        Mono M3 = make_mono(r, deg);
        vector<int> c3(M3.m, 0);
        int mode = (int)(rnd() % 4);
        for (int i = 1; i < M3.m; i++) {
            if (mode == 0) c3[i] = (int)(rnd() % 3);          /* dense */
            else if (mode == 1) c3[i] = (rnd() % 4 == 0) ? (int)(rnd() % 3) : 0; /* sparse */
            else if (mode == 2) c3[i] = (i & 1) ? 1 : 2;      /* alternating */
            else c3[i] = (rnd() % 5 == 0) ? 1 : 0;
        }
        /* keep a modest menu of P2 rectangles so each trial stays cheap */
        vector<Mono> menu;
        for (const Mono &M : p2s_all) {
            if (M.m <= (r == 2 ? 36 : 16)) menu.push_back(M);
        }
        scan_p3(best, r, L, M3, c3, menu, clk, "random");
    }
}

/* Binomial coefficients of a function given on the rectangle
   0..deg_i, assuming the binomial degree is at most deg. */
static void newton_box(int r, const int *deg, const vector<int> &vals, int p, vector<int> &coeff) {
    Mono M = make_mono(r, deg);
    coeff.assign(M.m, 0);
    int beta[MAXR], alpha[MAXR];
    for (int ia = 0; ia < M.m; ia++) {
        decode_mono(M, ia, alpha);
        int acc = 0;
        /* iterate beta <= alpha */
        int bidx_n = 1;
        for (int i = 0; i < r; i++) bidx_n *= (alpha[i] + 1);
        for (int t = 0; t < bidx_n; t++) {
            int u = t, sign = 1, bin = 1, vid = 0, stride = 1;
            for (int i = 0; i < r; i++) {
                beta[i] = u % (alpha[i] + 1);
                u /= (alpha[i] + 1);
                int diff = alpha[i] - beta[i];
                if (diff & 1) sign = -sign;
                int bc = (p == 2) ? bin2[alpha[i]][beta[i]] : bin3[alpha[i]][beta[i]];
                bin *= bc;
                vid += beta[i] * stride;
                stride *= (deg[i] + 1);
            }
            int term = sign * bin * vals[vid];
            acc += term;
        }
        acc %= p;
        if (acc < 0) acc += p;
        coeff[ia] = acc;
    }
}

static int uni_eval3(const vector<int> &c, int s) {
    int v = 0;
    int d = (int)c.size() - 1;
    for (int k = 1; k <= d && k <= s; k++) v = (v + c[k] * bin3[s][k]) % 3;
    return v;
}

/* Tensor a pure ternary univariate seed across the first two axes:
   P(s) = u(s1) + u(s2) * (1 - u(s1)^2). Nonzero if either axis is nonzero,
   provided u itself is {used as a cover} — the formula returns 0 only when
   both u(s1) and u(s2) are 0, because 1 - u^2 is 1 exactly on F3-zeros. */
static void tensor_seed_p3(int r, const vector<int> &uni, Mono &M, vector<int> &c) {
    int d = (int)uni.size() - 1;
    int deg[MAXR] = {0, 0, 0, 0};
    for (int ax = 0; ax < r; ax++) deg[ax] = (ax + 1 == r) ? d : min(LCAP, 2 * d);
    M = make_mono(r, deg);
    int side[MAXR];
    int n = 1;
    for (int i = 0; i < r; i++) {
        side[i] = deg[i] + 1;
        n *= side[i];
    }
    vector<int> vals(n, 0);
    int s[MAXR];
    for (int id = 0; id < n; id++) {
        int u = id;
        for (int i = 0; i < r; i++) {
            s[i] = u % side[i];
            u /= side[i];
        }
        int a = uni_eval3(uni, s[0]);
        int b = (r >= 2) ? uni_eval3(uni, s[1]) : 0;
        int v = a;
        if (a == 0) v = b;
        /* fold further axes with the same selector */
        for (int ax = 2; ax < r; ax++) {
            if (v == 0) v = uni_eval3(uni, s[ax]);
        }
        vals[id] = v;
    }
    newton_box(r, deg, vals, 3, c);
}

static void structured_search(Best &best, int r, int L, const Clock &clk) {
    vector<int> seeds_d = {2, 3, 8, 9, 17, 26, 27};
    auto p2s = p2_rectangles(r, r == 2 ? 4 : 2, r == 2 ? 36 : 27);
    for (int d : seeds_d) {
        if (d > L) continue;
        if (clk.up()) return;
        vector<int> uni;
        seed_alt(d, uni);
        for (int ax = 0; ax < r; ax++) {
            Mono M3;
            vector<int> c3;
            lift_axis_p3(r, ax, uni, M3, c3);
            scan_p3(best, r, L, M3, c3, p2s, clk, "axis-seed");
        }
        if (r >= 2) {
            Mono M3;
            vector<int> c3;
            sum_axes_p3(r, 0, 1, uni, uni, M3, c3);
            scan_p3(best, r, L, M3, c3, p2s, clk, "sum-seed");
            if (d <= 9) {
                product_axes_p3(r, 0, 1, uni, uni, M3, c3);
                scan_p3(best, r, L, M3, c3, p2s, clk, "product-seed");
            }
            if (2 * d <= LCAP) {
                tensor_seed_p3(r, uni, M3, c3);
                if (M3.m <= MAXM3) scan_p3(best, r, L, M3, c3, p2s, clk, "tensor-seed");
            }
        }
    }
    /* BBR-style indicators: nonzero unless the coordinate is 0 mod 3^b */
    for (int b = 1; b <= 3; b++) {
        if (clk.up()) return;
        int period = 1;
        for (int i = 0; i < b; i++) period *= 3;
        int deg = period - 1;
        if (deg > LCAP) continue;
        /* build binomial coefficients of the period indicator by Newton interpolation */
        vector<int> vals(period);
        for (int s = 0; s < period; s++) vals[s] = (s % period == 0) ? 0 : 1;
        vector<int> uni(deg + 1, 0);
        vector<int> row = vals;
        for (int k = 0; k <= deg; k++) {
            uni[k] = row[0];
            for (int i = 0; i + 1 < (int)row.size(); i++) row[i] = (row[i + 1] - row[i] + 9) % 3;
            row.pop_back();
        }
        for (int ax = 0; ax < r; ax++) {
            Mono M3;
            vector<int> c3;
            lift_axis_p3(r, ax, uni, M3, c3);
            scan_p3(best, r, min(L, period * 2), M3, c3, p2s, clk, "period-indicator");
        }
    }
}

static void write_json(const char *path, const Best &b, int L, double elapsed) {
    FILE *f = fopen(path, "w");
    if (!f) { perror(path); exit(1); }
    char sbuf[64], dbuf[64];
    print_u128(b.S, sbuf);
    u128 den = (u128)b.M2 * (u128)b.M3;
    print_u128(den, dbuf);
    fprintf(f, "{\n");
    fprintf(f, "  \"r\": %d,\n", b.r);
    fprintf(f, "  \"L\": %d,\n", L);
    fprintf(f, "  \"W\": [");
    for (int i = 0; i < b.r; i++) fprintf(f, "%d%s", b.W[i], i + 1 < b.r ? ", " : "");
    fprintf(f, "],\n");
    fprintf(f, "  \"deg2\": [");
    for (int i = 0; i < b.r; i++) fprintf(f, "%d%s", b.deg2[i], i + 1 < b.r ? ", " : "");
    fprintf(f, "],\n");
    fprintf(f, "  \"deg3\": [");
    for (int i = 0; i < b.r; i++) fprintf(f, "%d%s", b.deg3[i], i + 1 < b.r ? ", " : "");
    fprintf(f, "],\n");
    fprintf(f, "  \"M2\": %d,\n", b.M2);
    fprintf(f, "  \"M3\": %d,\n", b.M3);
    fprintf(f, "  \"S\": %s,\n", sbuf);
    fprintf(f, "  \"M2M3\": %s,\n", dbuf);
    fprintf(f, "  \"tag\": \"%s\",\n", b.tag.c_str());
    fprintf(f, "  \"elapsed_sec\": %.3f,\n", elapsed);
    fprintf(f, "  \"c2\": [");
    for (int i = 0; i < (int)b.c2.size(); i++) fprintf(f, "%d%s", b.c2[i], i + 1 < (int)b.c2.size() ? ", " : "");
    fprintf(f, "],\n");
    fprintf(f, "  \"c3\": [");
    for (int i = 0; i < (int)b.c3.size(); i++) fprintf(f, "%d%s", b.c3[i], i + 1 < (int)b.c3.size() ? ", " : "");
    fprintf(f, "]\n");
    fprintf(f, "}\n");
    fclose(f);
}

static int scan_limit_for(int r) {
    /* Wide enough for the degree-27 ternary seed (first common zero 55)
       when the tensor monomial budget fits, and for the smaller seeds
       that fit at r = 3 and r = 4. */
    if (r == 2) return 60;
    if (r == 3) return 20;
    return 12;
}

int main(int argc, char **argv) {
    double budget = 170.0;
    const char *outdir = "experiments/wave38c";
    if (argc > 1) budget = atof(argv[1]);
    if (argc > 2) outdir = argv[2];
    build_binom();
    Clock clk(budget);

    Best global;
    /* Search each arity. Split the budget so later arities still run. */
    double slice[5] = {0, 0, 0.46, 0.30, 0.24};
    for (int r = 2; r <= 4; r++) {
        if (clk.up()) break;
        R = r;
        int L = scan_limit_for(r);
        double start = clk.elapsed();
        double stop_at = min(budget, start + budget * slice[r]);
        Clock local(stop_at); /* absolute? no: local clock starts now */
        /* Use the global clock by wrapping: pass a clock whose limit is stop_at
           measured from the global start. Simpler to construct from remaining. */
        Clock phase(max(1.0, stop_at - clk.elapsed()));
        Best best;
        printf("SEARCH r=%d L=%d phase_budget=%.1f\n", r, L, phase.limit);
        fflush(stdout);

        /* tiny exhaustive rectangles */
        int exh_deg = (r == 2 ? 2 : 1);
        int deg3[MAXR];
        for (int i = 0; i < r; i++) deg3[i] = exh_deg;
        Mono Mex = make_mono(r, deg3);
        auto p2ex = p2_rectangles(r, exh_deg, MAXM + 1);
        exhaustive_p3(best, r, min(L, r == 2 ? 24 : 8), Mex, p2ex, phase);

        structured_search(best, r, L, phase);
        random_search(best, r, L, 1000000, phase);

        if (best.have) {
            char path[512];
            snprintf(path, sizeof path, "%s/best_r%d.json", outdir, r);
            write_json(path, best, L, clk.elapsed());
            char sbuf[64];
            print_u128(best.S, sbuf);
            u128 thresh = ipow_u128(2, r) * (u128)best.M2 * (u128)best.M3;
            printf("BEST r=%d S=%s M2=%d M3=%d W=", r, sbuf, best.M2, best.M3);
            for (int i = 0; i < r; i++) printf("%d%s", best.W[i], i + 1 < r ? "," : "");
            printf(" tag=%s LAMBDA_GT_2 %s\n", best.tag.c_str(), best.S > thresh ? "yes" : "no");
            if (!global.have || better(best, global)) {
                /* better() assumes equal r; keep the candidate with larger
                   raw improvement over its own threshold S / (2^r M2 M3). */
            }
            /* track the candidate maximizing S / (2^r M2 M3) */
            auto score_gt = [](const Best &a, const Best &b) {
                if (!b.have) return true;
                if (!a.have) return false;
                u128 left = a.S * ipow_u128(2, b.r) * (u128)b.M2 * (u128)b.M3;
                u128 right = b.S * ipow_u128(2, a.r) * (u128)a.M2 * (u128)a.M3;
                return left > right;
            };
            if (score_gt(best, global)) global = best;
        } else {
            printf("BEST r=%d none\n", r);
        }
        fflush(stdout);
    }

    if (global.have) {
        char path[512];
        snprintf(path, sizeof path, "%s/best.json", outdir);
        write_json(path, global, scan_limit_for(global.r), clk.elapsed());
        u128 thresh = ipow_u128(2, global.r) * (u128)global.M2 * (u128)global.M3;
        char sbuf[64];
        print_u128(global.S, sbuf);
        printf("GLOBAL r=%d S=%s M2=%d M3=%d LAMBDA_GT_2 %s\n",
               global.r, sbuf, global.M2, global.M3, global.S > thresh ? "yes" : "no");
    } else {
        printf("GLOBAL none\n");
    }
    printf("ELAPSED %.3f\n", clk.elapsed());
    return 0;
}
