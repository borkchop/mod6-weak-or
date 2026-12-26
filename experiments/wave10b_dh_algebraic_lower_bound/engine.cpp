// Wave 10B: anatomy of minimal F3 H-gates and constructive castle tests.
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave10b_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u64 = uint64_t;
using u32 = uint32_t;

static int wt(u32 x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static int choose3[32][32];
static void init_choose3() {
    for (int n = 0; n < 32; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

struct Block {
    u64 one, two;
};
using Row = vector<Block>;

static int nblocks_of(int m) { return (m + 63) >> 6; }

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    u64 bit = 1ULL << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

static void row_submul_from(Row &a, const Row &b, int factor, int from) {
    int len = (int)a.size();
    if (factor != 1 && factor != 2) return;
    for (int j = from; j < len; ++j) {
        u64 p = a[j].one, m = a[j].two;
        u64 s = (factor == 2) ? b[j].one : b[j].two;
        u64 t = (factor == 2) ? b[j].two : b[j].one;
        u64 z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}

static vector<int> load_q(const string &path, int n) {
    ifstream in(path);
    string s;
    in >> s;
    int L = 1 << n;
    if ((int)s.size() != L) {
        cerr << "bad q length " << s.size() << " expected " << L << "\n";
        exit(1);
    }
    vector<int> q(L);
    for (int i = 0; i < L; ++i) q[i] = s[i] == '1';
    if (q[0] != 0) {
        cerr << "q(0) != 0\n";
        exit(1);
    }
    return q;
}

static void write_table(const string &path, const vector<int> &v) {
    ofstream out(path);
    for (int x : v) out << x;
    out << "\n";
}

static void transform_pm(vector<int> &v, int sign) {
    int L = (int)v.size();
    for (int b = 1; b < L; b *= 2)
        for (int x = 0; x < L; ++x)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}

static void mobius_f3(vector<int> &a) {
    int L = (int)a.size();
    int n = 0;
    while ((1 << n) < L) ++n;
    for (int i = 0; i < n; ++i) {
        int bit = 1 << i;
        for (int m = 0; m < L; ++m)
            if (m & bit) a[m] = md(a[m] - a[m ^ bit]);
    }
}

static int anf_degree_f3(vector<int> a) {
    int L = (int)a.size();
    mobius_f3(a);
    int deg = 0;
    for (int m = 0; m < L; ++m)
        if (a[m]) deg = max(deg, wt((u32)m));
    return deg;
}

static int support_size(const vector<int> &h) {
    int s = 0;
    for (int v : h)
        if (v) ++s;
    return s;
}

static int hamming_weight_nonzero(const vector<int> &h) { return support_size(h); }

static bool is_gate(const vector<int> &q, const vector<int> &h) {
    if (h[0] != 1) return false;
    for (size_t x = 1; x < q.size(); ++x)
        if (q[x] && h[x]) return false;
    return true;
}

// -------------------- interpolator / solution space --------------------
// Port of the Wave 7C origin interpolator, extended with kernel dimension
// and reconstruction from free low-weight zero values.
struct GateSpace {
    int n = 0, k = -1, allowed = 0;
    int last = 0, nfree = 0, rank = 0;
    bool feasible = false;
    vector<int> q;
    vector<int> index;   // point -> column, origin -> last
    vector<int> col;     // column -> point
    vector<Row> pivot;
    vector<int> leading;
    vector<int> free_cols;
    vector<int> particular;  // truth table
};

static GateSpace build_space(int n, const vector<int> &q, int k, int allowed) {
    GateSpace S;
    S.n = n;
    S.k = k;
    S.allowed = allowed;
    S.q = q;
    const int L = 1 << n;
    if (k < 0) return S;
    if (k >= n) {
        S.feasible = true;
        S.particular.assign(L, 0);
        S.particular[0] = 1;
        S.nfree = 0;
        for (int x = 1; x < L; ++x)
            if (q[x] == allowed) ++S.nfree;
        return S;
    }
    S.index.assign(L, -1);
    for (int j = k; j > 0; --j)
        for (int u = 1; u < L; ++u)
            if (wt((u32)u) == j && q[u] == allowed) {
                S.index[u] = (int)S.col.size();
                S.col.push_back(u);
            }
    S.last = (int)S.col.size();
    int len = 1 + (S.last >> 6);
    S.index[0] = S.last;
    S.pivot.assign(S.last, Row());
    S.leading.assign(S.last, 0);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[64] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < L; ++x) {
            if (wt((u32)x) != w || q[x] == allowed) continue;
            Row row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (S.index[u] >= 0) write_cell(row, S.index[u], coeff[wt((u32)u)]);
            write_cell(row, S.last, coeff[0]);
            int b = 0;
            bool inconsistent = false;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == S.last) {
                    inconsistent = true;
                    break;
                }
                int v = read_cell(row, i);
                if (!S.leading[i]) {
                    S.leading[i] = v;
                    S.pivot[i] = std::move(row);
                    break;
                }
                row_submul_from(row, S.pivot[i], v == S.leading[i] ? 1 : 2, b);
            }
            if (inconsistent) return S;
        }
    }
    S.feasible = true;
    for (int i = 0; i < S.last; ++i) {
        if (S.leading[i]) ++S.rank;
        else S.free_cols.push_back(i);
    }
    S.nfree = (int)S.free_cols.size();
    return S;
}

static vector<int> realize(const GateSpace &S, const vector<int> &free_vals) {
    const int L = 1 << S.n;
    vector<int> values(L, 0);
    values[0] = 1;
    if (S.k >= S.n) {
        // Degree n: unique interpolant is delta_0 if we force zeros off origin
        // on the complementary set; here we only need one witness.
        return values;
    }
    vector<int> assign(S.last, 0);
    for (int t = 0; t < S.nfree; ++t) assign[S.free_cols[t]] = free_vals[t] % 3;
    for (int i = S.last - 1; i >= 0; --i) {
        if (!S.leading[i]) {
            values[S.col[i]] = assign[i];
            continue;
        }
        int s = read_cell(S.pivot[i], S.last);
        for (int j = i + 1; j < S.last; ++j) s += read_cell(S.pivot[i], j) * values[S.col[j]];
        values[S.col[i]] = md(s * (3 - S.leading[i]));
    }
    transform_pm(values, 2);
    for (int x = 0; x < L; ++x)
        if (wt((u32)x) > S.k) values[x] = 0;
    transform_pm(values, 1);
    return values;
}

static vector<int> particular_gate(const GateSpace &S) {
    vector<int> z(S.nfree, 0);
    auto h = realize(S, z);
    if (h[0] != 1) return {};
    for (int x = 1; x < (1 << S.n); ++x)
        if (S.q[x] != S.allowed && h[x]) return {};
    return h;
}

static bool try_degree(int n, const vector<int> &q, int k, int allowed, vector<int> *out, GateSpace *space) {
    GateSpace S = build_space(n, q, k, allowed);
    if (!S.feasible) return false;
    auto p = particular_gate(S);
    if (p.empty() && k < n) return false;
    if (k >= n) {
        p.assign(1 << n, 0);
        p[0] = 1;
    }
    if (out) *out = std::move(p);
    if (space) *space = std::move(S);
    return true;
}

static int min_degree_color(int n, const vector<int> &q, int allowed, vector<int> *out, GateSpace *space) {
    int lo = 0, hi = n, best = n;
    vector<int> bestp, tmp;
    GateSpace bestS, tmpS;
    // Degree n is always feasible via delta_0.
    try_degree(n, q, n, allowed, &bestp, &bestS);
    while (lo <= hi) {
        int mid = (lo + hi) >> 1;
        if (try_degree(n, q, mid, allowed, &tmp, &tmpS)) {
            best = mid;
            bestp = tmp;
            bestS = std::move(tmpS);
            hi = mid - 1;
        } else {
            lo = mid + 1;
        }
    }
    if (out) *out = bestp;
    if (space) *space = std::move(bestS);
    return best;
}

// -------------------- subcube dimension --------------------
static bool origin_subcube_in_Z(const vector<int> &q, int n, u32 mask) {
    // All points supported inside `mask` must be zeros.
    u32 x = mask;
    while (true) {
        if (q[x]) return false;
        if (x == 0) break;
        x = (x - 1) & mask;
    }
    return true;
}

static int dim_origin_subcube(const vector<int> &q, int n, u32 *witness) {
    int best = 0;
    u32 bestm = 0;
    int L = 1 << n;
    for (int mask = 0; mask < L; ++mask) {
        int k = wt((u32)mask);
        if (k <= best) continue;
        if (origin_subcube_in_Z(q, n, (u32)mask)) {
            best = k;
            bestm = (u32)mask;
        }
    }
    if (witness) *witness = bestm;
    return best;
}

static int dim_any_subcube(const vector<int> &q, int n) {
    // Maximum dimension of any coordinate subcube contained in Z(q).
    int best = 0;
    int L = 1 << n;
    for (int freem = 0; freem < L; ++freem) {
        int k = wt((u32)freem);
        if (k <= best) continue;
        int fixed = ((L - 1) ^ freem);
        // Enumerate assignments of fixed bits.
        int fcount = n - k;
        int F = 1 << fcount;
        vector<int> fixed_bits;
        for (int i = 0; i < n; ++i)
            if ((fixed >> i) & 1) fixed_bits.push_back(i);
        bool found = false;
        for (int a = 0; a < F && !found; ++a) {
            int base = 0;
            for (int t = 0; t < fcount; ++t)
                if ((a >> t) & 1) base |= 1 << fixed_bits[t];
            bool ok = true;
            u32 x = (u32)freem;
            while (true) {
                if (q[base | (int)x]) {
                    ok = false;
                    break;
                }
                if (x == 0) break;
                x = (x - 1) & (u32)freem;
            }
            if (ok) found = true;
        }
        if (found) best = k;
    }
    return best;
}

// -------------------- support search --------------------
struct SupportSearch {
    int min_found = 1 << 30;
    int samples = 0;
    int exact = 0;
    vector<int> bestH;
};

static SupportSearch search_min_support(const GateSpace &S, int enum_cap, int sample_cap, uint64_t seed) {
    SupportSearch R;
    if (!S.feasible) return R;
    const int L = 1 << S.n;
    auto consider = [&](const vector<int> &h) {
        int s = support_size(h);
        if (s < R.min_found) {
            R.min_found = s;
            R.bestH = h;
        }
    };
    vector<int> z(S.nfree, 0);
    consider(realize(S, z));
    if (S.k >= S.n) {
        R.min_found = 1;
        R.bestH.assign(L, 0);
        R.bestH[0] = 1;
        R.exact = 1;
        return R;
    }
    long long space = 1;
    int enumerable = 1;
    for (int i = 0; i < S.nfree; ++i) {
        if (space > enum_cap / 3) {
            enumerable = 0;
            break;
        }
        space *= 3;
    }
    if (enumerable && space <= enum_cap) {
        R.exact = 1;
        vector<int> fv(S.nfree, 0);
        for (long long t = 1; t < space; ++t) {
            long long u = t;
            for (int i = 0; i < S.nfree; ++i) {
                fv[i] = (int)(u % 3);
                u /= 3;
            }
            consider(realize(S, fv));
            ++R.samples;
        }
        return R;
    }
    mt19937_64 rng(seed);
    vector<int> fv(S.nfree, 0);
    int budget = sample_cap;
    for (int s = 0; s < sample_cap; ++s) {
        for (int i = 0; i < S.nfree; ++i) fv[i] = (int)(rng() % 3);
        consider(realize(S, fv));
        ++R.samples;
    }
    // Sparse free-variable assignments: most coordinates stay 0.
    for (int s = 0; s < sample_cap && S.nfree > 0; ++s) {
        fill(fv.begin(), fv.end(), 0);
        int flips = 1 + (int)(rng() % min(6, S.nfree));
        for (int t = 0; t < flips; ++t) fv[rng() % S.nfree] = 1 + (int)(rng() % 2);
        consider(realize(S, fv));
        ++R.samples;
    }
    // Bounded coordinate descent: touch at most 48 free coordinates.
    auto descend = [&](vector<int> cur) {
        auto h = realize(S, cur);
        int best = support_size(h);
        int touched = 0;
        int limit = min(S.nfree, 48);
        for (int step = 0; step < limit && budget > 0; ++step) {
            int i = (S.nfree <= 48) ? step : (int)(rng() % S.nfree);
            int old = cur[i];
            int bestv = old;
            for (int v = 0; v < 3; ++v) {
                if (v == old) continue;
                cur[i] = v;
                auto hh = realize(S, cur);
                int ss = support_size(hh);
                ++R.samples;
                --budget;
                if (ss < best) {
                    best = ss;
                    bestv = v;
                    h = std::move(hh);
                }
            }
            cur[i] = bestv;
            ++touched;
        }
        (void)touched;
        consider(h);
    };
    descend(z);
    for (int r = 0; r < 4; ++r) {
        for (int i = 0; i < S.nfree; ++i) fv[i] = (int)(rng() % 3);
        descend(fv);
    }
    return R;
}

// Sparse Z-side search: assign small support on zeros and test degree.
static SupportSearch sparse_support_probe(int n, const vector<int> &q, int D, int max_support, int trials, uint64_t seed) {
    SupportSearch R;
    const int L = 1 << n;
    vector<int> zeros;
    for (int x = 1; x < L; ++x)
        if (!q[x]) zeros.push_back(x);
    mt19937_64 rng(seed);
    vector<int> h(L, 0);
    h[0] = 1;
    // Support 1: origin indicator, degree n.
    if (anf_degree_f3(h) <= D) {
        R.min_found = 1;
        R.bestH = h;
        R.exact = 1;
        return R;
    }
    for (int s = 2; s <= max_support; ++s) {
        int local_trials = trials;
        if (s == 2) local_trials = min(trials, (int)zeros.size());
        for (int t = 0; t < local_trials; ++t) {
            fill(h.begin(), h.end(), 0);
            h[0] = 1;
            // sample s-1 extra zeros
            for (int j = 0; j < s - 1; ++j) {
                int x = zeros[rng() % zeros.size()];
                h[x] = 1 + (int)(rng() % 2);
            }
            ++R.samples;
            if (!is_gate(q, h)) continue;
            if (anf_degree_f3(h) <= D) {
                int ss = support_size(h);
                if (ss < R.min_found) {
                    R.min_found = ss;
                    R.bestH = h;
                }
                break;
            }
        }
        if (R.min_found <= s) break;
    }
    return R;
}

// -------------------- factorization probes --------------------
static int dot3(u32 a_ones, u32 a_twos, int x) {
    // a encoded as two bitmasks of +1 and +2 coefficients.
    int s = wt(a_ones & (u32)x) + 2 * wt(a_twos & (u32)x);
    return md(s);
}

struct FactorInfo {
    int zero_one_valued = 0;
    int takes_two = 0;
    int coord_peel = 0;
    int linear_peel = 0;
    int peeled_degree = -1;
    int remainder_degree = -1;
    int support_is_subcube = 0;
    int support_dim_if_subcube = -1;
    u32 peeled_coords = 0;
};

static FactorInfo dissect_H(int n, const vector<int> &h) {
    FactorInfo F;
    const int L = 1 << n;
    F.zero_one_valued = 1;
    for (int v : h) {
        if (v == 2) {
            F.takes_two = 1;
            F.zero_one_valued = 0;
        }
        if (v != 0 && v != 1) F.zero_one_valued = 0;
    }
    vector<int> cur = h;
    // Peel coordinate factors (1 - x_i): H vanishes whenever x_i = 1.
    for (int i = 0; i < n; ++i) {
        bool vanishes = true;
        for (int x = 0; x < L; ++x)
            if (((x >> i) & 1) && cur[x]) {
                vanishes = false;
                break;
            }
        if (!vanishes) continue;
        F.peeled_coords |= 1u << i;
        ++F.coord_peel;
        for (int x = 0; x < L; ++x)
            if ((x >> i) & 1) cur[x] = 0;
            else cur[x] = cur[x];  // already the restriction
        // After peeling (1-x_i), remainder is H restricted to x_i=0, lifted as H itself
        // because H = (1-x_i) * H|_{x_i=0} when H vanishes on x_i=1.
    }
    F.remainder_degree = anf_degree_f3(cur);
    F.peeled_degree = F.coord_peel;
    // Support subcube test: support equals a coordinate subcube (any fixing).
    vector<int> supp;
    for (int x = 0; x < L; ++x)
        if (h[x]) supp.push_back(x);
    if (!supp.empty()) {
        int inter = supp[0], uni = supp[0];
        for (int x : supp) {
            inter &= x;
            uni |= x;
        }
        // free bits: bits that vary
        u32 vary = 0;
        for (int x : supp) vary |= (u32)(x ^ supp[0]);
        u32 fixed = ((1u << n) - 1) ^ vary;
        bool sub = true;
        int need = 1 << wt(vary);
        if ((int)supp.size() != need) sub = false;
        else {
            for (int x : supp)
                if ((((u32)x) & fixed) != (((u32)supp[0]) & fixed)) sub = false;
        }
        F.support_is_subcube = sub ? 1 : 0;
        F.support_dim_if_subcube = sub ? wt(vary) : -1;
    }
    // Linear peel over F3 forms of support <= 3: H vanishes off l=0.
    vector<int> rem = h;
    int peeled = 0;
    bool progressed = true;
    while (progressed) {
        progressed = false;
        // Try support-1 and support-2 forms first, then support-3 if n small.
        int maxs = n <= 12 ? 3 : 2;
        for (int s = 1; s <= maxs && !progressed; ++s) {
            vector<int> idx(s);
            iota(idx.begin(), idx.end(), 0);
            auto consider_form = [&](u32 ones, u32 twos) {
                for (int x = 0; x < L; ++x) {
                    if (!rem[x]) continue;
                    if (dot3(ones, twos, x) != 0) return false;
                }
                return true;
            };
            // enumerate combinations
            vector<int> combn(s);
            function<void(int, int)> rec = [&](int pos, int start) {
                if (progressed) return;
                if (pos == s) {
                    int ways = 1;
                    for (int i = 0; i < s; ++i) ways *= 2;
                    for (int m = 0; m < ways; ++m) {
                        u32 ones = 0, twos = 0;
                        for (int i = 0; i < s; ++i) {
                            if ((m >> i) & 1) twos |= 1u << combn[i];
                            else ones |= 1u << combn[i];
                        }
                        if (consider_form(ones, twos)) {
                            // peel: rem := rem restricted to l=0; since rem vanishes off l=0,
                            // rem = (1-l^2) * rem.
                            ++peeled;
                            progressed = true;
                            return;
                        }
                    }
                    return;
                }
                for (int i = start; i < n; ++i) {
                    combn[pos] = i;
                    rec(pos + 1, i + 1);
                }
            };
            rec(0, 0);
        }
        if (progressed) {
            // Cannot easily divide as a function without changing values on l=0.
            // Record peel count only; remainder degree stays the current H degree
            // unless the support is contained in a hyperplane, in which case the
            // interpolating degree may drop after multiplying by 1.
            break;
        }
    }
    F.linear_peel = peeled;
    return F;
}

// -------------------- constructive algorithms --------------------
struct Constr {
    string name;
    int deg = -1;
    int savings = -1;
    int valid = 0;
    int factors = 0;
    vector<int> H;
};

static Constr origin_subcube_gate(int n, const vector<int> &q) {
    Constr C;
    C.name = "origin_subcube";
    u32 mask = 0;
    int k = dim_origin_subcube(q, n, &mask);
    const int L = 1 << n;
    C.H.assign(L, 0);
    u32 fixed = ((1u << n) - 1) ^ mask;
    for (int x = 0; x < L; ++x)
        if ((((u32)x) & fixed) == 0) C.H[x] = 1;
    C.valid = is_gate(q, C.H) ? 1 : 0;
    C.deg = anf_degree_f3(C.H);
    C.savings = n - C.deg;
    C.factors = n - k;
    return C;
}

static vector<pair<u32, u32>> linear_forms(int n, int max_supp) {
    vector<pair<u32, u32>> forms;
    int maxs = min(max_supp, n);
    for (int s = 1; s <= maxs; ++s) {
        vector<int> combn(s);
        function<void(int, int)> rec = [&](int pos, int start) {
            if (pos == s) {
                int ways = 1;
                for (int i = 0; i < s; ++i) ways *= 2;
                for (int m = 0; m < ways; ++m) {
                    u32 ones = 0, twos = 0;
                    for (int i = 0; i < s; ++i) {
                        if ((m >> i) & 1) twos |= 1u << combn[i];
                        else ones |= 1u << combn[i];
                    }
                    forms.push_back({ones, twos});
                }
                return;
            }
            for (int i = start; i < n; ++i) {
                combn[pos] = i;
                rec(pos + 1, i + 1);
            }
        };
        rec(0, 0);
    }
    return forms;
}

static Constr greedy_linear_cover(int n, const vector<int> &q, int max_supp) {
    Constr C;
    C.name = "f3_linear_product";
    const int L = 1 << n;
    vector<int> ones;
    for (int x = 1; x < L; ++x)
        if (q[x]) ones.push_back(x);
    auto forms = linear_forms(n, max_supp);
    vector<char> uncovered(ones.size(), 1);
    int left = (int)ones.size();
    vector<int> H(L, 1);
    int factors = 0;
    while (left > 0) {
        int best = -1, best_hit = -1;
        for (int f = 0; f < (int)forms.size(); ++f) {
            int hit = 0;
            auto [onesm, twosm] = forms[f];
            for (int i = 0; i < (int)ones.size(); ++i)
                if (uncovered[i] && dot3(onesm, twosm, ones[i]) != 0) ++hit;
            if (hit > best_hit) {
                best_hit = hit;
                best = f;
            }
        }
        if (best_hit <= 0) break;
        auto [onesm, twosm] = forms[best];
        for (int x = 0; x < L; ++x) {
            int l = dot3(onesm, twosm, x);
            int factor = (l == 0) ? 1 : 0;  // 1 - l^2
            H[x] = md(H[x] * factor);
        }
        for (int i = 0; i < (int)ones.size(); ++i)
            if (uncovered[i] && dot3(onesm, twosm, ones[i]) != 0) {
                uncovered[i] = 0;
                --left;
            }
        ++factors;
        if (factors > n + 2) break;
    }
    C.H = H;
    C.factors = factors;
    C.valid = (left == 0 && is_gate(q, H)) ? 1 : 0;
    C.deg = anf_degree_f3(H);
    C.savings = C.valid ? n - C.deg : 0;
    return C;
}

static Constr greedy_monomial_cover(int n, const vector<int> &q, int max_sz) {
    Constr C;
    C.name = "monomial_product";
    const int L = 1 << n;
    vector<int> ones;
    for (int x = 1; x < L; ++x)
        if (q[x]) ones.push_back(x);
    vector<u32> mons;
    int maxs = min(max_sz, n);
    for (int s = 1; s <= maxs; ++s) {
        vector<int> combn(s);
        function<void(int, int)> rec = [&](int pos, int start) {
            if (pos == s) {
                u32 m = 0;
                for (int i = 0; i < s; ++i) m |= 1u << combn[i];
                mons.push_back(m);
                return;
            }
            for (int i = start; i < n; ++i) {
                combn[pos] = i;
                rec(pos + 1, i + 1);
            }
        };
        rec(0, 0);
    }
    vector<char> uncovered(ones.size(), 1);
    int left = (int)ones.size();
    vector<int> H(L, 1);
    int factors = 0;
    int deg_budget_est = 0;
    while (left > 0) {
        int best = -1, best_hit = -1, best_sz = 99;
        for (int f = 0; f < (int)mons.size(); ++f) {
            int hit = 0;
            u32 m = mons[f];
            for (int i = 0; i < (int)ones.size(); ++i)
                if (uncovered[i] && (((u32)ones[i] & m) == m)) ++hit;
            int sz = wt(m);
            if (hit > best_hit || (hit == best_hit && sz < best_sz)) {
                best_hit = hit;
                best = f;
                best_sz = sz;
            }
        }
        if (best_hit <= 0) break;
        u32 m = mons[best];
        for (int x = 0; x < L; ++x) {
            int factor = ((((u32)x) & m) == m) ? 0 : 1;  // 1 - x^m
            H[x] = md(H[x] * factor);
        }
        for (int i = 0; i < (int)ones.size(); ++i)
            if (uncovered[i] && (((u32)ones[i] & m) == m)) {
                uncovered[i] = 0;
                --left;
            }
        ++factors;
        deg_budget_est += wt(m);
        if (factors > 2 * n) break;
    }
    C.H = H;
    C.factors = factors;
    C.valid = (left == 0 && is_gate(q, H)) ? 1 : 0;
    C.deg = anf_degree_f3(H);
    C.savings = C.valid ? n - C.deg : 0;
    (void)deg_budget_est;
    return C;
}

static Constr block_product_gate(int n, const vector<int> &q, int bsz) {
    Constr C;
    C.name = "block_local_product";
    const int L = 1 << n;
    vector<int> H(L, 1);
    int factors = 0;
    for (int start = 0; start < n; start += bsz) {
        int b = min(bsz, n - start);
        int BL = 1 << b;
        vector<int> qb(BL, 0);
        for (int y = 0; y < BL; ++y) {
            int x = y << start;
            qb[y] = q[x];
        }
        qb[0] = 0;
        vector<int> local;
        int dloc = min_degree_color(b, qb, 0, &local, nullptr);
        (void)dloc;
        if (local.empty()) {
            local.assign(BL, 0);
            local[0] = 1;
        }
        for (int x = 0; x < L; ++x) {
            int y = (x >> start) & (BL - 1);
            H[x] = md(H[x] * local[y]);
        }
        ++factors;
    }
    C.H = H;
    C.factors = factors;
    C.valid = is_gate(q, H) ? 1 : 0;
    C.deg = anf_degree_f3(H);
    C.savings = C.valid ? n - C.deg : 0;
    return C;
}

static int search_product_gate(int n, const vector<int> &q, int D, string *kind) {
    int best = n + 1;
    string bestk = "none";
    auto consider = [&](const Constr &C) {
        if (C.valid && C.deg < best) {
            best = C.deg;
            bestk = C.name;
        }
    };
    consider(origin_subcube_gate(n, q));
    consider(greedy_linear_cover(n, q, n <= 12 ? 3 : 2));
    consider(greedy_monomial_cover(n, q, 3));
    consider(block_product_gate(n, q, 4));
    if (kind) *kind = bestk;
    if (best > n) return -1;
    (void)D;
    return best;
}

// -------------------- commands --------------------
static void cmd_analyze(int n, const string &qpath, const string &outdir, const string &name) {
    auto q = load_q(qpath, n);
    const int L = 1 << n;
    int zsz = 0, osz = 0;
    for (int x = 0; x < L; ++x)
        if (q[x]) ++osz;
        else ++zsz;

    vector<int> sep, gate;
    GateSpace sepS, gateS;
    int o = min_degree_color(n, q, 1, &sep, &sepS);
    int dH = min_degree_color(n, q, 0, &gate, &gateS);
    int sum = o + dH;

    u32 subw = 0;
    int dim_or = dim_origin_subcube(q, n, &subw);
    int dim_any = (n <= 12) ? dim_any_subcube(q, n) : -1;

    write_table(outdir + "/" + name + ".sep", sep);
    write_table(outdir + "/" + name + ".gate", gate);

    cout << "ROW\t" << name << "\tN=" << n << "\to=" << o << "\tdH=" << dH << "\tsum=" << sum
         << "\t|Z|=" << zsz << "\t|ones|=" << osz << "\tdim_or_sub=" << dim_or
         << "\tdim_any_sub=" << dim_any << "\tgate_supp=" << support_size(gate)
         << "\tgate_deg=" << anf_degree_f3(gate) << "\tsep_deg=" << anf_degree_f3(sep)
         << "\n";

    // Duality product
    int prod_ok = 1;
    for (int x = 0; x < L; ++x) {
        int p = md(sep[x] * gate[x]);
        if (p != (x == 0 ? 1 : 0)) prod_ok = 0;
    }
    cout << "DUAL\t" << name << "\tprod_ok=" << prod_ok << "\tsum_eq_N=" << (sum == n) << "\n";

    vector<int> Ds;
    auto addD = [&](int D) {
        if (D < 0 || D > n) return;
        if (find(Ds.begin(), Ds.end(), D) == Ds.end()) Ds.push_back(D);
    };
    addD(dH);
    addD(dH + 1);
    addD(n - 4);
    addD(n - 3);
    addD(n - 2);
    sort(Ds.begin(), Ds.end());

    int enum_cap = (n <= 10) ? 20000 : (n <= 12 ? 8000 : 729);
    int sample_cap = (n <= 12) ? 240 : 80;

    for (int D : Ds) {
        GateSpace S = build_space(n, q, D, 0);
        int feas = 0, dim = -1, nfree = 0, rank = 0;
        vector<int> Hpart;
        if (S.feasible) {
            Hpart = particular_gate(S);
            if (!Hpart.empty() || D >= n) {
                feas = 1;
                dim = S.nfree;
                nfree = S.nfree;
                rank = S.rank;
            }
        }
        cout << "SPACE\t" << name << "\tD=" << D << "\tfeas=" << feas << "\tdim=" << dim
             << "\tnfree=" << nfree << "\trank=" << rank << "\n";
        if (!feas) continue;
        uint64_t seed = 0x9e3779b97f4a7c15ULL ^ (uint64_t)n * 10007 + D * 17 + name.size();
        SupportSearch SS = search_min_support(S, enum_cap, sample_cap, seed);
        int two_o = 1 << max(0, n - D);  // 2^{N-D} = 2^K when D=N-K
        FactorInfo FI = dissect_H(n, SS.bestH.empty() ? Hpart : SS.bestH);
        string pkind;
        int pdeg = search_product_gate(n, q, D, &pkind);
        int prod_beats = (pdeg >= 0 && pdeg <= D) ? 1 : 0;
        cout << "ANAT\t" << name << "\tD=" << D << "\tK=" << (n - D) << "\tdim=" << dim
             << "\tmin_supp=" << SS.min_found << "\texact=" << SS.exact
             << "\tsamples=" << SS.samples << "\tpart_supp=" << support_size(Hpart)
             << "\ttwo_NminusD=" << two_o << "\tzero_one=" << FI.zero_one_valued
             << "\ttakes_two=" << FI.takes_two << "\tcoord_peel=" << FI.coord_peel
             << "\tlinear_peel=" << FI.linear_peel << "\tsubcube_supp=" << FI.support_is_subcube
             << "\tsubcube_dim=" << FI.support_dim_if_subcube << "\tbest_prod_deg=" << pdeg
             << "\tbest_prod=" << pkind << "\tprod_le_D=" << prod_beats << "\n";
        if (!SS.bestH.empty())
            write_table(outdir + "/" + name + "_D" + to_string(D) + ".minH", SS.bestH);
        write_table(outdir + "/" + name + "_D" + to_string(D) + ".partH", Hpart);
    }

    // Minimum-support dual certificate vs K, using sparse probe + space search.
    for (int K = 1; K <= o; ++K) {
        int D = n - K;
        GateSpace S = build_space(n, q, D, 0);
        int min_found = -1, exact = 0;
        if (S.feasible) {
            auto Hpart = particular_gate(S);
            if (!Hpart.empty()) {
                uint64_t seed = 0xC0FFEEULL + n * 91 + K;
                int enum_cap_k = (n <= 10) ? 8000 : 729;
                SupportSearch SS = search_min_support(S, enum_cap_k, n <= 12 ? 80 : 40, seed);
                SupportSearch SP = sparse_support_probe(n, q, D, min(16, 1 << min(K + 1, 5)), n <= 12 ? 200 : 80, seed ^ 99);
                min_found = SS.min_found;
                exact = SS.exact;
                if (SP.min_found < min_found) min_found = SP.min_found;
            }
        }
        cout << "CERT\t" << name << "\tK=" << K << "\tD=" << D << "\tmin_supp=" << min_found
             << "\texact=" << exact << "\ttwo_K=" << (1 << K) << "\n";
    }

    Constr A = origin_subcube_gate(n, q);
    Constr B = greedy_linear_cover(n, q, n <= 12 ? 3 : 2);
    Constr C = greedy_monomial_cover(n, q, 3);
    Constr E = block_product_gate(n, q, 4);
    auto emitC = [&](const Constr &X) {
        cout << "CONS\t" << name << "\talg=" << X.name << "\tvalid=" << X.valid << "\tdeg=" << X.deg
             << "\tsavings=" << X.savings << "\tfactors=" << X.factors << "\to=" << o
             << "\tdim_or_sub=" << dim_or << "\tbeat_sub=" << (X.savings > dim_or)
             << "\tmatch_o=" << (X.savings == o) << "\n";
        if (X.valid) write_table(outdir + "/" + name + "." + X.name, X.H);
    };
    emitC(A);
    emitC(B);
    emitC(C);
    emitC(E);

    FactorInfo FG = dissect_H(n, gate);
    cout << "GATEF\t" << name << "\tzero_one=" << FG.zero_one_valued << "\ttakes_two=" << FG.takes_two
         << "\tcoord_peel=" << FG.coord_peel << "\tlinear_peel=" << FG.linear_peel
         << "\tsubcube_supp=" << FG.support_is_subcube << "\tsupp=" << support_size(gate)
         << "\tdeg=" << dH << "\n";
}

int main(int argc, char **argv) {
    init_choose3();
    if (argc < 2) {
        cerr << "usage: engine analyze N qpath outdir name\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "analyze" && argc >= 6) {
        int n = atoi(argv[2]);
        cmd_analyze(n, argv[3], argv[4], argv[5]);
        return 0;
    }
    if (cmd == "deg" && argc >= 4) {
        int n = atoi(argv[2]);
        auto q = load_q(argv[3], n);
        vector<int> sep, gate;
        int o = min_degree_color(n, q, 1, &sep, nullptr);
        int dH = min_degree_color(n, q, 0, &gate, nullptr);
        cout << o << " " << dH << " " << (o + dH) << "\n";
        return 0;
    }
    cerr << "unknown command\n";
    return 1;
}
