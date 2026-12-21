// Exact coupled (q, F) dual-certificate solver over F_2 / F_3.
// Build: g++ -O3 -std=c++17 -o solver solver.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

using std::vector;
using Word = uint64_t;

static int popc(uint32_t x) { return __builtin_popcount(x); }
static int binom_int(int w, int k);
static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Block {
    Word one, two;
};

static int read_cell(const Block *a, int i) {
    Block b = a[i >> 6];
    return int((b.one >> (i & 63)) & 1) + 2 * int((b.two >> (i & 63)) & 1);
}

static void write_cell(Block *a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

static void eliminate_row(Block *a, const Block *b, int len, int f) {
    int flip = (f == 2);
    for (int j = 0; j < len; j++) {
        Word p = a[j].one, m = a[j].two;
        Word s = flip ? b[j].one : b[j].two;
        Word t = flip ? b[j].two : b[j].one;
        Word z = ~(p | m), w = ~(s | t);
        a[j].one = (p & w) | (m & t) | (z & s);
        a[j].two = (m & w) | (p & s) | (z & t);
    }
}

static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        Word t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

static int choose3[17][17];

static void init_choose3() {
    for (int n = 0; n <= 16; n++) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; i++)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

// Degree-k origin separator of Z(q), adapted from origin_f3.cpp.
// Returns values on the cube, or empty if none exists.
static vector<int> origin_separator(int n, const vector<uint8_t> &q, int k) {
    const int M = 1 << n;
    vector<int> index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (popc(u) == j && q[u] != 0) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<vector<Block>> pivot(last);
    vector<int> leading(last, 0);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[17] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (popc(x) != w || q[x] != 0) continue;
            vector<Block> row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) write_cell(row.data(), index[u], coeff[popc(u)]);
            write_cell(row.data(), last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == last) return {};
                int v = read_cell(row.data(), i);
                if (!leading[i]) {
                    leading[i] = v;
                    pivot[i] = std::move(row);
                    break;
                }
                if (leading[i] == v)
                    eliminate_row(row.data() + b, pivot[i].data() + b, len - b, 1);
                else
                    eliminate_row(row.data() + b, pivot[i].data() + b, len - b, 2);
            }
        }
    }
    vector<int> values(M, 0);
    values[0] = 1;
    for (int i = last - 1; i >= 0 && popc(col[i]) == 1; --i) {
        if (!leading[i]) {
            values[col[i]] = 1;
            break;
        }
    }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i].data(), last);
        for (int j = i + 1; j < last; ++j)
            s += read_cell(pivot[i].data(), j) * values[col[j]];
        values[col[i]] = mod3(s) * (3 - leading[i]) % 3;
    }
    auto transform = [&](int sign) {
        for (int b = 1; b < M; b *= 2)
            for (int x = 0; x < M; ++x)
                if (x & b) values[x] = mod3(values[x] + sign * values[x ^ b]);
    };
    transform(2);
    for (int x = 0; x < M; ++x)
        if (popc(x) > k) values[x] = 0;
    transform(1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (q[x] == 0 && values[x] != 0) return {};
    return values;
}

static int origin_degree(int n, const vector<uint8_t> &q, vector<int> *sep_out) {
    for (int k = 0; k <= n; k++) {
        vector<int> sep = origin_separator(n, q, k);
        if (!sep.empty()) {
            if (sep_out) *sep_out = std::move(sep);
            return k;
        }
    }
    return n + 1;
}

static int anf_degree(int n, vector<uint8_t> q) {
    int L = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < L; x++)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
    int deg = 0;
    for (int m = 1; m < L; m++)
        if (q[m]) deg = std::max(deg, popc(m));
    return deg;
}

static vector<uint32_t> monomials_upto(int n, int k, int *outM) {
    vector<uint32_t> mons;
    mons.push_back(0);
    int idx[16];
    for (int d = 1; d <= k; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            mons.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == n - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    *outM = (int)mons.size();
    return mons;
}

struct Dual {
    vector<uint32_t> pts;
    vector<uint8_t> mu;
    int support = 0;
    int origin = 0;
};

static bool extract_dual(int n, const vector<uint8_t> &q, int K, Dual *out, bool sparsify) {
    int L = 1 << n;
    vector<uint32_t> zeros;
    zeros.reserve(L);
    for (int x = 0; x < L; x++)
        if (!q[x]) zeros.push_back((uint32_t)x);
    if (zeros.empty() || zeros[0] != 0) return false;
    int nZ = (int)zeros.size();
    int M = 0;
    vector<uint32_t> mons = monomials_upto(n, K, &M);
    int vars = nZ;
    int width = vars + 1;
    int len = (width + 63) >> 6;
    vector<Block> A((size_t)M * len);
    for (int e = 0; e < M; e++) {
        Block *row = A.data() + (size_t)e * len;
        uint32_t m = mons[e];
        for (int v = 1; v < nZ; v++)
            if ((zeros[v] & m) == m) write_cell(row, v, 1);
        if (m == 0) write_cell(row, vars, 2); // want mu(0) = 1, encoded as rhs 1 with sign
    }
    // We solve A^T wait: rows are monomials, columns are zeros.
    // Equation: sum_v mu[v] * mon(zeros[v]) = 0, and we set rhs for origin separately.
    // Standard: mu[0] * 1 + sum_{v>0} mu[v] * mon(z_v) = 0 for every mon.
    // Put mu[0] = 1, move to rhs: sum_{v>0} mu[v] mon(z_v) = -mon(0).
    // mon(0) is 1 only for the constant monomial.
    // Rebuild rhs correctly.
    for (int e = 0; e < M; e++) {
        Block *row = A.data() + (size_t)e * len;
        write_cell(row, vars, 0);
        if (mons[e] == 0) write_cell(row, vars, 2); // -1 = 2
    }

    vector<int> where(vars, -1);
    int rank = 0;
    for (int col = 1; col < vars && rank < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (read_cell(A.data() + (size_t)r * len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A.data() + (size_t)piv * len;
            Block *rr = A.data() + (size_t)rank * len;
            for (int j = 0; j < len; j++) std::swap(rp[j], rr[j]);
        }
        Block *prow = A.data() + (size_t)rank * len;
        if (read_cell(prow, col) == 2) scale2(prow, len);
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            Block *row = A.data() + (size_t)r * len;
            int f = read_cell(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        where[col] = rank++;
    }
    for (int r = 0; r < M; r++) {
        Block *row = A.data() + (size_t)r * len;
        int nz = 0;
        for (int c = 1; c < vars; c++)
            if (read_cell(row, c)) {
                nz = 1;
                break;
            }
        if (!nz && read_cell(row, vars)) return false;
    }

    vector<uint8_t> mu(nZ, 0);
    mu[0] = 1;
    for (int c = 1; c < vars; c++)
        if (where[c] >= 0) mu[c] = (uint8_t)read_cell(A.data() + (size_t)where[c] * len, vars);

    auto check = [&](const vector<uint8_t> &w) {
        if (!w[0]) return false;
        for (int e = 0; e < M; e++) {
            int s = 0;
            uint32_t m = mons[e];
            for (int v = 0; v < nZ; v++)
                if ((zeros[v] & m) == m) s += w[v];
            if (mod3(s) != 0) return false;
        }
        return true;
    };
    if (!check(mu)) return false;

    if (sparsify) {
        // Collect a sample of homogeneous duals by freeing each non-pivot column.
        vector<int> free_cols;
        for (int c = 1; c < vars; c++)
            if (where[c] < 0) free_cols.push_back(c);
        int sample = std::min((int)free_cols.size(), nZ > 8000 ? 16 : 48);
        vector<vector<uint8_t>> hom;
        for (int t = 0; t < sample; t++) {
            vector<uint8_t> h(nZ, 0);
            int fc = free_cols[t];
            h[fc] = 1;
            for (int c = 1; c < vars; c++)
                if (where[c] >= 0) {
                    // After RREF, pivot row `where[c]` expresses pivot var in terms of free vars.
                    // The stored matrix still has the original columns; re-read reduced row.
                    int val = read_cell(A.data() + (size_t)where[c] * len, fc);
                    // pivot + val * free = 0 => pivot = -val * free
                    h[c] = (uint8_t)mod3(-val);
                }
            hom.push_back(std::move(h));
        }
        auto weight = [&](const vector<uint8_t> &w) {
            int s = 0;
            for (uint8_t v : w)
                if (v) s++;
            return s;
        };
        int best_w = weight(mu);
        vector<uint8_t> best = mu;
        // Greedy sparsify with sampled homogeneous duals, both signs, two passes.
        for (int pass = 0; pass < 3; pass++) {
            bool improved = false;
            for (const auto &h : hom) {
                for (int scale : {1, 2}) {
                    vector<uint8_t> cand = best;
                    for (int v = 0; v < nZ; v++) cand[v] = (uint8_t)mod3(cand[v] + scale * h[v]);
                    if (!cand[0]) continue;
                    int ww = weight(cand);
                    if (ww < best_w && check(cand)) {
                        best_w = ww;
                        best.swap(cand);
                        improved = true;
                    }
                }
            }
            if (!improved) break;
        }
        // Random combinations of a few homogeneous duals.
        uint32_t rng = 0x9e3779b9u ^ (uint32_t)nZ ^ (uint32_t)K;
        auto rnd = [&]() {
            rng = rng * 1664525u + 1013904223u;
            return rng;
        };
        int trials = nZ > 8000 ? 40 : std::min(400, 20 * std::max(1, sample));
        for (int t = 0; t < trials && sample > 0; t++) {
            vector<uint8_t> cand = mu;
            int picks = 1 + (int)(rnd() % std::min(6, sample));
            for (int p = 0; p < picks; p++) {
                const auto &h = hom[rnd() % sample];
                int scale = 1 + (int)(rnd() % 2);
                for (int v = 0; v < nZ; v++) cand[v] = (uint8_t)mod3(cand[v] + scale * h[v]);
            }
            if (!cand[0] || !check(cand)) continue;
            int ww = weight(cand);
            if (ww < best_w) {
                best_w = ww;
                best.swap(cand);
            }
        }
        mu.swap(best);
    }

    out->pts.clear();
    out->mu.clear();
    out->support = 0;
    out->origin = mu[0];
    for (int v = 0; v < nZ; v++)
        if (mu[v]) {
            out->pts.push_back(zeros[v]);
            out->mu.push_back(mu[v]);
            out->support++;
        }
    return true;
}

static int eval_f3_anf(const vector<int> &coeff, const vector<uint32_t> &mons, uint32_t x) {
    int s = 0;
    for (size_t i = 0; i < mons.size(); i++)
        if ((x & mons[i]) == mons[i]) s += coeff[i];
    return mod3(s);
}

static void anf_f3(int n, vector<int> &vals) {
    int L = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < L; x++)
            if (x & bit) vals[x] = mod3(vals[x] - vals[x ^ bit]);
    }
}

static int degree_f3_values(int n, vector<int> vals) {
    anf_f3(n, vals);
    int deg = 0;
    int L = 1 << n;
    for (int m = 0; m < L; m++)
        if (vals[m]) deg = std::max(deg, popc(m));
    return deg;
}

// Search a degree-k partner: F(0)=0, F != 0 on Z\{0}.
static bool find_partner(int n, const vector<uint8_t> &q, int k, vector<int> *F_out, int restarts) {
    int L = 1 << n;
    vector<uint32_t> zeros;
    for (int x = 1; x < L; x++)
        if (!q[x]) zeros.push_back((uint32_t)x);
    int nZ = (int)zeros.size();
    int M = 0;
    vector<uint32_t> mons = monomials_upto(n, k, &M);
    vector<uint32_t> pos;
    for (int i = 1; i < M; i++) pos.push_back(mons[i]);
    int P = (int)pos.size();
    if (P == 0) return zeros.empty();

    vector<vector<int>> hit(P);
    for (int i = 0; i < P; i++) {
        hit[i].reserve(nZ);
        for (int z = 0; z < nZ; z++)
            if ((zeros[z] & pos[i]) == pos[i]) hit[i].push_back(z);
    }

    uint32_t rng = 0xC0FFEEu + 17u * n + 31u * k;
    auto rnd = [&]() {
        rng = rng * 1664525u + 1013904223u;
        return rng;
    };

    vector<int> best_coeff(P, 0);
    int best = nZ + 1;
    vector<int> val(nZ), coeff(P);
    auto rebuild = [&]() {
        std::fill(val.begin(), val.end(), 0);
        int sc = 0;
        for (int i = 0; i < P; i++)
            if (coeff[i])
                for (int z : hit[i]) val[z] = mod3(val[z] + coeff[i]);
        for (int z = 0; z < nZ; z++)
            if (val[z] == 0) sc++;
        return sc;
    };
    auto apply = [&](int i, int delta, int &sc) {
        if (!delta) return;
        for (int z : hit[i]) {
            int old = val[z];
            int nw = mod3(old + delta);
            val[z] = nw;
            if (old == 0 && nw != 0) sc--;
            if (old != 0 && nw == 0) sc++;
        }
    };

    // Symmetric partners: F depends only on Hamming weight.
    {
        vector<int> layer(k + 1, 0);
        auto rec = [&](auto &&self, int t) -> bool {
            if (t > k) {
                vector<int> Fw(n + 1, 0);
                for (int w = 0; w <= n; w++) {
                    int s = 0;
                    for (int j = 1; j <= k; j++) s += layer[j] * (binom_int(w, j) % 3);
                    Fw[w] = mod3(s);
                }
                if (Fw[0] != 0) return false;
                for (uint32_t x : zeros)
                    if (Fw[popc(x)] == 0) return false;
                vector<int> F(L, 0);
                for (int x = 0; x < L; x++) F[x] = Fw[popc(x)];
                if (F_out) *F_out = std::move(F);
                return true;
            }
            for (int v = 0; v < 3; v++) {
                layer[t] = v;
                if (self(self, t + 1)) return true;
            }
            return false;
        };
        if (rec(rec, 1)) return true;
    }

    int steps = (n <= 12) ? 800 : (n <= 14 ? 400 : 200);
    for (int r = 0; r < restarts; r++) {
        for (int i = 0; i < P; i++) coeff[i] = (int)(rnd() % 3);
        int sc = rebuild();
        for (int s = 0; s < steps && sc > 0; s++) {
            int i = (int)(rnd() % P);
            int old = coeff[i];
            int best_v = old, best_sc = sc;
            for (int v = 0; v < 3; v++) {
                if (v == old) continue;
                apply(i, mod3(v - old), sc);
                if (sc < best_sc) {
                    best_sc = sc;
                    best_v = v;
                }
                apply(i, mod3(old - v), sc);
            }
            if (best_sc < sc || (rnd() % 16) == 0) {
                int v = best_sc < sc ? best_v : (int)(rnd() % 3);
                apply(i, mod3(v - old), sc);
                coeff[i] = v;
            }
        }
        if (sc < best) {
            best = sc;
            best_coeff = coeff;
        }
        if (best == 0) break;
    }
    if (best != 0) return false;
    vector<int> F(L, 0);
    for (int x = 0; x < L; x++) F[x] = eval_f3_anf(best_coeff, pos, (uint32_t)x);
    if (F[0] != 0) return false;
    for (uint32_t x : zeros)
        if (F[x] == 0) return false;
    if (F_out) *F_out = std::move(F);
    return true;
}

static bool partner_from_separator(int n, const vector<int> &sep, vector<int> *F_out) {
    int L = 1 << n;
    vector<int> F(L);
    for (int x = 0; x < L; x++) F[x] = mod3(1 - sep[x]);
    if (F[0] != 0) return false;
    if (F_out) *F_out = std::move(F);
    return true;
}

struct D3Result {
    int d3 = -1;
    int lo = -1;
    int hi = -1;
    int exact = 0;
    vector<int> F;
};

static D3Result compute_d3(int n, const vector<uint8_t> &q, int odeg, const vector<int> &sep) {
    D3Result R;
    int lo = (odeg + 1) / 2;
    int hi = odeg;
    R.lo = lo;
    R.hi = hi;
    int restarts = (n <= 12) ? 8 : (n <= 14 ? 4 : 3);
    for (int k = lo; k <= hi; k++) {
        vector<int> F;
        bool found = false;
        if (k >= odeg) {
            found = partner_from_separator(n, sep, &F);
        } else {
            found = find_partner(n, q, k, &F, restarts);
            if (!found && k + 1 >= odeg) {
                // separator partner has degree at most odeg, already covered later
            }
        }
        if (found) {
            int deg = degree_f3_values(n, F);
            R.d3 = deg;
            R.hi = deg;
            R.lo = lo;
            R.F = std::move(F);
            R.exact = (deg <= lo) ? 1 : 0;
            return R;
        }
    }
    partner_from_separator(n, sep, &R.F);
    R.d3 = degree_f3_values(n, R.F);
    R.hi = R.d3;
    R.lo = lo;
    R.exact = (R.d3 <= lo) ? 1 : 0;
    return R;
}

// ---------- finite fields and hard families ----------

static uint32_t gf_mul(uint32_t a, uint32_t b, int n, uint32_t prim) {
    uint32_t res = 0, hi = 1u << n;
    while (b) {
        if (b & 1) res ^= a;
        b >>= 1;
        a <<= 1;
        if (a & hi) a ^= prim;
    }
    return res;
}

static uint32_t gf_pow(uint32_t a, uint32_t e, int n, uint32_t prim) {
    uint32_t res = 1;
    while (e) {
        if (e & 1) res = gf_mul(res, a, n, prim);
        a = gf_mul(a, a, n, prim);
        e >>= 1;
    }
    return res;
}

static int gf_trace(uint32_t a, int n, uint32_t prim) {
    uint32_t t = 0, x = a;
    for (int i = 0; i < n; i++) {
        t ^= x;
        x = gf_mul(x, x, n, prim);
    }
    return (int)(t & 1);
}

static uint32_t prim_poly(int n) {
    switch (n) {
    case 11: return 0x805;
    case 12: return 0x1053;
    case 13: return 0x201B;
    case 14: return 0x4443;
    case 15: return 0x8003;
    case 16: return 0x1100B;
    default: return 0;
    }
}

static vector<uint8_t> trace_power(int n, int exponent) {
    uint32_t prim = prim_poly(n);
    vector<uint8_t> q(1 << n, 0);
    if (!prim) return q;
    for (int x = 0; x < (1 << n); x++)
        q[x] = (uint8_t)gf_trace(gf_pow((uint32_t)x, (uint32_t)exponent, n, prim), n, prim);
    q[0] = 0;
    return q;
}

static vector<uint8_t> bent_mm(int n) {
    // Maiorana-McFarland: inner product on two halves, even n.
    vector<uint8_t> q(1 << n, 0);
    int m = n / 2;
    uint32_t mask = (1u << m) - 1;
    for (int x = 0; x < (1 << n); x++) {
        uint32_t a = x & mask, b = (x >> m) & mask;
        q[x] = (uint8_t)(__builtin_parity(a & b));
    }
    q[0] = 0;
    return q;
}

static int binom_int(int w, int k) {
    if (k < 0 || w < k) return 0;
    int c = 1;
    for (int i = 0; i < k; i++) c = c * (w - i) / (i + 1);
    return c;
}

static vector<uint8_t> symmetric_sum(int n, int d) {
    vector<uint8_t> q(1 << n, 0);
    for (int x = 0; x < (1 << n); x++) {
        int w = popc(x), s = 0;
        for (int k = 1; k <= d; k++) s ^= binom_int(w, k) & 1;
        q[x] = (uint8_t)s;
    }
    q[0] = 0;
    return q;
}

static vector<uint8_t> symmetric_elem(int n, int d) {
    vector<uint8_t> q(1 << n, 0);
    for (int x = 0; x < (1 << n); x++)
        q[x] = (uint8_t)(binom_int(popc(x), d) & 1);
    q[0] = 0;
    return q;
}

static vector<uint8_t> random_deg(int n, int d, uint32_t seed) {
    int L = 1 << n;
    vector<uint8_t> anf(L, 0);
    uint32_t rng = seed ? seed : 1;
    auto rnd = [&]() {
        rng = rng * 1664525u + 1013904223u;
        return rng;
    };
    for (int m = 1; m < L; m++)
        if (popc(m) <= d) anf[m] = (uint8_t)(rnd() & 1);
    // force a degree-d monomial so the degree is exactly d when possible
    for (int m = 1; m < L; m++)
        if (popc(m) == d) {
            anf[m] = 1;
            break;
        }
    vector<uint8_t> q = anf;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < L; x++)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
    q[0] = 0;
    return q;
}

static vector<uint8_t> linear_parity(int n) {
    vector<uint8_t> q(1 << n);
    for (int x = 0; x < (1 << n); x++) q[x] = (uint8_t)(popc(x) & 1);
    q[0] = 0;
    return q;
}

static int max_zero_subspace_dim(int n, const vector<uint8_t> &q) {
    // Greedy subspace inside Z(q), then a short exact extension of that basis.
    vector<uint32_t> basis;
    auto in_zero_span = [&](uint32_t v) {
        int dim = (int)basis.size();
        for (int m = 0; m < (1 << dim); m++) {
            uint32_t s = v;
            for (int i = 0; i < dim; i++)
                if (m & (1 << i)) s ^= basis[i];
            if (q[s]) return false;
        }
        return true;
    };
    auto independent = [&](uint32_t v) {
        int dim = (int)basis.size();
        for (int m = 0; m < (1 << dim); m++) {
            uint32_t s = 0;
            for (int i = 0; i < dim; i++)
                if (m & (1 << i)) s ^= basis[i];
            if (s == v) return false;
        }
        return v != 0;
    };
    for (int i = 0; i < n; i++) {
        uint32_t v = 1u << i;
        if (!q[v] && independent(v) && in_zero_span(v)) basis.push_back(v);
    }
    for (uint32_t v = 1; v < (1u << n); v++) {
        if ((int)basis.size() >= 8) break;
        if (independent(v) && in_zero_span(v)) basis.push_back(v);
    }
    return (int)basis.size();
}

static int zero_count(const vector<uint8_t> &q) {
    int c = 0;
    for (uint8_t v : q)
        if (!v) c++;
    return c;
}

static void write_dual(const char *path, int n, int K, const Dual &D) {
    FILE *f = fopen(path, "w");
    if (!f) return;
    fprintf(f, "N %d\nK %d\nORIGIN %d\nSUPPORT %d\n", n, K, D.origin, D.support);
    for (size_t i = 0; i < D.pts.size(); i++)
        fprintf(f, "%u %u\n", D.pts[i], D.mu[i]);
    fclose(f);
}

static void usage() {
    fprintf(stderr, "usage: solver --scan | solver --one N qbits\n");
}

int main(int argc, char **argv) {
    init_choose3();
    if (argc >= 2 && std::string(argv[1]) == "--one") {
        if (argc < 4) {
            usage();
            return 1;
        }
        int n = atoi(argv[2]);
        std::string qs = argv[3];
        if ((int)qs.size() != (1 << n) || qs[0] != '0') return 1;
        vector<uint8_t> q(1 << n);
        for (int i = 0; i < (1 << n); i++) q[i] = qs[i] == '1';
        vector<int> sep;
        int o = origin_degree(n, q, &sep);
        D3Result d3 = compute_d3(n, q, o, sep);
        printf("N %d DEGQ %d ZEROS %d ORIGIN %d D3 %d LO %d HI %d EXACT %d\n",
               n, anf_degree(n, q), zero_count(q), o, d3.d3, d3.lo, d3.hi, d3.exact);
        return 0;
    }

    const char *outdir = "experiments/wave43f_coupled_dual/artifacts";
    if (argc >= 3 && std::string(argv[1]) == "--outdir") outdir = argv[2];

    FILE *tsv = fopen((std::string(outdir) + "/results.tsv").c_str(), "w");
    if (!tsv) {
        // try local
        tsv = fopen("results.tsv", "w");
        outdir = ".";
    }
    fprintf(tsv, "family\td\tN\tdeg_q\tzeros\tzsub\torigin\td3\td3_lo\td3_hi\texact\tdualK\tdual_support\tdual_origin\n");

    struct Job {
        const char *family;
        int d, N;
        vector<uint8_t> q;
    };
    vector<Job> jobs;

    auto add = [&](const char *fam, int d, int N, vector<uint8_t> q) {
        if (anf_degree(N, q) > d) return;
        jobs.push_back({fam, d, N, std::move(q)});
    };

    for (int N : {11, 12}) {
        add("sym_sum2", 2, N, symmetric_sum(N, 2));
        add("sym_e2", 2, N, symmetric_elem(N, 2));
        add("gold3", 2, N, trace_power(N, 3));
        add("bent", 2, N, bent_mm(N));
        add("rand_q0", 2, N, random_deg(N, 2, 1));
        add("rand_q1", 2, N, random_deg(N, 2, 2));
        add("rand_q2", 2, N, random_deg(N, 2, 3));
        add("linear", 2, N, linear_parity(N));
    }
    for (int N = 12; N <= 16; N++) {
        add("sym_sum3", 3, N, symmetric_sum(N, 3));
        add("sym_e3", 3, N, symmetric_elem(N, 3));
        add("gold7", 3, N, trace_power(N, 7));
        add("kasami13", 3, N, trace_power(N, 13));
        add("rand_c0", 3, N, random_deg(N, 3, 11));
        add("rand_c1", 3, N, random_deg(N, 3, 22));
        if (N <= 14) add("rand_c2", 3, N, random_deg(N, 3, 33));
        add("linear", 3, N, linear_parity(N));
        if ((N % 2) == 0) add("bent", 2, N, bent_mm(N));
    }

    int dual_files = 0;
    for (const Job &J : jobs) {
        int n = J.N;
        vector<int> sep;
        int o = origin_degree(n, J.q, &sep);
        D3Result d3 = compute_d3(n, J.q, o, sep);
        int zsub = max_zero_subspace_dim(n, J.q);
        Dual D;
        int dualK = J.d;
        int has_dual = extract_dual(n, J.q, dualK, &D, true) ? 1 : 0;
        if (!has_dual) {
            // try the origin-separator degree minus one, which must admit a dual if o>0
            if (o > 0) {
                dualK = o - 1;
                has_dual = extract_dual(n, J.q, dualK, &D, true) ? 1 : 0;
            }
        }
        fprintf(tsv, "%s\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n",
                J.family, J.d, J.N, anf_degree(n, J.q), zero_count(J.q), zsub, o,
                d3.d3, d3.lo, d3.hi, d3.exact, has_dual ? dualK : -1,
                has_dual ? D.support : -1, has_dual ? D.origin : 0);
        fflush(tsv);
        fprintf(stderr, "done %s d=%d N=%d origin=%d d3=%d zeros=%d dual=%d\n",
                J.family, J.d, J.N, o, d3.d3, zero_count(J.q), has_dual ? D.support : -1);
        fflush(stderr);

        char path[512];
        if (has_dual && dual_files < 24) {
            snprintf(path, sizeof(path), "%s/%s_d%d_N%d.dual", outdir, J.family, J.d, J.N);
            write_dual(path, n, dualK, D);
            dual_files++;
        }
        if (!d3.F.empty()) {
            snprintf(path, sizeof(path), "%s/%s_d%d_N%d.partner", outdir, J.family, J.d, J.N);
            FILE *pf = fopen(path, "w");
            if (pf) {
                fprintf(pf, "N %d\nDEG %d\n", n, degree_f3_values(n, d3.F));
                for (int x = 0; x < (1 << n); x++) fputc('0' + d3.F[x], pf);
                fputc('\n', pf);
                fclose(pf);
            }
        }
        snprintf(path, sizeof(path), "%s/%s_d%d_N%d.q", outdir, J.family, J.d, J.N);
        FILE *qf = fopen(path, "w");
        if (qf) {
            for (int x = 0; x < (1 << n); x++) fputc('0' + J.q[x], qf);
            fputc('\n', qf);
            fclose(qf);
        }
    }
    fclose(tsv);
    printf("SCAN_DONE jobs=%zu duals=%d\n", jobs.size(), dual_files);
    return 0;
}
