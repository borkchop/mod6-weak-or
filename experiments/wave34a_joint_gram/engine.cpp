// Wave 34A engine: exact origin degree, punctured F3 Grams, and joint
// (q, F) square-separator tests. Compile:
//   g++ -O3 -std=c++17 -o /tmp/wave34a_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

using namespace std;
using u64 = uint64_t;

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }
static int mod3(int x) {
    int r = x % 3;
    return r < 0 ? r + 3 : r;
}

struct Row {
    vector<u64> one, two;
    explicit Row(int m = 0) : one((m + 63) / 64, 0), two((m + 63) / 64, 0) {}
    int get(int i) const {
        return int((one[i >> 6] >> (i & 63)) & 1) + 2 * int((two[i >> 6] >> (i & 63)) & 1);
    }
    void set(int i, int v) {
        u64 bit = u64(1) << (i & 63);
        one[i >> 6] &= ~bit;
        two[i >> 6] &= ~bit;
        if (v == 1) one[i >> 6] |= bit;
        if (v == 2) two[i >> 6] |= bit;
    }
};

// a := a - coeff * b, coeff in {1,2}. Over F3, -1 == 2 and -2 == 1.
static void submul(Row &a, const Row &b, int coeff) {
    int n = (int)a.one.size();
    for (int j = 0; j < n; ++j) {
        u64 p = a.one[j], m = a.two[j];
        // Add (-coeff)*b. For coeff=1, -1*b swaps the 1- and 2-planes of b.
        u64 s = (coeff == 1) ? b.two[j] : b.one[j];
        u64 t = (coeff == 1) ? b.one[j] : b.two[j];
        u64 z = ~(p | m), w = ~(s | t);
        a.one[j] = (p & w) | (t & m) | (s & z);
        a.two[j] = (m & w) | (s & p) | (t & z);
    }
}

struct Basis {
    int m = 0;
    vector<Row> rows;
    vector<int> piv;
    explicit Basis(int m_ = 0) : m(m_) {}
    int rank() const { return (int)piv.size(); }
    // Returns true if v was independent and inserted.
    bool insert(Row v) {
        for (int r = 0; r < (int)piv.size(); ++r) {
            int c = v.get(piv[r]);
            if (c) submul(v, rows[r], c);
        }
        int p = -1;
        for (int i = 0; i < m; ++i) {
            if (v.get(i)) {
                p = i;
                break;
            }
        }
        if (p < 0) return false;
        int lead = v.get(p);
        if (lead == 2) {
            // scale by 2 so leading entry is 1: 2*2=1 mod 3
            for (int i = 0; i < m; ++i) {
                int x = v.get(i);
                if (x) v.set(i, mod3(2 * x));
            }
        }
        // Eliminate this pivot from previous rows.
        for (int r = 0; r < (int)rows.size(); ++r) {
            int c = rows[r].get(p);
            if (c) submul(rows[r], v, c);
        }
        rows.push_back(std::move(v));
        piv.push_back(p);
        return true;
    }
    bool contains_span_increase(Row v) const {
        // Does v lie outside the current span?
        for (int r = 0; r < (int)piv.size(); ++r) {
            int c = v.get(piv[r]);
            if (c) submul(v, rows[r], c);
        }
        for (int i = 0; i < m; ++i)
            if (v.get(i)) return true;
        return false;
    }
};

static vector<int> monomials_upto(int n, int k) {
    vector<int> cols;
    int M = 1 << n;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) <= k) cols.push_back(s);
    return cols;
}

static Row eval_row(int x, const vector<int> &cols) {
    Row r((int)cols.size());
    for (int i = 0; i < (int)cols.size(); ++i)
        if ((cols[i] & x) == cols[i]) r.set(i, 1);
    return r;
}

static Row weighted_eval_row(int x, int w, const vector<int> &cols) {
    Row r((int)cols.size());
    if (!w) return r;
    for (int i = 0; i < (int)cols.size(); ++i)
        if ((cols[i] & x) == cols[i]) r.set(i, w);
    return r;
}

// ANF coefficients on masks; constant term must be 0.
static void mobius_f2(vector<int> &a) {
    int M = (int)a.size();
    for (int i = 1; i < M; i <<= 1)
        for (int j = 0; j < M; ++j)
            if (j & i) a[j] ^= a[j ^ i];
}

static vector<int> eval_f2_from_anf(int n, const vector<int> &anf) {
    vector<int> v = anf;
    mobius_f2(v);
    for (int &x : v) x &= 1;
    (void)n;
    return v;
}

static vector<int> anf_from_eval_f2(vector<int> v) {
    mobius_f2(v);
    for (int &x : v) x &= 1;
    return v;
}

static int degree_of_anf(const vector<int> &anf) {
    int d = 0;
    for (int s = 0; s < (int)anf.size(); ++s)
        if (anf[s] & 1) d = max(d, popcnt(s));
    return d;
}

static vector<int> lift_eval_f3(int n, const vector<int> &anf) {
    int M = 1 << n;
    vector<int> val(M, 0);
    for (int x = 0; x < M; ++x) {
        int s = 0;
        for (int m = 0; m < M; ++m)
            if ((anf[m] & 1) && (m & x) == m) s++;
        val[x] = mod3(s);
    }
    return val;
}

struct QData {
    int n = 0;
    vector<int> anf;
    vector<int> q;     // F2 values
    vector<int> q3;    // F3 lift of ANF
    vector<int> zeros; // masks with q=0, origin first
};

static QData make_q(int n, vector<int> anf) {
    QData Q;
    Q.n = n;
    Q.anf = std::move(anf);
    Q.q = eval_f2_from_anf(n, Q.anf);
    Q.q3 = lift_eval_f3(n, Q.anf);
    Q.zeros.push_back(0);
    int M = 1 << n;
    for (int x = 1; x < M; ++x)
        if (Q.q[x] == 0) Q.zeros.push_back(x);
    return Q;
}

static vector<int> anf_zero(int n) { return vector<int>(1 << n, 0); }

static vector<int> anf_parity(int n) {
    vector<int> a = anf_zero(n);
    for (int i = 0; i < n; ++i) a[1 << i] = 1;
    return a;
}

static vector<int> anf_elem(int n, int k) {
    vector<int> a = anf_zero(n);
    int M = 1 << n;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) == k) a[s] = 1;
    return a;
}

static vector<int> anf_elem_sum(int n, const vector<int> &ks) {
    vector<int> a = anf_zero(n);
    for (int k : ks) {
        vector<int> e = anf_elem(n, k);
        for (int s = 0; s < (int)a.size(); ++s) a[s] ^= e[s];
    }
    return a;
}

// Two blocks of size b: q = parity(A) OR parity(B) = pA + pB + pA pB over F2.
static vector<int> anf_two_block_or_parity(int b) {
    int n = 2 * b;
    vector<int> val(1 << n, 0);
    int mask = (1 << b) - 1;
    for (int x = 0; x < (1 << n); ++x) {
        int pa = popcnt(x & mask) & 1;
        int pb = popcnt(x >> b) & 1;
        val[x] = pa | pb;
    }
    return anf_from_eval_f2(val);
}

static vector<int> anf_disjoint_ands(int n, int d) {
    vector<int> a = anf_zero(n);
    for (int i = 0; i + d <= n; i += d) {
        int m = 0;
        for (int j = 0; j < d; ++j) m |= 1 << (i + j);
        a[m] = 1;
    }
    return a;
}

static uint64_t rng_state = 0x34A20261221ULL;
static uint32_t rnd() {
    rng_state = rng_state * 6364136223846793005ULL + 1;
    return (uint32_t)(rng_state >> 32);
}

static vector<int> anf_random(int n, int d) {
    vector<int> a = anf_zero(n);
    int M = 1 << n;
    int forced = -1;
    for (int s = 1; s < M; ++s) {
        int w = popcnt(s);
        if (w > d) continue;
        if (w == d && forced < 0) forced = s;
        a[s] = (rnd() & 1);
    }
    if (forced >= 0) a[forced] = 1;
    a[0] = 0;
    return a;
}

struct SepInfo {
    int K = -1;
    int rank_punct = 0;
    int nmon = 0;
    bool exists = false;
};

static bool separator_exists(const QData &Q, int K, int *rank_punct = nullptr, int *nmon = nullptr) {
    vector<int> cols = monomials_upto(Q.n, K);
    Basis B((int)cols.size());
    for (int i = 1; i < (int)Q.zeros.size(); ++i)
        B.insert(eval_row(Q.zeros[i], cols));
    if (rank_punct) *rank_punct = B.rank();
    if (nmon) *nmon = (int)cols.size();
    Row origin = eval_row(0, cols);
    return B.contains_span_increase(origin);
}

static int origin_degree(const QData &Q) {
    int lo = 0, hi = Q.n, ans = Q.n;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        if (separator_exists(Q, mid)) {
            ans = mid;
            hi = mid - 1;
        } else {
            lo = mid + 1;
        }
    }
    return ans;
}

static int eval_rank_on_zeros(const QData &Q, int K, bool puncture) {
    vector<int> cols = monomials_upto(Q.n, K);
    Basis B((int)cols.size());
    int start = puncture ? 1 : 0;
    for (int i = start; i < (int)Q.zeros.size(); ++i)
        B.insert(eval_row(Q.zeros[i], cols));
    return B.rank();
}

static int weighted_eval_rank(const QData &Q, int K) {
    vector<int> cols = monomials_upto(Q.n, K);
    Basis B((int)cols.size());
    for (int i = 1; i < (int)Q.zeros.size(); ++i) {
        int x = Q.zeros[i];
        int w = Q.q3[x];
        if (w) B.insert(weighted_eval_row(x, w, cols));
    }
    return B.rank();
}

// Punctured monomial Gram rank over F3.
static int gram_rank_monomial(const QData &Q, int K) {
    vector<int> cols = monomials_upto(Q.n, K);
    int m = (int)cols.size();
    vector<vector<int>> G(m, vector<int>(m, 0));
    for (int i = 1; i < (int)Q.zeros.size(); ++i) {
        int x = Q.zeros[i];
        for (int a = 0; a < m; ++a) {
            if ((cols[a] & x) != cols[a]) continue;
            for (int b = a; b < m; ++b) {
                if ((cols[b] & x) == cols[b]) G[a][b] = mod3(G[a][b] + 1);
            }
        }
    }
    for (int a = 0; a < m; ++a)
        for (int b = 0; b < a; ++b) G[a][b] = G[b][a];
    // Gaussian rank
    int rank = 0;
    vector<int> pivcol(m, -1);
    for (int c = 0; c < m; ++c) {
        int piv = -1;
        for (int r = rank; r < m; ++r)
            if (G[r][c]) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        swap(G[piv], G[rank]);
        if (G[rank][c] == 2)
            for (int j = c; j < m; ++j) G[rank][j] = mod3(2 * G[rank][j]);
        for (int r = 0; r < m; ++r) {
            if (r == rank || !G[r][c]) continue;
            int f = G[r][c];
            for (int j = c; j < m; ++j) G[r][j] = mod3(G[r][j] - f * G[rank][j]);
        }
        pivcol[rank] = c;
        rank++;
        if (rank == m) break;
    }
    return rank;
}

static int chi3(int alpha, int x) {
    return (popcnt(alpha & x) & 1) ? 2 : 1;
}

static int gram_rank_character(const QData &Q, int K) {
    vector<int> cols = monomials_upto(Q.n, K);
    int m = (int)cols.size();
    vector<int> walsh(1 << Q.n, 0);
    for (int i = 1; i < (int)Q.zeros.size(); ++i) {
        int x = Q.zeros[i];
        for (int g = 0; g < (1 << Q.n); ++g) walsh[g] = mod3(walsh[g] + chi3(g, x));
    }
    vector<vector<int>> G(m, vector<int>(m, 0));
    for (int a = 0; a < m; ++a)
        for (int b = 0; b < m; ++b)
            G[a][b] = walsh[cols[a] ^ cols[b]];
    int rank = 0;
    for (int c = 0; c < m; ++c) {
        int piv = -1;
        for (int r = rank; r < m; ++r)
            if (G[r][c]) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        swap(G[piv], G[rank]);
        if (G[rank][c] == 2)
            for (int j = c; j < m; ++j) G[rank][j] = mod3(2 * G[rank][j]);
        for (int r = 0; r < m; ++r) {
            if (r == rank || !G[r][c]) continue;
            int f = G[r][c];
            for (int j = c; j < m; ++j) G[r][j] = mod3(G[r][j] - f * G[rank][j]);
        }
        rank++;
        if (rank == m) break;
    }
    return rank;
}

static int joint_lift_gram_rank(const QData &Q, int K) {
    vector<int> cols = monomials_upto(Q.n, K);
    int m = (int)cols.size();
    vector<vector<int>> G(m, vector<int>(m, 0));
    for (int i = 1; i < (int)Q.zeros.size(); ++i) {
        int x = Q.zeros[i];
        int w = Q.q3[x];
        if (!w) continue;
        for (int a = 0; a < m; ++a) {
            if ((cols[a] & x) != cols[a]) continue;
            for (int b = a; b < m; ++b) {
                if ((cols[b] & x) == cols[b]) G[a][b] = mod3(G[a][b] + w);
            }
        }
    }
    for (int a = 0; a < m; ++a)
        for (int b = 0; b < a; ++b) G[a][b] = G[b][a];
    int rank = 0;
    for (int c = 0; c < m; ++c) {
        int piv = -1;
        for (int r = rank; r < m; ++r)
            if (G[r][c]) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        swap(G[piv], G[rank]);
        if (G[rank][c] == 2)
            for (int j = c; j < m; ++j) G[rank][j] = mod3(2 * G[rank][j]);
        for (int r = 0; r < m; ++r) {
            if (r == rank || !G[r][c]) continue;
            int f = G[r][c];
            for (int j = c; j < m; ++j) G[r][j] = mod3(G[r][j] - f * G[rank][j]);
        }
        rank++;
        if (rank == m) break;
    }
    return rank;
}

// Evaluate a degree-<=d F3 polynomial given by coefficients on monomials.
static int eval_f3_poly(int x, const vector<int> &cols, const vector<int> &coeff) {
    int s = 0;
    for (int i = 0; i < (int)cols.size(); ++i)
        if (coeff[i] && (cols[i] & x) == cols[i]) s += coeff[i];
    return mod3(s);
}

static bool weak_or_pair(const QData &Q, const vector<int> &Fcols, const vector<int> &Fcoeff) {
    int M = 1 << Q.n;
    if (eval_f3_poly(0, Fcols, Fcoeff) != 0) return false;
    for (int x = 1; x < M; ++x) {
        int fv = eval_f3_poly(x, Fcols, Fcoeff);
        if (Q.q[x] == 0 && fv == 0) return false;
    }
    return true;
}

static uint32_t rnd_local(uint64_t &st) {
    st = st * 6364136223846793005ULL + 1;
    return (uint32_t)(st >> 32);
}

static int zero_hits(const QData &Q, const vector<int> &cols, const vector<int> &coeff) {
    int hits = 0;
    for (int i = 1; i < (int)Q.zeros.size(); ++i)
        if (eval_f3_poly(Q.zeros[i], cols, coeff) == 0) hits++;
    return hits;
}

static bool random_partner_sample(const QData &Q, int d, int trials, uint64_t seed) {
    vector<int> cols = monomials_upto(Q.n, d);
    vector<int> coeff(cols.size(), 0);
    uint64_t st = seed;
    for (int t = 0; t < trials; ++t) {
        for (int i = 0; i < (int)cols.size(); ++i)
            coeff[i] = cols[i] ? (int)(rnd_local(st) % 3) : 0;
        bool nz = false;
        for (int c : coeff) nz |= c != 0;
        if (!nz) continue;
        if (weak_or_pair(Q, cols, coeff)) return true;
    }
    return false;
}

static bool hillclimb_partner(const QData &Q, int d, int restarts, int steps, uint64_t seed) {
    vector<int> cols = monomials_upto(Q.n, d);
    vector<int> coeff(cols.size(), 0), best(cols.size(), 0);
    uint64_t st = seed;
    int best_hits = (int)Q.zeros.size();
    for (int r = 0; r < restarts; ++r) {
        for (int i = 0; i < (int)cols.size(); ++i)
            coeff[i] = cols[i] ? (int)(rnd_local(st) % 3) : 0;
        int hits = zero_hits(Q, cols, coeff);
        for (int s = 0; s < steps && hits > 0; ++s) {
            int i = 1 + (int)(rnd_local(st) % (cols.size() - 1));
            int old = coeff[i];
            int neu = (old + 1 + (int)(rnd_local(st) % 2)) % 3;
            coeff[i] = neu;
            int nh = zero_hits(Q, cols, coeff);
            if (nh <= hits) hits = nh;
            else coeff[i] = old;
        }
        if (hits < best_hits) {
            best_hits = hits;
            best = coeff;
        }
        if (hits == 0 && weak_or_pair(Q, cols, coeff)) return true;
    }
    return best_hits == 0 && weak_or_pair(Q, cols, best);
}

// Search F of degree <= d, F(0)=0, nonzero on Z(q)\{0}. Node-limited DFS.
struct PartnerSearch {
    const QData *Q = nullptr;
    vector<int> cols; // monomials deg 1..d
    vector<int> coeff;
    vector<int> zeros_nz;
    long long nodes = 0;
    long long limit = 0;
    bool found = false;
    vector<int> witness;

    int partial_eval(int x, int upto) const {
        int s = 0;
        for (int i = 0; i < upto; ++i)
            if (coeff[i] && (cols[i] & x) == cols[i]) s += coeff[i];
        return mod3(s);
    }
    bool remaining_can_affect(int x, int upto) const {
        for (int i = upto; i < (int)cols.size(); ++i)
            if ((cols[i] & x) == cols[i]) return true;
        return false;
    }
    bool forward_ok(int upto) const {
        for (int x : zeros_nz) {
            int v = partial_eval(x, upto);
            if (v == 0 && !remaining_can_affect(x, upto)) return false;
        }
        return true;
    }
    void dfs(int i) {
        if (found || nodes >= limit) return;
        nodes++;
        if (i == (int)cols.size()) {
            for (int x : zeros_nz)
                if (partial_eval(x, i) == 0) return;
            found = true;
            witness = coeff;
            return;
        }
        for (int v = 0; v < 3; ++v) {
            coeff[i] = v;
            if (forward_ok(i + 1)) dfs(i + 1);
            if (found || nodes >= limit) return;
        }
        coeff[i] = 0;
    }
};

static int partner_search(const QData &Q, int d, long long limit, vector<int> *witness_out, long long *nodes_out) {
    PartnerSearch S;
    S.Q = &Q;
    vector<int> all = monomials_upto(Q.n, d);
    for (int m : all)
        if (m) S.cols.push_back(m);
    S.coeff.assign(S.cols.size(), 0);
    for (int i = 1; i < (int)Q.zeros.size(); ++i) S.zeros_nz.push_back(Q.zeros[i]);
    S.limit = limit;
    S.dfs(0);
    if (nodes_out) *nodes_out = S.nodes;
    if (S.found && witness_out) *witness_out = S.witness;
    if (S.found) return 1;
    if (S.nodes >= limit) return -1;
    return 0;
}

// Symmetric partner: F = sum_{k=1}^d a_k e_k over F3.
static bool symmetric_partner(const QData &Q, int d, vector<int> *acoeff) {
    int n = Q.n;
    int total = 1;
    for (int i = 0; i < d; ++i) total *= 3;
    for (int code = 0; code < total; ++code) {
        vector<int> a(d + 1, 0);
        int t = code;
        bool all0 = true;
        for (int k = 1; k <= d; ++k) {
            a[k] = t % 3;
            t /= 3;
            if (a[k]) all0 = false;
        }
        if (all0) continue;
        bool ok = true;
        for (int w = 1; w <= n && ok; ++w) {
            // q depends only on weight for elementary-symmetric sums; still evaluate q at a weight-w point.
            int x = (w == 0) ? 0 : ((1 << w) - 1);
            int fv = 0;
            // e_k(weight w) = C(w,k) mod 3
            for (int k = 1; k <= d; ++k) {
                int c = 1;
                if (k > w) c = 0;
                else {
                    for (int i = 0; i < k; ++i) c = c * (w - i) / (i + 1);
                    c %= 3;
                }
                fv = mod3(fv + a[k] * c);
            }
            if (Q.q[x] == 0 && fv == 0) ok = false;
        }
        if (ok) {
            if (acoeff) *acoeff = a;
            return true;
        }
    }
    return false;
}

static bool two_block_partner_n10(const QData &Q) {
    // F = wA^2 + wB^2 over F3, blocks of 5.
    int n = Q.n;
    if (n != 10) return false;
    for (int x = 1; x < (1 << n); ++x) {
        int wa = popcnt(x & 31);
        int wb = popcnt(x >> 5);
        int fv = mod3(wa * wa + wb * wb);
        if (Q.q[x] == 0 && fv == 0) return false;
    }
    return Q.q[0] == 0;
}

struct InstanceResult {
    string family;
    int n = 0, d = 0, seed = -1;
    int deg = 0;
    int z = 0;
    int Kstar = -1;
    int rank_punct_2d = 0;
    int rank_full_2d = 0;
    int nmon_2d = 0;
    int gram_m_2d = 0;
    int gram_chi_2d = 0;
    int gram_lift_2d = 0;
    int weighted_rank_2d = 0;
    int lift_zero_on_Z = 0;
    int lift_hist[3] = {0, 0, 0};
    int partner = -2; // 1 found, 0 none, -1 timeout, -2 skipped
    int sep_2d = 0;
};

static InstanceResult analyze(const string &family, int n, int d, int seed, const vector<int> &anf, bool do_partner, long long partner_limit) {
    InstanceResult R;
    R.family = family;
    R.n = n;
    R.d = d;
    R.seed = seed;
    QData Q = make_q(n, anf);
    R.deg = degree_of_anf(Q.anf);
    R.z = (int)Q.zeros.size();
    R.Kstar = origin_degree(Q);
    int K = min(n, 2 * d);
    R.sep_2d = separator_exists(Q, K, &R.rank_punct_2d, &R.nmon_2d) ? 1 : 0;
    R.rank_full_2d = eval_rank_on_zeros(Q, K, false);
        if (R.nmon_2d <= 260) {
        R.gram_m_2d = gram_rank_monomial(Q, K);
        R.gram_chi_2d = gram_rank_character(Q, K);
        R.gram_lift_2d = joint_lift_gram_rank(Q, K);
    } else {
        R.gram_m_2d = -1;
        R.gram_chi_2d = -1;
        R.gram_lift_2d = -1;
    }
    R.weighted_rank_2d = weighted_eval_rank(Q, K);
    for (int i = 0; i < (int)Q.zeros.size(); ++i) {
        int v = Q.q3[Q.zeros[i]];
        R.lift_hist[v]++;
        if (v == 0) R.lift_zero_on_Z++;
    }
    if (do_partner) {
        if (R.Kstar > 2 * d) {
            R.partner = 0; // even an unrestricted degree-2d separator is impossible
        } else if (R.Kstar <= d) {
            R.partner = 1; // F = 1-P has degree K* <= d
        } else if (family == "two_block" && n == 10 && two_block_partner_n10(Q)) {
            R.partner = 1;
        } else if (family == "parity") {
            vector<int> cols = monomials_upto(n, 1);
            vector<int> coeff(cols.size(), 0);
            for (int i = 0; i < (int)cols.size(); ++i)
                if (popcnt(cols[i]) == 1) coeff[i] = 1;
            R.partner = weak_or_pair(Q, cols, coeff) ? 1 : 0;
        } else {
            vector<int> a;
            if ((family.find("elem") != string::npos) && symmetric_partner(Q, d, &a)) {
                R.partner = 1;
            } else if (random_partner_sample(Q, d, 1500, 0x9e3779b97f4a7c15ULL ^ (uint64_t)n << 8 ^ d)) {
                R.partner = 1;
            } else {
                R.partner = -1; // joint gap: sampling found no partner; absence is not certified
            }
        }
    }
    return R;
}

static void print_header() {
    printf("family,n,d,seed,deg,Z,Kstar,sep_2d,rank_punct_2d,rank_full_2d,nmon_2d,"
           "gram_m_2d,gram_chi_2d,gram_lift_2d,weighted_rank_2d,lift_zero_on_Z,"
           "lift0,lift1,lift2,partner\n");
}

static void print_row(const InstanceResult &R) {
    printf("%s,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
           R.family.c_str(), R.n, R.d, R.seed, R.deg, R.z, R.Kstar, R.sep_2d,
           R.rank_punct_2d, R.rank_full_2d, R.nmon_2d, R.gram_m_2d, R.gram_chi_2d,
           R.gram_lift_2d, R.weighted_rank_2d, R.lift_zero_on_Z, R.lift_hist[0],
           R.lift_hist[1], R.lift_hist[2], R.partner);
}

static double B_t(int t) {
    // (2t)^{2t} / (2t-1)^{2t-1}
    long double num = 1, den = 1;
    for (int i = 0; i < 2 * t; ++i) num *= (2 * t);
    for (int i = 0; i < 2 * t - 1; ++i) den *= (2 * t - 1);
    return (double)(num / den);
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "census";
    if (mode == "self-test") {
        // Parity on 5 bits: K* = 2, partner exists. On 6 bits partner of degree 1 fails.
        QData p5 = make_q(5, anf_parity(5));
        int k5 = origin_degree(p5);
        vector<int> cols = monomials_upto(5, 1), coeff(cols.size(), 0);
        for (int i = 0; i < (int)cols.size(); ++i)
            if (popcnt(cols[i]) == 1) coeff[i] = 1;
        bool ok5 = weak_or_pair(p5, cols, coeff);
        QData p6 = make_q(6, anf_parity(6));
        int k6 = origin_degree(p6);
        QData tb = make_q(10, anf_two_block_or_parity(5));
        bool tbok = two_block_partner_n10(tb);
        int ktb = origin_degree(tb);
        printf("parity5 Kstar=%d partner=%d\n", k5, ok5 ? 1 : 0);
        printf("parity6 Kstar=%d\n", k6);
        printf("twoblock10 Kstar=%d partner=%d deg=%d\n", ktb, tbok ? 1 : 0, degree_of_anf(tb.anf));
        printf("Bt %.6f %.6f %.6f\n", B_t(1), B_t(2), B_t(3));
        if (k5 == 2 && ok5 && k6 == 3 && tbok && degree_of_anf(tb.anf) == 2 && ktb <= 4) {
            printf("SELFTEST_OK\n");
            return 0;
        }
        printf("SELFTEST_FAIL\n");
        return 1;
    }

    if (mode == "one") {
        // one n d family seed
        int n = atoi(argv[2]), d = atoi(argv[3]), seed = atoi(argv[5]);
        string family = argv[4];
        rng_state = 0x34A20261221ULL + 1000003ULL * seed + 17 * n + d;
        vector<int> anf;
        if (family == "parity") anf = anf_parity(n);
        else if (family == "elem") anf = anf_elem(n, d);
        else if (family == "elem_sum") {
            vector<int> ks;
            for (int k = 1; k <= d; ++k) ks.push_back(k);
            anf = anf_elem_sum(n, ks);
        } else if (family == "two_block") anf = anf_two_block_or_parity(n / 2);
        else if (family == "disjoint") anf = anf_disjoint_ands(n, d);
        else anf = anf_random(n, d);
        InstanceResult R = analyze(family, n, d, seed, anf, true, 400000);
        print_header();
        print_row(R);
        return 0;
    }

    int nmax_struct = 12;
    int nmax_rand = 11;
    bool do_large = true;
    if (mode == "census12") {
        nmax_struct = 12;
        nmax_rand = 11;
        do_large = false;
    }

    // census
    print_header();
    vector<InstanceResult> all;

    auto emit = [&](const InstanceResult &R) {
        print_row(R);
        fflush(stdout);
        all.push_back(R);
    };

    // Degree-1 gate family.
    for (int n = 3; n <= 9; ++n)
        emit(analyze("parity", n, 1, -1, anf_parity(n), true, 200000));

    // Structured d=2,3,4.
    for (int d = 2; d <= 4; ++d) {
        for (int n = d + 1; n <= nmax_struct; ++n) {
            emit(analyze("elem", n, d, -1, anf_elem(n, d), true, 3000));
            vector<int> ks;
            for (int k = 1; k <= d; ++k) ks.push_back(k);
            emit(analyze("elem_sum", n, d, -1, anf_elem_sum(n, ks), true, 3000));
            emit(analyze("disjoint", n, d, -1, anf_disjoint_ands(n, d), true, 3000));
        }
    }
    emit(analyze("two_block", 10, 2, -1, anf_two_block_or_parity(5), true, 250000));
    emit(analyze("two_block", 8, 2, -1, anf_two_block_or_parity(4), true, 250000));
    emit(analyze("two_block", 12, 2, -1, anf_two_block_or_parity(6), true, 250000));

    // Random samples.
    for (int d = 2; d <= 4; ++d) {
            for (int n = max(d + 2, 6); n <= nmax_rand; ++n) {
            for (int s = 0; s < 4; ++s) {
                rng_state = 0x34A20261221ULL + 1000003ULL * s + 17 * n + d;
                emit(analyze("random", n, d, s, anf_random(n, d), true, 3000));
            }
        }
    }

    // N=13,14 structured: K* only. Partner search is unnecessary once K*>2d,
    // and the joint gap is recorded as unresolved.
    if (do_large) {
        for (int d = 2; d <= 4; ++d) {
            for (int n : {13, 14}) {
                emit(analyze("elem", n, d, -1, anf_elem(n, d), true, 0));
                vector<int> ks;
                for (int k = 1; k <= d; ++k) ks.push_back(k);
                emit(analyze("elem_sum", n, d, -1, anf_elem_sum(n, ks), true, 0));
                emit(analyze("disjoint", n, d, -1, anf_disjoint_ands(n, d), true, 0));
            }
        }
    }

    fprintf(stderr, "instances %d\n", (int)all.size());
    return 0;
}
