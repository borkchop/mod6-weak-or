// Wave 7B: obstruction kernels of character-weighted Grams over F3.
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o /tmp/wave7b_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <random>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using Word = uint64_t;

static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Block {
    Word one, two;
};
using Row = vector<Block>;

static int row_len(int m) { return (m + 63) >> 6; }

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    else if (v == 2) a[i >> 6].two |= bit;
}
static void clear_row(Row &a) {
    for (auto &b : a) b = {0, 0};
}

template <bool flip>
static void eliminate(Block *__restrict a, const Block *__restrict b, int len) {
    for (int j = 0; j < len; ++j) {
        Word p = a[j].one, m = a[j].two;
        Word s = flip ? b[j].one : b[j].two;
        Word t = flip ? b[j].two : b[j].one;
        Word z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void eliminate_row(Block *a, const Block *b, int len, int f) {
    if (f == 1) eliminate<false>(a, b, len);
    else if (f == 2) eliminate<true>(a, b, len);
}
static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        Word t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

template <class F>
static void foreach_sub(int x, int n, int D, F fn) {
    int bits[32];
    int nb = 0;
    for (int i = 0; i < n; i++) if ((x >> i) & 1) bits[nb++] = i;
    struct Rec {
        static void go(int start, int left, int mask, int nb, const int *bits, F &fn) {
            fn(mask);
            if (left == 0) return;
            for (int i = start; i < nb; i++)
                go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, fn);
        }
    };
    Rec::go(0, D, 0, nb, bits, fn);
}

// Reduce `row` against an echelon basis, carrying a parallel rhs entry.
static int reduce_into(Row &row, int &rhs, vector<Row> &pivots, vector<int> &plead,
                       vector<int> &prhs, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = plead[i];
        int v = read_cell(row, c);
        if (!v) continue;
        if (v == 1) eliminate_row(row.data(), pivots[i].data(), len, 1);
        else eliminate_row(row.data(), pivots[i].data(), len, 2);
        rhs = md(rhs - v * prhs[i]);
    }
    int piv = -1;
    for (int j = 0; j < m; j++) {
        if (read_cell(row, j)) {
            piv = j;
            break;
        }
    }
    if (piv < 0) return -1;
    if (read_cell(row, piv) == 2) {
        scale2(row.data(), len);
        rhs = md(2 * rhs);
    }
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(pivots[i], piv);
        if (!v) continue;
        if (v == 1) eliminate_row(pivots[i].data(), row.data(), len, 1);
        else eliminate_row(pivots[i].data(), row.data(), len, 2);
        prhs[i] = md(prhs[i] - v * rhs);
    }
    pivots.push_back(row);
    plead.push_back(piv);
    prhs.push_back(rhs);
    return piv;
}

static vector<int> monomials(int n, int K) {
    vector<int> cols;
    cols.push_back(0);
    for (int d = 1; d <= K; d++) {
        for (int m = 1; m < (1 << n); m++) if (wt(m) == d) cols.push_back(m);
    }
    return cols;
}

static void fill_index(int n, const vector<int> &cols, vector<int> &index) {
    index.assign(1 << n, -1);
    for (int i = 0; i < (int)cols.size(); i++) index[cols[i]] = i;
}

struct WeightSpec {
    string kind;
    int alpha = 0;
    vector<int> lin;          // length n, for lin
    int lin_c = 0;
    vector<pair<int, int>> terms; // (coeff, mask) for wpoly
    vector<int> phase_mons;   // F2 monomials whose XOR is the phase
};

static int weight_at(const WeightSpec &w, int x, int n) {
    if (w.kind == "unw") return 1;
    if (w.kind == "char") return (__builtin_parity((unsigned)(x & w.alpha))) ? 2 : 1;
    if (w.kind == "lin") {
        int s = w.lin_c;
        for (int i = 0; i < n; i++) if ((x >> i) & 1) s += w.lin[i];
        return md(s);
    }
    if (w.kind == "wpoly") {
        int s = 0;
        for (auto [c, mask] : w.terms) {
            if ((x & mask) == mask) s += c;
        }
        return md(s);
    }
    if (w.kind == "phase") {
        int bit = 0;
        for (int mask : w.phase_mons) if ((x & mask) == mask) bit ^= 1;
        return bit ? 2 : 1;
    }
    return 1;
}

static string read_q(int n) {
    string q;
    if (!(cin >> q) || (int)q.size() != (1 << n)) {
        fprintf(stderr, "bad qbits\n");
        exit(1);
    }
    return q;
}

static vector<int> punctured_zeros(const string &q) {
    vector<int> pts;
    for (int x = 1; x < (int)q.size(); x++) if (q[x] == '0') pts.push_back(x);
    return pts;
}

// Forward elimination. Pivot rows are scaled to leading 1 and stored in pivot order.
static int forward_reduce(Row &row, vector<Row> &pivots, vector<int> &lead, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(row, lead[i]);
        if (!v) continue;
        if (v == 1) eliminate_row(row.data(), pivots[i].data(), len, 1);
        else eliminate_row(row.data(), pivots[i].data(), len, 2);
    }
    int piv = -1;
    for (int j = 0; j < m; j++) {
        if (read_cell(row, j)) {
            piv = j;
            break;
        }
    }
    if (piv < 0) return -1;
    if (read_cell(row, piv) == 2) scale2(row.data(), len);
    pivots.push_back(row);
    lead.push_back(piv);
    return piv;
}

static int forward_reduce_rhs(Row &row, int &rhs, vector<Row> &pivots, vector<int> &lead,
                              vector<int> &prhs, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(row, lead[i]);
        if (!v) continue;
        if (v == 1) eliminate_row(row.data(), pivots[i].data(), len, 1);
        else eliminate_row(row.data(), pivots[i].data(), len, 2);
        rhs = md(rhs - v * prhs[i]);
    }
    int piv = -1;
    for (int j = 0; j < m; j++) {
        if (read_cell(row, j)) {
            piv = j;
            break;
        }
    }
    if (piv < 0) return -1;
    if (read_cell(row, piv) == 2) {
        scale2(row.data(), len);
        rhs = md(2 * rhs);
    }
    pivots.push_back(row);
    lead.push_back(piv);
    prhs.push_back(rhs);
    return piv;
}

static vector<int> back_substitute(const vector<Row> &pivots, const vector<int> &lead,
                                   const vector<int> &prhs, int m) {
    vector<int> x(m, 0);
    for (int i = (int)pivots.size() - 1; i >= 0; i--) {
        int col = lead[i];
        int sum = prhs[i];
        for (int j = col + 1; j < m; j++) {
            int v = read_cell(pivots[i], j);
            if (v) sum = md(sum - v * x[j]);
        }
        x[col] = sum;
    }
    return x;
}

// Orthogonal complement of a row-echelon basis. Each vector u satisfies pivot·u = 0.
static vector<vector<int>> orthogonal_complement(const vector<Row> &pivots, const vector<int> &lead, int m) {
    vector<char> is_lead(m, 0);
    for (int c : lead) is_lead[c] = 1;
    vector<vector<int>> basis;
    for (int free = 0; free < m; free++) {
        if (is_lead[free]) continue;
        vector<int> u(m, 0);
        u[free] = 1;
        for (int i = (int)pivots.size() - 1; i >= 0; i--) {
            int col = lead[i];
            int sum = 0;
            for (int j = col + 1; j < m; j++) {
                int v = read_cell(pivots[i], j);
                if (v) sum = md(sum + v * u[j]);
            }
            u[col] = md(-sum);
        }
        basis.push_back(std::move(u));
    }
    return basis;
}

static int dot_eval_row(const vector<int> &u, const Row &row, int m) {
    int sum = 0;
    for (int j = 0; j < m; j++) {
        int v = read_cell(row, j);
        if (v) sum += v * u[j];
    }
    return md(sum);
}

static int eval_origin_gt(int n, int K, const vector<int> &pts, const vector<int> &cols,
                          const vector<int> &index) {
    int M = (int)cols.size();
    int len = row_len(M);
    vector<int> col_of_mask(1 << n, -1);
    for (int i = 1; i < M; i++) col_of_mask[cols[i]] = i - 1;
    int const_col = M - 1;
    vector<Row> pivots;
    vector<int> lead, rhs;
    vector<int> order = pts;
    // Sorted order makes the first rows highly dependent on symmetric zero sets.
    // A fixed shuffle reaches full rank after about M independent evaluations.
    mt19937 rng(1);
    shuffle(order.begin(), order.end(), rng);
    vector<vector<int>> complement;
    int complement_rank = -1;
    for (int x : order) {
        if ((int)pivots.size() == M) break;
        Row row(len);
        clear_row(row);
        write_cell(row, const_col, 1);
        foreach_sub(x, n, K, [&](int mask) {
            if (mask && col_of_mask[mask] >= 0) write_cell(row, col_of_mask[mask], 1);
        });
        int rank_now = (int)pivots.size();
        if (rank_now > 0 && M - rank_now <= 64) {
            if (complement_rank != rank_now) {
                complement = orthogonal_complement(pivots, lead, M);
                complement_rank = rank_now;
            }
            bool dependent = true;
            for (const auto &u : complement) {
                if (dot_eval_row(u, row, M)) {
                    dependent = false;
                    break;
                }
            }
            if (dependent) continue;
        }
        forward_reduce(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    for (int c : lead) if (c == const_col) return 1;
    (void)index;
    (void)rhs;
    return 0;
}

static int eval_rank_only(int n, int K, const vector<int> &pts, const vector<int> &cols,
                          const vector<int> &index) {
    int M = (int)cols.size();
    int len = row_len(M);
    vector<Row> pivots;
    vector<int> lead, rhs;
    vector<int> order = pts;
    mt19937 rng(1);
    shuffle(order.begin(), order.end(), rng);
    vector<vector<int>> complement;
    int complement_rank = -1;
    for (int x : order) {
        if ((int)pivots.size() == M) break;
        Row row(len);
        clear_row(row);
        write_cell(row, 0, 1);
        foreach_sub(x, n, K, [&](int mask) {
            int id = index[mask];
            if (id > 0) write_cell(row, id, 1);
        });
        int rank_now = (int)pivots.size();
        if (rank_now > 0 && M - rank_now <= 64) {
            if (complement_rank != rank_now) {
                complement = orthogonal_complement(pivots, lead, M);
                complement_rank = rank_now;
            }
            bool dependent = true;
            for (const auto &u : complement) {
                if (dot_eval_row(u, row, M)) {
                    dependent = false;
                    break;
                }
            }
            if (dependent) continue;
        }
        forward_reduce(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    (void)rhs;
    return (int)pivots.size();
}

static void moments_weighted(int n, int D, const vector<int> &pts, const WeightSpec &w,
                             vector<int> &mom) {
    int L = 1 << n;
    mom.assign(L, 0);
#ifdef _OPENMP
    int nt = omp_get_max_threads();
    vector<vector<int>> local(nt, vector<int>(L, 0));
#pragma omp parallel
    {
        int tid = omp_get_thread_num();
        vector<int> &acc = local[tid];
#pragma omp for schedule(static)
        for (int i = 0; i < (int)pts.size(); i++) {
            int x = pts[i];
            int ww = weight_at(w, x, n);
            if (!ww) continue;
            foreach_sub(x, n, D, [&](int mask) { acc[mask] += ww; });
        }
    }
    for (int t = 0; t < nt; t++)
        for (int i = 0; i < L; i++) mom[i] += local[t][i];
    for (int i = 0; i < L; i++) mom[i] = md(mom[i]);
#else
    for (int x : pts) {
        int ww = weight_at(w, x, n);
        if (!ww) continue;
        foreach_sub(x, n, D, [&](int mask) { mom[mask] += ww; });
    }
    for (int i = 0; i < L; i++) mom[i] = md(mom[i]);
#endif
}

static void build_gram(const vector<int> &cols, const vector<int> &mom, vector<Row> &G) {
    int M = (int)cols.size();
    int len = row_len(M);
    G.assign(M, Row(len));
    for (int i = 0; i < M; i++) {
        clear_row(G[i]);
        for (int j = 0; j < M; j++) {
            int v = mom[cols[i] | cols[j]];
            if (v) write_cell(G[i], j, v);
        }
    }
}

static int gram_rank(const vector<Row> &G) {
    int M = (int)G.size();
    vector<Row> pivots;
    vector<int> lead;
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        forward_reduce(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    return (int)pivots.size();
}

// Solve G c = e_empty. Empty vector if inconsistent. Rank is the number of pivots.
static vector<int> solve_pivot(const vector<Row> &G, int &rank) {
    int M = (int)G.size();
    vector<Row> P;
    vector<int> L, R;
    bool inconsistent = false;
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        int rhs = (r == 0) ? 1 : 0;
        int piv = forward_reduce_rhs(row, rhs, P, L, R, M);
        if (piv < 0 && rhs) inconsistent = true;
    }
    rank = (int)P.size();
    if (inconsistent) return {};
    return back_substitute(P, L, R, M);
}

// Canonical f with G f = 0 and f(0) = 1, free variables set to 0.
// Empty if no such f exists.
static vector<int> solve_obstruction(const vector<Row> &G) {
    int M = (int)G.size();
    vector<Row> P;
    vector<int> L, R;
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        int rhs = 0;
        forward_reduce_rhs(row, rhs, P, L, R, M);
    }
    {
        Row row(row_len(M));
        clear_row(row);
        write_cell(row, 0, 1);
        int rhs = 1;
        int piv = forward_reduce_rhs(row, rhs, P, L, R, M);
        if (piv < 0 && rhs) return {};
    }
    return back_substitute(P, L, R, M);
}

static int poly_eval(const vector<int> &coeff, const vector<int> &cols, const vector<int> &index,
                     int x, int n, int K) {
    int acc = 0;
    foreach_sub(x, n, K, [&](int mask) {
        int id = index[mask];
        if (id >= 0) acc += coeff[id];
    });
    (void)cols;
    return md(acc);
}

static bool check_Gf_zero(int n, int K, const vector<int> &pts, const WeightSpec &w,
                          const vector<int> &f, const vector<int> &cols, const vector<int> &index) {
    vector<int> mom(cols.size(), 0);
    for (int x : pts) {
        int ww = weight_at(w, x, n);
        if (!ww) continue;
        int fv = poly_eval(f, cols, index, x, n, K);
        int mu = md(ww * fv);
        if (!mu) continue;
        foreach_sub(x, n, K, [&](int mask) {
            int id = index[mask];
            if (id >= 0) mom[id] = md(mom[id] + mu);
        });
    }
    for (int v : mom) if (v) return false;
    return true;
}

static bool check_dual(int n, int K, const vector<int> &pts, const WeightSpec &w,
                       const vector<int> &c, const vector<int> &cols, const vector<int> &index,
                       int &total) {
    vector<int> mom(cols.size(), 0);
    total = 0;
    for (int x : pts) {
        int ww = weight_at(w, x, n);
        if (!ww) continue;
        int Q = poly_eval(c, cols, index, x, n, K);
        int mu = md(ww * Q);
        total = md(total + mu);
        if (!mu) continue;
        foreach_sub(x, n, K, [&](int mask) {
            int id = index[mask];
            if (id >= 0) mom[id] = md(mom[id] + mu);
        });
    }
    if (total == 0) return false;
    for (int i = 1; i < (int)mom.size(); i++) if (mom[i]) return false;
    return mom[0] == total;
}

struct SupportInfo {
    int support = 0;
    int zeros = 0;
    int npts = 0;
    int deg = 0;
    int nnz = 0;
    int symmetric = 1;
    int f0 = 0;
    vector<int> by_wt_support; // support count per weight
    vector<int> by_wt_total;
};

static SupportInfo analyze_f(int n, int K, const vector<int> &pts, const vector<int> &f,
                             const vector<int> &cols, const vector<int> &index) {
    SupportInfo info;
    info.npts = (int)pts.size();
    info.f0 = f[0];
    info.by_wt_support.assign(n + 1, 0);
    info.by_wt_total.assign(n + 1, 0);
    for (int i = 0; i < (int)f.size(); i++) {
        if (!f[i]) continue;
        info.nnz++;
        info.deg = max(info.deg, wt(cols[i]));
    }
    // Track whether f is constant on weight classes.
    vector<int> seen(n + 1, -1);
    for (int x : pts) {
        int v = poly_eval(f, cols, index, x, n, K);
        int w = wt(x);
        info.by_wt_total[w]++;
        if (v) {
            info.support++;
            info.by_wt_support[w]++;
        } else info.zeros++;
        if (seen[w] < 0) seen[w] = v;
        else if (seen[w] != v) info.symmetric = 0;
    }
    return info;
}

static WeightSpec parse_spec(const string &line, int n) {
    stringstream ss(line);
    WeightSpec w;
    ss >> w.kind;
    if (w.kind == "unw") {
        w.kind = "unw";
        return w;
    }
    if (w.kind == "char") {
        ss >> w.alpha;
        return w;
    }
    if (w.kind == "lin") {
        ss >> w.lin_c;
        w.lin.assign(n, 0);
        for (int i = 0; i < n; i++) ss >> w.lin[i];
        return w;
    }
    if (w.kind == "wpoly") {
        int nt;
        ss >> nt;
        for (int t = 0; t < nt; t++) {
            int c, mask;
            ss >> c >> mask;
            w.terms.push_back({md(c), mask});
        }
        return w;
    }
    if (w.kind == "phase") {
        int nt;
        ss >> nt;
        for (int t = 0; t < nt; t++) {
            int mask;
            ss >> mask;
            w.phase_mons.push_back(mask);
        }
        return w;
    }
    fprintf(stderr, "bad spec %s\n", line.c_str());
    exit(1);
}

static void emit_profile(const SupportInfo &info) {
    printf(" PROFILE");
    for (int w = 0; w < (int)info.by_wt_total.size(); w++) {
        if (!info.by_wt_total[w]) continue;
        printf(" %d:%d/%d", w, info.by_wt_support[w], info.by_wt_total[w]);
    }
    printf("\n");
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr, "usage: engine eval|batch|checkf|checkdual\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "eval") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        auto t0 = chrono::steady_clock::now();
        int rankE = eval_rank_only(n, K, pts, cols, index);
        auto t1 = chrono::steady_clock::now();
        int ogt = eval_origin_gt(n, K, pts, cols, index);
        auto t2 = chrono::steady_clock::now();
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d rank_s=%.3f ogt_s=%.3f\n",
               n, K, (int)cols.size(), (int)pts.size() + 1, rankE, ogt,
               chrono::duration<double>(t1 - t0).count(),
               chrono::duration<double>(t2 - t1).count());
        return 0;
    }
    if (cmd == "batch") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int dump_coeff = (argc >= 5) ? atoi(argv[4]) : 1;
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        auto t_eval0 = chrono::steady_clock::now();
        int rankE = eval_rank_only(n, K, pts, cols, index);
        int ogt = eval_origin_gt(n, K, pts, cols, index);
        auto t_eval1 = chrono::steady_clock::now();
        int M = (int)cols.size();
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d eval_s=%.3f\n",
               n, K, M, (int)pts.size() + 1, rankE, ogt,
               chrono::duration<double>(t_eval1 - t_eval0).count());
        int nj;
        if (!(cin >> nj)) return 1;
        string line;
        getline(cin, line);
        for (int t = 0; t < nj; t++) {
            if (!getline(cin, line)) return 1;
            if (line.empty()) { t--; continue; }
            WeightSpec spec = parse_spec(line, n);
            auto t0 = chrono::steady_clock::now();
            vector<int> mom;
            moments_weighted(n, 2 * K, pts, spec, mom);
            auto t_mom = chrono::steady_clock::now();
            vector<Row> G;
            build_gram(cols, mom, G);
            auto t_build = chrono::steady_clock::now();
            int rank = 0;
            auto c = solve_pivot(G, rank);
            int pivot = c.empty() ? 0 : 1;
            auto t1 = chrono::steady_clock::now();
            fprintf(stderr, "timing mom=%.3f build=%.3f solve=%.3f rank=%d pivot=%d\n",
                    chrono::duration<double>(t_mom - t0).count(),
                    chrono::duration<double>(t_build - t_mom).count(),
                    chrono::duration<double>(t1 - t_build).count(), rank, pivot);
            printf("GRAM spec=%s kind=%s alpha=%d rank=%d dimker=%d delta=%d pivot=%d\n",
                   line.c_str(), spec.kind.c_str(), spec.alpha, rank, M - rank, rankE - rank, pivot);
            if (pivot) {
                int total = 0;
                int ok = check_dual(n, K, pts, spec, c, cols, index, total) ? 1 : 0;
                printf("DUAL ok=%d sum=%d\n", ok, total);
                if (dump_coeff) {
                    printf("COEFF");
                    for (int v : c) printf(" %d", v);
                    printf("\n");
                }
                if (!ok) return 2;
            } else {
                auto f = solve_obstruction(G);
                if (f.empty() || f[0] == 0) {
                    printf("OBSTRUCTION_MISSING\n");
                    return 2;
                }
                // Scale to f(0) = 1.
                if (f[0] == 2) for (int &v : f) v = md(2 * v);
                if (f[0] != 1) {
                    printf("OBSTRUCTION_BAD_F0 %d\n", f[0]);
                    return 2;
                }
                if (!check_Gf_zero(n, K, pts, spec, f, cols, index)) {
                    printf("OBSTRUCTION_GF_NONZERO\n");
                    return 2;
                }
                auto info = analyze_f(n, K, pts, f, cols, index);
                printf("F support=%d zeros=%d npts=%d deg=%d nnz=%d symmetric=%d f0=%d\n",
                       info.support, info.zeros, info.npts, info.deg, info.nnz,
                       info.symmetric, info.f0);
                emit_profile(info);
                if (dump_coeff) {
                    printf("FCOEFF");
                    for (int v : f) printf(" %d", v);
                    printf("\n");
                }
            }
        }
        return 0;
    }
    if (cmd == "checkf") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        string line;
        getline(cin, line); // end of qbits line
        if (!getline(cin, line)) return 1;
        WeightSpec spec = parse_spec(line, n);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        vector<int> f(cols.size());
        for (int i = 0; i < (int)cols.size(); i++) {
            if (!(cin >> f[i])) return 1;
            f[i] = md(f[i]);
        }
        auto pts = punctured_zeros(q);
        int f0 = f[0];
        int ok = (f0 == 1) && check_Gf_zero(n, K, pts, spec, f, cols, index);
        printf("CHECKF ok=%d f0=%d\n", ok, f0);
        return ok ? 0 : 2;
    }
    if (cmd == "checkdual") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        string line;
        getline(cin, line);
        if (!getline(cin, line)) return 1;
        WeightSpec spec = parse_spec(line, n);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        vector<int> c(cols.size());
        for (int i = 0; i < (int)cols.size(); i++) {
            if (!(cin >> c[i])) return 1;
            c[i] = md(c[i]);
        }
        auto pts = punctured_zeros(q);
        int total = 0;
        int ok = check_dual(n, K, pts, spec, c, cols, index, total) ? 1 : 0;
        printf("CHECKDUAL ok=%d sum=%d\n", ok, total);
        return ok ? 0 : 2;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
