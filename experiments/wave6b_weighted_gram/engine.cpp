// Wave 6B: weighted, character, and shifted Gram ranks over F3.
// Build: g++ -O3 -std=c++17 -fopenmp -o /tmp/wave6b_engine engine.cpp
#include <algorithm>
#include <cstdint>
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

static int row_len(int m) { return (m + 63) >> 6; }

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

// Reduce `row` against an echelon basis. Returns pivot column or -1 if zero.
static int reduce_into(Row &row, vector<Row> &pivots, vector<int> &lead, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = lead[i];
        int v = read_cell(row, c);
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
    // Make previous rows zero in this column.
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(pivots[i], piv);
        if (!v) continue;
        if (v == 1) eliminate_row(pivots[i].data(), row.data(), len, 1);
        else eliminate_row(pivots[i].data(), row.data(), len, 2);
    }
    pivots.push_back(row);
    lead.push_back(piv);
    return piv;
}

struct RankInfo {
    int rank = 0;
    int origin_pivot = 0; // 1 if constant column independent / e0 in col(G)
};

// Evaluation rank on the given points, constant column last.
// Column order for evaluation: nonconstant monomials first, constant last.
// Then o > K iff the constant column is a pivot column.
static RankInfo eval_rank(int n, int K, const vector<int> &pts, const vector<int> &cols,
                          const vector<int> &index) {
    int M = (int)cols.size();
    int len = row_len(M);
    vector<int> col_of_mask(1 << n, -1);
    for (int i = 1; i < M; i++) col_of_mask[cols[i]] = i - 1; // nonconstants -> 0..M-2
    int const_col = M - 1;
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    vector<int> order = pts;
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt(a), wb = wt(b);
        return wa != wb ? wa > wb : a < b;
    });
    for (int x : order) {
        if ((int)pivots.size() == M) break;
        Row row(len);
        clear_row(row);
        write_cell(row, const_col, 1);
        foreach_sub(x, n, K, [&](int mask) {
            if (mask && col_of_mask[mask] >= 0) write_cell(row, col_of_mask[mask], 1);
        });
        reduce_into(row, pivots, lead, M);
    }
    RankInfo info;
    info.rank = (int)pivots.size();
    info.origin_pivot = 0;
    for (int c : lead) if (c == const_col) info.origin_pivot = 1;
    (void)index;
    return info;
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

static int weight_of(const string &kind, int alpha, int x) {
    if (kind == "unw") return 1;
    if (kind == "parity") return (wt(x) & 1) ? 2 : 1;
    if (kind == "char") return (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
    if (kind == "combo_par") {
        // 1 + chi_parity : even -> 2, odd -> 0
        return (wt(x) & 1) ? 0 : 2;
    }
    if (kind == "combo_e0") {
        int c = (x & 1) ? 2 : 1;
        return md(1 + c);
    }
    return 1;
}

static void moments_weighted(int n, int D, const vector<int> &pts, const string &kind, int alpha,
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
            int w = weight_of(kind, alpha, x);
            if (!w) continue;
            foreach_sub(x, n, D, [&](int mask) { acc[mask] += w; });
        }
    }
    for (int t = 0; t < nt; t++)
        for (int i = 0; i < L; i++) mom[i] += local[t][i];
    for (int i = 0; i < L; i++) mom[i] = md(mom[i]);
#else
    for (int x : pts) {
        int w = weight_of(kind, alpha, x);
        if (!w) continue;
        foreach_sub(x, n, D, [&](int mask) { mom[mask] += w; });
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

static RankInfo gram_rank_and_pivot(const vector<Row> &G, int const_col) {
    int M = (int)G.size();
    // Rank from the unaugmented matrix, then consistency of G c = e_const.
    vector<Row> pivots;
    vector<int> lead;
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        reduce_into(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    RankInfo info;
    info.rank = (int)pivots.size();
    if (info.rank == M) {
        info.origin_pivot = 1;
        return info;
    }
    int M2 = M + 1;
    int len2 = row_len(M2);
    vector<Row> P;
    vector<int> L;
    for (int r = 0; r < M; r++) {
        Row row(len2);
        clear_row(row);
        for (int j = 0; j < M; j++) {
            int v = read_cell(G[r], j);
            if (v) write_cell(row, j, v);
        }
        if (r == const_col) write_cell(row, M, 1);
        reduce_into(row, P, L, M2);
    }
    bool consistent = true;
    for (int i = 0; i < (int)P.size(); i++) {
        bool zero = true;
        for (int j = 0; j < M; j++) if (read_cell(P[i], j)) { zero = false; break; }
        if (zero && read_cell(P[i], M)) consistent = false;
    }
    info.origin_pivot = consistent ? 1 : 0;
    return info;
}

// Solve G c = e_const. Returns empty if inconsistent. G is consumed logically, not modified by caller contract.
static vector<int> solve_pivot(const vector<Row> &G, int const_col) {
    int M = (int)G.size();
    int M2 = M + 1;
    int len2 = row_len(M2);
    vector<Row> P;
    vector<int> L;
    for (int r = 0; r < M; r++) {
        Row row(len2);
        clear_row(row);
        for (int j = 0; j < M; j++) {
            int v = read_cell(G[r], j);
            if (v) write_cell(row, j, v);
        }
        if (r == const_col) write_cell(row, M, 1);
        reduce_into(row, P, L, M2);
    }
    for (int i = 0; i < (int)P.size(); i++) {
        bool zero = true;
        for (int j = 0; j < M; j++) if (read_cell(P[i], j)) { zero = false; break; }
        if (zero && read_cell(P[i], M)) return {};
    }
    vector<int> c(M, 0);
    // back substitution using reduced rows: each lead column
    // reduce_into produces RREF, so c[lead] = rhs
    for (int i = 0; i < (int)P.size(); i++) {
        int col = L[i];
        if (col < M) c[col] = read_cell(P[i], M);
    }
    return c;
}

static RankInfo shifted_rank(int n, int K, const vector<int> &pts, int a, const vector<int> &cols,
                             const vector<int> &index) {
    int M = (int)cols.size();
    // Dense accumulation is M^2; M up to ~3500 => 12e6 entries, fine.
    vector<int> G((size_t)M * M, 0);
    vector<int> left_masks, right_masks;
    left_masks.reserve(512);
    right_masks.reserve(512);
    for (int x : pts) {
        int y = x ^ a;
        left_masks.clear();
        right_masks.clear();
        foreach_sub(x, n, K, [&](int mask) {
            if (index[mask] >= 0) left_masks.push_back(index[mask]);
        });
        foreach_sub(y, n, K, [&](int mask) {
            if (index[mask] >= 0) right_masks.push_back(index[mask]);
        });
        for (int i : left_masks)
            for (int j : right_masks)
                G[(size_t)i * M + j] = md(G[(size_t)i * M + j] + 1);
    }
    int len = row_len(M);
    vector<Row> rows(M, Row(len));
    for (int i = 0; i < M; i++) {
        clear_row(rows[i]);
        for (int j = 0; j < M; j++) {
            int v = G[(size_t)i * M + j];
            if (v) write_cell(rows[i], j, v);
        }
    }
    vector<Row> pivots;
    vector<int> lead;
    for (int r = 0; r < M; r++) {
        Row row = rows[r];
        reduce_into(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    RankInfo info;
    info.rank = (int)pivots.size();
    info.origin_pivot = (info.rank == M) ? 1 : 0; // full shifted rank => rank(E)=M => o>K
    return info;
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

static vector<int> slice_union_pts(const string &q, int n) {
    vector<char> U(1 << n, 0);
    U[0] = 1;
    for (int i = 0; i < min(3, n); i++) {
        int a = 1 << i;
        int qa = q[a] - '0';
        for (int x = 0; x < (1 << n); x++) {
            if (q[x] != '0') continue;
            int d = (q[x ^ a] - '0') ^ (q[x] - '0') ^ qa;
            if (d == 0) U[x] = 1;
        }
    }
    vector<int> pts;
    for (int x = 1; x < (1 << n); x++) if (U[x]) pts.push_back(x);
    return pts;
}

static void emit_weight(const char *tag, const RankInfo &g, int rankE) {
    int delta = rankE - g.rank;
    printf(" %s_rank=%d %s_delta=%d %s_pivot=%d", tag, g.rank, tag, delta, tag, g.origin_pivot);
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr, "usage: engine eval|gram|shift|slice|dual|moments ...\n");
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
        auto info = eval_rank(n, K, pts, cols, index);
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d\n",
               n, K, (int)cols.size(), (int)pts.size() + 1, info.rank, info.origin_pivot);
        return 0;
    }
    if (cmd == "gram") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string kind = argv[4];
        int alpha = (argc >= 6) ? atoi(argv[5]) : 0;
        int do_solve = (argc >= 7) ? atoi(argv[6]) : 0;
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        vector<int> mom;
        moments_weighted(n, 2 * K, pts, kind, alpha, mom);
        vector<Row> G;
        build_gram(cols, mom, G);
        auto info = gram_rank_and_pivot(G, 0);
        printf("GRAM n=%d K=%d M=%d kind=%s alpha=%d rank=%d pivot=%d\n",
               n, K, (int)cols.size(), kind.c_str(), alpha, info.rank, info.origin_pivot);
        if (do_solve && info.origin_pivot) {
            auto c = solve_pivot(G, 0);
            if (c.empty()) {
                printf("SOLVE_FAIL\n");
            } else {
                printf("COEFF");
                for (int v : c) printf(" %d", v);
                printf("\n");
            }
        }
        return 0;
    }
    if (cmd == "shift") {
        int n = atoi(argv[2]), K = atoi(argv[3]), a = atoi(argv[4]);
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        auto info = shifted_rank(n, K, pts, a, cols, index);
        printf("SHIFT n=%d K=%d M=%d a=%d rank=%d full=%d\n",
               n, K, (int)cols.size(), a, info.rank, info.origin_pivot);
        return 0;
    }
    if (cmd == "slice") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string kind = (argc >= 5) ? argv[4] : "unw";
        string q = read_q(n);
        auto pts = slice_union_pts(q, n);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        auto ev = eval_rank(n, K, pts, cols, index);
        vector<int> mom;
        moments_weighted(n, 2 * K, pts, kind, 0, mom);
        vector<Row> G;
        build_gram(cols, mom, G);
        auto gr = gram_rank_and_pivot(G, 0);
        printf("SLICE n=%d K=%d M=%d U=%d rankE=%d oU_gt=%d rankG=%d pivot=%d\n",
               n, K, (int)cols.size(), (int)pts.size() + 1, ev.rank, ev.origin_pivot, gr.rank, gr.origin_pivot);
        return 0;
    }
    if (cmd == "entry") {
        // Recompute one Gram entry (S,T) for independent checks.
        int n = atoi(argv[2]), K = atoi(argv[3]), S = atoi(argv[4]), T = atoi(argv[5]);
        string kind = argv[6];
        int alpha = atoi(argv[7]);
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        int U = S | T;
        int acc = 0;
        for (int x : pts) {
            if ((x & U) != U) continue;
            acc = md(acc + weight_of(kind, alpha, x));
        }
        printf("ENTRY %d\n", acc);
        (void)K;
        return 0;
    }
    if (cmd == "checkdual") {
        // stdin: qbits, then nsupp, then pairs x w, then K, kind, alpha, and nothing else.
        // Actually: argv n K kind alpha; stdin qbits; then line with coefficients? 
        // Simpler path used by verifier in Python. Keep a C++ moment check:
        // argv: n K kind alpha
        // stdin: qbits
        // then M coefficients
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string kind = argv[4];
        int alpha = atoi(argv[5]);
        string q = read_q(n);
        auto cols = monomials(n, K);
        vector<int> c(cols.size());
        for (int i = 0; i < (int)cols.size(); i++) {
            if (!(cin >> c[i])) {
                fprintf(stderr, "missing coeff\n");
                return 1;
            }
            c[i] = md(c[i]);
        }
        auto pts = punctured_zeros(q);
        vector<int> index;
        fill_index(n, cols, index);
        vector<int> mom(cols.size(), 0);
        int origin_mass = 0;
        for (int x : pts) {
            int Q = 0;
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) Q = md(Q + c[id]);
            });
            int mu = md(weight_of(kind, alpha, x) * Q);
            origin_mass = md(origin_mass + mu);
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) mom[id] = md(mom[id] + mu);
            });
        }
        int ok = (c[0] == 1) && (mom[0] == 1);
        for (int i = 1; i < (int)cols.size(); i++) if (mom[i]) ok = 0;
        // dual on Z: mu(0) = -sum mu = 2 if sum=1
        // Q(0) need not be 1. The certificate is a nonzero constant moment and
        // vanishing nonconstant moments of mu = w * Q on the punctured zeros.
        ok = (origin_mass != 0);
        for (int i = 1; i < (int)cols.size(); i++) if (mom[i]) ok = 0;
        printf("CHECKDUAL ok=%d sum=%d c0=%d\n", ok, origin_mass, c[0]);
        return ok ? 0 : 2;
    }
    if (cmd == "batch") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        vector<int> index;
        fill_index(n, cols, index);
        auto ev = eval_rank(n, K, pts, cols, index);
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d\n",
               n, K, (int)cols.size(), (int)pts.size() + 1, ev.rank, ev.origin_pivot);
        int nj;
        if (!(cin >> nj)) return 1;
        string line;
        getline(cin, line);
        for (int t = 0; t < nj; t++) {
            if (!getline(cin, line)) return 1;
            if (line.empty()) { t--; continue; }
            string kind;
            int alpha = 0;
            {
                stringstream ss(line);
                ss >> kind >> alpha;
            }
            if (kind == "shift") {
                auto info = shifted_rank(n, K, pts, alpha, cols, index);
                printf("SHIFT n=%d K=%d a=%d rank=%d full=%d\n", n, K, alpha, info.rank, info.origin_pivot);
            } else if (kind == "slice") {
                auto spts = slice_union_pts(q, n);
                auto sev = eval_rank(n, K, spts, cols, index);
                vector<int> mom;
                moments_weighted(n, 2 * K, spts, "unw", 0, mom);
                vector<Row> G;
                build_gram(cols, mom, G);
                auto gr = gram_rank_and_pivot(G, 0);
                printf("SLICE n=%d K=%d U=%d rankE=%d oU_gt=%d rankG=%d pivot=%d\n",
                       n, K, (int)spts.size() + 1, sev.rank, sev.origin_pivot, gr.rank, gr.origin_pivot);
            } else {
                vector<int> mom;
                moments_weighted(n, 2 * K, pts, kind, alpha, mom);
                vector<Row> G;
                build_gram(cols, mom, G);
                auto info = gram_rank_and_pivot(G, 0);
                printf("GRAM n=%d K=%d kind=%s alpha=%d rank=%d pivot=%d\n",
                       n, K, kind.c_str(), alpha, info.rank, info.origin_pivot);
                if (info.origin_pivot) {
                    auto c = solve_pivot(G, 0);
                    if (!c.empty()) {
                        printf("COEFF %s %d", kind.c_str(), alpha);
                        for (int v : c) printf(" %d", v);
                        printf("\n");
                    }
                }
            }
        }
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
