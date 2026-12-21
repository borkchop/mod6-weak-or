// Wave 7A: character-weighted punctured Gram success over F3.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave7a_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u64 = uint64_t;

static int wt(unsigned x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Block {
    u64 one, two;
};
using Row = vector<Block>;

static int row_len(int m) { return (m + 63) >> 6; }

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    u64 bit = u64(1) << (i & 63);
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
        u64 p = a[j].one, m = a[j].two;
        u64 s = flip ? b[j].one : b[j].two;
        u64 t = flip ? b[j].two : b[j].one;
        u64 z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void eliminate_row(Block *a, const Block *b, int len, int f) {
    if (f == 1) eliminate<false>(a, b, len);
    else if (f == 2) eliminate<true>(a, b, len);
}
static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        u64 t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

template <class F>
static void foreach_sub(int x, int n, int D, F fn) {
    int bits[32];
    int nb = 0;
    for (int i = 0; i < n; i++)
        if ((x >> i) & 1) bits[nb++] = i;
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

static vector<int> monomials(int n, int K) {
    vector<int> cols;
    cols.push_back(0);
    for (int d = 1; d <= K; d++) {
        vector<int> idx(d);
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            int m = 0;
            for (int i = 0; i < d; i++) m |= 1 << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == n - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return cols;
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
    for (int x = 1; x < (int)q.size(); x++)
        if (q[x] == '0') pts.push_back(x);
    return pts;
}

struct EvalInfo {
    int rank = 0;
    int o_gt = 0;
};

static EvalInfo eval_rank(int n, int K, const vector<int> &pts, const vector<int> &cols) {
    int M = (int)cols.size();
    int len = row_len(M);
    vector<int> col_of_mask(1 << n, -1);
    for (int i = 1; i < M; i++) col_of_mask[cols[i]] = i - 1;
    int const_col = M - 1;
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    vector<int> order = pts;
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt((unsigned)a), wb = wt((unsigned)b);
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
    EvalInfo info;
    info.rank = (int)pivots.size();
    for (int c : lead)
        if (c == const_col) info.o_gt = 1;
    return info;
}

static void zeta_superset(vector<int> &a, int n) {
    int L = 1 << n;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int mask = 0; mask < L; mask++) {
            if ((mask & bit) == 0) a[mask] += a[mask | bit];
        }
    }
}

static void fill_signed(const string &q, int alpha, vector<int> &f) {
    int L = (int)q.size();
    f.assign(L, 0);
    f[0] = 0;
    for (int x = 1; x < L; x++) {
        if (q[x] != '0') continue;
        f[x] = (__builtin_parity((unsigned)(x & alpha))) ? -1 : 1;
    }
}

static void build_gram(const vector<int> &cols, const vector<int> &zeta, vector<Row> &G) {
    int M = (int)cols.size();
    int len = row_len(M);
    G.assign(M, Row(len));
    for (int i = 0; i < M; i++) {
        clear_row(G[i]);
        int Si = cols[i];
        for (int j = 0; j < M; j++) {
            int v = md(zeta[Si | cols[j]]);
            if (v) write_cell(G[i], j, v);
        }
    }
}

struct GramInfo {
    int rank = 0;
    int pivot = 0;
    int full = 0;
};

static GramInfo gram_rank_and_pivot(const vector<Row> &G) {
    int M = (int)G.size();
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        reduce_into(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    GramInfo info;
    info.rank = (int)pivots.size();
    info.full = (info.rank == M) ? 1 : 0;
    if (info.full) {
        info.pivot = 1;
        return info;
    }
    // e_empty in col(G) iff e_empty is in the row space of the symmetric matrix G.
    // Reduce the unit vector against the RREF basis.
    int len = row_len(M);
    Row e(len);
    clear_row(e);
    write_cell(e, 0, 1);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = lead[i];
        int v = read_cell(e, c);
        if (!v) continue;
        if (v == 1) eliminate_row(e.data(), pivots[i].data(), len, 1);
        else eliminate_row(e.data(), pivots[i].data(), len, 2);
    }
    bool zero = true;
    for (int j = 0; j < M; j++)
        if (read_cell(e, j)) {
            zero = false;
            break;
        }
    info.pivot = zero ? 1 : 0;
    return info;
}

static vector<int> solve_pivot(const vector<Row> &G) {
    int M = (int)G.size();
    int M2 = M + 1;
    int len2 = row_len(M2);
    vector<Row> P;
    vector<int> L;
    P.reserve(M);
    L.reserve(M);
    for (int r = 0; r < M; r++) {
        Row row(len2);
        clear_row(row);
        for (int j = 0; j < M; j++) {
            int v = read_cell(G[r], j);
            if (v) write_cell(row, j, v);
        }
        if (r == 0) write_cell(row, M, 1);
        reduce_into(row, P, L, M2);
    }
    for (int i = 0; i < (int)P.size(); i++) {
        bool zero = true;
        for (int j = 0; j < M; j++)
            if (read_cell(P[i], j)) {
                zero = false;
                break;
            }
        if (zero && read_cell(P[i], M)) return {};
    }
    vector<int> c(M, 0);
    for (int i = 0; i < (int)P.size(); i++) {
        int col = L[i];
        if (col < M) c[col] = read_cell(P[i], M);
    }
    return c;
}

struct Workspace {
    vector<int> f;
    vector<int> zeta;
    vector<Row> G;
};

static GramInfo test_alpha(const string &q, int n, int alpha, const vector<int> &cols, Workspace &ws,
                           bool want_solve, vector<int> *coeff) {
    fill_signed(q, alpha, ws.f);
    ws.zeta = ws.f;
    zeta_superset(ws.zeta, n);
    build_gram(cols, ws.zeta, ws.G);
    GramInfo info = gram_rank_and_pivot(ws.G);
    if (want_solve && info.pivot && coeff) *coeff = solve_pivot(ws.G);
    return info;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr, "usage: engine eval|probe|solve|sweep|checkdual ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "eval") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        auto pts = punctured_zeros(q);
        auto cols = monomials(n, K);
        auto info = eval_rank(n, K, pts, cols);
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d\n", n, K, (int)cols.size(),
               (int)pts.size() + 1, info.rank, info.o_gt);
        return 0;
    }
    if (cmd == "probe" || cmd == "solve") {
        int n = atoi(argv[2]), K = atoi(argv[3]), alpha = atoi(argv[4]);
        string q = read_q(n);
        auto cols = monomials(n, K);
        Workspace ws;
        vector<int> coeff;
        auto info = test_alpha(q, n, alpha, cols, ws, cmd == "solve", &coeff);
        printf("GRAM n=%d K=%d M=%d alpha=%d rank=%d full=%d pivot=%d\n", n, K, (int)cols.size(),
               alpha, info.rank, info.full, info.pivot);
        if (cmd == "solve") {
            if (!info.pivot || coeff.empty()) {
                printf("SOLVE_FAIL\n");
                return 2;
            }
            printf("COEFF");
            for (int v : coeff) printf(" %d", v);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "sweep") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        int na = 0;
        if (!(cin >> na)) return 1;
        vector<int> alphas(na);
        for (int i = 0; i < na; i++) {
            if (!(cin >> alphas[i])) return 1;
        }
        auto cols = monomials(n, K);
        int M = (int)cols.size();
        vector<int> ranks(na), fulls(na), pivots(na);
#ifdef _OPENMP
#pragma omp parallel
        {
            Workspace ws;
#pragma omp for schedule(dynamic, 1)
            for (int i = 0; i < na; i++) {
                auto info = test_alpha(q, n, alphas[i], cols, ws, false, nullptr);
                ranks[i] = info.rank;
                fulls[i] = info.full;
                pivots[i] = info.pivot;
            }
        }
#else
        Workspace ws;
        for (int i = 0; i < na; i++) {
            auto info = test_alpha(q, n, alphas[i], cols, ws, false, nullptr);
            ranks[i] = info.rank;
            fulls[i] = info.full;
            pivots[i] = info.pivot;
        }
#endif
        int n_piv = 0, n_full = 0;
        for (int i = 0; i < na; i++) {
            n_piv += pivots[i];
            n_full += fulls[i];
            printf("ROW alpha=%d wt=%d rank=%d full=%d pivot=%d\n", alphas[i], wt((unsigned)alphas[i]),
                   ranks[i], fulls[i], pivots[i]);
        }
        printf("SWEEP n=%d K=%d M=%d samples=%d pivots=%d full=%d\n", n, K, M, na, n_piv, n_full);
        return 0;
    }
    if (cmd == "checkdual") {
        int n = atoi(argv[2]), K = atoi(argv[3]), alpha = atoi(argv[4]);
        string q = read_q(n);
        auto cols = monomials(n, K);
        vector<int> c(cols.size()), index(1 << n, -1), mom(cols.size(), 0);
        for (int i = 0; i < (int)cols.size(); i++) {
            if (!(cin >> c[i])) return 1;
            c[i] = md(c[i]);
            index[cols[i]] = i;
        }
        int total = 0;
        for (int x = 1; x < (int)q.size(); x++) {
            if (q[x] != '0') continue;
            int Q = 0;
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) Q = md(Q + c[id]);
            });
            int w = (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
            int mu = md(w * Q);
            total = md(total + mu);
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) mom[id] = md(mom[id] + mu);
            });
        }
        int ok = total != 0;
        for (int i = 1; i < (int)mom.size(); i++)
            if (mom[i]) ok = 0;
        printf("CHECKDUAL ok=%d sum=%d\n", ok, total);
        return ok ? 0 : 2;
    }
    if (cmd == "entry") {
        int n = atoi(argv[2]), S = atoi(argv[3]), T = atoi(argv[4]), alpha = atoi(argv[5]);
        string q = read_q(n);
        int U = S | T;
        int acc = 0;
        for (int x = 1; x < (int)q.size(); x++) {
            if (q[x] != '0') continue;
            if ((x & U) != U) continue;
            acc += (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
        }
        printf("ENTRY %d\n", md(acc));
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
