// Exact joint (q, b) degrees over F3 on the Boolean cube, N <= 16.
//
//   o      least deg of P with P(0)=1 and P=0 on Z(q)\{0}
//   o01    least such degree with P(x) in {0,1} everywhere
//   bdeg   least deg of b with b(0)=0 and b(x)!=0 on Z(q)\{0}
//   sqdeg  deg(1-b^2) for a recovered minimum-degree partner
//
// Build: g++ -O3 -std=c++17 -o joint_degree joint_degree.cpp
// Input:  N qbits
// Output: N o o01 bdeg sqdeg two_bdeg |Z| search_b search_01
//         SEP / SEP01 / PARTNER / SQUARE tables

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

static int N, L;
static string Q;
static vector<uint32_t> Mons;
static int Choose[17][17];
static uint64_t g_nodes, g_node_limit;
static bool g_timeout;
static chrono::steady_clock::time_point g_deadline;

static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int mod3(int x) {
    x %= 3;
    if (x < 0) x += 3;
    return x;
}

static void fill_choose() {
    for (int n = 0; n <= 16; n++) {
        Choose[n][0] = 1;
        for (int k = 1; k <= n; k++)
            Choose[n][k] = (Choose[n - 1][k] + Choose[n - 1][k - 1]) % 3;
    }
}

static void fill_mons() {
    Mons.clear();
    for (int d = 1; d <= N; d++) {
        vector<int> idx(d);
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            Mons.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
}

static int mon_count_upto(int d) {
    int c = 0;
    for (uint32_t m : Mons)
        if (wt((int)m) <= d) c++;
        else break;
    return c;
}

static vector<int> anf_f3(const vector<int> &val) {
    vector<int> c = val;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < L; x++)
            if (x & bit) c[x] = mod3(c[x] - c[x ^ bit]);
    }
    return c;
}

static int degree_f3(const vector<int> &val) {
    vector<int> c = anf_f3(val);
    int d = 0;
    for (int m = 0; m < L; m++)
        if (c[m]) d = max(d, wt(m));
    return d;
}

static vector<int> eval_anf(const vector<int> &c) {
    vector<int> v = c;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int x = 0; x < L; x++)
            if (x & bit) v[x] = mod3(v[x] + v[x ^ bit]);
    }
    return v;
}

struct Block { uint64_t one, two; };

static int read_cell(const vector<Block> &a, int i) {
    Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(vector<Block> &a, int i, int v) {
    uint64_t bit = 1ULL << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}
template <bool flip>
static void eliminate(Block *a, const Block *b, int len) {
    for (int j = 0; j < len; j++) {
        uint64_t p = a[j].one, m = a[j].two;
        uint64_t s = flip ? b[j].one : b[j].two;
        uint64_t t = flip ? b[j].two : b[j].one;
        uint64_t z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void transform(vector<int> &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); x++)
            if (x & b) v[x] = mod3(v[x] + sign * v[x ^ b]);
}

static vector<int> solve_sep(int k) {
    vector<int> index(L, -1), col;
    for (int j = k; j > 0; j--)
        for (int u = 1; u < L; u++)
            if (wt(u) == j && Q[u] == '1') {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<vector<Block>> pivot(last);
    vector<int> leading(last, 0);
    for (int w = k + 1; w <= N; w++) {
        int coeff[17] = {};
        for (int i = 0; i <= k; i++)
            coeff[i] = Choose[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < L; x++) {
            if (wt(x) != w || Q[x] == '1') continue;
            vector<Block> row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) write_cell(row, index[u], coeff[wt(u)]);
            write_cell(row, last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) b++;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == last) return {};
                int v = read_cell(row, i);
                if (!leading[i]) {
                    leading[i] = v;
                    pivot[i] = std::move(row);
                    break;
                }
                if (leading[i] == v)
                    eliminate<false>(row.data() + b, pivot[i].data() + b, len - b);
                else
                    eliminate<true>(row.data() + b, pivot[i].data() + b, len - b);
            }
        }
    }
    vector<int> values(L, 0);
    values[0] = 1;
    for (int i = last - 1; i >= 0; i--) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; j++)
            s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform(values, 2);
    for (int x = 0; x < L; x++)
        if (wt(x) > k) values[x] = 0;
    transform(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < L; x++)
        if (Q[x] == '0' && values[x] != 0) return {};
    if (degree_f3(values) > k) return {};
    return values;
}

static int origin_degree(vector<int> &sep_out) {
    for (int k = 0; k <= N; k++) {
        vector<int> p = solve_sep(k);
        if (!p.empty()) {
            sep_out = std::move(p);
            return k;
        }
    }
    sep_out.assign(L, 0);
    sep_out[0] = 1;
    return N;
}

static int rank_and_rref(vector<vector<int>> &A, vector<int> &pivcol) {
    int rows = (int)A.size();
    if (!rows) {
        pivcol.clear();
        return 0;
    }
    int cols = (int)A[0].size();
    pivcol.assign(cols, -1);
    int r = 0;
    for (int c = 0; c < cols && r < rows; c++) {
        int piv = -1;
        for (int i = r; i < rows; i++)
            if (A[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        swap(A[piv], A[r]);
        if (A[r][c] == 2)
            for (int j = c; j < cols; j++) A[r][j] = mod3(2 * A[r][j]);
        for (int i = 0; i < rows; i++) {
            if (i == r || !A[i][c]) continue;
            int f = A[i][c];
            for (int j = c; j < cols; j++) A[i][j] = mod3(A[i][j] - f * A[r][j]);
        }
        pivcol[c] = r++;
    }
    return r;
}

// Packed affine search on value vectors.
// kern is kmax rows of length m, row-major. Only the first kdim rows are live.
struct SearchState {
    int m = 0, kmax = 0, kdim = 0;
    vector<uint8_t> part;
    vector<uint8_t> kern;  // kmax * m
    vector<uint8_t> need_nz, forbid2;
};

static uint8_t *krow(SearchState &S, int r) { return S.kern.data() + (size_t)r * S.m; }
static const uint8_t *krow(const SearchState &S, int r) {
    return S.kern.data() + (size_t)r * S.m;
}

static bool coord_free(const SearchState &S, int i) {
    for (int r = 0; r < S.kdim; r++)
        if (krow(S, r)[i]) return true;
    return false;
}

static bool forced_violation(const SearchState &S) {
    for (int i = 0; i < S.m; i++) {
        if (coord_free(S, i)) continue;
        if (S.need_nz[i] && S.part[i] == 0) return true;
        if (S.forbid2[i] && S.part[i] == 2) return true;
    }
    return false;
}

static bool all_constraints_hold(const SearchState &S) {
    for (int i = 0; i < S.m; i++) {
        if (S.need_nz[i] && S.part[i] == 0) return false;
        if (S.forbid2[i] && S.part[i] == 2) return false;
    }
    return true;
}

static int pick_coord(const SearchState &S) {
    int best = -1, best_score = -100000;
    for (int i = 0; i < S.m; i++) {
        if (!coord_free(S, i)) continue;
        if (!S.need_nz[i] && !S.forbid2[i]) continue;
        int score = 0;
        if (S.need_nz[i] && S.part[i] == 0) score += 5;
        if (S.forbid2[i] && S.part[i] == 2) score += 5;
        // Prefer coordinates constrained by few kernel rows: cheaper to scan? skip
        if (score > best_score) {
            best_score = score;
            best = i;
            if (score >= 5) return best;
        }
    }
    return best;
}

struct Undo {
    int i, kdim;
    vector<uint8_t> part, killed;
    vector<uint8_t> rows;  // previous live kernel, kdim * m, only if needed
};

static bool restrict_inplace(SearchState &S, int i, int val, Undo &U) {
    int piv = -1;
    for (int r = 0; r < S.kdim; r++)
        if (krow(S, r)[i]) { piv = r; break; }
    U.i = i;
    U.kdim = S.kdim;
    U.part = S.part;
    if (piv < 0) return S.part[i] == val;
    if (piv != S.kdim - 1) {
        uint8_t *a = krow(S, piv), *b = krow(S, S.kdim - 1);
        for (int t = 0; t < S.m; t++) swap(a[t], b[t]);
    }
    uint8_t *pr = krow(S, S.kdim - 1);
    if (pr[i] == 2)
        for (int t = 0; t < S.m; t++) pr[t] = (uint8_t)mod3(2 * pr[t]);
    int delta = mod3(val - S.part[i]);
    if (delta)
        for (int t = 0; t < S.m; t++)
            S.part[t] = (uint8_t)mod3(S.part[t] + delta * pr[t]);
    U.killed.assign(pr, pr + S.m);
    S.kdim--;
    for (int r = 0; r < S.kdim; r++) {
        uint8_t *row = krow(S, r);
        int f = row[i];
        if (!f) continue;
        for (int t = 0; t < S.m; t++)
            row[t] = (uint8_t)mod3(row[t] - f * U.killed[t]);
    }
    return true;
}

static void undo_restrict(SearchState &S, const Undo &U) {
    S.part = U.part;
    S.kdim = U.kdim;
    // Kernel rows were modified; restore by re-eliminating is hard.
    // We stored only the killed row. Full restore needs the old kernel.
    // So restrict_inplace also saves rows below.
}

// Because elimination mutates every kernel row, save the live kernel in Undo.
static bool restrict_save(SearchState &S, int i, int val, Undo &U) {
    U.kdim = S.kdim;
    U.part = S.part;
    U.rows.assign(S.kern.begin(), S.kern.begin() + (size_t)S.kdim * S.m);
    return restrict_inplace(S, i, val, U);
}
static void undo_save(SearchState &S, const Undo &U) {
    S.part = U.part;
    S.kdim = U.kdim;
    copy(U.rows.begin(), U.rows.end(), S.kern.begin());
}

static bool packed_search(SearchState &S, vector<uint8_t> &witness) {
    if (g_timeout) return false;
    if (++g_nodes > g_node_limit || chrono::steady_clock::now() > g_deadline) {
        g_timeout = true;
        return false;
    }
    if (forced_violation(S)) return false;
    if (all_constraints_hold(S)) {
        witness = S.part;
        return true;
    }
    int i = pick_coord(S);
    if (i < 0) return false;
    int opts[2], nopt = 0;
    if (S.need_nz[i]) {
        opts[nopt++] = 1;
        opts[nopt++] = 2;
    } else {
        opts[nopt++] = 0;
        opts[nopt++] = 1;
    }
    if (S.part[i] == opts[1]) swap(opts[0], opts[1]);
    for (int a = 0; a < nopt; a++) {
        Undo U;
        if (!restrict_save(S, i, opts[a], U)) {
            undo_save(S, U);
            continue;
        }
        bool ok = packed_search(S, witness);
        undo_save(S, U);
        if (ok) return true;
        if (g_timeout) return false;
    }
    return false;
}

static vector<vector<int>> image_basis(const vector<int> &pts, int d, int &rank) {
    int D = mon_count_upto(d);
    int m = (int)pts.size();
    vector<vector<int>> cols(D, vector<int>(m));
    for (int j = 0; j < D; j++)
        for (int i = 0; i < m; i++)
            cols[j][i] = (((uint32_t)pts[i] & Mons[j]) == Mons[j]) ? 1 : 0;
    vector<vector<int>> basis;
    vector<int> piv(m, -1);
    rank = 0;
    for (int j = 0; j < D; j++) {
        vector<int> v = cols[j];
        for (int i = 0; i < m; i++) {
            if (piv[i] < 0 || !v[i]) continue;
            int f = v[i];
            for (int t = 0; t < m; t++) v[t] = mod3(v[t] - f * basis[piv[i]][t]);
        }
        int p = -1;
        for (int i = 0; i < m; i++)
            if (v[i]) { p = i; break; }
        if (p < 0) continue;
        if (v[p] == 2)
            for (int t = 0; t < m; t++) v[t] = mod3(2 * v[t]);
        for (int b = 0; b < (int)basis.size(); b++) {
            if (!basis[b][p]) continue;
            int f = basis[b][p];
            for (int t = 0; t < m; t++) basis[b][t] = mod3(basis[b][t] - f * v[t]);
        }
        piv[p] = (int)basis.size();
        basis.push_back(std::move(v));
        rank++;
    }
    return basis;
}

static bool recover_partner(const vector<int> &pts, const vector<uint8_t> &wit, int d,
                            vector<int> &b_table) {
    int D = mon_count_upto(d);
    vector<vector<int>> A(pts.size(), vector<int>(D + 1, 0));
    for (int i = 0; i < (int)pts.size(); i++) {
        int x = pts[i];
        for (int j = 0; j < D; j++)
            if (((uint32_t)x & Mons[j]) == Mons[j]) A[i][j] = 1;
        A[i][D] = wit[i];
    }
    vector<int> piv;
    rank_and_rref(A, piv);
    vector<int> coeff(L, 0);
    for (int j = 0; j < D; j++)
        if (piv[j] >= 0) coeff[Mons[j]] = A[piv[j]][D];
    b_table = eval_anf(coeff);
    if (b_table[0] != 0) return false;
    for (int x = 1; x < L; x++)
        if (Q[x] == '0' && b_table[x] == 0) return false;
    return true;
}

static bool find_partner(int d, vector<int> &b_table, const char *&status) {
    vector<int> pts;
    for (int x = 1; x < L; x++)
        if (Q[x] == '0') pts.push_back(x);
    int rank = 0;
    auto basis = image_basis(pts, d, rank);
    SearchState S;
    S.m = (int)pts.size();
    S.kmax = rank;
    S.kdim = rank;
    S.part.assign(S.m, 0);
    S.kern.assign((size_t)rank * S.m, 0);
    for (int r = 0; r < rank; r++)
        for (int i = 0; i < S.m; i++) S.kern[(size_t)r * S.m + i] = (uint8_t)basis[r][i];
    S.need_nz.assign(S.m, 1);
    S.forbid2.assign(S.m, 0);
    g_nodes = 0;
    g_timeout = false;
    vector<uint8_t> wit;
    bool ok = packed_search(S, wit);
    if (g_timeout) {
        status = "timeout";
        return false;
    }
    status = "exact";
    if (!ok) return false;
    return recover_partner(pts, wit, d, b_table);
}

static bool find_sep01(int k, vector<int> &sep, const char *&status) {
    vector<int> base = solve_sep(k);
    if (base.empty()) {
        status = "exact";
        return false;
    }
    // If the interpolant is already {0,1}-valued, done.
    if (find(base.begin(), base.end(), 2) == base.end()) {
        sep = base;
        status = "exact";
        return true;
    }
    vector<int> pts;
    for (int x = 0; x < L; x++)
        if (Q[x] == '0') pts.push_back(x);
    int Dnz = mon_count_upto(k);
    int D = Dnz + 1;
    vector<vector<int>> E(pts.size(), vector<int>(D, 0));
    for (int i = 0; i < (int)pts.size(); i++) {
        int x = pts[i];
        E[i][0] = 1;
        for (int j = 0; j < Dnz; j++)
            if (((uint32_t)x & Mons[j]) == Mons[j]) E[i][j + 1] = 1;
    }
    vector<int> piv;
    rank_and_rref(E, piv);
    vector<int> free_cols;
    for (int c = 0; c < D; c++)
        if (piv[c] < 0) free_cols.push_back(c);
    // Kernel value tables on the full cube.
    vector<vector<int>> kern_val;
    for (int f : free_cols) {
        vector<int> c(D, 0);
        c[f] = 1;
        for (int col = 0; col < D; col++)
            if (piv[col] >= 0) c[col] = mod3(-E[piv[col]][f]);
        vector<int> anf(L, 0);
        anf[0] = c[0];
        for (int j = 0; j < Dnz; j++) anf[Mons[j]] = c[j + 1];
        kern_val.push_back(eval_anf(anf));
    }
    SearchState S;
    S.m = L;
    S.kmax = (int)kern_val.size();
    S.kdim = S.kmax;
    S.part.resize(L);
    for (int x = 0; x < L; x++) S.part[x] = (uint8_t)base[x];
    S.kern.assign((size_t)S.kmax * L, 0);
    for (int r = 0; r < S.kmax; r++)
        for (int x = 0; x < L; x++)
            S.kern[(size_t)r * L + x] = (uint8_t)kern_val[r][x];
    S.need_nz.assign(L, 0);
    S.forbid2.assign(L, 1);
    g_nodes = 0;
    g_timeout = false;
    vector<uint8_t> wit;
    bool ok = packed_search(S, wit);
    if (g_timeout) {
        status = "timeout";
        return false;
    }
    status = "exact";
    if (!ok) return false;
    sep.resize(L);
    for (int x = 0; x < L; x++) sep[x] = wit[x];
    if (sep[0] != 1) return false;
    for (int x = 0; x < L; x++)
        if (sep[x] == 2) return false;
    for (int x = 1; x < L; x++)
        if (Q[x] == '0' && sep[x] != 0) return false;
    return degree_f3(sep) <= k;
}

static vector<int> square_sep(const vector<int> &b) {
    vector<int> P(L);
    for (int x = 0; x < L; x++) P[x] = mod3(1 - b[x] * b[x]);
    return P;
}

static string table_str(const vector<int> &v) {
    string s(v.size(), '0');
    for (size_t i = 0; i < v.size(); i++) s[i] = char('0' + v[i]);
    return s;
}

int main(int argc, char **argv) {
    fill_choose();
    g_node_limit = 30000000ULL;
    int budget_ms = 8000;
    if (argc >= 2) g_node_limit = strtoull(argv[1], nullptr, 10);
    if (argc >= 3) budget_ms = atoi(argv[2]);
    bool skip_partner = argc >= 4 && string(argv[3]) == "o01only";
    int n;
    string q;
    while (cin >> n >> q) {
        if (n < 1 || n > 16 || (int)q.size() != (1 << n) || q[0] != '0') {
            fprintf(stderr, "bad instance\n");
            return 1;
        }
        N = n;
        L = 1 << n;
        Q = q;
        fill_mons();
        int nZ = 0;
        for (int x = 0; x < L; x++) nZ += Q[x] == '0';

        vector<int> sep;
        int o = origin_degree(sep);

        int bdeg = -1;
        vector<int> partner;
        const char *search_b = "exact";
        if (skip_partner) search_b = "skipped";
        for (int d = 1; !skip_partner && d <= o; d++) {
            vector<int> b;
            const char *st = "exact";
            g_deadline = chrono::steady_clock::now() + chrono::milliseconds(budget_ms);
            bool found = find_partner(d, b, st);
            if (st[0] == 't') {
                search_b = "timeout";
                break;
            }
            if (found) {
                partner = std::move(b);
                bdeg = degree_f3(partner);
                break;
            }
        }
        if (bdeg < 0 && !skip_partner && search_b[0] != 't') {
            partner.assign(L, 0);
            for (int x = 0; x < L; x++) partner[x] = mod3(1 - sep[x]);
            bdeg = degree_f3(partner);
        }

        vector<int> sq;
        int sqdeg = -1;
        if (!partner.empty() && bdeg >= 0) {
            sq = square_sep(partner);
            sqdeg = degree_f3(sq);
        }

        int o01 = -1;
        vector<int> sep01;
        const char *search_01 = "exact";
        int upper01 = N;
        if (sqdeg >= 0) upper01 = min(N, max(o, sqdeg));
        if (find(sep.begin(), sep.end(), 2) == sep.end()) {
            o01 = o;
            sep01 = sep;
        } else {
            for (int k = o; k <= upper01; k++) {
                vector<int> p;
                const char *st = "exact";
                g_deadline = chrono::steady_clock::now() + chrono::milliseconds(budget_ms);
                bool found = find_sep01(k, p, st);
                if (st[0] == 't') {
                    search_01 = "timeout";
                    break;
                }
                if (found) {
                    sep01 = std::move(p);
                    o01 = degree_f3(sep01);
                    break;
                }
            }
            if (o01 < 0 && search_01[0] != 't' && !sq.empty()) {
                sep01 = sq;
                o01 = sqdeg;
            }
        }

        int two_b = bdeg >= 0 ? 2 * bdeg : -1;
        printf("%d %d %d %d %d %d %d %s %s\n", N, o, o01, bdeg, sqdeg, two_b, nZ,
               search_b, search_01);
        printf("SEP %s\n", table_str(sep).c_str());
        printf("SEP01 %s\n", (o01 >= 0 && !sep01.empty()) ? table_str(sep01).c_str() : "-");
        printf("PARTNER %s\n",
               (bdeg >= 0 && !partner.empty()) ? table_str(partner).c_str() : "-");
        printf("SQUARE %s\n", !sq.empty() ? table_str(sq).c_str() : "-");
        fflush(stdout);
    }
    return 0;
}
