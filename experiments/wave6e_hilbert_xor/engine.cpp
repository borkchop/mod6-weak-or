// Exact F3 origin degree, Hilbert function on Z'(q), Groebner footprint,
// evaluation rank, and punctured Walsh Gram rank.
//
// Build: g++ -O3 -std=c++17 -fopenmp -o /tmp/wave6e_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using Word = uint64_t;
using Vec = vector<int>;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int choose3[25][25];
static long long binom[25][25];

static void init_tables() {
    for (int n = 0; n <= 24; ++n) {
        choose3[n][0] = 1;
        binom[n][0] = 1;
        for (int i = 1; i <= n; ++i) {
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
            binom[n][i] = binom[n - 1][i] + binom[n - 1][i - 1];
        }
        for (int i = n + 1; i <= 24; ++i) {
            choose3[n][i] = 0;
            binom[n][i] = 0;
        }
    }
}

static long long binom_sum(int n, int k) {
    long long s = 0;
    for (int i = 0; i <= k && i <= n; ++i) s += binom[n][i];
    return s;
}

struct Block {
    Word one, two;
};
using Row = vector<Block>;

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static int read_cell_b(const Block *a, int i) {
    Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}
static void write_cell_b(Block *a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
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

// Plane-separated F3 row: ones[0..len), twos[0..len). len padded to multiple of 8.
static void elim_planes(Word *a1, Word *a2, const Word *b1, const Word *b2, int len, int f) {
    const Word *s1 = (f == 1) ? b1 : b2;
    const Word *s2 = (f == 1) ? b2 : b1;
    int j = 0;
    for (; j + 8 <= len; j += 8) {
        __m512i p = _mm512_loadu_si512(a1 + j);
        __m512i m = _mm512_loadu_si512(a2 + j);
        __m512i s = _mm512_loadu_si512(s1 + j);
        __m512i t = _mm512_loadu_si512(s2 + j);
        __m512i z = _mm512_andnot_si512(_mm512_or_si512(p, m), _mm512_set1_epi64(-1));
        __m512i w = _mm512_andnot_si512(_mm512_or_si512(s, t), _mm512_set1_epi64(-1));
        __m512i one = _mm512_or_si512(_mm512_or_si512(_mm512_and_si512(p, w), _mm512_and_si512(m, t)),
                                      _mm512_and_si512(z, s));
        __m512i two = _mm512_or_si512(_mm512_or_si512(_mm512_and_si512(m, w), _mm512_and_si512(p, s)),
                                      _mm512_and_si512(z, t));
        _mm512_storeu_si512(a1 + j, one);
        _mm512_storeu_si512(a2 + j, two);
    }
    for (; j < len; ++j) {
        Word p = a1[j], m = a2[j], s = s1[j], t = s2[j];
        Word z = ~(p | m), w = ~(s | t);
        a1[j] = (p & w) | (m & t) | (z & s);
        a2[j] = (m & w) | (p & s) | (z & t);
    }
}
static void scale2_planes(Word *a1, Word *a2, int len) {
    for (int j = 0; j < len; ++j) {
        Word t = a1[j];
        a1[j] = a2[j];
        a2[j] = t;
    }
}
static int plane_cell(const Word *a1, const Word *a2, int i) {
    return (int)((a1[i >> 6] >> (i & 63)) & 1) + 2 * (int)((a2[i >> 6] >> (i & 63)) & 1);
}
static void plane_set(Word *a1, Word *a2, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a1[i >> 6] &= ~bit;
    a2[i >> 6] &= ~bit;
    if (v == 1) a1[i >> 6] |= bit;
    if (v == 2) a2[i >> 6] |= bit;
}
static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        Word t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

static void transform(Vec &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) v[x] = (v[x] + sign * v[x ^ b]) % 3;
}

static Vec solve_sep(int n, const string &q, int k, char allowed) {
    const int M = 1 << n;
    Vec index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && q[u] == allowed) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    Vec leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[25] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt(x) != w || q[x] == allowed) continue;
            Row row(len);
            // Only submasks of weight <= k can be free columns.
            {
                int bits[24], nb = 0;
                for (int i = 0; i < n; ++i)
                    if (x & (1 << i)) bits[nb++] = i;
                int lim = min(k, nb);
                int idx[24];
                for (int d = 1; d <= lim; ++d) {
                    for (int i = 0; i < d; ++i) idx[i] = i;
                    for (;;) {
                        int u = 0;
                        for (int i = 0; i < d; ++i) u |= 1 << bits[idx[i]];
                        if (index[u] >= 0) write_cell(row, index[u], coeff[wt(u)]);
                        int t = d - 1;
                        while (t >= 0 && idx[t] == nb - d + t) --t;
                        if (t < 0) break;
                        idx[t]++;
                        for (int i = t + 1; i < d; ++i) idx[i] = idx[i - 1] + 1;
                    }
                }
            }
            write_cell(row, last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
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
    Vec values(M);
    values[0] = 1;
    if (allowed == '1')
        for (int i = last - 1; i >= 0 && wt(col[i]) == 1; --i) {
            if (!leading[i]) {
                values[col[i]] = 1;
                break;
            }
        }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j)
            s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt(x) > k) values[x] = 0;
    transform(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (q[x] != allowed && values[x]) return {};
    return values;
}

static int exact_origin(int n, const string &q, Vec *sep_out) {
    // Upward scan: origin degree is small on the instances in this wave,
    // and solve_sep is cheap only while k stays near that degree.
    for (int k = 0; k <= n; ++k) {
        Vec p = solve_sep(n, q, k, '1');
        if (!p.empty()) {
            if (sep_out) *sep_out = std::move(p);
            return k;
        }
    }
    if (sep_out) {
        sep_out->assign(1 << n, 0);
        (*sep_out)[0] = 1;
    }
    return n;
}

static int anf_degree_f3(const Vec &values) {
    Vec a = values;
    int n = 0;
    while ((1 << n) < (int)a.size()) ++n;
    for (int b = 1; b < (int)a.size(); b *= 2)
        for (int x = 0; x < (int)a.size(); ++x)
            if (x & b) a[x] = (a[x] - a[x ^ b] + 3) % 3;
    int deg = 0;
    for (int m = 0; m < (int)a.size(); ++m)
        if (a[m] % 3) deg = max(deg, wt(m));
    return deg;
}

static vector<uint32_t> monomials_upto(int N, int K) {
    vector<uint32_t> mons;
    mons.push_back(0);
    int idx[24];
    for (int d = 1; d <= K; ++d) {
        for (int i = 0; i < d; ++i) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; ++i) m |= 1u << idx[i];
            mons.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) --t;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; ++i) idx[i] = idx[i - 1] + 1;
        }
    }
    return mons;
}

static string read_q(int n) {
    string q;
    if (!(cin >> q)) {
        fprintf(stderr, "missing q\n");
        exit(1);
    }
    if ((int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad q n=%d size=%zu\n", n, q.size());
        exit(1);
    }
    return q;
}

static vector<uint32_t> punctured_zeros(const string &q) {
    vector<uint32_t> Z;
    Z.reserve(q.size());
    for (int x = 1; x < (int)q.size(); ++x)
        if (q[x] == '0') Z.push_back((uint32_t)x);
    return Z;
}

// Graded colex already used by the combination generator: combinations are
// emitted in lexicographic order of index tuples, which is colex on masks
// if bits increase. Hilbert depends only on degree layers, not the order
// inside a layer. Footprint uses this graded order: lower degree first,
// and within a degree the combination-generation order.

struct HilbResult {
    int K = 0;
    int M = 0;
    int rank = 0;
    int k_dep = -1;
    int nZ = 0;
    vector<int> h;
    vector<int> C;
    vector<int> rank_le;
    vector<uint32_t> lead;
    vector<int> dep;  // kernel vector, length M, first dependence
    int dep_const = 0;
    int ker_origin_free = 0;  // 1 if some deg<=K vanishing poly has P(0)!=0
};

static void fill_eval_row(Row &row, uint32_t x, const vector<int> &mon_index, int K) {
    // Enumerate submasks of x with weight <= K. Those are exactly the
    // monomials of degree <= K that evaluate to 1 at x.
    write_cell(row, mon_index[0], 1);
    int bits[24], nb = 0;
    for (int i = 0; i < 24; ++i)
        if (x & (1u << i)) bits[nb++] = i;
    int lim = min(K, nb);
    int idx[24];
    for (int d = 1; d <= lim; ++d) {
        for (int i = 0; i < d; ++i) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; ++i) m |= 1u << bits[idx[i]];
            int id = mon_index[m];
            if (id >= 0) write_cell(row, id, 1);
            int t = d - 1;
            while (t >= 0 && idx[t] == nb - d + t) --t;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; ++i) idx[i] = idx[i - 1] + 1;
        }
    }
}

static HilbResult hilbert(int n, const string &q, int K, int mon_cap) {
    HilbResult R;
    R.K = K;
    auto Z = punctured_zeros(q);
    R.nZ = (int)Z.size();
    if (K < 0) K = 0;
    if (K > n) K = n;
    while (K > 0 && binom_sum(n, K) > mon_cap) --K;
    R.K = K;
    auto mons = monomials_upto(n, K);
    int M = (int)mons.size();
    R.M = M;
    int len = (M + 63) >> 6;
    vector<int> mon_index(1 << n, -1);
    for (int j = 0; j < M; ++j) mon_index[mons[j]] = j;
    vector<Block> pivots((size_t)M * (size_t)len);
    vector<int> pivcol;
    vector<int> pivrow(M, -1);
    pivcol.reserve(M);
    vector<char> is_piv(M, 0);

    // High-weight zeros see more monomials and tend to raise rank sooner.
    vector<uint32_t> order = Z;
    sort(order.begin(), order.end(), [](uint32_t a, uint32_t b) {
        int wa = wt((int)a), wb = wt((int)b);
        return wa > wb || (wa == wb && a < b);
    });

    int rank_now = 0;
    for (uint32_t x : order) {
        if (rank_now == M) break;
        Row row(len);
        fill_eval_row(row, x, mon_index, K);
        int b = 0;
        while (true) {
            while (b < len && !(row[b].one | row[b].two)) ++b;
            if (b == len) break;
            int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
            int v = read_cell(row, i);
            if (!is_piv[i]) {
                if (v == 2) scale2(row.data(), len);
                is_piv[i] = 1;
                pivrow[i] = rank_now;
                pivcol.push_back(i);
                memcpy(pivots.data() + (size_t)rank_now * len, row.data(),
                       (size_t)len * sizeof(Block));
                ++rank_now;
                break;
            }
            eliminate_row(row.data() + b, pivots.data() + (size_t)pivrow[i] * len + b,
                          len - b, v);
        }
    }

    R.rank = rank_now;
    R.h.assign(K + 1, 0);
    R.C.assign(K + 1, 0);
    R.rank_le.assign(K + 1, 0);
    for (int j = 0; j < M; ++j)
        if (is_piv[j]) R.h[wt((int)mons[j])]++;
    int acc = 0;
    for (int k = 0; k <= K; ++k) {
        R.C[k] = (int)binom[n][k];
        acc += R.h[k];
        R.rank_le[k] = acc;
        if (R.k_dep < 0 && R.h[k] < R.C[k]) R.k_dep = k;
    }

    if (R.k_dep >= 0) {
        for (int j = 0; j < M; ++j)
            if (!is_piv[j] && wt((int)mons[j]) == R.k_dep) R.lead.push_back(mons[j]);
        // Kernel vector for the first free column, via RREF of pivot rows.
        int rank = R.rank;
        // Copy pivot rows into a dense echelon indexed by pivot column.
        vector<Row> ech(rank, Row(len));
        vector<int> pcol = pivcol;
        for (int r = 0; r < rank; ++r)
            memcpy(ech[r].data(), pivots.data() + (size_t)r * len, (size_t)len * sizeof(Block));
        // Reduce to RREF.
        for (int r = 0; r < rank; ++r) {
            int pc = -1;
            for (int c = 0; c < M; ++c)
                if (read_cell(ech[r], c)) {
                    pc = c;
                    break;
                }
            if (pc < 0) continue;
            if (read_cell(ech[r], pc) == 2) scale2(ech[r].data(), len);
            pcol[r] = pc;
            for (int s = 0; s < rank; ++s) {
                if (s == r) continue;
                int f = read_cell(ech[s], pc);
                if (f) eliminate_row(ech[s].data(), ech[r].data(), len, f);
            }
        }
        int free_col = -1;
        for (int j = 0; j < M; ++j)
            if (!is_piv[j]) {
                free_col = j;
                break;
            }
        R.dep.assign(M, 0);
        if (free_col >= 0) {
            R.dep[free_col] = 1;
            for (int r = 0; r < rank; ++r) {
                int pc = pcol[r];
                if (pc < 0) continue;
                int s = read_cell(ech[r], free_col);
                R.dep[pc] = (3 - s) % 3;  // pivot=1, so c_pc = -c_free * row[free]
            }
            R.dep_const = R.dep[0];
        }
        // Does any kernel vector have nonzero constant term?
        // Constant column free, or some free column feeds a nonzero constant.
        bool const_forced_zero = true;
        if (!is_piv[0]) const_forced_zero = false;
        else {
            for (int r = 0; r < rank; ++r) {
                if (pcol[r] != 0) continue;
                for (int j = 0; j < M; ++j)
                    if (!is_piv[j] && read_cell(ech[r], j)) const_forced_zero = false;
            }
        }
        R.ker_origin_free = const_forced_zero ? 0 : 1;
    } else {
        R.ker_origin_free = 0;
    }
    return R;
}

static void hadamard_int(vector<int> &a) {
    int n = (int)a.size();
    for (int s = 1; s < n; s *= 2)
        for (int i = 0; i < n; i += 2 * s)
            for (int j = i; j < i + s; ++j) {
                int v = a[j], w = a[j + s];
                a[j] = v + w;
                a[j + s] = v - w;
            }
}

static int rank_mod3_dense(vector<vector<int>> A) {
    int rows = (int)A.size();
    if (!rows) return 0;
    int cols = (int)A[0].size();
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i)
            if (A[i][c] % 3) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        int inv = (A[r][c] % 3 == 1) ? 1 : 2;
        for (int j = c; j < cols; ++j) A[r][j] = (A[r][j] * inv) % 3;
        for (int i = 0; i < rows; ++i) {
            if (i == r) continue;
            int f = A[i][c] % 3;
            if (!f) continue;
            for (int j = c; j < cols; ++j) A[i][j] = (A[i][j] - f * A[r][j] % 3 + 3) % 3;
        }
        ++r;
    }
    return r;
}

static int rank_eval(int n, const string &q, int K) {
    auto Z = punctured_zeros(q);
    auto mons = monomials_upto(n, K);
    // Rank via the same insertion, but only the rank.
    string dummy = q;
    (void)dummy;
    HilbResult H = hilbert(n, q, K, 30000);
    (void)Z;
    (void)mons;
    return H.rank;
}

static int rank_gram(int n, const string &q, int K, int *outM) {
    auto mons = monomials_upto(n, K);
    int M = (int)mons.size();
    if (outM) *outM = M;
    int L = 1 << n;
    vector<int> mask(L, 0);
    for (int x = 1; x < L; ++x)
        if (q[x] == '0') mask[x] = 1;
    hadamard_int(mask);
    for (int &v : mask) {
        v %= 3;
        if (v < 0) v += 3;
    }
    vector<vector<int>> G(M, vector<int>(M));
    for (int i = 0; i < M; ++i)
        for (int j = 0; j < M; ++j)
            G[i][j] = mask[mons[i] ^ mons[j]];
    return rank_mod3_dense(std::move(G));
}

static void print_hilbert(const HilbResult &R, int n) {
    printf("N=%d K=%d M=%d rank=%d nZp=%d k_dep=%d ker_sep=%d dep_const=%d\n",
           n, R.K, R.M, R.rank, R.nZ, R.k_dep, R.ker_origin_free, R.dep_const);
    printf("h=");
    for (int k = 0; k <= R.K; ++k) {
        if (k) printf(",");
        printf("%d", R.h[k]);
    }
    printf("\nC=");
    for (int k = 0; k <= R.K; ++k) {
        if (k) printf(",");
        printf("%d", R.C[k]);
    }
    printf("\nrank_le=");
    for (int k = 0; k <= R.K; ++k) {
        if (k) printf(",");
        printf("%d", R.rank_le[k]);
    }
    printf("\nlead=");
    int shown = 0;
    for (uint32_t m : R.lead) {
        if (shown++) printf(",");
        printf("%u", m);
        if (shown >= 32) break;
    }
    printf("\nlead_count=%d\n", (int)R.lead.size());
    printf("dep=");
    int nz = 0;
    for (int j = 0; j < (int)R.dep.size(); ++j) {
        if (!R.dep[j]) continue;
        if (nz++) printf(",");
        printf("%d:%d", j, R.dep[j]);
        if (nz >= 64) break;
    }
    printf("\n");
}

int main(int argc, char **argv) {
    init_tables();
    if (argc < 3) {
        fprintf(stderr,
                "usage: engine origin|sep|hilbert|ranks|gram N [K] [mon_cap]\n");
        return 1;
    }
    string cmd = argv[1];
    int n = atoi(argv[2]);
    if (n < 1 || n > 24) {
        fprintf(stderr, "bad N\n");
        return 1;
    }
    string q = read_q(n);
    if (cmd == "origin" || cmd == "sep") {
        Vec sep;
        int o = exact_origin(n, q, &sep);
        int deg = anf_degree_f3(sep);
        printf("%d %d\n", o, deg);
        if (cmd == "sep") {
            for (int v : sep) printf("%d", v);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "hilbert") {
        int K = argc >= 4 ? atoi(argv[3]) : n;
        int cap = argc >= 5 ? atoi(argv[4]) : 24000;
        HilbResult R = hilbert(n, q, K, cap);
        print_hilbert(R, n);
        return 0;
    }
    if (cmd == "ranks") {
        int K = argc >= 4 ? atoi(argv[3]) : 3;
        int cap = argc >= 5 ? atoi(argv[4]) : 8000;
        HilbResult R = hilbert(n, q, K, cap);
        int GM = 0;
        int rg = -1;
        if (R.M <= 4500) rg = rank_gram(n, q, R.K, &GM);
        printf("N=%d K=%d M=%d rankE=%d rankG=%d nZp=%d\n", n, R.K, R.M, R.rank, rg,
               R.nZ);
        return 0;
    }
    if (cmd == "gram") {
        int K = argc >= 4 ? atoi(argv[3]) : 3;
        int GM = 0;
        int rg = rank_gram(n, q, K, &GM);
        printf("N=%d K=%d M=%d rankG=%d\n", n, K, GM, rg);
        return 0;
    }
    fprintf(stderr, "unknown cmd\n");
    return 1;
}
