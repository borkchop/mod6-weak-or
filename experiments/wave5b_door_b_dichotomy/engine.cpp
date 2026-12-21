// Exact F3 origin degree, dual measures, and low-degree separator tests.
// N <= 24 for origin degree; dual extraction capped at N <= 16.
//
// Build: c++ -O3 -std=c++17 -fopenmp -o /tmp/strike8_engine engine.cpp
#include <algorithm>
#include <cassert>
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
using Word = uint64_t;
using Vec = vector<int>;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int choose3[25][25];

static void init_choose3() {
    for (int n = 0; n <= 24; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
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

// Degree-k separator of Z = {x : q[x]==allowed}? Returns values or empty.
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
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) write_cell(row, index[u], coeff[wt(u)]);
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

static int origin_degree(int n, const string &q, Vec *sep_out) {
    int k = n / 2;
    Vec p = solve_sep(n, q, k, '1'), g;
    if (p.empty()) {
        do {
            ++k;
            p = solve_sep(n, q, k, '1');
        } while (p.empty() && k < n);
        if (p.empty()) {
            k = n;
            p.assign(1 << n, 0);
            p[0] = 1;  // fallback: delta_0 has degree n
        }
        g = solve_sep(n, q, n - k, '0');
    } else {
        while ((g = solve_sep(n, q, n - k, '0')).empty()) {
            --k;
            p = solve_sep(n, q, k, '1');
            if (p.empty() || k <= 0) break;
        }
    }
    if (sep_out) *sep_out = p;
    return k;
}

static uint32_t *monomials(int N, int K, int *outM) {
    int cap = 1;
    for (int d = 1; d <= K; d++) {
        long long c = 1;
        for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
        cap += (int)c;
    }
    uint32_t *mons = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    int M = 0;
    mons[M++] = 0;
    int idx[20];
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            mons[M++] = m;
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    *outM = M;
    return mons;
}

static int extract_dual(int N, int K, const string &qs) {
    if (N < 1 || N > 16 || K < 0 || K > N) return 1;
    int L = 1 << N;
    vector<uint32_t> zeros;
    zeros.reserve(L);
    for (int x = 0; x < L; x++)
        if (qs[x] == '0') zeros.push_back((uint32_t)x);
    if (zeros.empty() || zeros[0] != 0) {
        fprintf(stderr, "origin missing\n");
        return 1;
    }
    int nZ = (int)zeros.size();
    int M = 0;
    uint32_t *mons = monomials(N, K, &M);
    int vars = nZ;
    int width = vars + 1;
    int len = (width + 63) >> 6;
    Block *A = (Block *)calloc((size_t)M * (size_t)len, sizeof(Block));
    if (!A) {
        fprintf(stderr, "oom\n");
        return 1;
    }
    for (int e = 0; e < M; e++) {
        Block *row = A + (size_t)e * len;
        uint32_t m = mons[e];
        for (int v = 1; v < nZ; v++)
            if ((zeros[v] & m) == m) write_cell_b(row, v, 1);
        if (m == 0) write_cell_b(row, vars, 2);
    }

    int rank = 0;
    int *where = (int *)malloc((size_t)vars * sizeof(int));
    for (int c = 0; c < vars; c++) where[c] = -1;

    for (int col = 1; col < vars && rank < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (read_cell_b(A + (size_t)r * len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A + (size_t)piv * len;
            Block *rr = A + (size_t)rank * len;
            for (int j = 0; j < len; j++) {
                Block tmp = rp[j];
                rp[j] = rr[j];
                rr[j] = tmp;
            }
        }
        Block *prow = A + (size_t)rank * len;
        if (read_cell_b(prow, col) == 2) scale2(prow, len);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            Block *row = A + (size_t)r * len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        where[col] = rank++;
    }

    for (int r = 0; r < M; r++) {
        Block *row = A + (size_t)r * len;
        int nz = 0;
        for (int c = 1; c < vars; c++)
            if (read_cell_b(row, c)) {
                nz = 1;
                break;
            }
        if (!nz && read_cell_b(row, vars)) {
            fprintf(stderr, "NO_DUAL N=%d K=%d zeros=%d mons=%d\n", N, K, nZ, M);
            free(A);
            free(where);
            free(mons);
            return 2;
        }
    }

    vector<uint8_t> mu(nZ, 0);
    mu[0] = 1;
    for (int c = 1; c < vars; c++)
        if (where[c] >= 0) mu[c] = (uint8_t)read_cell_b(A + (size_t)where[c] * len, vars);

    for (int e = 0; e < M; e++) {
        int s = 0;
        for (int v = 0; v < nZ; v++)
            if ((zeros[v] & mons[e]) == mons[e]) s += mu[v];
        if (s % 3 != 0) {
            fprintf(stderr, "SELF_CHECK_FAIL mon=%u\n", mons[e]);
            free(A);
            free(where);
            free(mons);
            return 3;
        }
    }

    int supp = 0;
    for (int v = 0; v < nZ; v++)
        if (mu[v]) supp++;
    printf("DUAL %d\n", supp);
    for (int v = 0; v < nZ; v++)
        if (mu[v]) printf("%u %u\n", zeros[v], mu[v]);

    free(A);
    free(where);
    free(mons);
    return 0;
}

static int cube_dim(int n, const string &q) {
    int L = 1 << n;
    vector<char> full(L, 0);
    full[0] = 1;
    int best = 0;
    for (int m = 1; m < L; m++) {
        int ok = q[m] == '0';
        if (ok) {
            int mm = m;
            while (mm && ok) {
                int b = mm & -mm;
                if (!full[m ^ b]) ok = 0;
                mm ^= b;
            }
        }
        full[m] = (char)ok;
        if (ok) best = max(best, wt(m));
    }
    return best;
}

static int anf_degree_f2(int n, const string &q) {
    int L = 1 << n;
    vector<int> a(L);
    for (int i = 0; i < L; i++) a[i] = q[i] - '0';
    for (int i = 0; i < n; i++)
        for (int m = 0; m < L; m++)
            if (m & (1 << i)) a[m] ^= a[m ^ (1 << i)];
    int deg = 0;
    for (int m = 0; m < L; m++)
        if (a[m]) deg = max(deg, wt(m));
    return deg;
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

static int exact_origin(int n, const string &q, Vec *sep_out) {
    int lo = 0, hi = n, best = n;
    Vec best_sep;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        Vec p = solve_sep(n, q, mid, '1');
        if (!p.empty()) {
            best = mid;
            best_sep = std::move(p);
            hi = mid - 1;
        } else {
            lo = mid + 1;
        }
    }
    if (best_sep.empty()) {
        best_sep.assign(1 << n, 0);
        best_sep[0] = 1;
        best = n;
    }
    if (sep_out) *sep_out = best_sep;
    return best;
}

static int sq1_search(int n, const string &q, int *coeff_out) {
    if (n < 1 || n > 14) return -1;
    int L = 1 << n;
    vector<int> zeros;
    for (int x = 1; x < L; x++)
        if (q[x] == '0') zeros.push_back(x);
    if (zeros.empty()) {
        if (coeff_out)
            for (int i = 0; i < n; i++) coeff_out[i] = 0;
        return 1;
    }
    int total = 1;
    for (int i = 0; i < n; i++) total *= 3;
    vector<int> c(n, 0);
    for (int code = 1; code < total; code++) {
        int t = code;
        for (int i = 0; i < n; i++) {
            c[i] = t % 3;
            t /= 3;
        }
        int ok = 1;
        for (int x : zeros) {
            int s = 0;
            for (int i = 0; i < n; i++)
                if (x & (1 << i)) s += c[i];
            if (s % 3 == 0) {
                ok = 0;
                break;
            }
        }
        if (ok) {
            if (coeff_out)
                for (int i = 0; i < n; i++) coeff_out[i] = c[i];
            return 1;
        }
    }
    return 0;
}

static int Nsq, Lsq;
static string qsq;
static vector<int> bvsq;
static int a1sq[16], a2sq[16][16];
static long long nodes_sq;
static int sq2_dfs(int k) {
    if (k == Nsq) return 1;
    int nv = k + 1;
    long long tot = 1;
    for (int i = 0; i < nv; i++) tot *= 3;
    for (long long c = 0; c < tot; c++) {
        long long t = c;
        a1sq[k] = (int)(t % 3);
        t /= 3;
        for (int i = 0; i < k; i++) {
            a2sq[i][k] = (int)(t % 3);
            t /= 3;
        }
        nodes_sq++;
        int ok = 1, base = 1 << k;
        for (int y = 0; y < base && ok; y++) {
            int s = bvsq[y] + a1sq[k];
            for (int i = 0; i < k; i++)
                if (y >> i & 1) s += a2sq[i][k];
            s %= 3;
            bvsq[y | base] = s;
            if (qsq[y | base] == '0' && s == 0) ok = 0;
        }
        if (ok && sq2_dfs(k + 1)) return 1;
    }
    return 0;
}

static int sq2_search(int n, const string &q) {
    if (n < 1 || n > 12) return -1;
    Nsq = n;
    Lsq = 1 << n;
    qsq = q;
    bvsq.assign(Lsq, 0);
    nodes_sq = 0;
    return sq2_dfs(0);
}

static int e2_bit(int n, int x) {
    int w = wt(x), s = 0;
    auto C = [](int a, int b) {
        if (b < 0 || b > a) return 0;
        int r = 1;
        for (int i = 1; i <= b; i++) r = r * (a - b + i) / i;
        return r;
    };
    s ^= C(w, 2) & 1;
    (void)n;
    return s;
}

int main(int argc, char **argv) {
    init_choose3();
    if (argc < 2) {
        fprintf(stderr,
                "usage:\n"
                "  engine origin N   < qbits\n"
                "  engine exacto N   < qbits\n"
                "  engine dual N K   < qbits\n"
                "  engine can N K    < qbits   # 1 if degree-K separator exists\n"
                "  engine sep N K    < qbits\n"
                "  engine stats N    < qbits\n"
                "  engine sq1 N      < qbits\n"
                "  engine sq2 N      < qbits\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "origin" || cmd == "exacto") {
        int n = atoi(argv[2]);
        if (n < 1 || n > 24) return 1;
        string q = read_q(n);
        Vec sep;
        int o = (cmd == "exacto") ? exact_origin(n, q, &sep) : origin_degree(n, q, &sep);
        int viol = 0;
        for (int x = 1; x < (1 << n); x++)
            if (q[x] == '0' && sep[x]) viol++;
        printf("%d %d %d\n", o, sep[0], viol);
        for (int x = 0; x < (1 << n); x++) printf("%d", sep[x] % 3);
        printf("\n");
        return 0;
    }
    if (cmd == "can") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        Vec p = solve_sep(n, q, K, '1');
        printf("%d\n", p.empty() ? 0 : 1);
        return 0;
    }
    if (cmd == "sep") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        Vec p = solve_sep(n, q, K, '1');
        if (p.empty()) {
            printf("NONE\n");
            return 0;
        }
        printf("SEP %d\n", K);
        for (int x = 0; x < (1 << n); x++) printf("%d", p[x] % 3);
        printf("\n");
        return 0;
    }
    if (cmd == "dual") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        return extract_dual(n, K, q);
    }
    if (cmd == "stats") {
        int n = atoi(argv[2]);
        string q = read_q(n);
        int zeros = 0;
        for (char c : q) zeros += (c == '0');
        printf("N=%d zeros=%d degF2=%d cube=%d\n", n, zeros, anf_degree_f2(n, q),
               cube_dim(n, q));
        return 0;
    }
    if (cmd == "sq1") {
        int n = atoi(argv[2]);
        string q = read_q(n);
        int coeff[16] = {};
        int r = sq1_search(n, q, coeff);
        if (r < 0) {
            printf("SKIP\n");
            return 0;
        }
        printf("%s\n", r ? "SAT" : "UNSAT");
        if (r) {
            for (int i = 0; i < n; i++) printf("%d%c", coeff[i], i + 1 == n ? '\n' : ' ');
        }
        return 0;
    }
    if (cmd == "sq2") {
        int n = atoi(argv[2]);
        string q = read_q(n);
        int r = sq2_search(n, q);
        if (r < 0) {
            printf("SKIP\n");
            return 0;
        }
        printf("%s nodes=%lld\n", r ? "SAT" : "UNSAT", nodes_sq);
        if (r) {
            for (int i = 0; i < n; i++) printf("a%d=%d ", i, a1sq[i]);
            printf("\n");
            for (int i = 0; i < n; i++)
                for (int j = i + 1; j < n; j++) printf("a%d,%d=%d ", i, j, a2sq[i][j]);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "e2check") {
        int n = atoi(argv[2]);
        string q = read_q(n);
        int bad = 0;
        for (int x = 0; x < (1 << n); x++)
            if ((q[x] - '0') != e2_bit(n, x)) bad++;
        printf("%d\n", bad);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
