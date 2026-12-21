// Wave 6C exact engine: bias, origin degree, evaluation rank, punctured Gram rank.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave6c_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

static int wt(unsigned x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

struct Word {
    uint64_t p = 0, n = 0;
    int get(int j) const { return int((p >> (j & 63)) & 1) + 2 * int((n >> (j & 63)) & 1); }
    void set(int j, int c) {
        uint64_t bit = uint64_t(1) << (j & 63);
        p &= ~bit;
        n &= ~bit;
        if (c == 1) p |= bit;
        else if (c == 2) n |= bit;
    }
};
using Row = vector<Word>;

static void addrow(Word *__restrict a, const Word *__restrict b, int len, bool minus) {
    for (int i = 0; i < len; i++) {
        uint64_t p = a[i].p, n = a[i].n, r = minus ? b[i].n : b[i].p, s = minus ? b[i].p : b[i].n;
        uint64_t z = ~(p | n), w = ~(r | s);
        a[i] = {(p & w) | (r & z) | (n & s), (n & w) | (s & z) | (p & r)};
    }
}
static void scale2(Word *a, int len) {
    for (int i = 0; i < len; i++) swap(a[i].p, a[i].n);
}

static vector<uint32_t> monomials(int N, int K) {
    vector<uint32_t> cols;
    cols.push_back(0);
    vector<int> idx(max(K, 1));
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return cols;
}

static void fwht(vector<int> &a) {
    int n = (int)a.size();
    for (int s = 1; s < n; s *= 2)
        for (int i = 0; i < n; i += 2 * s)
            for (int j = i; j < i + s; j++) {
                int v = a[j], w = a[j + s];
                a[j] = v + w;
                a[j + s] = v - w;
            }
}

static vector<int> walsh_mod3(const string &q, int N) {
    int L = 1 << N;
    vector<int> a(L);
    for (int x = 0; x < L; x++) a[x] = (q[x] == '0' && x != 0) ? 1 : 0;
    fwht(a);
    for (int &v : a) v = md(v);
    return a;
}

// Gauss-Jordan over F3. Returns rank. If kernel != nullptr, writes a kernel basis.
static int rref(vector<Row> &a, int m, vector<Row> *kernel) {
    int w = (m + 63) / 64;
    vector<int> piv_of_row(m, -1), row_of_piv(m, -1);
    int rank = 0;
    for (int j = 0; j < m; j++) {
        int s = j / 64;
        int piv = -1;
        for (int t = rank; t < m; t++)
            if (a[t][s].get(j)) {
                piv = t;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) swap(a[piv], a[rank]);
        if (a[rank][s].get(j) == 2) scale2(a[rank].data(), w);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int i = 0; i < m; i++) {
            if (i == rank) continue;
            int v = a[i][s].get(j);
            if (v) addrow(a[i].data(), a[rank].data(), w, v == 1);
        }
        piv_of_row[rank] = j;
        row_of_piv[j] = rank;
        rank++;
    }
    if (kernel) {
        kernel->clear();
        for (int j = 0; j < m; j++)
            if (row_of_piv[j] < 0) {
                Row x(w);
                x[j / 64].set(j, 1);
                for (int r = 0; r < rank; r++) {
                    int pc = piv_of_row[r];
                    int v = a[r][j / 64].get(j);
                    // pivot equation: x[pc] + v * x[j] + ... = 0, and other free vars 0
                    // so x[pc] = -v
                    if (v) x[pc / 64].set(pc, md(-v));
                }
                kernel->push_back(std::move(x));
            }
    }
    return rank;
}

struct EvalRank {
    int rankE = 0, sep = 0;
};

// Incremental evaluation rank on punctured zeros, high weight first.
static EvalRank eval_rank(const string &q, int N, const vector<uint32_t> &cols) {
    int M = (int)cols.size();
    int w = (M + 63) / 64;
    int L = 1 << N;
    vector<int> order;
    order.reserve(L);
    for (int x = 1; x < L; x++)
        if (q[x] == '0') order.push_back(x);
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt(a), wb = wt(b);
        return wa != wb ? wa > wb : a < b;
    });
    vector<Row> basis;
    vector<int> pivcol;
    basis.reserve(M);
    Row row(w);
    int rank = 0;
    auto reduce = [&](Row &r) {
        for (int b = 0; b < rank; b++) {
            int v = r[pivcol[b] / 64].get(pivcol[b]);
            if (v) addrow(r.data(), basis[b].data(), w, v == 1);
        }
    };
    auto absorb = [&](Row &r) -> bool {
        reduce(r);
        int lead = -1;
        for (int j = 0; j < M; j++)
            if (r[j / 64].get(j)) {
                lead = j;
                break;
            }
        if (lead < 0) return false;
        if (r[lead / 64].get(lead) == 2) scale2(r.data(), w);
        pivcol.push_back(lead);
        basis.push_back(r);
        rank++;
        return true;
    };
    for (int x : order) {
        if (rank == M) break;
        for (int t = 0; t < w; t++) row[t] = {};
        for (int j = 0; j < M; j++) row[j / 64].set(j, __builtin_parity(cols[j] & (uint32_t)x) ? 2 : 1);
        absorb(row);
    }
    for (int t = 0; t < w; t++) row[t] = {};
    for (int j = 0; j < M; j++) row[j / 64].set(j, 1);  // origin: every character is 1
    reduce(row);
    int sep = 0;
    for (int j = 0; j < M; j++)
        if (row[j / 64].get(j)) {
            sep = 1;
            break;
        }
    return {rank, sep};
}

struct GramResult {
    int M = 0, rankE = 0, rankG = 0, zeros = 0, sep = 0;
};

static GramResult gram_ranks(const string &q, int N, int K, bool want_rankE) {
    GramResult R;
    auto cols = monomials(N, K);
    int M = (int)cols.size();
    R.M = M;
    int L = 1 << N;
    vector<int> zeros;
    for (int x = 1; x < L; x++)
        if (q[x] == '0') zeros.push_back(x);
    R.zeros = (int)zeros.size();
    vector<int> W = walsh_mod3(q, N);
    int w = (M + 63) / 64;
    vector<Row> G(M, Row(w));
    for (int i = 0; i < M; i++)
        for (int j = i; j < M; j++) {
            int v = W[cols[i] ^ cols[j]];
            G[i][j / 64].set(j, v);
            G[j][i / 64].set(i, v);
        }
    vector<Row> kernel;
    R.rankG = rref(G, M, &kernel);
    int nullity = M - R.rankG;
    if (!want_rankE) {
        R.rankE = -1;
        R.sep = -1;
        return R;
    }
    if (nullity == 0) {
        R.rankE = M;
        R.sep = 0;
        return R;
    }
    // Kernel path when the G-kernel is moderate: Delta = rank of kernel evaluations on zeros.
    long long cost = 1LL * nullity * (R.zeros + 1);
    if (nullity <= 3000 && cost <= 120000000LL) {
        int nz = R.zeros;
        // evaluations[k][t] for zero t, plus origin at index nz
        vector<vector<uint8_t>> ev(nullity, vector<uint8_t>(nz + 1));
        vector<int> coeff(L), hat(L);
        for (int k = 0; k < nullity; k++) {
            fill(coeff.begin(), coeff.end(), 0);
            for (int j = 0; j < M; j++) coeff[cols[j]] = kernel[k][j / 64].get(j);
            hat = coeff;
            fwht(hat);
            for (int t = 0; t < nz; t++) ev[k][t] = (uint8_t)md(hat[zeros[t]]);
            ev[k][nz] = (uint8_t)md(hat[0]);
        }
        // Row-reduce the nullity evaluation vectors. Rank on zero coordinates = Delta.
        // Separator iff some combination vanishes on zeros and is nonzero at origin.
        vector<vector<uint8_t>> basis;
        vector<int> piv;
        int delta = 0;
        int sep = 0;
        for (int k = 0; k < nullity; k++) {
            auto v = ev[k];
            for (int b = 0; b < delta; b++) {
                int c = v[piv[b]];
                if (!c) continue;
                for (int t = 0; t <= nz; t++) v[t] = (uint8_t)md(v[t] - c * basis[b][t]);
            }
            int lead = -1;
            for (int t = 0; t < nz; t++)
                if (v[t]) {
                    lead = t;
                    break;
                }
            if (lead < 0) {
                if (v[nz]) sep = 1;
                continue;
            }
            if (v[lead] == 2)
                for (int t = 0; t <= nz; t++) v[t] = (uint8_t)md(-v[t]);
            piv.push_back(lead);
            basis.push_back(std::move(v));
            delta++;
        }
        R.rankE = R.rankG + delta;
        R.sep = sep;
        return R;
    }
    EvalRank er = eval_rank(q, N, cols);
    R.rankE = er.rankE;
    R.sep = er.sep;
    return R;
}

static string load_q(const string &path, int N) {
    FILE *f = fopen(path.c_str(), "rb");
    if (!f) {
        fprintf(stderr, "cannot open %s\n", path.c_str());
        exit(2);
    }
    string s;
    s.resize(1 << N);
    size_t got = fread(s.data(), 1, s.size(), f);
    fclose(f);
    if ((int)got != (1 << N)) {
        fprintf(stderr, "short q file\n");
        exit(2);
    }
    return s;
}

static void bias_stats(const string &q, int N) {
    int L = 1 << N;
    vector<int> f(L);
    long long sum = 0;
    int zeros = 0;
    for (int x = 0; x < L; x++) {
        f[x] = q[x] == '0' ? 1 : -1;
        sum += f[x];
        zeros += q[x] == '0';
    }
    vector<int> hat = f;
    fwht(hat);
    vector<long long> a(L);
    for (int i = 0; i < L; i++) a[i] = 1LL * hat[i] * hat[i];
    for (int s = 1; s < L; s *= 2)
        for (int i = 0; i < L; i += 2 * s)
            for (int j = i; j < i + s; j++) {
                long long v = a[j], wv = a[j + s];
                a[j] = v + wv;
                a[j + s] = v - wv;
            }
    long long maxcorr = 0;
    int maxdir = 0;
    for (int d = 1; d < L; d++) {
        long long c = llabs(a[d] / L);
        if (c > maxcorr) {
            maxcorr = c;
            maxdir = d;
        }
    }
    printf("BIAS %lld %d MAXDER %lld %d ZEROS %d\n", llabs(sum), L, maxcorr, maxdir, zeros);
}

static int choose3[33][33];
static void init_choose3() {
    for (int n = 0; n <= 32; n++) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; i++) choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}
struct Block {
    uint64_t one, two;
};
using Grow = vector<Block>;
static int read_cell(const Grow &a, int i) {
    Block b = a[i >> 6];
    return int((b.one >> (i & 63)) & 1) + 2 * int((b.two >> (i & 63)) & 1);
}
static void write_cell(Grow &a, int i, int v) {
    uint64_t bit = uint64_t(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}
template <bool flip>
static void gelim(Block *__restrict a, const Block *__restrict b, int len) {
    for (int j = 0; j < len; j++) {
        uint64_t p = a[j].one, m = a[j].two;
        uint64_t s = flip ? b[j].one : b[j].two;
        uint64_t t = flip ? b[j].two : b[j].one;
        uint64_t z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void transform3(vector<int> &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); x++)
            if (x & b) v[x] = md(v[x] + sign * v[x ^ b]);
}
static vector<int> solve_sep(int n, const string &q, int k, char allowed) {
    const int M = 1 << n;
    vector<int> index(M, -1), col;
    for (int j = k; j > 0; j--)
        for (int u = 1; u < M; u++)
            if (wt(u) == j && q[u] == allowed) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Grow> pivot(last);
    vector<char> leading(last);
    for (int w = k + 1; w <= n; w++) {
        int coeff[33] = {};
        for (int i = 0; i <= k; i++) coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; x++) {
            if (wt(x) != w || q[x] == allowed) continue;
            Grow row(len);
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
                    leading[i] = 1;
                    // store the leading value by scaling? keep raw pivot and record value separately
                    pivot[i] = std::move(row);
                    leading[i] = (char)v;
                    break;
                }
                if (leading[i] == v) gelim<false>(row.data() + b, pivot[i].data() + b, len - b);
                else gelim<true>(row.data() + b, pivot[i].data() + b, len - b);
            }
        }
    }
    vector<int> values(M);
    values[0] = 1;
    if (allowed == '1')
        for (int i = last - 1; i >= 0 && wt(col[i]) == 1; i--) {
            if (!leading[i]) {
                values[col[i]] = 1;
                break;
            }
        }
    for (int i = last - 1; i >= 0; i--) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; j++) s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = md(s * (3 - leading[i]));
    }
    transform3(values, 2);
    for (int x = 0; x < M; x++)
        if (wt(x) > k) values[x] = 0;
    transform3(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; x++)
        if (q[x] != allowed && values[x]) return {};
    return values;
}

static int origin_degree(const string &q, int N, int kmax, vector<int> *sep_out) {
    int hi = min(kmax, N);
    int ans = -1;
    vector<int> found;
    for (int k = 1; k <= hi; k++) {
        // Cheap reject: if Gram/evaluation rank is full at this K, no separator.
        // Only worth it for moderate M; interpolator is the exact test.
        found = solve_sep(N, q, k, '1');
        if (!found.empty()) {
            ans = k;
            break;
        }
    }
    if (ans < 0) ans = hi + 1;  // lower bound only: o > kmax
    if (sep_out) *sep_out = found;
    return ans;
}

int main(int argc, char **argv) {
    init_choose3();
#ifdef _OPENMP
    omp_set_num_threads(4);
#endif
    if (argc < 2) return 2;
    string cmd = argv[1];
    if (cmd == "bias" && argc == 4) {
        int N = atoi(argv[2]);
        bias_stats(load_q(argv[3], N), N);
        return 0;
    }
    if (cmd == "origin" && argc >= 4) {
        int N = atoi(argv[2]);
        int kmax = argc >= 5 ? atoi(argv[4]) : N;
        string q = load_q(argv[3], N);
        vector<int> sep;
        int o = origin_degree(q, N, kmax, &sep);
        printf("ORIGIN %d\n", o);
        if (!sep.empty()) {
            string outp = string(argv[3]) + ".sep";
            FILE *f = fopen(outp.c_str(), "wb");
            for (int v : sep) fputc('0' + v, f);
            fclose(f);
        }
        return 0;
    }
    if (cmd == "gram" && argc >= 5) {
        int N = atoi(argv[2]), K = atoi(argv[3]);
        string q = load_q(argv[4], N);
        bool want_rankE = !(argc >= 6 && string(argv[5]) == "nE");
        GramResult R = gram_ranks(q, N, K, want_rankE);
        int delta = R.rankE < 0 ? -1 : R.rankE - R.rankG;
        printf("GRAM M %d rankE %d rankG %d Delta %d zeros %d sep %d\n", R.M, R.rankE, R.rankG, delta,
               R.zeros, R.sep);
        return 0;
    }
    if (cmd == "ranke" && argc == 5) {
        int N = atoi(argv[2]), K = atoi(argv[3]);
        string q = load_q(argv[4], N);
        auto cols = monomials(N, K);
        EvalRank er = eval_rank(q, N, cols);
        printf("RANKE M %d rankE %d sep %d\n", (int)cols.size(), er.rankE, er.sep);
        return 0;
    }
    fprintf(stderr, "bad args\n");
    return 2;
}
