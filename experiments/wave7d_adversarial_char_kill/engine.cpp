// Wave 7D: adversarial character-family kill search and BBR-scale e123 Grams.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave7d_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u32 = uint32_t;
using u64 = uint64_t;

static int wt(u32 x) { return __builtin_popcount(x); }
static int md(long long x) {
    int r = (int)(x % 3);
    return r < 0 ? r + 3 : r;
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

static int reduce_into(Row &row, vector<Row> &pivots, vector<int> &lead, int m) {
    int len = row_len(m);
    for (int i = 0; i < (int)pivots.size(); i++) {
        int c = lead[i];
        int v = read_cell(row, c);
        if (!v) continue;
        eliminate_row(row.data(), pivots[i].data(), len, v);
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
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (int i = 0; i < (int)pivots.size(); i++) {
        int v = read_cell(pivots[i], piv);
        if (!v) continue;
        eliminate_row(pivots[i].data(), row.data(), len, v);
    }
    pivots.push_back(row);
    lead.push_back(piv);
    return piv;
}

static vector<u32> monomials(int n, int K) {
    vector<u32> cols;
    cols.push_back(0);
    vector<int> idx(max(K, 1));
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            u32 m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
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

static int M_of(int n, int K) {
    int m = 0;
    long long c = 1;
    for (int k = 0; k <= K && k <= n; k++) {
        m += (int)c;
        c = c * (n - k) / (k + 1);
    }
    return m;
}

static long long binom_ll(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static int chi_of(u32 alpha, u32 x) {
    return (__builtin_parity(x & alpha)) ? 2 : 1;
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
    pts.reserve(q.size() / 2);
    for (int x = 1; x < (int)q.size(); x++)
        if (q[x] == '0') pts.push_back(x);
    return pts;
}

// ---------- families ----------
static string bits_of(const vector<int> &q) {
    string s(q.size(), '0');
    for (size_t i = 0; i < q.size(); i++) s[i] = q[i] ? '1' : '0';
    return s;
}

static string fam_e123(int n) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); x++) q[x] = (wt(x) % 4 == 0) ? '0' : '1';
    return q;
}
static string fam_e2(int n) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); x++) {
        int w = wt(x);
        q[x] = ((w * (w - 1) / 2) & 1) ? '1' : '0';
    }
    return q;
}
static string fam_dickson(int n) {
    string q(1 << n, '0');
    int r = n / 2;
    for (int x = 0; x < (1 << n); x++) {
        int s = 0;
        for (int i = 0; i < r; i++) s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1);
        q[x] = s ? '1' : '0';
    }
    return q;
}
static string fam_bent_quad(int n) {
    int m = n / 2;
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); x++) {
        int y = x & ((1 << m) - 1);
        int z = x >> m;
        int s = wt((u32)(y & z)) & 1;
        if (n % 2) s ^= (x >> (n - 1)) & 1;
        q[x] = s ? '1' : '0';
    }
    return q;
}
static string fam_bent_plus_cubic(int n) {
    string q = fam_bent_quad(n);
    for (int x = 0; x < (1 << n); x++) {
        int cubic = (x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1);
        q[x] = char('0' + ((q[x] - '0') ^ cubic));
    }
    return q;
}
static string fam_block_bbr(int n) {
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); x++) {
        int s = 0, i = 0;
        while (i + 2 < n) {
            s ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1) & ((x >> (i + 2)) & 1);
            i += 3;
        }
        while (i < n) {
            s ^= (x >> i) & 1;
            i++;
        }
        q[x] = s ? '1' : '0';
    }
    return q;
}

// Match Wave 6C lowrank_cubic(n, r, seed=7): rng seed = 7 + 17*r + n
static string fam_lowrank(int n, int r) {
    mt19937 rng(7 + 17 * r + n);
    vector<pair<int, vector<pair<int, int>>>> terms;
    for (int t = 0; t < r; t++) {
        int lin = t % n;
        vector<int> bits;
        for (int j = 0; j < min(6, n); j++) bits.push_back((t + 1 + j) % n);
        vector<pair<int, int>> pairs;
        for (int a = 0; a < (int)bits.size(); a++)
            for (int b = a + 1; b < (int)bits.size(); b++)
                if (rng() & 1) pairs.push_back({bits[a], bits[b]});
        if (pairs.empty()) pairs.push_back({bits[0], bits[1 % (int)bits.size()]});
        terms.push_back({lin, pairs});
    }
    string q(1 << n, '0');
    for (int x = 0; x < (1 << n); x++) {
        int s = 0;
        for (auto &tm : terms) {
            if ((x >> tm.first) & 1) {
                int qv = 0;
                for (auto &p : tm.second) qv ^= ((x >> p.first) & 1) & ((x >> p.second) & 1);
                s ^= qv;
            }
        }
        q[x] = s ? '1' : '0';
    }
    return q;
}

static string load_lowcube14() {
    const char *paths[] = {
        "experiments/wave7d_adversarial_char_kill/artifacts/lowcube_14.bits",
        "artifacts/lowcube_14.bits",
        "/agent/repos/mod6-weak-or/experiments/wave7d_adversarial_char_kill/artifacts/lowcube_14.bits",
    };
    for (auto p : paths) {
        ifstream in(p);
        if (!in) continue;
        string s;
        in >> s;
        if ((int)s.size() == (1 << 14)) return s;
    }
    fprintf(stderr, "missing lowcube_14.bits\n");
    exit(1);
}

static string fam_lowcube(int n) {
    string base = load_lowcube14();
    if (n == 14) return base;
    string q(1 << n, '0');
    u32 mask = (1u << 14) - 1;
    for (int x = 0; x < (1 << n); x++) q[x] = base[x & mask];
    return q;
}

static string make_family(const string &name, int n, int r) {
    if (name == "e123") return fam_e123(n);
    if (name == "e2") return fam_e2(n);
    if (name == "dickson") return fam_dickson(n);
    if (name == "bent_quad") return fam_bent_quad(n);
    if (name == "bent_plus_cubic") return fam_bent_plus_cubic(n);
    if (name == "block_bbr") return fam_block_bbr(n);
    if (name == "lowcube") return fam_lowcube(n);
    if (name == "lowrank") return fam_lowrank(n, r);
    fprintf(stderr, "unknown family %s\n", name.c_str());
    exit(1);
}

static void anf_to_truth(int n, vector<int> &a) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    a[0] = 0;
}

static vector<int> truth_to_anf(int n, const string &q) {
    vector<int> a(1 << n);
    for (int x = 0; x < (1 << n); x++) a[x] = q[x] - '0';
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) a[x] ^= a[x ^ bit];
    }
    return a;
}

static int anf_degree(int n, const string &q) {
    auto a = truth_to_anf(n, q);
    int deg = 0;
    for (int m = 0; m < (1 << n); m++)
        if (a[m]) deg = max(deg, wt(m));
    return deg;
}

// ---------- evaluation rank / o > K ----------
struct EvalInfo {
    int M = 0, rankE = 0, o_gt = 0, zeros = 0;
};

static EvalInfo eval_rank(int n, int K, const string &q) {
    auto cols = monomials(n, K);
    int M = (int)cols.size();
    int len = row_len(M);
    vector<int> col_of(1u << n, -1);
    for (int i = 1; i < M; i++) col_of[cols[i]] = i - 1;
    int const_col = M - 1;
    vector<int> order;
    for (int x = 1; x < (1 << n); x++)
        if (q[x] == '0') order.push_back(x);
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt(a), wb = wt(b);
        return wa != wb ? wa > wb : a < b;
    });
    vector<Row> pivots;
    vector<int> lead;
    pivots.reserve(M);
    lead.reserve(M);
    auto absorb_point = [&](int x) {
        Row row(len);
        clear_row(row);
        write_cell(row, const_col, 1);
        // submasks of weight <= K
        int bits[32], nb = 0;
        for (int i = 0; i < n; i++)
            if ((x >> i) & 1) bits[nb++] = i;
        struct Rec {
            static void go(int start, int left, int mask, int nb, const int *bits, int K,
                           const vector<int> &col_of, Row &row) {
                if (mask) {
                    int id = col_of[mask];
                    if (id >= 0) write_cell(row, id, 1);
                }
                if (left == 0) return;
                for (int i = start; i < nb; i++)
                    go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, K, col_of, row);
            }
        };
        Rec::go(0, K, 0, nb, bits, K, col_of, row);
        reduce_into(row, pivots, lead, M);
    };
    for (int x : order) {
        if ((int)pivots.size() == M) break;
        absorb_point(x);
    }
    EvalInfo info;
    info.M = M;
    info.rankE = (int)pivots.size();
    info.zeros = (int)order.size() + 1;
    info.o_gt = 0;
    for (int c : lead)
        if (c == const_col) info.o_gt = 1;
    return info;
}

// ---------- moments / Gram ----------
static void zeta_moments(int n, const string &q, u32 alpha, vector<int> &mom) {
    int L = 1 << n;
    vector<int> f(L, 0);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
    for (int x = 1; x < L; x++) {
        if (q[x] != '0') continue;
        f[x] = chi_of(alpha, (u32)x);
    }
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int mask = 0; mask < L; mask++) {
            if ((mask & bit) == 0) f[mask] += f[mask | bit];
        }
    }
    mom.resize(L);
    for (int i = 0; i < L; i++) mom[i] = md(f[i]);
}

static void build_gram(const vector<u32> &cols, const vector<int> &mom, vector<Row> &G) {
    int M = (int)cols.size();
    int len = row_len(M);
    G.assign(M, Row(len));
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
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
    pivots.reserve(M);
    for (int r = 0; r < M; r++) {
        Row row = G[r];
        reduce_into(row, pivots, lead, M);
        if ((int)pivots.size() == M) break;
    }
    return (int)pivots.size();
}

static vector<int> solve_pivot(const vector<Row> &G) {
    int M = (int)G.size();
    int M2 = M + 1;
    int len2 = row_len(M2);
    vector<Row> P;
    vector<int> L;
    P.reserve(M);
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

static int check_dual_full(int n, int K, const string &q, u32 alpha, const vector<int> &c) {
    auto cols = monomials(n, K);
    if ((int)c.size() != (int)cols.size()) return 0;
    vector<int> index(1u << n, -1);
    for (int i = 0; i < (int)cols.size(); i++) index[cols[i]] = i;
    vector<int> mom(cols.size(), 0);
    int total = 0;
    for (int x = 1; x < (1 << n); x++) {
        if (q[x] != '0') continue;
        int bits[32], nb = 0;
        for (int i = 0; i < n; i++)
            if ((x >> i) & 1) bits[nb++] = i;
        int Q = md(c[0]);
        vector<int> active = {0};
        struct Rec {
            static void go(int start, int left, int mask, int nb, const int *bits,
                           const vector<int> &index, const vector<int> &c, int &Q, vector<int> &active) {
                if (mask) {
                    int id = index[mask];
                    if (id >= 0) {
                        Q = md(Q + c[id]);
                        active.push_back(id);
                    }
                }
                if (left == 0) return;
                for (int i = start; i < nb; i++)
                    go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, index, c, Q, active);
            }
        };
        Rec::go(0, K, 0, nb, bits, index, c, Q, active);
        int mu = md(chi_of(alpha, (u32)x) * Q);
        total = md(total + mu);
        for (int id : active) mom[id] = md(mom[id] + mu);
    }
    if (total == 0) return 0;
    for (int i = 1; i < (int)mom.size(); i++)
        if (mom[i]) return 0;
    return total;
}

// ---------- character family ----------
static u32 alternating_mask(int n) {
    u32 a = 0;
    for (int i = 0; i < n; i += 2) a |= 1u << i;
    return a;
}
static u32 lowmask(int n, int w) {
    w = min(w, n);
    return w == 32 ? 0xffffffffu : ((1u << w) - 1u);
}

struct CharJob {
    string tag;
    u32 alpha;
};

static vector<CharJob> family_a6b(int n) {
    vector<CharJob> jobs;
    auto add = [&](const string &tag, u32 alpha) {
        for (auto &j : jobs)
            if (j.alpha == alpha) return;
        jobs.push_back({tag, alpha});
    };
    add("zero", 0);
    for (int i = 0; i < n; i++) add("e" + to_string(i), 1u << i);
    add("63", lowmask(n, 6));
    add("alt", alternating_mask(n));
    add("ones", n == 32 ? 0xffffffffu : ((1u << n) - 1u));
    return jobs;
}

static vector<CharJob> family_w2(int n) {
    vector<CharJob> jobs;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            jobs.push_back({"w2_" + to_string(i) + "_" + to_string(j), (1u << i) | (1u << j)});
    return jobs;
}

struct ScanHit {
    int tested = 0, failed = 0, pivot = 0;
    u32 win_alpha = 0;
    string win_tag;
    vector<int> coeff;
    int rank = -1;
};

static ScanHit scan_jobs(int n, int K, const string &q, const vector<CharJob> &jobs, bool want_dual,
                         bool stop_on_win, bool want_rank) {
    auto cols = monomials(n, K);
    ScanHit hit;
    for (auto &job : jobs) {
        vector<int> mom;
        zeta_moments(n, q, job.alpha, mom);
        vector<Row> G;
        build_gram(cols, mom, G);
        hit.tested++;
        auto c = solve_pivot(G);
        if (c.empty()) {
            hit.failed++;
            continue;
        }
        int mass = check_dual_full(n, K, q, job.alpha, c);
        if (!mass) {
            fprintf(stderr, "dual check failed n=%d K=%d alpha=%u\n", n, K, job.alpha);
            exit(2);
        }
        hit.pivot = 1;
        hit.win_alpha = job.alpha;
        hit.win_tag = job.tag;
        if (want_dual) hit.coeff = std::move(c);
        if (want_rank) hit.rank = gram_rank(G);
        if (stop_on_win) return hit;
    }
    return hit;
}

// ---------- compressed e123 Gram ----------
struct Type {
    int a, b;
};

static vector<Type> orbit_types(int n, int K, int w) {
    vector<Type> ts;
    ts.push_back({0, 0});
    for (int d = 1; d <= K; d++) {
        for (int a = 0; a <= d; a++) {
            int b = d - a;
            if (a <= w && b <= n - w) ts.push_back({a, b});
        }
    }
    return ts;
}

static long long moment_e123(int n, int w, int a, int b) {
    // Integer moment sum_{x != 0, wt=0 mod 4, U subset x} (-1)^{|x cap A|}
    // with |U cap A|=a, |U cap B|=b, |A|=w.
    long long acc = 0;
    int ra = w - a, rb = n - w - b;
    for (int r = 0; r <= ra; r++) {
        long long ca = binom_ll(ra, r);
        for (int s = 0; s <= rb; s++) {
            int tot = a + b + r + s;
            if (tot == 0 || (tot & 3)) continue;
            long long ways = ca * binom_ll(rb, s);
            if ((a + r) & 1) acc -= ways;
            else acc += ways;
        }
    }
    return acc;
}

static vector<vector<int>> compressed_gram(int n, int K, int w) {
    auto ts = orbit_types(n, K, w);
    int R = (int)ts.size();
    vector<long long> mom((w + 1) * (n - w + 1), 0);
    auto mid = [&](int a, int b) { return a * (n - w + 1) + b; };
    for (int a = 0; a <= w; a++)
        for (int b = 0; b <= n - w; b++)
            if (a + b <= 2 * K) mom[mid(a, b)] = moment_e123(n, w, a, b);

    vector<vector<int>> C(R, vector<int>(R, 0));
    for (int i = 0; i < R; i++) {
        int a = ts[i].a, b = ts[i].b;
        for (int j = 0; j < R; j++) {
            int at = ts[j].a, bt = ts[j].b;
            long long acc = 0;
            for (int kA = 0; kA <= min(a, at); kA++) {
                int remA = at - kA;
                if (remA > w - a) continue;
                long long waysA = binom_ll(a, kA) * binom_ll(w - a, remA);
                for (int kB = 0; kB <= min(b, bt); kB++) {
                    int remB = bt - kB;
                    if (remB > n - w - b) continue;
                    long long ways = waysA * binom_ll(b, kB) * binom_ll(n - w - b, remB);
                    int aU = a + remA, bU = b + remB;
                    acc += ways * mom[mid(aU, bU)];
                }
            }
            C[i][j] = md(acc);
        }
    }
    return C;
}

static vector<int> solve_small(vector<vector<int>> A, vector<int> rhs) {
    int R = (int)A.size();
    if (R == 0) return {0};  // empty system: free solution, caller treats non-empty as success only if vars>0
    int C = (int)A[0].size();
    vector<int> lead(R, -1);
    int rank = 0;
    for (int col = 0; col < C; col++) {
        int piv = -1;
        for (int i = rank; i < R; i++)
            if (A[i][col]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[piv], A[rank]);
        swap(rhs[piv], rhs[rank]);
        if (A[rank][col] == 2) {
            for (int j = 0; j < C; j++) A[rank][j] = md(2 * A[rank][j]);
            rhs[rank] = md(2 * rhs[rank]);
        }
        for (int i = 0; i < R; i++) {
            if (i == rank || !A[i][col]) continue;
            int f = A[i][col];
            for (int j = 0; j < C; j++) A[i][j] = md(A[i][j] - f * A[rank][j]);
            rhs[i] = md(rhs[i] - f * rhs[rank]);
        }
        lead[rank] = col;
        rank++;
        if (rank == R) break;
    }
    for (int i = rank; i < R; i++)
        if (rhs[i]) return {};
    vector<int> c(C, 0);
    for (int i = 0; i < rank; i++) c[lead[i]] = rhs[i];
    // Distinguish success from failure: empty vector means inconsistent.
    // A valid all-zero solution is possible only if rhs reduced to 0; prepend a sentinel via size.
    // Callers only test emptiness, so encode the zero solution as a non-empty vector of length C.
    if (C == 0) return {0};
    return c;
}

static int type_index(const vector<Type> &ts, int a, int b) {
    for (int i = 0; i < (int)ts.size(); i++)
        if (ts[i].a == a && ts[i].b == b) return i;
    return -1;
}

static int check_dual_sym(int n, int K, int w, const vector<int> &ctype) {
    auto ts = orbit_types(n, K, w);
    if ((int)ctype.size() != (int)ts.size()) return 0;
    u32 Amask = (w == 32) ? 0xffffffffu : ((w == 0) ? 0u : ((1u << w) - 1u));
    // Precompute C(u,a) mod 3
    vector<vector<int>> C3(n + 1, vector<int>(K + 1, 0));
    for (int u = 0; u <= n; u++) {
        C3[u][0] = 1;
        for (int a = 1; a <= K && a <= u; a++) C3[u][a] = md(C3[u - 1][a - 1] + C3[u - 1][a]);
    }
    auto Q_of = [&](int u, int v) {
        int Q = 0;
        for (int i = 0; i < (int)ts.size(); i++) {
            int a = ts[i].a, b = ts[i].b;
            if (a > u || b > v) continue;
            int term = md(ctype[i] * C3[u][a]);
            term = md(term * C3[v][b]);
            Q = md(Q + term);
        }
        return Q;
    };
    // Moments of representative monomials, one per type.
    vector<int> mom(ts.size(), 0);
    int total = 0;
    u32 L = 1u << n;
    vector<u32> reps(ts.size());
    for (int i = 0; i < (int)ts.size(); i++) {
        u32 S = 0;
        for (int t = 0; t < ts[i].a; t++) S |= 1u << t;
        for (int t = 0; t < ts[i].b; t++) S |= 1u << (w + t);
        reps[i] = S;
    }
    int T = (int)ts.size();
#ifdef _OPENMP
    int nt = omp_get_max_threads();
    vector<int> tot_loc(nt, 0);
    vector<vector<int>> mom_loc(nt, vector<int>(T, 0));
#pragma omp parallel
    {
        int tid = omp_get_thread_num();
        int local_tot = 0;
        vector<int> local_mom(T, 0);
#pragma omp for schedule(static)
        for (u32 x = 1; x < L; x++) {
            if (wt(x) % 4) continue;
            int u = wt(x & Amask);
            int v = wt(x) - u;
            int Q = Q_of(u, v);
            int mu = md(((u & 1) ? 2 : 1) * Q);
            local_tot = md(local_tot + mu);
            for (int i = 0; i < T; i++)
                if ((x & reps[i]) == reps[i]) local_mom[i] = md(local_mom[i] + mu);
        }
        tot_loc[tid] = local_tot;
        mom_loc[tid] = std::move(local_mom);
    }
    for (int t = 0; t < nt; t++) {
        total = md(total + tot_loc[t]);
        for (int i = 0; i < T; i++) mom[i] = md(mom[i] + mom_loc[t][i]);
    }
#else
    for (u32 x = 1; x < L; x++) {
        if (wt(x) % 4) continue;
        int u = wt(x & Amask);
        int v = wt(x) - u;
        int Q = Q_of(u, v);
        int mu = md(((u & 1) ? 2 : 1) * Q);
        total = md(total + mu);
        for (int i = 0; i < T; i++)
            if ((x & reps[i]) == reps[i]) mom[i] = md(mom[i] + mu);
    }
#endif
    if (total == 0) return 0;
    for (int i = 1; i < (int)mom.size(); i++)
        if (mom[i]) return 0;
    if (mom[0] != total) return 0;
    return total;
}

static int symmetric_separator_degree(int n, int kmax) {
    // Search invariant F3 separator: c0=1, sum_{k=0}^d c_k C(w,k) = 0 for w=4,8,...,<=n.
    for (int d = 0; d <= kmax; d++) {
        int vars = d + 1;
        vector<int> weights;
        for (int w = 4; w <= n; w += 4) weights.push_back(w);
        int rows = (int)weights.size();
        vector<vector<int>> A(rows, vector<int>(vars, 0));
        vector<int> rhs(rows, 0);
        for (int i = 0; i < rows; i++) {
            int w = weights[i];
            // C(w,0)=1, so c0 + ... = 0 => remaining = -1 = 2, and we set c0=1 so rhs = 2
            A[i][0] = 1;
            for (int k = 1; k <= d && k <= w; k++) A[i][k] = md(binom_ll(w, k));
            rhs[i] = 0;
        }
        // Force c0 = 1 by substituting: move to rhs
        for (int i = 0; i < rows; i++) {
            rhs[i] = md(rhs[i] - A[i][0]);  // A c = 0, c0=1 => A' c' = -1 = 2? Wait A row is sum c_k C = 0
            // sum_{k>=1} c_k C(w,k) = -c0 = 2
            rhs[i] = 2;
        }
        if (d == 0) {
            bool ok = true;
            for (int w : weights)
                if (1 != 0) ok = false;  // constant 1 never vanishes
            if (weights.empty()) return 0;
            (void)ok;
            continue;
        }
        vector<vector<int>> B(rows, vector<int>(d, 0));
        for (int i = 0; i < rows; i++)
            for (int k = 1; k <= d; k++) B[i][k - 1] = A[i][k];
        auto sol = solve_small(B, rhs);
        if (!sol.empty()) return d;
        // solve_small returns empty on inconsistency OR on success with all-zero? 
        // If solution is the zero vector, rhs must have been 0, but rhs is 2. Empty means fail.
        // BUT solve_small returns empty vector on inconsistency; a valid solution could theoretically
        // be distinguished... if d>=1, solution length d >=1, empty means fail. Good.
    }
    return kmax + 1;
}

// ---------- hill climb ----------
static string random_cubic(int n, uint32_t seed) {
    mt19937 rng(seed);
    vector<int> anf(1 << n, 0);
    vector<int> tops;
    for (int m = 1; m < (1 << n); m++) {
        if (wt(m) <= 3) {
            anf[m] = rng() & 1;
            if (wt(m) == 3) tops.push_back(m);
        }
    }
    bool any = false;
    for (int t : tops) any |= anf[t];
    if (!any && !tops.empty()) anf[tops[rng() % tops.size()]] = 1;
    anf_to_truth(n, anf);
    return bits_of(anf);
}

static int count_a6b_fails(int n, int K, const string &q, int *o_gt_out) {
    auto jobs = family_a6b(n);
    auto hit = scan_jobs(n, K, q, jobs, false, false, false);
    if (hit.pivot) {
        if (o_gt_out) *o_gt_out = 1;
        return hit.failed;
    }
    EvalInfo ev = eval_rank(n, K, q);
    if (o_gt_out) *o_gt_out = ev.o_gt;
    if (!ev.o_gt) return -1;
    return hit.failed;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
#ifdef _OPENMP
    omp_set_num_threads(min(4, omp_get_max_threads()));
#endif
    if (argc < 2) {
        fprintf(stderr, "usage: engine <cmd> ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "family") {
        string name = argv[2];
        int n = atoi(argv[3]);
        int r = argc >= 5 ? atoi(argv[4]) : 1;
        cout << make_family(name, n, r) << "\n";
        return 0;
    }
    if (cmd == "eval") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        auto ev = eval_rank(n, K, q);
        printf("EVAL n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d deg=%d\n",
               n, K, ev.M, ev.zeros, ev.rankE, ev.o_gt, anf_degree(n, q));
        return 0;
    }
    if (cmd == "scan") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string mode = argc >= 5 ? argv[4] : "early";
        int do_eval = argc >= 6 ? atoi(argv[5]) : 1;
        string q = read_q(n);
        auto a6b = family_a6b(n);
        bool full = (mode == "full" || mode == "a6b");
        bool stop = (mode == "early");
        auto hit = scan_jobs(n, K, q, a6b, true, stop && !full, false);
        int w2_tested = 0, w2_failed = 0, w2_pivot = 0;
        u32 w2_alpha = 0;
        vector<int> w2_coeff;
        string w2_tag;
        if (!hit.pivot || mode == "full") {
            auto w2 = family_w2(n);
            auto h2 = scan_jobs(n, K, q, w2, true, mode != "full", false);
            w2_tested = h2.tested;
            w2_failed = h2.failed;
            w2_pivot = h2.pivot;
            w2_alpha = h2.win_alpha;
            w2_coeff = h2.coeff;
            w2_tag = h2.win_tag;
        }
        int any = hit.pivot || w2_pivot;
        EvalInfo ev{M_of(n, K), -1, any ? 1 : -1, -1};
        if (do_eval || !any) ev = eval_rank(n, K, q);
        printf("SCAN n=%d K=%d M=%d zeros=%d rankE=%d o_gt=%d a6b_tested=%d a6b_failed=%d "
               "a6b_pivot=%d a6b_alpha=%u a6b_tag=%s w2_tested=%d w2_failed=%d w2_pivot=%d "
               "w2_alpha=%u any=%d\n",
               n, K, ev.M, ev.zeros, ev.rankE, ev.o_gt, hit.tested, hit.failed, hit.pivot,
               hit.win_alpha, hit.win_tag.empty() ? "-" : hit.win_tag.c_str(), w2_tested, w2_failed,
               w2_pivot, w2_alpha, any);
        if (hit.pivot && !hit.coeff.empty()) {
            printf("DUAL a6b %u", hit.win_alpha);
            for (int v : hit.coeff) printf(" %d", v);
            printf("\n");
        } else if (w2_pivot && !w2_coeff.empty()) {
            printf("DUAL w2 %u", w2_alpha);
            for (int v : w2_coeff) printf(" %d", v);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "e123sym") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int w = argc >= 5 ? atoi(argv[4]) : -1;
        int w0 = (w < 0) ? 0 : w;
        int w1 = (w < 0) ? n : w;
        int win_w = -1;
        vector<int> win_c;
        vector<Type> win_ts;
        for (int ww = w0; ww <= w1; ww++) {
            auto C = compressed_gram(n, K, ww);
            int R = (int)C.size();
            vector<int> rhs(R, 0);
            rhs[0] = 1;
            auto sol = solve_small(C, rhs);
            int piv = sol.empty() ? 0 : 1;
            int mass = -1;
            if (piv && win_w < 0) {
                mass = check_dual_sym(n, K, ww, sol);
                if (!mass) {
                    fprintf(stderr, "sym dual failed n=%d K=%d w=%d\n", n, K, ww);
                    exit(2);
                }
                win_w = ww;
                win_c = sol;
                win_ts = orbit_types(n, K, ww);
            }
            printf("E123SYM n=%d K=%d w=%d types=%d pivot=%d mass=%d\n", n, K, ww, R, piv, mass);
        }
        int osym = symmetric_separator_degree(n, min(n, K + 3));
        printf("E123SUM n=%d K=%d win_w=%d o_sym=%d\n", n, K, win_w, osym);
        if (win_w >= 0) {
            printf("SYMDUAL %d %d", win_w, (int)win_c.size());
            for (int i = 0; i < (int)win_ts.size(); i++)
                printf(" %d %d %d", win_ts[i].a, win_ts[i].b, win_c[i]);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "osym") {
        int n = atoi(argv[2]);
        int kmax = argc >= 4 ? atoi(argv[3]) : n;
        int d = symmetric_separator_degree(n, kmax);
        printf("OSYM n=%d o_sym=%d\n", n, d);
        return 0;
    }
    if (cmd == "checkdual") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        u32 alpha = (u32)strtoul(argv[4], nullptr, 10);
        string q = read_q(n);
        auto cols = monomials(n, K);
        vector<int> c(cols.size());
        for (int i = 0; i < (int)cols.size(); i++) {
            if (!(cin >> c[i])) return 1;
            c[i] = md(c[i]);
        }
        int mass = check_dual_full(n, K, q, alpha, c);
        printf("CHECKDUAL ok=%d mass=%d\n", mass ? 1 : 0, mass);
        return mass ? 0 : 2;
    }
    if (cmd == "checksym") {
        int n = atoi(argv[2]), K = atoi(argv[3]), w = atoi(argv[4]);
        auto ts = orbit_types(n, K, w);
        vector<int> c(ts.size());
        for (int i = 0; i < (int)ts.size(); i++) {
            if (!(cin >> c[i])) return 1;
            c[i] = md(c[i]);
        }
        int mass = check_dual_sym(n, K, w, c);
        printf("CHECKSYM ok=%d mass=%d types=%d\n", mass ? 1 : 0, mass, (int)ts.size());
        return mass ? 0 : 2;
    }
    if (cmd == "selftest") {
        int n = atoi(argv[2]), K = atoi(argv[3]), w = atoi(argv[4]);
        string q = fam_e123(n);
        u32 alpha = (w == 0) ? 0u : ((1u << w) - 1u);
        auto cols = monomials(n, K);
        vector<int> mom;
        zeta_moments(n, q, alpha, mom);
        vector<Row> G;
        build_gram(cols, mom, G);
        auto cfull = solve_pivot(G);
        int full_piv = cfull.empty() ? 0 : 1;
        auto C = compressed_gram(n, K, w);
        vector<int> rhs(C.size(), 0);
        rhs[0] = 1;
        auto csym = solve_small(C, rhs);
        int sym_piv = csym.empty() ? 0 : 1;
        int mass = 0;
        if (sym_piv) mass = check_dual_sym(n, K, w, csym);
        printf("SELFTEST n=%d K=%d w=%d full_pivot=%d sym_pivot=%d mass=%d match=%d\n",
               n, K, w, full_piv, sym_piv, mass, full_piv == sym_piv);
        return full_piv == sym_piv ? 0 : 2;
    }
    if (cmd == "hill") {
        int n = atoi(argv[2]), K = atoi(argv[3]), steps = atoi(argv[4]);
        uint32_t seed = argc >= 6 ? (uint32_t)strtoul(argv[5], nullptr, 10) : 1;
        string start = argc >= 7 ? argv[6] : "rand";
        string q;
        if (start == "bent") q = fam_bent_plus_cubic(n);
        else if (start == "lowcube") q = fam_lowcube(n);
        else if (start == "block") q = fam_block_bbr(n);
        else if (start == "lowrank1") q = fam_lowrank(n, 1);
        else if (start == "lowrank2") q = fam_lowrank(n, 2);
        else q = random_cubic(n, seed);

        int o_gt = 0;
        int best_fail = count_a6b_fails(n, K, q, &o_gt);
        string best_q = q;
        if (best_fail < 0) {
            // force a high-o start
            q = fam_bent_plus_cubic(n);
            best_fail = count_a6b_fails(n, K, q, &o_gt);
            best_q = q;
        }
        mt19937 rng(seed ^ 0x9e3779b9);
        vector<int> mons;
        for (int m = 1; m < (1 << n); m++)
            if (wt(m) <= 3) mons.push_back(m);
        int a6b_size = (int)family_a6b(n).size();
        printf("HILLSTART n=%d K=%d fails=%d/%d o_gt=%d\n", n, K, best_fail, a6b_size, o_gt);
        for (int step = 0; step < steps; step++) {
            auto anf = truth_to_anf(n, best_q);
            int m = mons[rng() % mons.size()];
            anf[m] ^= 1;
            bool cubic = false;
            for (int t : mons)
                if (wt(t) == 3 && anf[t]) cubic = true;
            if (!cubic) continue;
            vector<int> truth = anf;
            anf_to_truth(n, truth);
            string cand = bits_of(truth);
            int og = 0;
            int fails = count_a6b_fails(n, K, cand, &og);
            if (fails < 0) continue;
            if (fails > best_fail || (fails == best_fail && (rng() % 5 == 0))) {
                best_fail = fails;
                best_q = cand;
                printf("HILL step=%d fails=%d/%d\n", step, best_fail, a6b_size);
                fflush(stdout);
            }
            if (best_fail == a6b_size) break;
        }
        int og = 0;
        auto ev = eval_rank(n, K, best_q);
        auto jobs = family_a6b(n);
        auto hit = scan_jobs(n, K, best_q, jobs, true, false, false);
        auto h2 = scan_jobs(n, K, best_q, family_w2(n), true, true, false);
        printf("HILLBEST n=%d K=%d fails=%d/%d o_gt=%d rankE=%d a6b_pivot=%d w2_pivot=%d w2_alpha=%u deg=%d\n",
               n, K, hit.failed, hit.tested, ev.o_gt, ev.rankE, hit.pivot, h2.pivot, h2.win_alpha,
               anf_degree(n, best_q));
        printf("QBITS %s\n", best_q.c_str());
        if (hit.pivot && !hit.coeff.empty()) {
            printf("DUAL a6b %u", hit.win_alpha);
            for (int v : hit.coeff) printf(" %d", v);
            printf("\n");
        } else if (h2.pivot && !h2.coeff.empty()) {
            printf("DUAL w2 %u", h2.win_alpha);
            for (int v : h2.coeff) printf(" %d", v);
            printf("\n");
        }
        (void)og;
        return 0;
    }
    if (cmd == "a6bfails") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        int og = 0;
        int fails = count_a6b_fails(n, K, q, &og);
        printf("A6BFAILS n=%d K=%d fails=%d o_gt=%d\n", n, K, fails, og);
        return 0;
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
