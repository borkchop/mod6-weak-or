// Wave 11D: minimum leak count and shell-reweighted rho.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave11d_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using u64 = uint64_t;
using Word = uint64_t;

static int wt(unsigned x) { return __builtin_popcount(x); }
static int md3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static string read_line() {
    string s;
    if (!getline(cin, s)) return "";
    if (!s.empty() && s.back() == '\r') s.pop_back();
    return s;
}

static string read_q(int n) {
    string q = read_line();
    if ((int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad q table n=%d size=%zu\n", n, q.size());
        exit(2);
    }
    return q;
}

static string read_p_optional(int n) {
    string p = read_line();
    if (p.empty()) return "";
    if ((int)p.size() != (1 << n)) {
        fprintf(stderr, "bad P table n=%d size=%zu\n", n, p.size());
        exit(2);
    }
    return p;
}

static string read_p(int n) {
    string p = read_line();
    if ((int)p.size() != (1 << n)) {
        fprintf(stderr, "bad P table n=%d size=%zu\n", n, p.size());
        exit(2);
    }
    for (char c : p)
        if (c < '0' || c > '2') {
            fprintf(stderr, "bad P digit\n");
            exit(2);
        }
    return p;
}

static vector<int> parse_P(const string &P) {
    vector<int> v(P.size());
    for (size_t i = 0; i < P.size(); i++) v[i] = P[i] - '0';
    return v;
}

static string dump_P(const vector<int> &P) {
    string s(P.size(), '0');
    for (size_t i = 0; i < P.size(); i++) s[i] = char('0' + P[i]);
    return s;
}

// -------------------- origin interpolator --------------------
static int choose3[29][29];
static void init_choose() {
    for (int n = 0; n <= 28; ++n) {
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
static void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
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
static void transform3(vector<int> &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) v[x] = (v[x] + sign * v[x ^ b]) % 3;
}

static vector<int> solve_sep(int n, const string &q, int k) {
    const int M = 1 << n;
    vector<int> index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && q[u] == '1') {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    vector<int> leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[29] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt(x) != w || q[x] == '1') continue;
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
    vector<int> values(M);
    values[0] = 1;
    for (int i = last - 1; i >= 0 && wt(col[i]) == 1; --i) {
        if (!leading[i]) {
            values[col[i]] = 1;
            break;
        }
    }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j) s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform3(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt(x) > k) values[x] = 0;
    transform3(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (q[x] == '0' && values[x]) return {};
    return values;
}

static int f3_degree_vals(vector<int> c, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) c[x] = md3(c[x] - c[x ^ bit]);
    }
    int deg = -1;
    for (int m = 0; m < (1 << n); m++)
        if (c[m]) deg = max(deg, wt(m));
    return deg;
}

static int cmd_interp(int n) {
    string q = read_q(n);
    auto t0 = chrono::steady_clock::now();
    int o = -1;
    vector<int> sep;
    for (int k = 1; k <= n; k++) {
        sep = solve_sep(n, q, k);
        if (!sep.empty()) {
            o = k;
            break;
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (o < 0) {
        printf("INTERP n=%d o=-1 time=%.3f\n", n, sec);
        return 1;
    }
    int deg = f3_degree_vals(sep, n);
    printf("INTERP n=%d o=%d deg=%d time=%.3f\n", n, o, deg, sec);
    for (int v : sep) putchar('0' + v);
    putchar('\n');
    return 0;
}

static int cmd_tryk(int n, int k) {
    string q = read_q(n);
    auto sep = solve_sep(n, q, k);
    printf("TRYK n=%d k=%d ok=%d\n", n, k, sep.empty() ? 0 : 1);
    return 0;
}

// -------------------- ANF helpers --------------------
static vector<int> monomials_upto(int n, int K) {
    vector<int> cols;
    for (int m = 1; m < (1 << n); m++)
        if (wt(m) <= K) cols.push_back(m);
    return cols;
}

static void eval_from_anf(const vector<int> &anf, int n, vector<int> &vals) {
    vals = anf;
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) vals[x] = md3(vals[x] + vals[x ^ bit]);
    }
}

static void anf_from_vals(vector<int> &c, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) c[x] = md3(c[x] - c[x ^ bit]);
    }
}

static void add_monomial(vector<int> &P, int n, int mask, int delta) {
    if (!delta) return;
    int M = 1 << n;
    int free = (M - 1) ^ mask;
    for (int sub = free;; sub = (sub - 1) & free) {
        int x = sub | mask;
        P[x] = md3(P[x] + delta);
        if (sub == 0) break;
    }
}

static void force_origin(vector<int> &anf, vector<int> &P, int n) {
    if (P[0] == 1) {
        anf[0] = 1;
        return;
    }
    if (P[0] == 2) {
        for (int x = 0; x < (1 << n); x++) P[x] = md3(2 * P[x]);
        anf_from_vals(anf = P, n);
        anf[0] = 1;
        return;
    }
    anf[0] = 1;
    for (int x = 0; x < (1 << n); x++) P[x] = md3(P[x] + 1);
}

struct LeakStats {
    int leaks_z = 0, leaks_1 = 0, supp = 0, zeros = 0, ones = 0, p0 = 0, deg = -1;
    double mu = 0, rho = 0;
};

static LeakStats leak_stats(const vector<int> &P, const string &q, int n, bool with_deg) {
    int M = 1 << n;
    LeakStats s;
    s.p0 = P[0];
    long long sum_phi = 0, sum_chi_phi = 0, sum_chi = 0;
    for (int x = 0; x < M; x++) {
        int pv = P[x];
        int phi = (pv * pv) % 3;
        int chi = (q[x] == '0') ? 1 : -1;
        sum_phi += phi;
        sum_chi_phi += chi * phi;
        sum_chi += chi;
        if (pv) s.supp++;
        if (q[x] == '0') {
            s.zeros++;
            if (x && pv) s.leaks_z++;
        } else {
            s.ones++;
            if (pv) s.leaks_1++;
        }
    }
    s.mu = (double)sum_phi / M;
    double bias = (double)sum_chi / M;
    double e = (double)sum_chi_phi / M;
    s.rho = (s.mu > 0) ? fabs(e - s.mu * bias) / s.mu : -1.0;
    if (with_deg) s.deg = f3_degree_vals(P, n);
    return s;
}

static int cmd_measure(int n) {
    string q = read_q(n);
    string Ps = read_p(n);
    auto P = parse_P(Ps);
    LeakStats s = leak_stats(P, q, n, true);
    int sep = (s.p0 != 0 && s.leaks_z == 0) ? 1 : 0;
    printf("MEAS n=%d deg=%d p0=%d sep=%d leaks_z=%d leaks_1=%d supp=%d zeros=%d ones=%d "
           "mu=%.12g rho=%.12g\n",
           n, s.deg, s.p0, sep, s.leaks_z, s.leaks_1, s.supp, s.zeros, s.ones, s.mu, s.rho);
    return 0;
}

// -------------------- exact K=1 min leak --------------------
static int cmd_exactmin1(int n) {
    string q = read_q(n);
    int M = 1 << n;
    auto t0 = chrono::steady_clock::now();
    int best = M + 1;
    vector<int> bestP(M, 1);
    long long total = 1;
    for (int i = 0; i < n; i++) total *= 3;

    if ((n % 2) == 0 && n <= 16) {
        int h = n / 2, H = 1 << h;
        int nL = 1;
        for (int i = 0; i < h; i++) nL *= 3;
        vector<int> sL(nL * H), sR(nL * H);
        auto decode = [&](int idx, vector<int> &coeff) {
            for (int i = 0; i < h; i++) {
                coeff[i] = idx % 3;
                idx /= 3;
            }
        };
        vector<int> coeff(h);
        for (int idx = 0; idx < nL; idx++) {
            decode(idx, coeff);
            for (int x = 0; x < H; x++) {
                int v = 0;
                for (int i = 0; i < h; i++)
                    if (x & (1 << i)) v += coeff[i];
                sL[idx * H + x] = v % 3;
                sR[idx * H + x] = v % 3;
            }
        }
        vector<int> zcnt(nL * 3 * H);
        for (int aL = 0; aL < nL; aL++) {
            for (int r = 0; r < 3; r++) {
                for (int xR = 0; xR < H; xR++) {
                    int zc = 0;
                    for (int xL = 0; xL < H; xL++) {
                        if (sL[aL * H + xL] != r) continue;
                        int x = xL | (xR << h);
                        if (x && q[x] == '0') zc++;
                    }
                    zcnt[(aL * 3 + r) * H + xR] = zc;
                }
            }
        }
        int nthreads = 1;
#ifdef _OPENMP
        nthreads = omp_get_max_threads();
#endif
        vector<int> localBest(nthreads, M + 1);
        vector<int> localAL(nthreads, 0), localAR(nthreads, 0);
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            int tid = 0;
#ifdef _OPENMP
            tid = omp_get_thread_num();
#endif
            int begin = nL * tid / nthreads;
            int end = nL * (tid + 1) / nthreads;
            for (int aL = begin; aL < end; aL++) {
                for (int aR = 0; aR < nL; aR++) {
                    int leaks = 0;
                    for (int xR = 0; xR < H; xR++) {
                        int sr = sR[aR * H + xR];
                        for (int r = 0; r < 3; r++) {
                            int pv = (1 + r + sr) % 3;
                            if (pv) leaks += zcnt[(aL * 3 + r) * H + xR];
                        }
                    }
                    if (leaks < localBest[tid]) {
                        localBest[tid] = leaks;
                        localAL[tid] = aL;
                        localAR[tid] = aR;
                    }
                }
            }
        }
        int ba = 0, br = 0;
        for (int t = 0; t < nthreads; t++) {
            if (localBest[t] < best) {
                best = localBest[t];
                ba = localAL[t];
                br = localAR[t];
            }
        }
        vector<int> cL(h), cR(h);
        decode(ba, cL);
        decode(br, cR);
        for (int x = 0; x < M; x++) {
            int v = 1;
            for (int i = 0; i < h; i++) {
                if (x & (1 << i)) v += cL[i];
                if (x & (1 << (i + h))) v += cR[i];
            }
            bestP[x] = v % 3;
        }
    } else {
        vector<int> a(n, 0), P(M, 1);
        auto eval = [&]() {
            int leaks = 0;
            for (int x = 1; x < M; x++)
                if (q[x] == '0' && P[x]) leaks++;
            return leaks;
        };
        for (long long idx = 0; idx < total; idx++) {
            long long t = idx;
            for (int i = 0; i < n; i++) {
                a[i] = (int)(t % 3);
                t /= 3;
            }
            for (int x = 0; x < M; x++) {
                int v = 1, y = x, i = 0;
                while (y) {
                    if (y & 1) v += a[i];
                    y >>= 1;
                    i++;
                }
                P[x] = v % 3;
            }
            int leaks = eval();
            if (leaks < best) {
                best = leaks;
                bestP = P;
            }
        }
    }
    LeakStats s = leak_stats(bestP, q, n, true);
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("EXACTMIN1 n=%d total=%lld leaks_z=%d leaks_1=%d supp=%d mu=%.12g rho=%.12g time=%.3f\n",
           n, total, s.leaks_z, s.leaks_1, s.supp, s.mu, s.rho, sec);
    printf("%s\n", dump_P(bestP).c_str());
    return 0;
}

// -------------------- greedy max-vanish over F3 --------------------
static bool greedy_max_vanish(int n, int K, const string &q, mt19937 &rng, vector<int> &outP,
                              int trials) {
    auto cols = monomials_upto(n, K);
    int D = (int)cols.size();
    if (D == 0 || D > 420) return false;
    int M = 1 << n;
    vector<int> Z;
    for (int x = 1; x < M; x++)
        if (q[x] == '0') Z.push_back(x);
    int best = M + 1;
    vector<int> bestP;
    for (int trial = 0; trial < trials; trial++) {
        shuffle(Z.begin(), Z.end(), rng);
        vector<vector<int>> piv(D, vector<int>(D + 1, 0));
        vector<char> has(D, 0);
        int rank = 0;
        for (int x : Z) {
            vector<int> row(D + 1, 0);
            for (int j = 0; j < D; j++)
                if ((x & cols[j]) == cols[j]) row[j] = 1;
            row[D] = 2; // 1 + <c, mono(x)> = 0 => <c,mono> = 2
            for (int c = 0; c < D; c++)
                if (row[c] && has[c]) {
                    int f = row[c];
                    for (int j = c; j <= D; j++) row[j] = md3(row[j] - f * piv[c][j]);
                }
            int lead = -1;
            for (int c = 0; c < D; c++)
                if (row[c]) {
                    lead = c;
                    break;
                }
            if (lead < 0) {
                if (row[D] != 0) continue; // inconsistent, skip this zero
                continue;
            }
            int inv = row[lead];
            if (inv != 1)
                for (int j = lead; j <= D; j++) row[j] = md3(row[j] * inv);
            for (int c = 0; c < D; c++)
                if (has[c] && piv[c][lead]) {
                    int f = piv[c][lead];
                    for (int j = lead; j <= D; j++) piv[c][j] = md3(piv[c][j] - f * row[j]);
                }
            piv[lead] = row;
            has[lead] = 1;
            rank++;
            if (rank == D) break;
        }
        vector<int> coeff(D, 0);
        for (int i = D - 1; i >= 0; i--) {
            if (!has[i]) continue;
            int s = piv[i][D];
            for (int j = i + 1; j < D; j++) s = md3(s - piv[i][j] * coeff[j]);
            coeff[i] = s;
        }
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        for (int j = 0; j < D; j++) anf[cols[j]] = coeff[j];
        eval_from_anf(anf, n, P);
        force_origin(anf, P, n);
        LeakStats s = leak_stats(P, q, n, false);
        if (s.leaks_z < best) {
            best = s.leaks_z;
            bestP = P;
        }
    }
    if (bestP.empty()) return false;
    outP = bestP;
    return true;
}

// -------------------- min-leak search --------------------
struct MinChamp {
    int leaks = 1 << 30;
    vector<int> P;
    LeakStats st{};
};

static void consider_min(MinChamp &c, const vector<int> &P, const LeakStats &s) {
    if (s.p0 != 1) return;
    if (s.leaks_z < c.leaks || (s.leaks_z == c.leaks && s.supp < c.st.supp)) {
        c.leaks = s.leaks_z;
        c.P = P;
        c.st = s;
    }
}

struct IncLeak {
    vector<int> P;
    int leaks_z = 0, leaks_1 = 0, supp = 0;
    const string *q = nullptr;
    int n = 0;
    void rebuild(const vector<int> &src, const string &qq, int nn) {
        P = src;
        q = &qq;
        n = nn;
        leaks_z = leaks_1 = supp = 0;
        int M = 1 << n;
        for (int x = 0; x < M; x++) {
            if (P[x]) supp++;
            if (!P[x]) continue;
            if ((*q)[x] == '0') {
                if (x) leaks_z++;
            } else leaks_1++;
        }
    }
    void add(int mask, int delta) {
        if (!delta) return;
        int M = 1 << n;
        int free = (M - 1) ^ mask;
        for (int sub = free;; sub = (sub - 1) & free) {
            int x = sub | mask;
            int old = P[x];
            int neu = md3(old + delta);
            if (old && !neu) {
                supp--;
                if ((*q)[x] == '0') {
                    if (x) leaks_z--;
                } else leaks_1--;
            } else if (!old && neu) {
                supp++;
                if ((*q)[x] == '0') {
                    if (x) leaks_z++;
                } else leaks_1++;
            }
            P[x] = neu;
            if (sub == 0) break;
        }
    }
    LeakStats stats() const {
        LeakStats s;
        s.leaks_z = leaks_z;
        s.leaks_1 = leaks_1;
        s.supp = supp;
        s.p0 = P[0];
        s.zeros = 0;
        s.ones = 0;
        return s;
    }
};

static int cmd_minleak(int n, int K, int budget_ms, unsigned seed) {
    string q = read_q(n);
    string start_s = read_p_optional(n);
    int M = 1 << n;
    auto cols = monomials_upto(n, K);
    mt19937 rng(seed);
    auto t0 = chrono::steady_clock::now();
    auto elapsed_ms = [&]() {
        return chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
    };
    MinChamp champ;
    int evals = 0;
    IncLeak inc;
    auto considerP = [&](vector<int> &anf, vector<int> &P) {
        force_origin(anf, P, n);
        LeakStats s = leak_stats(P, q, n, false);
        evals++;
        consider_min(champ, P, s);
        inc.rebuild(P, q, n);
        return s;
    };
    auto load_start = [&](const vector<int> &Psrc, vector<int> &anf, vector<int> &P) {
        anf = Psrc;
        anf_from_vals(anf, n);
        for (int m = 0; m < M; m++)
            if (m && wt(m) > K) anf[m] = 0;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        force_origin(anf, P, n);
    };

    auto coord_descent = [&](vector<int> &anf, vector<int> &P, int passes) {
        considerP(anf, P);
        for (int pass = 0; pass < passes; pass++) {
            if (elapsed_ms() > budget_ms) return;
            int improved = 0;
            vector<int> order = cols;
            shuffle(order.begin(), order.end(), rng);
            for (int m : order) {
                int orig = anf[m];
                int localVal = orig, bestHit = inc.leaks_z, bestSupp = inc.supp;
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    anf[m] = v;
                    inc.add(m, md3(v - orig));
                    LeakStats s = inc.stats();
                    evals++;
                    consider_min(champ, inc.P, s);
                    if (s.leaks_z < bestHit || (s.leaks_z == bestHit && s.supp < bestSupp)) {
                        bestHit = s.leaks_z;
                        bestSupp = s.supp;
                        localVal = v;
                    }
                    inc.add(m, md3(orig - v));
                    anf[m] = orig;
                }
                if (localVal != orig) {
                    anf[m] = localVal;
                    inc.add(m, md3(localVal - orig));
                    improved = 1;
                }
            }
            P = inc.P;
            if (!improved) break;
        }
        considerP(anf, P);
    };

    auto anneal = [&](vector<int> &anf, vector<int> &P, int steps, double t_hot) {
        LeakStats cur = considerP(anf, P);
        double T = t_hot;
        for (int s = 0; s < steps; s++) {
            if (elapsed_ms() > budget_ms) return;
            int m = cols[rng() % cols.size()];
            int orig = anf[m];
            int v = (orig + 1 + (int)(rng() % 2)) % 3;
            anf[m] = v;
            inc.add(m, md3(v - orig));
            LeakStats nxt = inc.stats();
            evals++;
            consider_min(champ, inc.P, nxt);
            double d = (double)(nxt.leaks_z - cur.leaks_z);
            bool accept = d <= 0 || (T > 1e-12 && (rng() / double(rng.max())) < exp(-d / T));
            if (accept) cur = nxt;
            else {
                inc.add(m, md3(orig - v));
                anf[m] = orig;
            }
            P = inc.P;
            T *= 0.9993;
        }
    };

    auto tabu = [&](vector<int> &anf, vector<int> &P, int steps, int tenure) {
        considerP(anf, P);
        vector<int> last(M, -1000000);
        for (int s = 0; s < steps; s++) {
            if (elapsed_ms() > budget_ms) return;
            int bestHit = 1 << 30, bestM = -1, bestV = -1, bestSupp = 1 << 30;
            int samples = min((int)cols.size(), n <= 12 ? (int)cols.size() : 80);
            for (int t = 0; t < samples; t++) {
                int m = (samples == (int)cols.size()) ? cols[t] : cols[rng() % cols.size()];
                int orig = anf[m];
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    anf[m] = v;
                    inc.add(m, md3(v - orig));
                    LeakStats nxt = inc.stats();
                    evals++;
                    consider_min(champ, inc.P, nxt);
                    bool forbidden = (s - last[m] < tenure) && nxt.leaks_z >= champ.leaks;
                    if (!forbidden && (nxt.leaks_z < bestHit ||
                                       (nxt.leaks_z == bestHit && nxt.supp < bestSupp))) {
                        bestHit = nxt.leaks_z;
                        bestSupp = nxt.supp;
                        bestM = m;
                        bestV = v;
                    }
                    inc.add(m, md3(orig - v));
                    anf[m] = orig;
                }
            }
            if (bestM < 0) break;
            int orig = anf[bestM];
            anf[bestM] = bestV;
            inc.add(bestM, md3(bestV - orig));
            P = inc.P;
            last[bestM] = s;
        }
        considerP(anf, P);
    };

    auto pair_opt = [&](vector<int> &anf, vector<int> &P, int trials) {
        considerP(anf, P);
        if (cols.size() < 2) return;
        for (int t = 0; t < trials; t++) {
            if (elapsed_ms() > budget_ms) return;
            int m1 = cols[rng() % cols.size()];
            int m2 = cols[rng() % cols.size()];
            if (m1 == m2) continue;
            int o1 = anf[m1], o2 = anf[m2];
            int b1 = o1, b2 = o2, best = inc.leaks_z, bestSupp = inc.supp;
            int baseHit = best, baseSupp = bestSupp;
            for (int v1 = 0; v1 < 3; v1++)
                for (int v2 = 0; v2 < 3; v2++) {
                    if (v1 == o1 && v2 == o2) continue;
                    if (v1 != anf[m1]) {
                        inc.add(m1, md3(v1 - anf[m1]));
                        anf[m1] = v1;
                    }
                    if (v2 != anf[m2]) {
                        inc.add(m2, md3(v2 - anf[m2]));
                        anf[m2] = v2;
                    }
                    LeakStats s = inc.stats();
                    evals++;
                    consider_min(champ, inc.P, s);
                    if (s.leaks_z < best || (s.leaks_z == best && s.supp < bestSupp)) {
                        best = s.leaks_z;
                        bestSupp = s.supp;
                        b1 = v1;
                        b2 = v2;
                    }
                }
            if (b1 != anf[m1]) {
                inc.add(m1, md3(b1 - anf[m1]));
                anf[m1] = b1;
            }
            if (b2 != anf[m2]) {
                inc.add(m2, md3(b2 - anf[m2]));
                anf[m2] = b2;
            }
            if (best > baseHit || (best == baseHit && bestSupp >= baseSupp)) {
                if (anf[m1] != o1) {
                    inc.add(m1, md3(o1 - anf[m1]));
                    anf[m1] = o1;
                }
                if (anf[m2] != o2) {
                    inc.add(m2, md3(o2 - anf[m2]));
                    anf[m2] = o2;
                }
            }
            P = inc.P;
        }
    };

    // constant
    {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        coord_descent(anf, P, 6);
        anneal(anf, P, n <= 12 ? 5000 : 2000, 8.0);
        tabu(anf, P, n <= 10 ? 50 : 20, 7);
    }

    if (!start_s.empty()) {
        vector<int> src = parse_P(start_s), anf, P;
        load_start(src, anf, P);
        coord_descent(anf, P, 8);
        anneal(anf, P, n <= 12 ? 4000 : 1600, 6.0);
        pair_opt(anf, P, n <= 10 ? 100 : 40);
        vector<int> sanf = src;
        anf_from_vals(sanf, n);
        int dropped = 0;
        int top = f3_degree_vals(src, n);
        for (int m = 1; m < M && dropped < 32; m++) {
            if (wt(m) == top && sanf[m]) {
                vector<int> a2 = sanf;
                a2[m] = 0;
                for (int t = 0; t < M; t++)
                    if (t && wt(t) > K) a2[t] = 0;
                a2[0] = 1;
                vector<int> P2;
                eval_from_anf(a2, n, P2);
                force_origin(a2, P2, n);
                coord_descent(a2, P2, 3);
                dropped++;
                if (elapsed_ms() > budget_ms) break;
            }
        }
    }

    if (elapsed_ms() < budget_ms) {
        vector<int> gP;
        int trials = (n <= 8) ? 24 : (n <= 10 ? 12 : 6);
        if (greedy_max_vanish(n, K, q, rng, gP, trials)) {
            vector<int> anf = gP, P;
            anf_from_vals(anf, n);
            P = gP;
            coord_descent(anf, P, 4);
            anneal(anf, P, 1500, 5.0);
        }
    }

    int rst = 0;
    while (elapsed_ms() < budget_ms) {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        if (rst % 4 == 0 && !champ.P.empty()) {
            load_start(champ.P, anf, P);
            int flips = 1 + (int)(rng() % 5);
            for (int f = 0; f < flips; f++) {
                int m = cols[rng() % cols.size()];
                int orig = anf[m];
                int v = (int)(rng() % 3);
                anf[m] = v;
                add_monomial(P, n, m, md3(v - orig));
            }
            force_origin(anf, P, n);
        } else if (rst % 4 == 1 && !start_s.empty()) {
            load_start(parse_P(start_s), anf, P);
            int flips = 1 + (int)(rng() % 8);
            for (int f = 0; f < flips; f++) {
                int m = cols[rng() % cols.size()];
                int orig = anf[m];
                int v = (int)(rng() % 3);
                anf[m] = v;
                add_monomial(P, n, m, md3(v - orig));
            }
            force_origin(anf, P, n);
        } else {
            for (int m : cols) anf[m] = (int)(rng() % 3);
            eval_from_anf(anf, n, P);
        }
        coord_descent(anf, P, 5);
        if (rst % 2 == 0) anneal(anf, P, n <= 12 ? 2500 : 1000, 7.0);
        else tabu(anf, P, n <= 10 ? 20 : 8, 5);
        if (rst % 3 == 0) pair_opt(anf, P, n <= 10 ? 40 : 16);
        rst++;
        if (rst > 100000) break;
    }

    if (champ.P.empty()) {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        considerP(anf, P);
    }
    LeakStats s = leak_stats(champ.P, q, n, true);
    double sec = elapsed_ms() / 1000.0;
    printf("MINLEAK n=%d K=%d evals=%d leaks_z=%d leaks_1=%d supp=%d zeros=%d ones=%d "
           "mu=%.12g rho=%.12g deg=%d time=%.3f\n",
           n, K, evals, s.leaks_z, s.leaks_1, s.supp, s.zeros, s.ones, s.mu, s.rho, s.deg, sec);
    printf("%s\n", dump_P(champ.P).c_str());
    return 0;
}

// -------------------- shell-reweighted rho --------------------
static void fill_shell_w(const string &q, int n, vector<double> &wpt, double &bias) {
    int M = 1 << n;
    vector<int> mass(n + 1, 0), ones(n + 1, 0);
    for (int x = 0; x < M; x++) {
        int w = wt(x);
        mass[w]++;
        if (q[x] == '1') ones[w]++;
    }
    // If q is constant on shells, balance the two sides by shell mass.
    // Otherwise fall back to a global two-sided reweight that still uses shells
    // only as a carrier: each point keeps a positive weight.
    long long zc = 0, oc = 0;
    for (int x = 0; x < M; x++) {
        if (q[x] == '0') zc++;
        else oc++;
    }
    wpt.assign(M, 0.0);
    bool shell_const = true;
    for (int w = 0; w <= n; w++)
        if (mass[w] && ones[w] != 0 && ones[w] != mass[w]) shell_const = false;
    if (shell_const) {
        long long mass0 = 0, mass1 = 0;
        for (int w = 0; w <= n; w++) {
            if (!mass[w]) continue;
            if (ones[w] == 0) mass0 += mass[w];
            else mass1 += mass[w];
        }
        for (int x = 0; x < M; x++) {
            if (q[x] == '0') wpt[x] = 0.5 / (double)mass0;
            else wpt[x] = 0.5 / (double)mass1;
        }
    } else {
        for (int x = 0; x < M; x++) {
            if (q[x] == '0') wpt[x] = 0.5 / (double)zc;
            else wpt[x] = 0.5 / (double)oc;
        }
    }
    bias = 0;
    for (int x = 0; x < M; x++) bias += wpt[x] * ((q[x] == '0') ? 1.0 : -1.0);
}

struct ShellStats {
    double rho = -1, mu = 0, bias = 0, corr = 0;
    int leaks_z = 0, p0 = 0, sep = 0;
};

static ShellStats shell_stats(const vector<int> &P, const string &q, const vector<double> &wpt,
                              double bias) {
    int M = (int)P.size();
    double mu = 0, e = 0;
    int leaks = 0;
    for (int x = 0; x < M; x++) {
        int phi = (P[x] * P[x]) % 3;
        int chi = (q[x] == '0') ? 1 : -1;
        mu += wpt[x] * phi;
        e += wpt[x] * chi * phi;
        if (x && q[x] == '0' && P[x]) leaks++;
    }
    ShellStats s;
    s.mu = mu;
    s.bias = bias;
    s.corr = e;
    s.rho = (mu > 0) ? fabs(e - mu * bias) / mu : -1.0;
    s.leaks_z = leaks;
    s.p0 = P[0];
    s.sep = (P[0] != 0 && leaks == 0) ? 1 : 0;
    return s;
}

static int cmd_shellmeas(int n) {
    string q = read_q(n);
    string Ps = read_p(n);
    auto P = parse_P(Ps);
    vector<double> wpt;
    double bias;
    fill_shell_w(q, n, wpt, bias);
    ShellStats s = shell_stats(P, q, wpt, bias);
    int deg = f3_degree_vals(P, n);
    printf("SHELLMEAS n=%d deg=%d p0=%d sep=%d leaks_z=%d mu=%.12g rho=%.12g bias=%.12g "
           "corr=%.12g\n",
           n, deg, s.p0, s.sep, s.leaks_z, s.mu, s.rho, s.bias, s.corr);
    return 0;
}

static int binom_mod3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int nd = n % 3, kd = k % 3;
        if (kd > nd) return 0;
        int c = 1;
        for (int i = 0; i < kd; i++) c = c * (nd - i) / (i + 1);
        res = (res * c) % 3;
        n /= 3;
        k /= 3;
    }
    return res;
}

static void eval_sym(int n, const vector<int> &coeff, vector<int> &P) {
    int M = 1 << n;
    P.assign(M, 0);
    int K = (int)coeff.size() - 1;
    int val[32];
    for (int w = 0; w <= n; w++) {
        int v = 0;
        for (int k = 0; k <= K; k++) v = (v + coeff[k] * binom_mod3(w, k)) % 3;
        val[w] = v;
    }
    for (int x = 0; x < M; x++) P[x] = val[wt(x)];
}

static int cmd_shellsym(int n, int K) {
    string q = read_q(n);
    vector<double> wpt;
    double bias;
    fill_shell_w(q, n, wpt, bias);
    auto t0 = chrono::steady_clock::now();
    long long total = 1;
    for (int i = 0; i < K; i++) total *= 3;
    double best = -1;
    vector<int> bestC(K + 1, 0), bestP;
    ShellStats bestS;
    vector<int> coeff(K + 1, 0), P;
    coeff[0] = 1;
    for (long long idx = 0; idx < total; idx++) {
        long long t = idx;
        for (int k = 1; k <= K; k++) {
            coeff[k] = (int)(t % 3);
            t /= 3;
        }
        eval_sym(n, coeff, P);
        if (P[0] != 1) continue;
        ShellStats s = shell_stats(P, q, wpt, bias);
        if (s.sep) continue; // champions below degree o must be non-separators; still record if K>=o
        if (s.rho > best) {
            best = s.rho;
            bestC = coeff;
            bestP = P;
            bestS = s;
        }
    }
    // If every candidate was a separator (K >= o), rescan including separators.
    if (best < 0) {
        for (long long idx = 0; idx < total; idx++) {
            long long t = idx;
            for (int k = 1; k <= K; k++) {
                coeff[k] = (int)(t % 3);
                t /= 3;
            }
            eval_sym(n, coeff, P);
            ShellStats s = shell_stats(P, q, wpt, bias);
            if (s.rho > best) {
                best = s.rho;
                bestC = coeff;
                bestP = P;
                bestS = s;
            }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("SHELLSYM n=%d K=%d total=%lld rho=%.12g mu=%.12g sep=%d leaks_z=%d time=%.3f coeff=",
           n, K, total, bestS.rho, bestS.mu, bestS.sep, bestS.leaks_z, sec);
    for (int k = 0; k <= K; k++) printf("%d%s", bestC[k], k == K ? "\n" : ",");
    printf("%s\n", dump_P(bestP).c_str());
    return 0;
}

static int cmd_shellsearch(int n, int K, int budget_ms, unsigned seed) {
    string q = read_q(n);
    string start_s = read_p_optional(n);
    int M = 1 << n;
    vector<double> wpt;
    double bias;
    fill_shell_w(q, n, wpt, bias);
    auto cols = monomials_upto(n, K);
    mt19937 rng(seed);
    auto t0 = chrono::steady_clock::now();
    auto elapsed_ms = [&]() {
        return chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
    };
    double best = -1;
    vector<int> bestP;
    ShellStats bestS{};
    int evals = 0;
    auto consider = [&](vector<int> &anf, vector<int> &P) {
        force_origin(anf, P, n);
        ShellStats s = shell_stats(P, q, wpt, bias);
        evals++;
        if (s.sep == 0 && s.rho > best) {
            best = s.rho;
            bestP = P;
            bestS = s;
        }
        return s;
    };
    auto load_start = [&](const vector<int> &Psrc, vector<int> &anf, vector<int> &P) {
        anf = Psrc;
        anf_from_vals(anf, n);
        for (int m = 0; m < M; m++)
            if (m && wt(m) > K) anf[m] = 0;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        force_origin(anf, P, n);
    };
    auto coord = [&](vector<int> &anf, vector<int> &P, int passes) {
        consider(anf, P);
        int sample = (int)cols.size();
        if (n >= 20) sample = min(sample, n >= 23 ? 180 : 400);
        for (int pass = 0; pass < passes; pass++) {
            if (elapsed_ms() > budget_ms) return;
            int improved = 0;
            vector<int> order = cols;
            if (sample < (int)cols.size()) {
                shuffle(order.begin(), order.end(), rng);
                order.resize(sample);
            } else {
                shuffle(order.begin(), order.end(), rng);
            }
            for (int m : order) {
                int orig = anf[m];
                double localBest = shell_stats(P, q, wpt, bias).rho;
                int localVal = orig;
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    anf[m] = v;
                    add_monomial(P, n, m, md3(v - orig));
                    ShellStats s = shell_stats(P, q, wpt, bias);
                    evals++;
                    if (s.sep == 0 && s.rho > best) {
                        best = s.rho;
                        bestP = P;
                        bestS = s;
                    }
                    if (s.sep == 0 && s.rho > localBest + 1e-15) {
                        localBest = s.rho;
                        localVal = v;
                    }
                    add_monomial(P, n, m, md3(orig - v));
                    anf[m] = orig;
                }
                if (localVal != orig) {
                    anf[m] = localVal;
                    add_monomial(P, n, m, md3(localVal - orig));
                    improved = 1;
                }
            }
            if (!improved && sample == (int)cols.size()) break;
        }
    };
    auto anneal = [&](vector<int> &anf, vector<int> &P, int steps, double t_hot) {
        ShellStats cur = consider(anf, P);
        double T = t_hot;
        for (int s = 0; s < steps; s++) {
            if (elapsed_ms() > budget_ms) return;
            int m = cols[rng() % cols.size()];
            int orig = anf[m];
            int v = (orig + 1 + (int)(rng() % 2)) % 3;
            anf[m] = v;
            add_monomial(P, n, m, md3(v - orig));
            ShellStats nxt = shell_stats(P, q, wpt, bias);
            evals++;
            if (nxt.sep == 0 && nxt.rho > best) {
                best = nxt.rho;
                bestP = P;
                bestS = nxt;
            }
            double d = nxt.rho - cur.rho;
            bool accept = d >= 0 || (T > 1e-12 && (rng() / double(rng.max())) < exp(d / T));
            if (accept) cur = nxt;
            else {
                add_monomial(P, n, m, md3(orig - v));
                anf[m] = orig;
            }
            T *= 0.9994;
        }
    };

    {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        coord(anf, P, n >= 20 ? 2 : 4);
        anneal(anf, P, n >= 20 ? 400 : 2000, 0.05);
    }
    if (!start_s.empty()) {
        vector<int> anf, P;
        load_start(parse_P(start_s), anf, P);
        coord(anf, P, n >= 20 ? 3 : 5);
        anneal(anf, P, n >= 20 ? 500 : 2000, 0.04);
    }
    int rst = 0;
    while (elapsed_ms() < budget_ms) {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        if (rst % 3 == 0 && !bestP.empty()) {
            load_start(bestP, anf, P);
        } else if (rst % 3 == 1 && !start_s.empty()) {
            load_start(parse_P(start_s), anf, P);
            int flips = 1 + (int)(rng() % 6);
            for (int f = 0; f < flips; f++) {
                int m = cols[rng() % cols.size()];
                int orig = anf[m];
                int v = (int)(rng() % 3);
                anf[m] = v;
                add_monomial(P, n, m, md3(v - orig));
            }
            force_origin(anf, P, n);
        } else {
            int dens = (n >= 20) ? 8 : 1;
            for (int m : cols)
                if ((int)(rng() % dens) == 0) anf[m] = (int)(rng() % 3);
            eval_from_anf(anf, n, P);
        }
        coord(anf, P, n >= 20 ? 2 : 3);
        if (rst % 2 == 0) anneal(anf, P, n >= 20 ? 250 : 1200, 0.06);
        rst++;
        if (rst > 100000) break;
    }
    if (bestP.empty()) {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        consider(anf, P);
        if (bestP.empty()) {
            bestP = P;
            bestS = shell_stats(P, q, wpt, bias);
        }
    }
    int deg = f3_degree_vals(bestP, n);
    double sec = elapsed_ms() / 1000.0;
    printf("SHELLSEARCH n=%d K=%d evals=%d rho=%.12g mu=%.12g sep=%d leaks_z=%d deg=%d time=%.3f\n",
           n, K, evals, bestS.rho, bestS.mu, bestS.sep, bestS.leaks_z, deg, sec);
    printf("%s\n", dump_P(bestP).c_str());
    return 0;
}

static int cmd_bbr() {
    int coeff[6] = {1, 2, 1, 2, 1, 2};
    auto F = [&](int w) {
        int v = 0;
        for (int k = 0; k <= 5; k++) v = (v + coeff[k] * binom_mod3(w, k)) % 3;
        return v;
    };
    int ok = F(0) != 0;
    for (int w = 1; w <= 23; w++)
        if (w % 4 == 0 && F(w) != 0) ok = 0;
    printf("BBR ok=%d F0=%d\n", ok, F(0));
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    init_choose();
    if (argc < 2) {
        fprintf(stderr, "usage: engine interp|tryk|measure|exactmin1|minleak|shellmeas|shellsym|shellsearch|bbr\n");
        return 2;
    }
    string cmd = argv[1];
    if (cmd == "interp") return cmd_interp(atoi(argv[2]));
    if (cmd == "tryk") return cmd_tryk(atoi(argv[2]), atoi(argv[3]));
    if (cmd == "measure") return cmd_measure(atoi(argv[2]));
    if (cmd == "exactmin1") return cmd_exactmin1(atoi(argv[2]));
    if (cmd == "minleak") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int budget = argc >= 5 ? atoi(argv[4]) : 1500;
        unsigned seed = argc >= 6 ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        return cmd_minleak(n, K, budget, seed);
    }
    if (cmd == "shellmeas") return cmd_shellmeas(atoi(argv[2]));
    if (cmd == "shellsym") return cmd_shellsym(atoi(argv[2]), atoi(argv[3]));
    if (cmd == "shellsearch") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int budget = argc >= 5 ? atoi(argv[4]) : 1500;
        unsigned seed = argc >= 6 ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        return cmd_shellsearch(n, K, budget, seed);
    }
    if (cmd == "bbr") return cmd_bbr();
    fprintf(stderr, "unknown command %s\n", cmd.c_str());
    return 2;
}
