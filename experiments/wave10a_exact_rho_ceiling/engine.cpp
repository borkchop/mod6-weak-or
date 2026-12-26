// Wave 10A: exact/strong rho ceiling and Z/6Z exponential sums.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave10a_engine engine.cpp
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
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

static const double SQRT3_2 = 0.86602540378443864676;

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

// -------------------- origin interpolator (Wave 9B / origin_f3) --------------------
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

// -------------------- measurements --------------------
struct Stats {
    double rho, mu, absE, reE, imE, reW, bias_signed, corr_raw;
    int sep_ok, zeros_hit, p0, sum_phi;
};

static Stats stats_of(const vector<int> &P, const vector<int> &chi, int M, double bias_signed,
                      const string *q = nullptr) {
    long long sum_phi = 0, sum_chi_phi = 0;
    double sum_re = 0, sum_im = 0, sum_rew = 0;
    int zeros_hit = 0;
    static const double RE[3] = {1.0, -0.5, -0.5};
    static const double IM[3] = {0.0, SQRT3_2, -SQRT3_2};
    for (int x = 0; x < M; x++) {
        int pv = P[x];
        int phi = (pv * pv) % 3;
        sum_phi += phi;
        sum_chi_phi += chi[x] * phi;
        sum_re += chi[x] * RE[pv];
        sum_im += chi[x] * IM[pv];
        sum_rew += RE[pv];
        if (q && x && (*q)[x] == '0' && pv) zeros_hit++;
    }
    Stats s{};
    s.p0 = P[0];
    s.sum_phi = (int)sum_phi;
    s.mu = (double)sum_phi / M;
    s.bias_signed = bias_signed;
    s.corr_raw = fabs((double)sum_chi_phi / M);
    double e = (double)sum_chi_phi / M;
    s.rho = (s.mu > 0) ? fabs(e - s.mu * bias_signed) / s.mu : -1.0;
    s.reE = sum_re / M;
    s.imE = sum_im / M;
    s.absE = hypot(s.reE, s.imE);
    s.reW = sum_rew / M;
    s.zeros_hit = zeros_hit;
    s.sep_ok = 0;
    if (q) s.sep_ok = (s.p0 != 0 && zeros_hit == 0) ? 1 : 0;
    return s;
}

static void fill_chi(const string &q, vector<int> &chi, double &bias_signed) {
    int M = (int)q.size();
    chi.resize(M);
    long long sum = 0;
    for (int x = 0; x < M; x++) {
        chi[x] = (q[x] == '0') ? 1 : -1;
        sum += chi[x];
    }
    bias_signed = (double)sum / M;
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

static int cmd_measure(int n) {
    string q = read_q(n);
    string Ps = read_p(n);
    vector<int> chi;
    double bias;
    fill_chi(q, chi, bias);
    auto P = parse_P(Ps);
    Stats s = stats_of(P, chi, 1 << n, bias, &q);
    int deg = f3_degree_vals(P, n);
    printf("MEAS n=%d deg=%d p0=%d sep=%d zeros_hit=%d mu=%.12g rho=%.12g absE=%.12g "
           "reE=%.12g imE=%.12g reW=%.12g bias_signed=%.12g corr_raw=%.12g sum_phi=%d\n",
           n, deg, s.p0, s.sep_ok, s.zeros_hit, s.mu, s.rho, s.absE, s.reE, s.imE, s.reW,
           s.bias_signed, s.corr_raw, s.sum_phi);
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
        // Scale by 2 so P(0)=1; phi = P^2 is unchanged.
        for (int x = 0; x < (1 << n); x++) P[x] = md3(2 * P[x]);
        anf_from_vals(anf = P, n);
        anf[0] = 1;
        return;
    }
    int delta = 1;
    anf[0] = 1;
    for (int x = 0; x < (1 << n); x++) P[x] = md3(P[x] + delta);
}

// -------------------- exact K=1 --------------------
struct Champ {
    double rho = -1, absE = -1;
    int zeros_hit = 1 << 30;
    vector<int> Prho, Pabs, Pzero;
    Stats srho{}, sabs{}, szero{};
};

static void consider_champ(Champ &c, const vector<int> &P, const Stats &s) {
    if (s.rho > c.rho + 1e-15) {
        c.rho = s.rho;
        c.Prho = P;
        c.srho = s;
    }
    if (s.absE > c.absE + 1e-15) {
        c.absE = s.absE;
        c.Pabs = P;
        c.sabs = s;
    }
    if (s.zeros_hit < c.zeros_hit || (s.zeros_hit == c.zeros_hit && s.rho > c.szero.rho)) {
        c.zeros_hit = s.zeros_hit;
        c.Pzero = P;
        c.szero = s;
    }
}

static int cmd_exactk1(int n) {
    string q = read_q(n);
    int M = 1 << n;
    vector<int> chi;
    double bias;
    fill_chi(q, chi, bias);
    auto t0 = chrono::steady_clock::now();
    long long total = 1;
    for (int i = 0; i < n; i++) total *= 3;

    Champ best;
    if ((n % 2) == 0 && n <= 14) {
        int h = n / 2;
        int H = 1 << h;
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
        // For each left assignment, residue r, right point xR: count and chi-sum of matching left points.
        vector<int> cnt(nL * 3 * H), chis(nL * 3 * H), zcnt(nL * 3 * H);
        for (int aL = 0; aL < nL; aL++) {
            for (int r = 0; r < 3; r++) {
                for (int xR = 0; xR < H; xR++) {
                    int c = 0, cs = 0, zc = 0;
                    for (int xL = 0; xL < H; xL++) {
                        if (sL[aL * H + xL] != r) continue;
                        int x = xL | (xR << h);
                        c++;
                        cs += chi[x];
                        if (x && q[x] == '0') zc++;
                    }
                    cnt[(aL * 3 + r) * H + xR] = c;
                    chis[(aL * 3 + r) * H + xR] = cs;
                    zcnt[(aL * 3 + r) * H + xR] = zc;
                }
            }
        }
        static const double RE[3] = {1.0, -0.5, -0.5};
        static const double IM[3] = {0.0, SQRT3_2, -SQRT3_2};
        int nthreads = 1;
#ifdef _OPENMP
        nthreads = omp_get_max_threads();
#endif
        vector<Champ> local(nthreads);
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            int tid = 0;
#ifdef _OPENMP
            tid = omp_get_thread_num();
#endif
            Champ &ch = local[tid];
            vector<int> P(M);
            int begin = nL * tid / nthreads;
            int end = nL * (tid + 1) / nthreads;
            for (int aL = begin; aL < end; aL++) {
                for (int aR = 0; aR < nL; aR++) {
                    long long sum_phi = 0, sum_chi_phi = 0;
                    double sum_re = 0, sum_im = 0, sum_rew = 0;
                    int zeros_hit = 0;
                    for (int xR = 0; xR < H; xR++) {
                        int sr = sR[aR * H + xR];
                        for (int r = 0; r < 3; r++) {
                            int pv = (1 + r + sr) % 3;
                            int phi = (pv * pv) % 3;
                            int c = cnt[(aL * 3 + r) * H + xR];
                            int cs = chis[(aL * 3 + r) * H + xR];
                            sum_phi += (long long)phi * c;
                            sum_chi_phi += (long long)phi * cs;
                            sum_re += RE[pv] * cs;
                            sum_im += IM[pv] * cs;
                            sum_rew += RE[pv] * c;
                            if (phi) zeros_hit += zcnt[(aL * 3 + r) * H + xR];
                        }
                    }
                    // rebuild P only for champions; delay until needed
                    Stats s{};
                    s.p0 = 1;
                    s.sum_phi = (int)sum_phi;
                    s.mu = (double)sum_phi / M;
                    s.bias_signed = bias;
                    s.corr_raw = fabs((double)sum_chi_phi / M);
                    double e = (double)sum_chi_phi / M;
                    s.rho = (s.mu > 0) ? fabs(e - s.mu * bias) / s.mu : -1.0;
                    s.reE = sum_re / M;
                    s.imE = sum_im / M;
                    s.absE = hypot(s.reE, s.imE);
                    s.reW = sum_rew / M;
                    s.zeros_hit = zeros_hit;
                    s.sep_ok = (zeros_hit == 0) ? 1 : 0;
                    bool needP = (s.rho > ch.rho + 1e-15) || (s.absE > ch.absE + 1e-15) ||
                                 (s.zeros_hit < ch.zeros_hit) ||
                                 (s.zeros_hit == ch.zeros_hit && s.rho > ch.szero.rho);
                    if (needP) {
                        vector<int> cL(h), cR(h);
                        decode(aL, cL);
                        decode(aR, cR);
                        for (int x = 0; x < M; x++) {
                            int v = 1;
                            for (int i = 0; i < h; i++) {
                                if (x & (1 << i)) v += cL[i];
                                if (x & (1 << (i + h))) v += cR[i];
                            }
                            P[x] = v % 3;
                        }
                        consider_champ(ch, P, s);
                    } else {
                        if (s.rho > ch.rho) ch.rho = s.rho;
                        if (s.absE > ch.absE) ch.absE = s.absE;
                    }
                }
            }
        }
        for (auto &c : local) {
            if (c.Prho.empty()) continue;
            consider_champ(best, c.Prho, c.srho);
            consider_champ(best, c.Pabs, c.sabs);
            consider_champ(best, c.Pzero, c.szero);
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("EXACTK1 n=%d total=%lld rho=%.12g absE=%.12g zeros_hit=%d mu_rho=%.12g mu_abs=%.12g "
               "sep_rho=%d time=%.3f method=mitm\n",
               n, total, best.srho.rho, best.sabs.absE, best.zeros_hit, best.srho.mu, best.sabs.mu,
               best.srho.sep_ok, sec);
        printf("%s\n%s\n", dump_P(best.Prho).c_str(), dump_P(best.Pabs).c_str());
        return 0;
    }

    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    vector<Champ> local(nthreads);

#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        Champ &ch = local[tid];
        vector<int> P(M, 1);
        vector<int> a(n, 0);
        static const double RE[3] = {1.0, -0.5, -0.5};
        static const double IM[3] = {0.0, SQRT3_2, -SQRT3_2};
        long long sum_phi = 0, sum_chi_phi = 0;
        double sum_re = 0, sum_im = 0, sum_rew = 0;
        int zeros_hit = 0;
        auto rebuild_stats = [&]() {
            sum_phi = sum_chi_phi = 0;
            sum_re = sum_im = sum_rew = 0;
            zeros_hit = 0;
            for (int x = 0; x < M; x++) {
                int pv = P[x];
                int phi = (pv * pv) % 3;
                sum_phi += phi;
                sum_chi_phi += chi[x] * phi;
                sum_re += chi[x] * RE[pv];
                sum_im += chi[x] * IM[pv];
                sum_rew += RE[pv];
                if (x && q[x] == '0' && pv) zeros_hit++;
            }
        };
        auto apply_delta = [&](int i, int delta) {
            int bit = 1 << i;
            for (int x = 0; x < M; x++) {
                if ((x & bit) == 0) continue;
                int old = P[x];
                int neu = md3(old + delta);
                P[x] = neu;
                int dphi = ((neu * neu) % 3) - ((old * old) % 3);
                sum_phi += dphi;
                sum_chi_phi += chi[x] * dphi;
                sum_re += chi[x] * (RE[neu] - RE[old]);
                sum_im += chi[x] * (IM[neu] - IM[old]);
                sum_rew += RE[neu] - RE[old];
                if (x && q[x] == '0') zeros_hit += (neu != 0) - (old != 0);
            }
        };
        auto current_stats = [&]() {
            Stats s{};
            s.p0 = P[0];
            s.sum_phi = (int)sum_phi;
            s.mu = (double)sum_phi / M;
            s.bias_signed = bias;
            s.corr_raw = fabs((double)sum_chi_phi / M);
            double e = (double)sum_chi_phi / M;
            s.rho = (s.mu > 0) ? fabs(e - s.mu * bias) / s.mu : -1.0;
            s.reE = sum_re / M;
            s.imE = sum_im / M;
            s.absE = hypot(s.reE, s.imE);
            s.reW = sum_rew / M;
            s.zeros_hit = zeros_hit;
            s.sep_ok = (s.p0 != 0 && zeros_hit == 0) ? 1 : 0;
            return s;
        };
        long long begin = total * tid / nthreads;
        long long end = total * (tid + 1) / nthreads;
        auto decode = [&](long long idx, vector<int> &coeff) {
            for (int i = 0; i < n; i++) {
                coeff[i] = (int)(idx % 3);
                idx /= 3;
            }
        };
        auto build = [&](const vector<int> &coeff) {
            for (int x = 0; x < M; x++) {
                int v = 1;
                int y = x;
                int i = 0;
                while (y) {
                    if (y & 1) v += coeff[i];
                    y >>= 1;
                    i++;
                }
                P[x] = v % 3;
            }
        };
        if (begin < end) {
            decode(begin, a);
            build(a);
            rebuild_stats();
            consider_champ(ch, P, current_stats());
            for (long long idx = begin + 1; idx < end; idx++) {
                for (int i = 0; i < n; i++) {
                    int prev = a[i];
                    a[i] = (a[i] + 1) % 3;
                    apply_delta(i, md3(a[i] - prev));
                    if (a[i] != 0) break;
                }
                consider_champ(ch, P, current_stats());
            }
        }
    }

    for (auto &c : local) {
        if (c.Prho.empty()) continue;
        consider_champ(best, c.Prho, c.srho);
        consider_champ(best, c.Pabs, c.sabs);
        consider_champ(best, c.Pzero, c.szero);
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("EXACTK1 n=%d total=%lld rho=%.12g absE=%.12g zeros_hit=%d mu_rho=%.12g mu_abs=%.12g "
           "sep_rho=%d time=%.3f\n",
           n, total, best.srho.rho, best.sabs.absE, best.zeros_hit, best.srho.mu, best.sabs.mu,
           best.srho.sep_ok, sec);
    printf("%s\n%s\n", dump_P(best.Prho).c_str(), dump_P(best.Pabs).c_str());
    return 0;
}

// -------------------- strong search --------------------
static int cmd_search(int n, int K, int budget_ms, unsigned seed) {
    string q = read_q(n);
    string start_s = read_p_optional(n);
    int M = 1 << n;
    vector<int> chi;
    double bias;
    fill_chi(q, chi, bias);
    auto cols = monomials_upto(n, K);
    mt19937 rng(seed);
    auto t0 = chrono::steady_clock::now();
    auto elapsed_ms = [&]() {
        return chrono::duration<double, milli>(chrono::steady_clock::now() - t0).count();
    };

    Champ champ;
    int evals = 0;
    auto considerP = [&](vector<int> &anf, vector<int> &P) {
        force_origin(anf, P, n);
        Stats s = stats_of(P, chi, M, bias, &q);
        evals++;
        consider_champ(champ, P, s);
        return s;
    };

    auto coord_ascent = [&](vector<int> &anf, vector<int> &P, int passes) {
        considerP(anf, P);
        for (int pass = 0; pass < passes; pass++) {
            if (elapsed_ms() > budget_ms) return;
            int improved = 0;
            vector<int> order = cols;
            shuffle(order.begin(), order.end(), rng);
            for (int m : order) {
                int orig = anf[m];
                double localBest = stats_of(P, chi, M, bias, nullptr).rho;
                int localVal = orig;
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    int delta = md3(v - orig);
                    anf[m] = v;
                    add_monomial(P, n, m, delta);
                    Stats s = stats_of(P, chi, M, bias, &q);
                    evals++;
                    consider_champ(champ, P, s);
                    if (s.rho > localBest + 1e-15) {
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
            considerP(anf, P);
            if (!improved) break;
        }
    };

    auto anneal = [&](vector<int> &anf, vector<int> &P, int steps, double t_hot) {
        Stats cur = considerP(anf, P);
        double T = t_hot;
        for (int s = 0; s < steps; s++) {
            if (elapsed_ms() > budget_ms) return;
            int m = cols[rng() % cols.size()];
            int orig = anf[m];
            int v = (orig + 1 + (int)(rng() % 2)) % 3;
            anf[m] = v;
            add_monomial(P, n, m, md3(v - orig));
            Stats nxt = stats_of(P, chi, M, bias, &q);
            evals++;
            consider_champ(champ, P, nxt);
            double d = nxt.rho - cur.rho;
            bool accept = d >= 0 || (T > 1e-12 && (rng() / double(rng.max())) < exp(d / T));
            if (accept) {
                cur = nxt;
            } else {
                add_monomial(P, n, m, md3(orig - v));
                anf[m] = orig;
            }
            T *= 0.9995;
        }
    };

    auto tabu = [&](vector<int> &anf, vector<int> &P, int steps, int tenure) {
        Stats cur = considerP(anf, P);
        vector<int> last(1 << n, -1000000);
        for (int s = 0; s < steps; s++) {
            if (elapsed_ms() > budget_ms) return;
            double bestR = -1;
            int bestM = -1, bestV = -1;
            Stats bestS{};
            // sample a subset of monomials for speed
            int samples = min((int)cols.size(), n <= 12 ? (int)cols.size() : 96);
            for (int t = 0; t < samples; t++) {
                int m = (samples == (int)cols.size()) ? cols[t] : cols[rng() % cols.size()];
                int orig = anf[m];
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    anf[m] = v;
                    add_monomial(P, n, m, md3(v - orig));
                    Stats nxt = stats_of(P, chi, M, bias, &q);
                    evals++;
                    consider_champ(champ, P, nxt);
                    bool forbidden = (s - last[m] < tenure) && nxt.rho <= champ.rho + 1e-15;
                    if (!forbidden && nxt.rho > bestR) {
                        bestR = nxt.rho;
                        bestM = m;
                        bestV = v;
                        bestS = nxt;
                    }
                    add_monomial(P, n, m, md3(orig - v));
                    anf[m] = orig;
                }
            }
            if (bestM < 0) break;
            int orig = anf[bestM];
            anf[bestM] = bestV;
            add_monomial(P, n, bestM, md3(bestV - orig));
            last[bestM] = s;
            cur = bestS;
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
            double base = stats_of(P, chi, M, bias, nullptr).rho;
            int b1 = o1, b2 = o2;
            double best = base;
            for (int v1 = 0; v1 < 3; v1++)
                for (int v2 = 0; v2 < 3; v2++) {
                    if (v1 == o1 && v2 == o2) continue;
                    if (v1 != anf[m1]) {
                        add_monomial(P, n, m1, md3(v1 - anf[m1]));
                        anf[m1] = v1;
                    }
                    if (v2 != anf[m2]) {
                        add_monomial(P, n, m2, md3(v2 - anf[m2]));
                        anf[m2] = v2;
                    }
                    Stats s = stats_of(P, chi, M, bias, &q);
                    evals++;
                    consider_champ(champ, P, s);
                    if (s.rho > best + 1e-15) {
                        best = s.rho;
                        b1 = v1;
                        b2 = v2;
                    }
                }
            if (b1 != anf[m1]) {
                add_monomial(P, n, m1, md3(b1 - anf[m1]));
                anf[m1] = b1;
            }
            if (b2 != anf[m2]) {
                add_monomial(P, n, m2, md3(b2 - anf[m2]));
                anf[m2] = b2;
            }
            if (best <= base + 1e-15) {
                if (anf[m1] != o1) {
                    add_monomial(P, n, m1, md3(o1 - anf[m1]));
                    anf[m1] = o1;
                }
                if (anf[m2] != o2) {
                    add_monomial(P, n, m2, md3(o2 - anf[m2]));
                    anf[m2] = o2;
                }
            }
        }
    };

    auto zeros_descent = [&](vector<int> &anf, vector<int> &P, int passes) {
        considerP(anf, P);
        for (int pass = 0; pass < passes; pass++) {
            if (elapsed_ms() > budget_ms) return;
            int improved = 0;
            vector<int> order = cols;
            shuffle(order.begin(), order.end(), rng);
            for (int m : order) {
                int orig = anf[m];
                Stats cur = stats_of(P, chi, M, bias, &q);
                int localVal = orig;
                int bestHit = cur.zeros_hit;
                double bestRho = cur.rho;
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    anf[m] = v;
                    add_monomial(P, n, m, md3(v - orig));
                    Stats s = stats_of(P, chi, M, bias, &q);
                    evals++;
                    consider_champ(champ, P, s);
                    if (s.zeros_hit < bestHit || (s.zeros_hit == bestHit && s.rho > bestRho + 1e-15)) {
                        bestHit = s.zeros_hit;
                        bestRho = s.rho;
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
            if (!improved) break;
        }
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

    // constant start
    {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        eval_from_anf(anf, n, P);
        coord_ascent(anf, P, 4);
        anneal(anf, P, n <= 12 ? 4000 : 1500, 0.05);
        tabu(anf, P, n <= 10 ? 40 : 16, 7);
        zeros_descent(anf, P, 2);
    }

    if (!start_s.empty()) {
        vector<int> src = parse_P(start_s), anf, P;
        load_start(src, anf, P);
        coord_ascent(anf, P, 5);
        zeros_descent(anf, P, 3);
        anneal(anf, P, n <= 12 ? 3000 : 1200, 0.04);
        pair_opt(anf, P, n <= 10 ? 80 : 30);
        // drop each top-degree monomial of the untruncated start, then reproject
        vector<int> sanf = src;
        anf_from_vals(sanf, n);
        int dropped = 0;
        for (int m = 1; m < M && dropped < 24; m++) {
            if (wt(m) == f3_degree_vals(src, n) && sanf[m]) {
                vector<int> a2 = sanf;
                a2[m] = 0;
                for (int t = 0; t < M; t++)
                    if (t && wt(t) > K) a2[t] = 0;
                a2[0] = 1;
                vector<int> P2;
                eval_from_anf(a2, n, P2);
                force_origin(a2, P2, n);
                coord_ascent(a2, P2, 2);
                zeros_descent(a2, P2, 1);
                dropped++;
                if (elapsed_ms() > budget_ms) break;
            }
        }
    }

    int rst = 0;
    while (elapsed_ms() < budget_ms) {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        if (rst == 0 && !champ.Prho.empty()) {
            // restart from current rho champion
            load_start(champ.Prho, anf, P);
        } else if (rst % 5 == 1 && !champ.Pzero.empty()) {
            load_start(champ.Pzero, anf, P);
        } else if (rst % 5 == 2 && !start_s.empty()) {
            load_start(parse_P(start_s), anf, P);
            // random sparse perturbation of the truncated separator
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
            for (int m : cols) anf[m] = (int)(rng() % 3);
            eval_from_anf(anf, n, P);
        }
        coord_ascent(anf, P, 4);
        if (rst % 2 == 0) anneal(anf, P, n <= 12 ? 3000 : 1200, 0.07);
        else tabu(anf, P, n <= 10 ? 24 : 10, 5);
        if (rst % 3 == 0) pair_opt(anf, P, n <= 10 ? 60 : 20);
        if (rst % 3 == 1) zeros_descent(anf, P, 2);
        rst++;
        if (rst > 100000) break;
    }

    // low-support exhaustive for small instances
    if (n <= 10 && (int)cols.size() <= 60 && elapsed_ms() < budget_ms) {
        // all support-1 and a sample is not exhaustive; do full support-1
        vector<int> anf(M, 0), P;
        for (int m : cols) {
            for (int v = 1; v <= 2; v++) {
                fill(anf.begin(), anf.end(), 0);
                anf[0] = 1;
                anf[m] = v;
                eval_from_anf(anf, n, P);
                Stats s = stats_of(P, chi, M, bias, &q);
                evals++;
                consider_champ(champ, P, s);
            }
        }
    }

    double sec = elapsed_ms() / 1000.0;
    printf("SEARCH n=%d K=%d evals=%d rho=%.12g absE=%.12g zeros_hit=%d mu_rho=%.12g "
           "mu_abs=%.12g sep_rho=%d sep_abs=%d time=%.3f\n",
           n, K, evals, champ.srho.rho, champ.sabs.absE, champ.zeros_hit, champ.srho.mu,
           champ.sabs.mu, champ.srho.sep_ok, champ.sabs.sep_ok, sec);
    printf("%s\n%s\n%s\n", dump_P(champ.Prho).c_str(), dump_P(champ.Pabs).c_str(),
           dump_P(champ.Pzero).c_str());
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
        fprintf(stderr, "usage: engine interp|tryk|measure|exactk1|search|bbr\n");
        return 2;
    }
    string cmd = argv[1];
    if (cmd == "interp") return cmd_interp(atoi(argv[2]));
    if (cmd == "tryk") return cmd_tryk(atoi(argv[2]), atoi(argv[3]));
    if (cmd == "measure") return cmd_measure(atoi(argv[2]));
    if (cmd == "exactk1") return cmd_exactk1(atoi(argv[2]));
    if (cmd == "search") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int budget = argc >= 5 ? atoi(argv[4]) : 2000;
        unsigned seed = argc >= 6 ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        return cmd_search(n, K, budget, seed);
    }
    if (cmd == "bbr") return cmd_bbr();
    fprintf(stderr, "unknown command %s\n", cmd.c_str());
    return 2;
}
