// Wave 9B: mixed-modulus spectrum, centered correlation, Gowers norms.
// Build: g++ -O3 -std=c++17 -march=native -fopenmp -o /tmp/wave9b_engine engine.cpp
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

// -------------------- origin interpolator (from origin_f3) --------------------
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

static int f3_degree(const vector<int> &vals, int n) {
    vector<int> c = vals;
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
    int deg = f3_degree(sep, n);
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

// -------------------- polar rank --------------------
static int gf2_rank(vector<u64> B, int n) {
    int rank = 0;
    for (int col = 0; col < n; col++) {
        int piv = -1;
        for (int i = rank; i < n; i++)
            if ((B[i] >> col) & 1ULL) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(B[rank], B[piv]);
        for (int i = 0; i < n; i++)
            if (i != rank && ((B[i] >> col) & 1ULL)) B[i] ^= B[rank];
        rank++;
    }
    return rank;
}

static void anf_inplace(vector<int> &q, int n) {
    for (int i = 0; i < n; i++) {
        int bit = 1 << i;
        for (int x = 0; x < (1 << n); x++)
            if (x & bit) q[x] ^= q[x ^ bit];
    }
}

static int quadratic_polar_rank(const vector<int> &truth, int n) {
    vector<int> a = truth;
    anf_inplace(a, n);
    vector<u64> B(n, 0);
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int mask = (1 << i) | (1 << j);
            if (a[mask] & 1) {
                B[i] |= 1ULL << j;
                B[j] |= 1ULL << i;
            }
        }
    }
    return gf2_rank(B, n);
}

static int cmd_polar(int n, int sample_cap) {
    string q = read_q(n);
    int M = 1 << n;
    vector<int> truth(M);
    for (int x = 0; x < M; x++) truth[x] = q[x] - '0';
    vector<int> dirs;
    if (sample_cap <= 0 || M - 1 <= sample_cap) {
        for (int a = 1; a < M; a++) dirs.push_back(a);
    } else {
        for (int i = 0; i < n; i++) dirs.push_back(1 << i);
        mt19937 rng(20261221u + n);
        while ((int)dirs.size() < sample_cap) {
            int a = (int)(rng() & (M - 1));
            if (a) dirs.push_back(a);
        }
    }
    vector<int> ranks;
    ranks.reserve(dirs.size());
    for (int a : dirs) {
        vector<int> der(M);
        for (int x = 0; x < M; x++) der[x] = truth[x] ^ truth[x ^ a];
        ranks.push_back(quadratic_polar_rank(der, n));
    }
    sort(ranks.begin(), ranks.end());
    int mn = ranks.front(), mx = ranks.back(), med = ranks[ranks.size() / 2];
    double avg = 0;
    for (int r : ranks) avg += r;
    avg /= ranks.size();
    printf("POLAR n=%d samples=%d min=%d med=%d max=%d avg=%.3f\n", n, (int)ranks.size(), mn, med,
           mx, avg);
    return 0;
}

// -------------------- Walsh / measurements --------------------
static void walsh_inplace_ll(vector<long long> &a) {
    int N = (int)a.size();
    for (int len = 1; len < N; len <<= 1) {
        for (int i = 0; i < N; i += len << 1) {
            for (int j = 0; j < len; ++j) {
                long long u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

static void walsh_inplace_d(vector<double> &a) {
    int N = (int)a.size();
    for (int len = 1; len < N; len <<= 1) {
        for (int i = 0; i < N; i += len << 1) {
            for (int j = 0; j < len; ++j) {
                double u = a[i + j], v = a[i + j + len];
                a[i + j] = u + v;
                a[i + j + len] = u - v;
            }
        }
    }
}

static double u2_pow4_from_vals(const vector<double> &f) {
    vector<double> a = f;
    walsh_inplace_d(a);
    int N = (int)a.size();
    double s = 0, inv = 1.0 / N;
    for (double v : a) {
        double t = v * inv;
        s += t * t * t * t;
    }
    return s;
}

static double gowers_u2(const vector<double> &f) {
    double p = u2_pow4_from_vals(f);
    return pow(max(p, 0.0), 0.25);
}

static double gowers_u3_exact(const vector<double> &f, int n) {
    int M = 1 << n;
    double acc = 0;
#pragma omp parallel for reduction(+ : acc) schedule(static)
    for (int h = 0; h < M; h++) {
        vector<double> d(M);
        for (int x = 0; x < M; x++) d[x] = f[x] * f[x ^ h];
        acc += u2_pow4_from_vals(d);
    }
    double p = acc / M;
    return pow(max(p, 0.0), 0.125);
}

static double gowers_u4_exact(const vector<double> &f, int n) {
    int M = 1 << n;
    double acc = 0;
    vector<double> g(M);
    for (int x = 0; x < M; x++) {
        double v = f[x];
        g[x] = v * v * v * v;
    }
    acc += u2_pow4_from_vals(g);
    for (int b = 1; b < M; b++) {
        for (int x = 0; x < M; x++) {
            double v = f[x] * f[x ^ b];
            g[x] = v * v;
        }
        acc += 3.0 * u2_pow4_from_vals(g);
    }
    double sub = 0;
#pragma omp parallel reduction(+ : sub)
    {
        vector<double> gg(M);
#pragma omp for schedule(dynamic, 8)
        for (int a = 1; a < M; a++) {
            for (int b = a + 1; b < M; b++) {
                int c = a ^ b;
                if (!c) continue;
                int mn = a;
                if (b < mn) mn = b;
                if (c < mn) mn = c;
                if (mn != a) continue;
                int o1 = b, o2 = c;
                if (o1 > o2) swap(o1, o2);
                if (b != o1) continue;
                for (int x = 0; x < M; x++) gg[x] = f[x] * f[x ^ a] * f[x ^ b] * f[x ^ c];
                sub += 6.0 * u2_pow4_from_vals(gg);
            }
        }
    }
    acc += sub;
    double p = acc / ((double)M * (double)M);
    return pow(max(p, 0.0), 1.0 / 16.0);
}

static double gowers_u4_pair_mc(const vector<double> &f, int n, int nsamp, unsigned seed,
                               double *stderr_out) {
    int M = 1 << n;
    mt19937 rng(seed);
    double sum = 0, sum2 = 0;
    vector<double> g(M);
    for (int s = 0; s < nsamp; s++) {
        int a = (int)(rng() & (M - 1));
        int b = (int)(rng() & (M - 1));
        for (int x = 0; x < M; x++) g[x] = f[x] * f[x ^ a] * f[x ^ b] * f[x ^ a ^ b];
        double u = u2_pow4_from_vals(g);
        sum += u;
        sum2 += u * u;
    }
    double mean = sum / nsamp;
    double var = max(0.0, sum2 / nsamp - mean * mean);
    double se_mean = sqrt(var / nsamp);
    double p = max(mean, 0.0);
    double norm = pow(p, 1.0 / 16.0);
    if (stderr_out) {
        if (p > 0)
            *stderr_out = (norm / (16.0 * p)) * se_mean;
        else
            *stderr_out = se_mean;
    }
    return norm;
}

static double gowers_mc(const vector<double> &f, int n, int k, int nsamp, unsigned seed,
                        double *stderr_out) {
    int M = 1 << n;
    mt19937 rng(seed);
    int tuples = 1 << k;
    double sum = 0, sum2 = 0;
    for (int s = 0; s < nsamp; s++) {
        int x = (int)(rng() & (M - 1));
        int h[8];
        for (int i = 0; i < k; i++) h[i] = (int)(rng() & (M - 1));
        double prod = 1.0;
        for (int omega = 0; omega < tuples; omega++) {
            int y = x;
            for (int i = 0; i < k; i++)
                if (omega & (1 << i)) y ^= h[i];
            prod *= f[y];
        }
        sum += prod;
        sum2 += prod * prod;
    }
    double mean = sum / nsamp;
    double var = max(0.0, sum2 / nsamp - mean * mean);
    double se_mean = sqrt(var / nsamp);
    double p = max(mean, 0.0);
    double norm = pow(p, 1.0 / tuples);
    if (stderr_out) {
        // delta method: d(mean^{1/t}) = mean^{1/t - 1} / t * se
        if (p > 0)
            *stderr_out = (norm / (tuples * p)) * se_mean;
        else
            *stderr_out = se_mean;
    }
    return norm;
}

struct Meas {
    double bias_signed, bias, mu, sz, corr_raw, max_alpha_corr, rho, ident_max;
    double e_signed_phi, mass0, mass1, mass2, massK;
    int sep_ok, zeros_hit, p0;
    double u_phi[5], u_tilde[5], se_phi[5], se_tilde[5];
    int exact_u[5];
};

static Meas measure_tables(const string &q, const string &P, int n, int K, int degq, int gowers_mode,
                           int nsamp, unsigned seed) {
    int M = 1 << n;
    Meas m{};
    vector<int> phi(M), chi(M);
    long long sum_chi = 0, sum_phi = 0, sum_chi_phi = 0;
    int zeros_hit = 0;
    for (int x = 0; x < M; x++) {
        int pv = P[x] - '0';
        phi[x] = (pv * pv) % 3;  // 0,1,1
        chi[x] = (q[x] == '0') ? 1 : -1;
        sum_chi += chi[x];
        sum_phi += phi[x];
        sum_chi_phi += chi[x] * phi[x];
        if (x && q[x] == '0' && phi[x]) zeros_hit++;
    }
    m.p0 = P[0] - '0';
    m.sep_ok = (m.p0 != 0 && zeros_hit == 0) ? 1 : 0;
    m.zeros_hit = zeros_hit;
    m.bias_signed = (double)sum_chi / M;
    m.bias = fabs(m.bias_signed);
    m.mu = (double)sum_phi / M;
    m.sz = ldexp(1.0, -K);
    m.e_signed_phi = (double)sum_chi_phi / M;
    m.corr_raw = fabs(m.e_signed_phi);
    double centered = m.e_signed_phi - m.mu * m.bias_signed;
    m.rho = (m.mu > 0) ? fabs(centered) / m.mu : 0.0;

    vector<long long> Wphi(M), Wq(M);
    for (int x = 0; x < M; x++) {
        Wphi[x] = phi[x];
        Wq[x] = (long long)chi[x] * phi[x];
    }
    walsh_inplace_ll(Wphi);
    walsh_inplace_ll(Wq);
    long long ident = 0;
    long long maxcorr = 0;
    long double mass_all = 0, mass_w0 = 0, mass_w1 = 0, mass_w2 = 0, mass_wK = 0;
    for (int a = 0; a < M; a++) {
        long long resid = Wphi[a] + Wq[a] - 2;
        if (llabs(resid) > ident) ident = llabs(resid);
        long long ac = llabs(Wq[a]);
        if (ac > maxcorr) maxcorr = ac;
        long double h = (long double)Wphi[a];
        long double sq = h * h;
        mass_all += sq;
        int w = wt(a);
        if (w <= 0) mass_w0 += sq;
        if (w <= 1) mass_w1 += sq;
        if (w <= 2) mass_w2 += sq;
        if (w <= K) mass_wK += sq;
    }
    m.ident_max = (double)ident;  // unnormalized residual; 0 means identity holds
    m.max_alpha_corr = (double)maxcorr / M;
    if (mass_all > 0) {
        m.mass0 = (double)(mass_w0 / mass_all);
        m.mass1 = (double)(mass_w1 / mass_all);
        m.mass2 = (double)(mass_w2 / mass_all);
        m.massK = (double)(mass_wK / mass_all);
    }

    vector<double> f(M), tphi(M);
    for (int x = 0; x < M; x++) {
        f[x] = phi[x];
        tphi[x] = phi[x] - m.mu;
    }
    for (int k = 2; k <= 4; k++) {
        m.u_phi[k] = m.u_tilde[k] = 0;
        m.se_phi[k] = m.se_tilde[k] = 0;
        m.exact_u[k] = 0;
    }
    bool exact_u2 = true;
    bool exact_u3 = (gowers_mode >= 1 && n <= 16);
    bool exact_u4 = (gowers_mode >= 1 && n <= 12);
    if (gowers_mode == 0) {
        exact_u3 = exact_u4 = false;
    }
    int want_u4 = degq >= 3;
    if (exact_u2) {
        m.u_phi[2] = gowers_u2(f);
        m.u_tilde[2] = gowers_u2(tphi);
        m.exact_u[2] = 1;
    }
    if (exact_u3) {
        m.u_phi[3] = gowers_u3_exact(f, n);
        m.u_tilde[3] = gowers_u3_exact(tphi, n);
        m.exact_u[3] = 1;
    } else if (gowers_mode >= 1) {
        m.u_phi[3] = gowers_mc(f, n, 3, nsamp, seed, &m.se_phi[3]);
        m.u_tilde[3] = gowers_mc(tphi, n, 3, nsamp, seed + 17, &m.se_tilde[3]);
        m.exact_u[3] = 0;
    }
    if (want_u4 && exact_u4) {
        m.u_phi[4] = gowers_u4_exact(f, n);
        m.u_tilde[4] = gowers_u4_exact(tphi, n);
        m.exact_u[4] = 1;
    } else if (want_u4 && gowers_mode >= 1) {
        int pairs = max(nsamp / 50, 2000);
        m.u_phi[4] = gowers_u4_pair_mc(f, n, pairs, seed + 31, &m.se_phi[4]);
        m.u_tilde[4] = gowers_u4_pair_mc(tphi, n, pairs, seed + 47, &m.se_tilde[4]);
        m.exact_u[4] = 0;
    }
    return m;
}

static void print_meas(const Meas &m, int n, int K, int degq) {
    int uk = degq + 1;
    if (uk < 2) uk = 2;
    if (uk > 4) uk = 4;
    printf("MEAS n=%d K=%d sep_ok=%d p0=%d zeros_hit=%d bias_signed=%.12g bias=%.12g mu=%.12g "
           "sz=%.12g corr_raw=%.12g max_alpha_corr=%.12g rho=%.12g ident_max=%.12g "
           "e_chi_phi=%.12g mass0=%.12g mass1=%.12g mass2=%.12g massK=%.12g "
           "U2=%.12g U2c=%.12g U3=%.12g U3c=%.12g U3se=%.12g U3cse=%.12g U3exact=%d "
           "U4=%.12g U4c=%.12g U4se=%.12g U4cse=%.12g U4exact=%d "
           "Ud1=%.12g Ud1c=%.12g Ud1se=%.12g Ud1cse=%.12g Ud1exact=%d Ud1k=%d\n",
           n, K, m.sep_ok, m.p0, m.zeros_hit, m.bias_signed, m.bias, m.mu, m.sz, m.corr_raw,
           m.max_alpha_corr, m.rho, m.ident_max, m.e_signed_phi, m.mass0, m.mass1, m.mass2, m.massK,
           m.u_phi[2], m.u_tilde[2], m.u_phi[3], m.u_tilde[3], m.se_phi[3], m.se_tilde[3],
           m.exact_u[3], m.u_phi[4], m.u_tilde[4], m.se_phi[4], m.se_tilde[4], m.exact_u[4],
           m.u_phi[uk], m.u_tilde[uk], m.se_phi[uk], m.se_tilde[uk], m.exact_u[uk], uk);
}

static int cmd_measure(int n, int K, int degq, int gowers_mode, int nsamp, unsigned seed) {
    string q = read_q(n);
    string P = read_p(n);
    Meas m = measure_tables(q, P, n, K, degq, gowers_mode, nsamp, seed);
    print_meas(m, n, K, degq);
    return 0;
}

// -------------------- hill climb --------------------
static vector<int> monomials_upto(int n, int K) {
    vector<int> cols;
    for (int m = 0; m < (1 << n); m++)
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

static double rho_of(const vector<int> &P, const vector<int> &chi, int M, double bias_signed) {
    long long sum_phi = 0, sum_chi_phi = 0;
    for (int x = 0; x < M; x++) {
        int phi = (P[x] * P[x]) % 3;
        sum_phi += phi;
        sum_chi_phi += chi[x] * phi;
    }
    if (sum_phi == 0) return -1.0;
    double mu = (double)sum_phi / M;
    double e = (double)sum_chi_phi / M;
    return fabs(e - mu * bias_signed) / mu;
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

static int separates(const vector<int> &P, const string &q) {
    if (P[0] == 0) return 0;
    for (int x = 1; x < (int)P.size(); x++)
        if (q[x] == '0' && P[x]) return 0;
    return 1;
}

static int cmd_hill(int n, int K, int restarts, int passes, unsigned seed) {
    string q = read_q(n);
    int M = 1 << n;
    vector<int> chi(M);
    long long sum_chi = 0;
    for (int x = 0; x < M; x++) {
        chi[x] = (q[x] == '0') ? 1 : -1;
        sum_chi += chi[x];
    }
    double bias_signed = (double)sum_chi / M;
    auto cols = monomials_upto(n, K);
    mt19937 rng(seed);
    vector<int> bestP(M, 0), bestAnf(M, 0);
    double bestRho = -1;
    int bestSep = 0;
    int evals = 0;

    auto consider = [&](vector<int> &anf, vector<int> &P) {
        double r = rho_of(P, chi, M, bias_signed);
        evals++;
        int sep = separates(P, q);
        if (r > bestRho + 1e-15 || (fabs(r - bestRho) <= 1e-15 && sep > bestSep)) {
            bestRho = r;
            bestSep = sep;
            bestP = P;
            bestAnf = anf;
        }
        return r;
    };

    // adversarial start: random, plus the constant-1 polynomial
    for (int rst = 0; rst < restarts; rst++) {
        vector<int> anf(M, 0), P(M);
        anf[0] = 1;
        if (rst > 0) {
            for (int m : cols)
                if (m) anf[m] = (int)(rng() % 3);
        }
        eval_from_anf(anf, n, P);
        consider(anf, P);
        for (int pass = 0; pass < passes; pass++) {
            int improved = 0;
            vector<int> order = cols;
            shuffle(order.begin() + 1, order.end(), rng);
            for (int m : order) {
                if (m == 0) continue;
                int orig = anf[m];
                double localBest = rho_of(P, chi, M, bias_signed);
                int localVal = orig;
                for (int v = 0; v < 3; v++) {
                    if (v == orig) continue;
                    int delta = md3(v - orig);
                    anf[m] = v;
                    add_monomial(P, n, m, delta);
                    double r = rho_of(P, chi, M, bias_signed);
                    evals++;
                    if (r > localBest + 1e-15) {
                        localBest = r;
                        localVal = v;
                    }
                    add_monomial(P, n, m, md3(orig - v));
                    anf[m] = orig;
                }
                if (localVal != orig) {
                    int delta = md3(localVal - orig);
                    anf[m] = localVal;
                    add_monomial(P, n, m, delta);
                    improved = 1;
                }
            }
            consider(anf, P);
            if (!improved) break;
        }
    }

    printf("HILL n=%d K=%d restarts=%d rho=%.12g sep=%d mu_evals=%d bias_signed=%.12g\n", n, K,
           restarts, bestRho, bestSep, evals, bias_signed);
    for (int v : bestP) putchar('0' + v);
    putchar('\n');
    return 0;
}

static int cmd_randmax(int n, int K, int trials, unsigned seed) {
    string q = read_q(n);
    int M = 1 << n;
    vector<int> chi(M);
    long long sum_chi = 0;
    for (int x = 0; x < M; x++) {
        chi[x] = (q[x] == '0') ? 1 : -1;
        sum_chi += chi[x];
    }
    double bias_signed = (double)sum_chi / M;
    auto cols = monomials_upto(n, K);
    mt19937 rng(seed);
    double bestRho = -1, sumRho = 0;
    int bestSep = 0;
    vector<int> bestP;
    for (int t = 0; t < trials; t++) {
        vector<int> anf(M, 0), P;
        anf[0] = 1;
        for (int m : cols)
            if (m) anf[m] = (int)(rng() % 3);
        eval_from_anf(anf, n, P);
        double r = rho_of(P, chi, M, bias_signed);
        sumRho += r;
        int sep = separates(P, q);
        if (r > bestRho) {
            bestRho = r;
            bestP = P;
            bestSep = sep;
        }
    }
    printf("RANDMAX n=%d K=%d trials=%d rho_max=%.12g rho_mean=%.12g sep=%d\n", n, K, trials,
           bestRho, sumRho / trials, bestSep);
    for (int v : bestP) putchar('0' + v);
    putchar('\n');
    return 0;
}

// -------------------- symmetric e123 --------------------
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

static bool e123_sym_sep(int n, int D, vector<int> &coeff) {
    // c0=1, sum_{k=0}^D c_k C(w,k) = 0 for w=4,8,...,<=n
    vector<int> bad;
    for (int w = 4; w <= n; w += 4) bad.push_back(w);
    if (bad.empty()) {
        coeff.assign(D + 1, 0);
        coeff[0] = 1;
        return true;
    }
    int rows = (int)bad.size(), cols = D;  // unknowns c1..cD
    vector<vector<int>> A(rows, vector<int>(cols + 1));
    for (int r = 0; r < rows; r++) {
        int w = bad[r];
        for (int k = 1; k <= D; k++) A[r][k - 1] = binom_mod3(w, k);
        A[r][cols] = md3(-binom_mod3(w, 0));  // rhs = -1
    }
    int rank = 0;
    vector<int> where(cols, -1);
    for (int c = 0; c < cols; c++) {
        int piv = -1;
        for (int i = rank; i < rows; i++)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[rank], A[piv]);
        int inv = A[rank][c] == 1 ? 1 : 2;
        for (int j = c; j <= cols; j++) A[rank][j] = (A[rank][j] * inv) % 3;
        for (int i = 0; i < rows; i++)
            if (i != rank && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j <= cols; j++) A[i][j] = md3(A[i][j] - f * A[rank][j]);
            }
        where[c] = rank;
        rank++;
    }
    for (int i = 0; i < rows; i++) {
        bool z = true;
        for (int j = 0; j < cols; j++)
            if (A[i][j]) z = false;
        if (z && A[i][cols]) return false;
    }
    coeff.assign(D + 1, 0);
    coeff[0] = 1;
    for (int c = 0; c < cols; c++)
        if (where[c] >= 0) coeff[c + 1] = A[where[c]][cols];
    return true;
}

static int cmd_e123sym(int n) {
    int o = -1;
    vector<int> coeff;
    for (int D = 1; D <= n; D++) {
        if (e123_sym_sep(n, D, coeff)) {
            o = D;
            break;
        }
    }
    printf("E123SYM n=%d o=%d coeff=", n, o);
    for (int c : coeff) printf("%d", c);
    printf("\n");
    if (n <= 20) {
        for (int x = 0; x < (1 << n); x++) {
            int w = wt(x), v = 0;
            for (int k = 0; k <= o; k++) v = (v + coeff[k] * binom_mod3(w, k)) % 3;
            putchar('0' + v);
        }
        putchar('\n');
    }
    return 0;
}

static int cmd_measure_sym(int n, int K, int degq, int gowers_mode, int nsamp, unsigned seed) {
    string q = read_q(n);
    string coeff_s = read_line();
    vector<int> coeff;
    for (char c : coeff_s)
        if (c >= '0' && c <= '2') coeff.push_back(c - '0');
    string P(1 << n, '0');
    for (int x = 0; x < (1 << n); x++) {
        int w = wt(x), v = 0;
        for (int k = 0; k < (int)coeff.size(); k++) v = (v + coeff[k] * binom_mod3(w, k)) % 3;
        P[x] = char('0' + v);
    }
    Meas m = measure_tables(q, P, n, K, degq, gowers_mode, nsamp, seed);
    print_meas(m, n, K, degq);
    return 0;
}

static int cmd_bbr() {
    // Wave 8B / BBR degree-5 symmetric separator of e1+e2+e3 at N=23.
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
        fprintf(stderr, "usage: engine interp|tryk|polar|measure|hill|randmax|e123sym|bbr\n");
        return 2;
    }
    string cmd = argv[1];
    if (cmd == "interp") return cmd_interp(atoi(argv[2]));
    if (cmd == "tryk") return cmd_tryk(atoi(argv[2]), atoi(argv[3]));
    if (cmd == "polar") {
        int cap = argc >= 4 ? atoi(argv[3]) : 0;
        return cmd_polar(atoi(argv[2]), cap);
    }
    if (cmd == "measure") {
        int n = atoi(argv[2]), K = atoi(argv[3]), degq = atoi(argv[4]);
        int gmode = argc >= 6 ? atoi(argv[5]) : 1;
        int nsamp = argc >= 7 ? atoi(argv[6]) : 100000;
        unsigned seed = argc >= 8 ? (unsigned)strtoul(argv[7], nullptr, 10) : 1u;
        return cmd_measure(n, K, degq, gmode, nsamp, seed);
    }
    if (cmd == "hill") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int restarts = argc >= 5 ? atoi(argv[4]) : 4;
        int passes = argc >= 6 ? atoi(argv[5]) : 3;
        unsigned seed = argc >= 7 ? (unsigned)strtoul(argv[6], nullptr, 10) : 1u;
        return cmd_hill(n, K, restarts, passes, seed);
    }
    if (cmd == "randmax") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int trials = argc >= 5 ? atoi(argv[4]) : 64;
        unsigned seed = argc >= 6 ? (unsigned)strtoul(argv[5], nullptr, 10) : 1u;
        return cmd_randmax(n, K, trials, seed);
    }
    if (cmd == "e123sym") return cmd_e123sym(atoi(argv[2]));
    if (cmd == "measure_sym") {
        int n = atoi(argv[2]), K = atoi(argv[3]), degq = atoi(argv[4]);
        int gmode = argc >= 6 ? atoi(argv[5]) : 0;
        int nsamp = argc >= 7 ? atoi(argv[6]) : 0;
        unsigned seed = argc >= 8 ? (unsigned)strtoul(argv[7], nullptr, 10) : 1u;
        return cmd_measure_sym(n, K, degq, gmode, nsamp, seed);
    }
    if (cmd == "bbr") return cmd_bbr();
    fprintf(stderr, "unknown command %s\n", cmd.c_str());
    return 2;
}
