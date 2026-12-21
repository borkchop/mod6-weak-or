// Exact F_3 monomial ranks of low-degree polynomials restricted to Z(q).
// Compile: g++ -O3 -std=c++17 experiments/wave26f_rs_zq/rank_zq.cpp -o /tmp/rank_zq
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;

static int popcnt(uint64_t x) { return __builtin_popcountll(x); }

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static vector<vector<long long>> binom_small;

static void init_binom(int nmax) {
    binom_small.assign(nmax + 1, vector<long long>(nmax + 1, 0));
    for (int n = 0; n <= nmax; ++n) {
        binom_small[n][0] = 1;
        for (int k = 1; k <= n; ++k)
            binom_small[n][k] = binom_small[n - 1][k - 1] + binom_small[n - 1][k];
    }
}

static long long Cnk(int n, int k) {
    if (n < 0 || k < 0 || k > n) return 0;
    return binom_small[n][k];
}

static int Cnk_mod(int n, int k, int p) {
    if (n < 0 || k < 0 || k > n) return 0;
    // Lucas for p = 2 or 3, n fits in the tables we need (n <= 66).
    int res = 1;
    while (n > 0 || k > 0) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 1; i <= ki; ++i) c = c * (ni - ki + i) / i;
        res = (res * (c % p)) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static long long dim_upto(int N, int k) {
    long long s = 0;
    for (int j = 0; j <= k && j <= N; ++j) s += Cnk(N, j);
    return s;
}

// -------------------- F_3 incremental rank --------------------

struct RankF3 {
    int cols;
    vector<vector<uint8_t>> piv;
    vector<int> lead;
    vector<uint8_t> row;

    explicit RankF3(int c) : cols(c), row(c) {}

    int rank() const { return (int)piv.size(); }

    // Insert a dense row. Returns true if the rank increased.
    bool insert(const uint8_t *v) {
        copy(v, v + cols, row.begin());
        for (size_t p = 0; p < piv.size(); ++p) {
            uint8_t f = row[lead[p]];
            if (!f) continue;
            const uint8_t *pr = piv[p].data();
            if (f == 1) {
                for (int j = 0; j < cols; ++j) {
                    int t = row[j] - pr[j];
                    row[j] = (uint8_t)(t < 0 ? t + 3 : t);
                }
            } else {
                for (int j = 0; j < cols; ++j) {
                    int t = row[j] - 2 * pr[j];
                    row[j] = (uint8_t)mod3(t);
                }
            }
        }
        int lead_col = -1;
        for (int j = 0; j < cols; ++j) {
            if (row[j]) {
                lead_col = j;
                break;
            }
        }
        if (lead_col < 0) return false;
        uint8_t inv = row[lead_col] == 1 ? 1 : 2; // inverse of 1 is 1, of 2 is 2
        if (inv != 1) {
            for (int j = lead_col; j < cols; ++j) row[j] = (uint8_t)mod3(row[j] * inv);
        }
        // Keep pivots reduced on the new leading column.
        for (size_t p = 0; p < piv.size(); ++p) {
            uint8_t f = piv[p][lead_col];
            if (!f) continue;
            if (f == 1) {
                for (int j = 0; j < cols; ++j) {
                    int t = piv[p][j] - row[j];
                    piv[p][j] = (uint8_t)(t < 0 ? t + 3 : t);
                }
            } else {
                for (int j = 0; j < cols; ++j) {
                    piv[p][j] = (uint8_t)mod3(piv[p][j] - 2 * row[j]);
                }
            }
        }
        piv.push_back(row);
        lead.push_back(lead_col);
        return true;
    }
};

static vector<uint64_t> monomials_upto(int N, int k) {
    vector<uint64_t> m;
    uint64_t lim = 1ULL << N;
    m.reserve((size_t)dim_upto(N, k));
    for (uint64_t s = 0; s < lim; ++s)
        if (popcnt(s) <= k) m.push_back(s);
    return m;
}

static void fill_monomial_row(uint64_t x, const vector<uint64_t> &monos, uint8_t *row) {
    for (size_t i = 0; i < monos.size(); ++i)
        row[i] = ((x & monos[i]) == monos[i]) ? 1 : 0;
}

struct RankResult {
    int rank = 0;
    long long scanned = 0;
    bool exact = false;
};

static RankResult rank_on_points(const vector<uint64_t> &Z, int N, int k, long long scan_cap) {
    RankResult out;
    auto monos = monomials_upto(N, k);
    int cols = (int)monos.size();
    RankF3 rk(cols);
    vector<uint8_t> row(cols);
    long long n = (long long)Z.size();
    if (n == 0) {
        out.exact = true;
        return out;
    }
    // Mix weights: stride through Z, then finish any remainder if needed.
    long long stride = 1000003;
    while (std::gcd(stride, n) != 1) ++stride;
    long long idx = 0;
    long long limit = scan_cap < 0 ? n : min(scan_cap, n);
    for (long long t = 0; t < n && out.scanned < limit; ++t) {
        uint64_t x = Z[(size_t)idx];
        fill_monomial_row(x, monos, row.data());
        rk.insert(row.data());
        ++out.scanned;
        if (rk.rank() == cols) break;
        idx = (idx + stride) % n;
    }
    out.rank = rk.rank();
    out.exact = (out.rank == cols) || (out.scanned == n);
    (void)N;
    return out;
}

// Origin indicator lies in the degree-<=k span on Z iff the augmented system is consistent.
static bool origin_in_span(const vector<uint64_t> &Z, int N, int k) {
    auto monos = monomials_upto(N, k);
    int cols = (int)monos.size();
    RankF3 rk(cols + 1);
    vector<uint8_t> row(cols + 1);
    for (uint64_t x : Z) {
        fill_monomial_row(x, monos, row.data());
        row[cols] = (x == 0) ? 1 : 0;
        // If the coefficient part vanishes but rhs does not, inconsistent.
        // RankF3 insert treats the whole row; detect inconsistency afterwards via a second pass.
        rk.insert(row.data());
    }
    // Re-check: a dependency 0 = 1 would have created a pivot in the rhs column
    // only if every coefficient column was already eliminated. Easier to solve by
    // comparing ranks of coefficient matrix and augmented matrix.
    RankF3 coeff(cols);
    vector<uint8_t> crow(cols);
    for (uint64_t x : Z) {
        fill_monomial_row(x, monos, crow.data());
        coeff.insert(crow.data());
    }
    return coeff.rank() == rk.rank();
}

static int origin_degree_exact(const vector<uint64_t> &Z, int N) {
    for (int k = 0; k <= N; ++k)
        if (origin_in_span(Z, N, k)) return k;
    return N + 1;
}

// -------------------- evaluators --------------------

static int weight_u(uint64_t x) { return __builtin_popcountll(x); }

// q = e1 + ... + ed over F_2, for the elementary-symmetric seed of degree d.
// For the classical period construction, q vanishes iff the weight is 0 mod 2^{floor(log2(d+1)) wait}.
// We evaluate the sum of all elementary monomials of degree 1..d by binomial parity.
static int elem_sum_f2(int w, int d) {
    int s = 0;
    for (int j = 1; j <= d; ++j) s ^= (Cnk_mod(w, j, 2));
    return s;
}

static int matching_pairs_full(uint64_t x, int p) {
    int full = 0;
    for (int i = 0; i < p; ++i) {
        uint32_t a = 1u << (2 * i), b = 1u << (2 * i + 1);
        if ((x & a) && (x & b)) ++full;
    }
    return full;
}

static int matching_q(uint64_t x, int p) {
    return (weight_u(x) + matching_pairs_full(x, p)) & 1;
}

static int matching_F(uint64_t x, int p) {
    return mod3(weight_u(x) + 2 * matching_pairs_full(x, p));
}

static int e123_F(int w) {
    return mod3(2 * Cnk_mod(w, 2, 3) + Cnk_mod(w, 3, 3));
}

// Two-block degree-6 binary coefficients from TwoBlockRecords.lean.
static const int Q6_TYPES[][2] = {
    {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6},
    {1, 0}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
    {2, 0}, {2, 1}, {2, 2}, {2, 3}, {2, 4},
    {3, 0}, {3, 1}, {3, 2}, {3, 3},
    {4, 0}, {4, 1}, {4, 2}};
static const int Q6_COEFF[] = {
    1, 1, 1, 1, 1, 1,
    1, 1, 1, 0, 1, 0,
    1, 0, 1, 0, 0,
    1, 0, 1, 0,
    1, 1, 1};
static const int F6_COEFF[] = {
    1, 0, 1, 0, 2, 2,
    1, 0, 2, 0, 2, 1,
    2, 0, 0, 0, 0,
    2, 2, 0, 2,
    2, 0, 0};

static int twoblock_eval(int wa, int wb, const int *coeff, int mod) {
    int s = 0;
    for (int t = 0; t < 24; ++t) {
        int term = Cnk_mod(wa, Q6_TYPES[t][0], mod) * Cnk_mod(wb, Q6_TYPES[t][1], mod);
        s += coeff[t] * term;
    }
    return mod == 2 ? (s & 1) : mod3(s);
}

// Random multilinear F_2 polynomial of degree <= d, q(0) = 0.
static vector<uint8_t> random_q_values(int N, int d, uint64_t seed) {
    uint64_t M = 1ULL << N;
    vector<uint8_t> anf(M, 0), val(M, 0);
    uint64_t st = seed ? seed : 1;
    auto rnd = [&]() {
        st ^= st << 7;
        st ^= st >> 9;
        st *= 0x9e3779b97f4a7c15ULL;
        return st;
    };
    for (uint64_t s = 1; s < M; ++s)
        if (popcnt(s) <= d) anf[s] = (uint8_t)(rnd() & 1);
    val.swap(anf);
    for (int b = 0; b < N; ++b) {
        uint64_t bit = 1ULL << b;
        for (uint64_t x = 0; x < M; ++x)
            if (x & bit) val[x] ^= val[x ^ bit];
    }
    return val;
}

static vector<uint64_t> collect_zeros_values(const vector<uint8_t> &qval) {
    vector<uint64_t> Z;
    for (uint64_t x = 0; x < qval.size(); ++x)
        if (qval[x] == 0) Z.push_back(x);
    return Z;
}

// -------------------- symmetric origin degree via averaged dual --------------------

// Returns the least K such that the origin indicator of a union of weight layers
// lies in the degree-<=K monomial span over F_3. Exact when Z is S_N-invariant.
static int symmetric_origin_degree(int N, const vector<int> &zero_weights) {
    int m = (int)zero_weights.size();
    // Unknowns mu[w] for each zero weight, including 0.
    for (int K = 0; K <= N; ++K) {
        // Constraints j = 0..K: sum_w mu[w] * C(N-j, w-j) = 0.
        int rows = K + 1;
        vector<vector<int>> A(rows, vector<int>(m, 0));
        for (int j = 0; j <= K; ++j) {
            for (int t = 0; t < m; ++t) {
                int w = zero_weights[t];
                A[j][t] = Cnk_mod(N - j, w - j, 3);
            }
        }
        auto rank_of = [&](vector<vector<int>> M) {
            int R = (int)M.size(), Cc = m, r = 0;
            for (int c = 0; c < Cc && r < R; ++c) {
                int piv = -1;
                for (int i = r; i < R; ++i)
                    if (M[i][c]) {
                        piv = i;
                        break;
                    }
                if (piv < 0) continue;
                swap(M[r], M[piv]);
                int inv = M[r][c] == 1 ? 1 : 2;
                for (int j = c; j < Cc; ++j) M[r][j] = mod3(M[r][j] * inv);
                for (int i = 0; i < R; ++i)
                    if (i != r && M[i][c]) {
                        int f = M[i][c];
                        for (int j = c; j < Cc; ++j) M[i][j] = mod3(M[i][j] - f * M[r][j]);
                    }
                ++r;
            }
            return r;
        };
        int r0 = rank_of(A);
        // Force mu(weight 0) = 0 by adding that equation. Weight 0 is index of value 0.
        int z0 = -1;
        for (int t = 0; t < m; ++t)
            if (zero_weights[t] == 0) z0 = t;
        vector<vector<int>> B = A;
        vector<int> extra(m, 0);
        extra[z0] = 1;
        B.push_back(extra);
        int r1 = rank_of(B);
        // Dual with mu(0) != 0 exists iff forcing mu(0)=0 increases rank? 
        // If r1 > r0, the equation mu(0)=0 is independent, so some kernel vector has mu(0) != 0.
        // Kernel here is the dual certificate space. Yes.
        bool dual_nonzero_origin = (r1 > r0);
        if (!dual_nonzero_origin) return K;
    }
    return N + 1;
}

static vector<int> zero_weights_elem(int N, int d) {
    vector<int> W;
    for (int w = 0; w <= N; ++w)
        if (elem_sum_f2(w, d) == 0) W.push_back(w);
    return W;
}

// Search symmetric degree-d pairs and return one q-coefficient tuple achieving max N.
struct SymWitness {
    int N = 0;
    int d = 0;
    vector<int> qc, fc; // qc[j] in {0,1}, fc[j] in {0,1,2}, index = degree j
};

static int sym_q_eval(const vector<int> &qc, int w) {
    int s = 0;
    for (int j = 1; j < (int)qc.size(); ++j)
        if (qc[j]) s ^= Cnk_mod(w, j, 2);
    return s;
}

static int sym_F_eval(const vector<int> &fc, int w) {
    int s = 0;
    for (int j = 1; j < (int)fc.size(); ++j) s += fc[j] * Cnk_mod(w, j, 3);
    return mod3(s);
}

static bool sym_pair_ok(const vector<int> &qc, const vector<int> &fc, int N) {
    for (int w = 1; w <= N; ++w)
        if (sym_q_eval(qc, w) == 0 && sym_F_eval(fc, w) == 0) return false;
    return true;
}

static SymWitness best_symmetric(int d, int Nmax) {
    SymWitness best;
    best.d = d;
    best.qc.assign(d + 1, 0);
    best.fc.assign(d + 1, 0);
    int qcount = 1 << d;
    // F coefficients: 3^d
    int fcount = 1;
    for (int i = 0; i < d; ++i) fcount *= 3;
    for (int qm = 1; qm < qcount; ++qm) { // skip q = 0
        vector<int> qc(d + 1, 0);
        for (int j = 1; j <= d; ++j) qc[j] = (qm >> (j - 1)) & 1;
        for (int fm = 1; fm < fcount; ++fm) {
            vector<int> fc(d + 1, 0);
            int t = fm;
            for (int j = 1; j <= d; ++j) {
                fc[j] = t % 3;
                t /= 3;
            }
            int N = 0;
            while (N + 1 <= Nmax && sym_pair_ok(qc, fc, N + 1)) ++N;
            if (N > best.N) {
                best.N = N;
                best.qc = qc;
                best.fc = fc;
            }
        }
    }
    return best;
}

static void emit_rank_row(const string &tag, int N, int d, int k, long long zcard,
                          const RankResult &rr) {
    long long D = dim_upto(N, k);
    cout << tag << '\t' << N << '\t' << d << '\t' << k << '\t' << zcard << '\t' << D << '\t'
         << rr.rank << '\t' << (rr.exact ? "exact" : "lower") << '\t' << rr.scanned << '\n';
}


int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_binom(66);
    string mode = argc > 1 ? argv[1] : "all";

    cout << "tag\tN\td\tk\tZ\tD_k\trank\tstatus\tscanned\n";

    auto run_family = [&](const string &tag, int N, int d, const vector<uint64_t> &Z,
                          int kmax, long long scan_cap) {
        for (int k = 0; k <= kmax; ++k) {
            long long D = dim_upto(N, k);
            // Skip hopeless exact ranks: if D_k is huge, only attempt a capped scan
            // that can still certify full rank.
            long long cap = scan_cap;
            if (D > 12000 && cap < 0) cap = 400000;
            RankResult rr = rank_on_points(Z, N, k, cap);
            emit_rank_row(tag, N, d, k, (long long)Z.size(), rr);
            cerr << tag << " N=" << N << " k=" << k << " rank=" << rr.rank
                 << (rr.exact ? " exact" : " lower") << " scanned=" << rr.scanned << "\n";
        }
    };

    if (mode == "small" || mode == "all") {
        // d=1, N=5, q = e1
        {
            int N = 5;
            vector<uint64_t> Z;
            for (uint64_t x = 0; x < (1ULL << N); ++x)
                if ((popcnt(x) & 1) == 0) Z.push_back(x);
            run_family("d1_parity", N, 1, Z, 5, -1);
            int od = origin_degree_exact(Z, N);
            cout << "origin_degree\td1_parity\t" << N << "\t" << od << "\n";
        }
        // d=2, N=10 matching
        {
            int N = 10, p = 5;
            vector<uint64_t> Z;
            for (uint64_t x = 0; x < (1ULL << N); ++x)
                if (matching_q(x, p) == 0) Z.push_back(x);
            run_family("d2_matching", N, 2, Z, 6, -1);
            int od = origin_degree_exact(Z, N);
            cout << "origin_degree\td2_matching\t" << N << "\t" << od << "\n";
            // weak-OR check
            int common = 0;
            for (uint64_t x = 1; x < (1ULL << N); ++x)
                if (matching_q(x, p) == 0 && matching_F(x, p) == 0) ++common;
            cout << "weakOR_common_zeros\td2_matching\t" << common << "\n";
        }
        // full cube baseline at N=10
        {
            int N = 10;
            vector<uint64_t> Z(1u << N);
            iota(Z.begin(), Z.end(), 0);
            run_family("full_cube", N, 0, Z, 4, -1);
        }
        // random degree-2 q at N=10 and N=12
        for (int N : {10, 12}) {
            for (int s = 0; s < 8; ++s) {
                auto qv = random_q_values(N, 2, 0xC0FFEEULL + 17 * N + s);
                auto Z = collect_zeros_values(qv);
                string tag = "rand_d2_N" + to_string(N) + "_s" + to_string(s);
                run_family(tag, N, 2, Z, 4, -1);
            }
        }
        // random degree-3 q at N=14
        for (int s = 0; s < 4; ++s) {
            int N = 14;
            auto qv = random_q_values(N, 3, 0xBADC0DEULL + s);
            auto Z = collect_zeros_values(qv);
            string tag = "rand_d3_N14_s" + to_string(s);
            run_family(tag, N, 3, Z, 4, -1);
        }
        // symmetric cubic zeros at N=16, exact ranks through k=4
        {
            int N = 16;
            vector<uint64_t> Z;
            for (uint64_t x = 0; x < (1ULL << N); ++x)
                if ((popcnt(x) % 4) == 0) Z.push_back(x);
            run_family("d3_e123_N16", N, 3, Z, 4, -1);
            int od = origin_degree_exact(Z, N);
            cout << "origin_degree\td3_e123_N16\t" << N << "\t" << od << "\n";
        }
    }

    if (mode == "n27" || mode == "all") {
        int N = 27;
        vector<uint64_t> Z;
        Z.reserve(1u << 25);
        for (uint64_t x = 0; x < (1ULL << N); ++x)
            if ((popcnt(x) & 3) == 0) Z.push_back(x);
        // k up to 3 exactly if the scan finishes; k=4 with a cap.
        run_family("d3_e123_N27", N, 3, Z, 3, -1);
        {
            RankResult rr = rank_on_points(Z, N, 4, 24000);
            emit_rank_row("d3_e123_N27", N, 3, 4, (long long)Z.size(), rr);
        }
        // Upper bound from the explicit partner F = 2 e2 + e3: 1 - F^2 separates
        // the origin on Z(q) and has degree at most 6.
        int sep_fail = 0;
        for (uint64_t x : Z) {
            int F = e123_F(popcnt(x));
            int P = mod3(1 - F * F);
            if (x == 0) {
                if (P != 1) ++sep_fail;
            } else if (P != 0) {
                ++sep_fail;
            }
        }
        cout << "separator_degree_ub\td3_e123_N27\t6\tfails\t" << sep_fail << "\n";
        cout << "Z_card\td3_e123_N27\t" << Z.size() << "\n";

        for (int s = 0; s < 3; ++s) {
            auto qv = random_q_values(N, 3, 0xABCDEFULL + 91 * s);
            auto Zr = collect_zeros_values(qv);
            string tag = "rand_d3_N27_s" + to_string(s);
            run_family(tag, N, 3, Zr, 3, 300000);
            cout << "Z_card\t" << tag << "\t" << Zr.size() << "\n";
        }
    }

    if (mode == "large" || mode == "all") {
        // Symmetric witnesses through degree 6, origin degree by averaged dual.
        for (int d = 1; d <= 6; ++d) {
            SymWitness w = best_symmetric(d, 90);
            cout << "sym_witness\td=" << d << "\tN=" << w.N << "\tqc=";
            for (int j = 1; j <= d; ++j) cout << w.qc[j] << (j == d ? '\0' : ',');
            cout << "\tfc=";
            for (int j = 1; j <= d; ++j) cout << w.fc[j] << (j == d ? '\0' : ',');
            cout << "\n";
            vector<int> Zw;
            long long zc = 0;
            for (int wt = 0; wt <= w.N; ++wt) {
                if (sym_q_eval(w.qc, wt) == 0) {
                    Zw.push_back(wt);
                    zc += Cnk(w.N, wt);
                }
            }
            // 1 - F^2 is an origin separator of degree at most 2d, so the
            // unrestricted origin degree is at most 2d. Do not symmetrize the
            // dual over F_3: |S_N| is divisible by 3 for N >= 3, so averaging
            // kills the origin mass.
            int sep_fail = 0;
            for (int wt = 0; wt <= w.N; ++wt) {
                if (sym_q_eval(w.qc, wt) != 0) continue;
                int F = sym_F_eval(w.fc, wt);
                int P = mod3(1 - F * F);
                if (wt == 0) {
                    if (P != 1) ++sep_fail;
                } else if (P != 0) {
                    ++sep_fail;
                }
            }
            cout << "separator_degree_ub\tsym_d" << d << "\t" << w.N << "\t"
                 << (2 * d) << "\tfails\t" << sep_fail << "\tZ=" << zc << "\n";
        }

        // Sampled ranks for the d=4 symmetric witness and the two-block d=6 pair.
        {
            SymWitness w = best_symmetric(4, 90);
            int N = w.N;
            // Sample points; keep those in Z(q).
            vector<uint64_t> Zs;
            uint64_t st = 0x123456789ULL;
            auto rnd = [&]() {
                st ^= st << 7;
                st ^= st >> 9;
                return st;
            };
            for (int t = 0; t < 400000; ++t) {
                uint64_t x = rnd() & ((N == 64) ? ~0ULL : ((1ULL << N) - 1));
                if (N < 64) x &= (1ULL << N) - 1;
                int wt = popcnt(x);
                if (sym_q_eval(w.qc, wt) == 0) Zs.push_back(x);
            }
            // Always include the origin.
            Zs.push_back(0);
            sort(Zs.begin(), Zs.end());
            Zs.erase(unique(Zs.begin(), Zs.end()), Zs.end());
            for (int k = 1; k <= 3; ++k) {
                RankResult rr = rank_on_points(Zs, N, k, -1);
                // Sample rank is a lower bound on the true rank.
                rr.exact = false;
                if (rr.rank == dim_upto(N, k)) rr.exact = true; // full column rank certified
                emit_rank_row("sample_sym_d4", N, 4, k, (long long)Zs.size(), rr);
            }
            cout << "sample_Z\tsym_d4\t" << Zs.size() << "\n";
        }
        {
            int N = 66, a = 4;
            vector<uint64_t> Zs;
            uint64_t st = 0x9999ULL;
            auto rnd = [&]() {
                st ^= st << 7;
                st ^= st >> 9;
                st *= 0xbf58476d1ce4e5b9ULL;
                return st;
            };
            for (int t = 0; t < 300000; ++t) {
                uint64_t x = rnd() & ((1ULL << N) - 1);
                int wa = popcnt(x & ((1ULL << a) - 1));
                int wb = popcnt(x >> a);
                if (twoblock_eval(wa, wb, Q6_COEFF, 2) == 0) Zs.push_back(x);
            }
            Zs.push_back(0);
            sort(Zs.begin(), Zs.end());
            Zs.erase(unique(Zs.begin(), Zs.end()), Zs.end());
            for (int k = 1; k <= 2; ++k) {
                RankResult rr = rank_on_points(Zs, N, k, -1);
                rr.exact = (rr.rank == dim_upto(N, k));
                emit_rank_row("sample_twoblock_d6", N, 6, k, (long long)Zs.size(), rr);
            }
            // Count |Z| by block weights.
            long long zc = 0;
            long long common = 0;
            for (int wa = 0; wa <= 4; ++wa)
                for (int wb = 0; wb <= 62; ++wb) {
                    int qv = twoblock_eval(wa, wb, Q6_COEFF, 2);
                    int fv = twoblock_eval(wa, wb, F6_COEFF, 3);
                    long long ways = Cnk(4, wa) * Cnk(62, wb);
                    if (qv == 0) zc += ways;
                    if ((wa + wb) > 0 && qv == 0 && fv == 0) common += ways;
                }
            cout << "Z_card\ttwoblock_d6\t" << zc << "\n";
            cout << "weakOR_common_zeros\ttwoblock_d6\t" << common << "\n";
        }
    }

    return 0;
}
