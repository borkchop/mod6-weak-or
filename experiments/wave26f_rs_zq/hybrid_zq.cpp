// Razborov-Smolensky / F^2 hybrid checks on Z(q).
// Compile: g++ -O3 -std=c++17 experiments/wave26f_rs_zq/hybrid_zq.cpp -o /tmp/hybrid_zq
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

static int popcnt(uint64_t x) { return __builtin_popcountll(x); }
static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

static long long binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

static long long dim_upto(int N, int k) {
    long long s = 0;
    for (int j = 0; j <= k && j <= N; ++j) s += binom(N, j);
    return s;
}

static int Cmod(int n, int k, int p) {
    if (n < 0 || k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 1; i <= ki; ++i) c = c * (ni - ki + i) / i;
        res = res * (c % p) % p;
        n /= p;
        k /= p;
    }
    return res;
}

struct RankF3 {
    int cols;
    vector<vector<uint8_t>> piv;
    vector<int> lead;
    vector<uint8_t> row;
    explicit RankF3(int c) : cols(c), row(c) {}
    int rank() const { return (int)piv.size(); }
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
                for (int j = 0; j < cols; ++j) row[j] = (uint8_t)mod3(row[j] - 2 * pr[j]);
            }
        }
        int lead_col = -1;
        for (int j = 0; j < cols; ++j)
            if (row[j]) {
                lead_col = j;
                break;
            }
        if (lead_col < 0) return false;
        if (row[lead_col] != 1) {
            for (int j = lead_col; j < cols; ++j) row[j] = (uint8_t)mod3(2 * row[j]);
        }
        for (size_t p = 0; p < piv.size(); ++p) {
            uint8_t f = piv[p][lead_col];
            if (!f) continue;
            if (f == 1) {
                for (int j = 0; j < cols; ++j) {
                    int t = piv[p][j] - row[j];
                    piv[p][j] = (uint8_t)(t < 0 ? t + 3 : t);
                }
            } else {
                for (int j = 0; j < cols; ++j) piv[p][j] = (uint8_t)mod3(piv[p][j] - 2 * row[j]);
            }
        }
        piv.push_back(row);
        lead.push_back(lead_col);
        return true;
    }
};

static vector<uint64_t> monomials_upto(int N, int k) {
    vector<uint64_t> m;
    for (uint64_t s = 0; s < (1ULL << N); ++s)
        if (popcnt(s) <= k) m.push_back(s);
    return m;
}

static int matching_full(uint64_t x, int p) {
    int full = 0;
    for (int i = 0; i < p; ++i)
        if ((x >> (2 * i) & 1) && (x >> (2 * i + 1) & 1)) ++full;
    return full;
}

struct PairSpec {
    string name;
    int N, d, p;
    // kind: 1 parity/sum, 2 matching, 3 e123
    int kind;
};

static int eval_q(const PairSpec &ps, uint64_t x) {
    int w = popcnt(x);
    if (ps.kind == 1) return w & 1;
    if (ps.kind == 2) return (w + matching_full(x, ps.p)) & 1;
    int s = 0;
    for (int j = 1; j <= 3; ++j) s ^= Cmod(w, j, 2);
    return s;
}

static int eval_F(const PairSpec &ps, uint64_t x) {
    int w = popcnt(x);
    if (ps.kind == 1) return mod3(w);
    if (ps.kind == 2) return mod3(w + 2 * matching_full(x, ps.p));
    return mod3(2 * Cmod(w, 2, 3) + Cmod(w, 3, 3));
}

static void analyze(const PairSpec &ps) {
    int N = ps.N;
    uint64_t M = 1ULL << N;
    long long agree_or = 0;     // F^2 equals OR on the full cube
    long long agree_or_Z = 0;   // F^2 equals OR on Z(q)
    long long zcard = 0;
    long long F_zero_off = 0;   // nonzero x outside Z with F=0, irrelevant
    vector<uint64_t> Z;
    for (uint64_t x = 0; x < M; ++x) {
        int F = eval_F(ps, x);
        int F2 = mod3(F * F);
        int OR = x ? 1 : 0;
        if (F2 == OR) ++agree_or;
        if (eval_q(ps, x) == 0) {
            Z.push_back(x);
            ++zcard;
            if (F2 == OR) ++agree_or_Z;
        } else if (x && F == 0) {
            ++F_zero_off;
        }
    }

    cout << "pair\t" << ps.name << "\tN\t" << N << "\td\t" << ps.d << "\n";
    cout << "Z\t" << zcard << "\tdensity\t" << (double)zcard / (double)M << "\n";
    cout << "F2_equals_OR_on_Z\t" << agree_or_Z << "\tof\t" << zcard << "\n";
    cout << "F2_equals_OR_on_cube\t" << agree_or << "\tof\t" << M
         << "\tfraction\t" << (double)agree_or / (double)M << "\n";
    cout << "cube_disagreement\t" << (M - agree_or) << "\n";
    cout << "two_to_N_minus_d\t" << (1LL << (N - ps.d)) << "\n";
    (void)F_zero_off;

    // Multiplication by F^2 on Z: F^2 is 0 at the origin and 1 elsewhere.
    // Compare rank of degree-<=k monomials with rank of those monomials times F^2.
    int kmax = min(N, 2 * ps.d + 1);
    if (N >= 16) kmax = min(kmax, 4);
    for (int k = 0; k <= kmax; ++k) {
        auto monos = monomials_upto(N, k);
        int cols = (int)monos.size();
        RankF3 base(cols), mult(cols), both(2 * cols);
        vector<uint8_t> row(cols), mrow(cols), brow(2 * cols);
        for (uint64_t x : Z) {
            int F = eval_F(ps, x);
            int F2 = mod3(F * F);
            for (int i = 0; i < cols; ++i) {
                uint8_t v = ((x & monos[i]) == monos[i]) ? 1 : 0;
                row[i] = v;
                mrow[i] = (uint8_t)mod3(v * F2);
                brow[i] = v;
                brow[cols + i] = mrow[i];
            }
            base.insert(row.data());
            mult.insert(mrow.data());
            both.insert(brow.data());
        }
        long long D = dim_upto(N, k);
        cout << "hybrid\tk\t" << k << "\tD\t" << D << "\trankV\t" << base.rank()
             << "\trankF2V\t" << mult.rank() << "\trankJoin\t" << both.rank()
             << "\tjoin_le_D_of_k_plus_2d\t" << dim_upto(N, min(N, k + 2 * ps.d)) << "\n";
    }
}

int main() {
    vector<PairSpec> pairs = {
        {"d1_sum", 5, 1, 0, 1},
        {"d2_matching", 10, 2, 5, 2},
        {"d3_e123", 12, 3, 0, 3},
    };
    // N=16 e123 is still cheap enough for the agreement counts; ranks through k=4.
    pairs.push_back({"d3_e123", 16, 3, 0, 3});

    for (const auto &ps : pairs) analyze(ps);

    // Explicit Razborov-Smolensky comparison at the witness parameters:
    // constant-error approximation of OR/MAJ needs degree Omega(sqrt(N)),
    // while these pairs have d = O(log N) and Z-density at least 2^{-d}.
    cout << "rs_note\tMAJ_OR_constant_error_degree_Omega_sqrtN\n";
    for (auto [N, d] : {pair<int, int>{5, 1}, {10, 2}, {27, 3}, {36, 4}, {66, 6}}) {
        double dens = 1.0 / (double)(1LL << d);
        cout << "density_floor\tN\t" << N << "\td\t" << d << "\t2^{-d}\t" << dens
             << "\tsqrtN\t" << sqrt((double)N) << "\n";
    }
    return 0;
}
