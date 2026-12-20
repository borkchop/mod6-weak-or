// Exact symmetric analysis of q = e1+e2+e3: polar ranks, P=1-b^2, and
// origin-degree bounds for derivatives via S_w x S_{N-w} orbit reduction.
// Invariant dual => lower bound; invariant separator => upper bound.
//
// Compile: g++ -O3 -std=c++17 experiments/sym_deriv_n27.cpp -o /tmp/sym_deriv_n27
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using namespace std;

static int N;
static int C2[64][64];
static int C3[64][64]; // binomial mod 3

static int binom_mod(int n, int k, int p) {
    if (k < 0 || n < 0 || k > n) return 0;
    int r = 1;
    // Lucas-free small n
    long long num = 1, den = 1;
    for (int i = 1; i <= k; ++i) {
        num *= (n - k + i);
        den *= i;
        long long g = std::gcd(num, den);
        num /= g;
        den /= g;
    }
    return (int)((num / den) % p);
}

static void init_binom() {
    for (int n = 0; n < 64; ++n) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k <= n; ++k) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
    }
}

static int q_weight(int w) { return (w % 4 == 0) ? 0 : 1; }

static int b_twoE2E3(int w) {
    // 2*C(w,2) + C(w,3) mod 3
    return (2 * C3[w][2] + C3[w][3]) % 3;
}
static int b_E2_2E3(int w) {
    return (C3[w][2] + 2 * C3[w][3]) % 3;
}
static int P_from_b(int b) { return (1 - (b * b) % 3 + 3) % 3; }

static int sub3(int a, int b) {
    int s = a - b;
    return s < 0 ? s + 3 : s;
}
static int mul3(int a, int b) { return (a * b) % 3; }
static int inv3(int a) { return a; }

static int rank_f3(vector<vector<int>> A) {
    if (A.empty()) return 0;
    int rows = (int)A.size(), cols = (int)A[0].size();
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        int inv = inv3(A[r][c]);
        if (inv != 1)
            for (int j = c; j < cols; ++j) A[r][j] = mul3(A[r][j], inv);
        for (int i = 0; i < rows; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j < cols; ++j) A[i][j] = sub3(A[i][j], mul3(f, A[r][j]));
            }
        ++r;
    }
    return r;
}

static bool solvable_f3(vector<vector<int>> A, vector<int> rhs) {
    int rows = (int)A.size(), cols = A.empty() ? 0 : (int)A[0].size();
    for (int i = 0; i < rows; ++i) A[i].push_back(rhs[i]);
    int r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        int inv = inv3(A[r][c]);
        if (inv != 1)
            for (int j = c; j <= cols; ++j) A[r][j] = mul3(A[r][j], inv);
        for (int i = 0; i < rows; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j <= cols; ++j) A[i][j] = sub3(A[i][j], mul3(f, A[r][j]));
            }
        ++r;
    }
    for (int i = r; i < rows; ++i)
        if (A[i][cols]) return false;
    return true;
}

// Derivative zero test for shift weight w, overlap i on supp(a), j outside.
static int Qa_zero(int w, int i, int j) {
    int wt = i + j;
    int wt2 = (w - i) + j;
    int qa = q_weight(w);
    int qx = q_weight(wt);
    int qxa = q_weight(wt2);
    return (qxa ^ qx ^ qa ^ 0) == 0;
}

static long long binom_ll(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r;
}

// Polar rank of Q_a for e1e2e3, a of weight w. Matrix B(e_s,e_t).
static int polar_rank_weight(int w) {
    // Coordinates: 0..w-1 in A, w..N-1 outside. Use a = bits 0..w-1.
    vector<int> a(N, 0);
    for (int i = 0; i < w; ++i) a[i] = 1;
    auto q_of = [&](const vector<int> &x) {
        int wt = 0;
        for (int v : x) wt += v;
        return q_weight(wt);
    };
    auto Qa = [&](vector<int> x) {
        vector<int> xa = x;
        for (int i = 0; i < N; ++i) xa[i] ^= a[i];
        return q_of(xa) ^ q_of(x) ^ q_of(a);
    };
    vector<int> zero(N, 0), ei(N), ej(N), eij(N);
    int q0 = Qa(zero);
    vector<int> basis;
    for (int s = 0; s < N; ++s) {
        int row = 0;
        for (int t = 0; t < N; ++t) {
            fill(ei.begin(), ei.end(), 0);
            fill(ej.begin(), ej.end(), 0);
            fill(eij.begin(), eij.end(), 0);
            ei[s] = 1;
            ej[t] = 1;
            eij[s] ^= 1;
            eij[t] ^= 1;
            int b = Qa(eij) ^ Qa(ei) ^ Qa(ej) ^ q0;
            if (b) row |= 1 << t; // N<=27, t<32? N=28 t<28, OK for 32-bit; N=28 still <32
        }
        for (int p : basis) {
            int hb = 31 - __builtin_clz((unsigned)p);
            if (row & (1 << hb)) row ^= p;
        }
        if (row) {
            int hb = 31 - __builtin_clz((unsigned)row);
            for (int &p : basis)
                if (p & (1 << hb)) p ^= row;
            basis.push_back(row);
        }
    }
    return (int)basis.size();
}

struct Bound {
    int lo, hi; // lo <= o <= hi; hi=-1 if no invariant separator found up to N
    bool exact;
};

static Bound deriv_origin_bounds(int w) {
    int inA = w, outA = N - w;
    // orbits that are zeros of Qa
    vector<pair<int, int>> Z;
    for (int i = 0; i <= inA; ++i)
        for (int j = 0; j <= outA; ++j)
            if (Qa_zero(w, i, j)) Z.push_back({i, j});

    auto invariant_sep = [&](int k) {
        vector<pair<int, int>> mons;
        for (int u = 0; u <= inA; ++u)
            for (int v = 0; v <= outA; ++v)
                if (u + v <= k) mons.push_back({u, v});
        int cols = (int)mons.size();
        vector<vector<int>> A(Z.size(), vector<int>(cols));
        vector<int> rhs(Z.size());
        for (int r = 0; r < (int)Z.size(); ++r) {
            int i = Z[r].first, j = Z[r].second;
            for (int c = 0; c < cols; ++c)
                A[r][c] = mul3(C3[i][mons[c].first], C3[j][mons[c].second]);
            rhs[r] = (i == 0 && j == 0) ? 1 : 0;
        }
        return solvable_f3(A, rhs);
    };

    auto invariant_dual = [&](int k) {
        // unknowns: mu on zero orbits; mu(origin) free
        int vars = (int)Z.size();
        vector<pair<int, int>> tests;
        for (int u = 0; u <= inA; ++u)
            for (int v = 0; v <= outA; ++v)
                if (u + v <= k) tests.push_back({u, v});
        // Also force mu(origin) = 1, then homogeneous? Better: find nonzero kernel
        // with origin coordinate, i.e. solve moments = 0, then check origin free.
        vector<vector<int>> M(tests.size(), vector<int>(vars, 0));
        for (int t = 0; t < (int)tests.size(); ++t) {
            int u = tests[t].first, v = tests[t].second;
            for (int r = 0; r < vars; ++r) {
                int i = Z[r].first, j = Z[r].second;
                if (i < u || j < v) continue;
                long long cnt = binom_ll(inA - u, i - u) * binom_ll(outA - v, j - v);
                M[t][r] = (int)(cnt % 3);
            }
        }
        // Kernel nontrivial on origin: add no extra; compute rank of M and of M without origin column.
        int origin = -1;
        for (int r = 0; r < vars; ++r)
            if (Z[r].first == 0 && Z[r].second == 0) origin = r;
        int rk = rank_f3(M);
        vector<vector<int>> M2 = M;
        for (auto &row : M2) row.erase(row.begin() + origin);
        int rk2 = rank_f3(M2);
        // origin is free in the kernel iff rk2 == rk (removing origin column does not drop rank)
        // Wait: if origin column is linearly independent of others, rk2 = rk-1, origin is forced 0 in kernel?
        // Kernel vectors: M mu = 0. If rk2 < rk, origin column is independent, so mu_origin=0 for all kernel vectors.
        // If rk2 == rk, origin column is dependent, some kernel vector has mu_origin != 0.
        return rk2 == rk;
    };

    int lo = 0, hi = -1;
    for (int k = 0; k <= N; ++k) {
        if (invariant_dual(k)) lo = k + 1;
        else break;
    }
    for (int k = 0; k <= N; ++k) {
        if (invariant_sep(k)) {
            hi = k;
            break;
        }
    }
    Bound b;
    b.lo = lo;
    b.hi = hi;
    b.exact = (hi >= 0 && lo == hi);
    return b;
}

static void analyze_N(int n, int bmode) {
    N = n;
    cout << "N=" << N << " partner=" << (bmode == 0 ? "2e2+e3" : "e2+2e3") << "\n";
    cout << "w q(a) b P rank o_lo o_hi exact #shifts 2K+1_if_K=floor? \n";
    long long pos = 0, rank_hist[64] = {};
    for (int w = 0; w <= N; ++w) {
        int qa = q_weight(w);
        int b = bmode == 0 ? b_twoE2E3(w) : b_E2_2E3(w);
        int P = P_from_b(b);
        int rk = (w == 0) ? 0 : polar_rank_weight(w);
        Bound bd = (w == 0 || !qa) ? Bound{0, 0, true} : deriv_origin_bounds(w);
        long long cnt = binom_ll(N, w);
        if (qa) {
            pos += cnt;
            rank_hist[rk] += cnt;
        }
        if (w <= 8 || w == N || qa)
            cout << "  w=" << w << " q=" << qa << " b=" << b << " P=" << P
                 << " rank=" << rk << " o in [" << bd.lo << "," << bd.hi << "]"
                 << (bd.exact ? " EXACT" : " GAP") << " count=" << cnt << "\n";
    }
    cout << "  positive_shifts=" << pos << "\n";
    for (int r = 0; r <= N; ++r)
        if (rank_hist[r]) cout << "  rank " << r << " positive_count=" << rank_hist[r] << "\n";
}

static void check_pair(int n, int bmode) {
    N = n;
    int viol = 0, nonempty = 0;
    // only weights matter
    for (int w = 1; w <= N; ++w) {
        ++nonempty;
        int qa = q_weight(w);
        int b = bmode == 0 ? b_twoE2E3(w) : b_E2_2E3(w);
        if (qa == 0 && b == 0) ++viol;
    }
    cout << "pair check N=" << N << " partner=" << (bmode == 0 ? "2e2+e3" : "e2+2e3")
         << " weight_violations=" << viol << "\n";
}

int main(int argc, char **argv) {
    init_binom();
    string mode = argc > 1 ? argv[1] : "n27";
    if (mode == "n27") {
        check_pair(27, 0);
        check_pair(27, 1);
        analyze_N(27, 0);
        analyze_N(27, 1);
    } else if (mode == "scan") {
        int n0 = argc > 2 ? atoi(argv[2]) : 8;
        int n1 = argc > 3 ? atoi(argv[3]) : 16;
        for (int n = n0; n <= n1; ++n) {
            N = n;
            cout << "==== N=" << n << " ====\n";
            for (int w = 1; w <= n; ++w) {
                if (!q_weight(w)) continue;
                int rk = polar_rank_weight(w);
                Bound bd = deriv_origin_bounds(w);
                int P = P_from_b(b_twoE2E3(w));
                cout << "  w=" << w << " rank=" << rk << " P=" << P << " o in [" << bd.lo
                     << "," << bd.hi << "]" << (bd.exact ? " EXACT" : "") << "\n";
            }
        }
    } else if (mode == "one") {
        N = atoi(argv[2]);
        int w = atoi(argv[3]);
        cout << "N=" << N << " w=" << w << " rank=" << polar_rank_weight(w) << "\n";
        Bound bd = deriv_origin_bounds(w);
        cout << "o in [" << bd.lo << "," << bd.hi << "]" << (bd.exact ? " EXACT" : " GAP")
             << "\n";
        cout << "P_2e2e3=" << P_from_b(b_twoE2E3(w)) << " P_e2_2e3=" << P_from_b(b_E2_2E3(w))
             << "\n";
    }
    return 0;
}
