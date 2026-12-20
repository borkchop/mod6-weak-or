// Independent exact verification of the N=27/28 symmetric gap:
// polar ranks, P=1-b^2, and origin degrees of derivatives via invariant
// certificates checked on the full cube.
//
// Compile: g++ -O3 -std=c++17 experiments/verify_sym_gap.cpp -o /tmp/verify_sym_gap
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using namespace std;

static int N, M;
static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int C3[64][64];
static int sub3(int a, int b) {
    int s = a - b;
    return s < 0 ? s + 3 : s;
}
static int mul3(int a, int b) { return (a * b) % 3; }

static void init_binom() {
    for (int n = 0; n < 64; ++n) {
        C3[n][0] = 1;
        for (int k = 1; k <= n; ++k) C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
    }
}

static int q_of(int x) { return (wt(x) % 4 == 0) ? 0 : 1; }
static int b_of(int x) { return (2 * C3[wt(x)][2] + C3[wt(x)][3]) % 3; }
static int P_of(int x) {
    int b = b_of(x);
    return (1 - b * b % 3 + 3) % 3;
}

static int polar_rank(int a) {
    vector<uint64_t> basis;
    auto Qa = [&](int x) { return q_of(x ^ a) ^ q_of(x) ^ q_of(a); };
    for (int i = 0; i < N; ++i) {
        uint64_t row = 0;
        for (int j = 0; j < N; ++j) {
            int b = Qa((1 << i) ^ (1 << j)) ^ Qa(1 << i) ^ Qa(1 << j) ^ Qa(0);
            if (b) row |= 1ULL << j;
        }
        for (uint64_t p : basis) {
            int hb = 63 - __builtin_clzll(p);
            if (row & (1ULL << hb)) row ^= p;
        }
        if (row) {
            int hb = 63 - __builtin_clzll(row);
            for (uint64_t &p : basis)
                if (p & (1ULL << hb)) p ^= row;
            basis.push_back(row);
        }
    }
    return (int)basis.size();
}

static int rank_f3(vector<vector<int>> A) {
    if (A.empty()) return 0;
    int rows = (int)A.size(), cols = (int)A[0].size(), r = 0;
    for (int c = 0; c < cols && r < rows; ++c) {
        int piv = -1;
        for (int i = r; i < rows; ++i)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        if (A[r][c] != 1)
            for (int j = c; j < cols; ++j) A[r][j] = mul3(A[r][j], A[r][c]);
        for (int i = 0; i < rows; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j < cols; ++j) A[i][j] = sub3(A[i][j], mul3(f, A[r][j]));
            }
        ++r;
    }
    return r;
}

// Solve A x = rhs, free vars 0. Return empty if impossible.
static vector<int> solve_f3(vector<vector<int>> A, vector<int> rhs) {
    int rows = (int)A.size(), cols = A.empty() ? 0 : (int)A[0].size();
    for (int i = 0; i < rows; ++i) A[i].push_back(rhs[i]);
    vector<int> where(cols, -1);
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
        int inv = A[r][c];
        if (inv != 1)
            for (int j = c; j <= cols; ++j) A[r][j] = mul3(A[r][j], inv);
        for (int i = 0; i < rows; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j <= cols; ++j) A[i][j] = sub3(A[i][j], mul3(f, A[r][j]));
            }
        where[c] = r++;
    }
    for (int i = r; i < rows; ++i)
        if (A[i][cols]) return {};
    vector<int> x(cols, 0);
    for (int c = 0; c < cols; ++c)
        if (where[c] >= 0) x[c] = A[where[c]][cols];
    return x;
}

static vector<int> kernel_origin(vector<vector<int>> M, int origin) {
    // Find kernel vector with coordinate `origin` = 1, if any.
    int rows = (int)M.size(), cols = M.empty() ? 0 : (int)M[0].size();
    // Add equation mu[origin] = 1
    M.push_back(vector<int>(cols, 0));
    M.back()[origin] = 1;
    vector<int> rhs(rows + 1, 0);
    rhs[rows] = 1;
    return solve_f3(M, rhs);
}

static void zeta_supersums(vector<int> &v) {
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (!(x & b)) v[x] = (v[x] + v[x | b]) % 3;
}

static bool verify_weight(int w, int expect_o, int expect_rank) {
    int a = (1 << w) - 1;
    int rk = polar_rank(a);
    int P = P_of(a);
    cout << "N=" << N << " w=" << w << " rank=" << rk << " P(a)=" << P
         << " q(a)=" << q_of(a) << endl;
    if (rk != expect_rank) {
        cout << "  RANK MISMATCH expected " << expect_rank << endl;
        return false;
    }

    int inA = w, outA = N - w;
    vector<pair<int, int>> Z;
    vector<int> orbit_id(M, -1);
    auto Qa = [&](int x) { return q_of(x ^ a) ^ q_of(x) ^ q_of(a); };
    vector<int> zeros;
    for (int x = 0; x < M; ++x)
        if (Qa(x) == 0) zeros.push_back(x);

    auto type_of = [&](int x) {
        int i = wt(x & a), j = wt(x & ~a);
        return pair<int, int>{i, j};
    };
    for (int i = 0; i <= inA; ++i)
        for (int j = 0; j <= outA; ++j) {
            // check one representative zero status via formula
            int x = ((1 << i) - 1) | (((1 << j) - 1) << w);
            if (Qa(x) == 0) Z.push_back({i, j});
        }
    for (int x = 0; x < M; ++x) {
        auto t = type_of(x);
        for (int r = 0; r < (int)Z.size(); ++r)
            if (Z[r] == t) orbit_id[x] = r;
        if ((Qa(x) == 0) != (orbit_id[x] >= 0)) {
            cout << "  orbit/zero mismatch at " << x << endl;
            return false;
        }
    }

    // Dual through degree expect_o - 1
    int kdual = expect_o - 1;
    vector<pair<int, int>> tests;
    for (int u = 0; u <= inA; ++u)
        for (int v = 0; v <= outA; ++v)
            if (u + v <= kdual) tests.push_back({u, v});
    vector<vector<int>> Mom(tests.size(), vector<int>(Z.size(), 0));
    auto binom_ll = [](int n, int k) -> long long {
        if (k < 0 || k > n || n < 0) return 0;
        long long r = 1;
        for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
        return r;
    };
    for (int t = 0; t < (int)tests.size(); ++t) {
        int u = tests[t].first, v = tests[t].second;
        for (int r = 0; r < (int)Z.size(); ++r) {
            int i = Z[r].first, j = Z[r].second;
            if (i < u || j < v) continue;
            Mom[t][r] = (int)((binom_ll(inA - u, i - u) * binom_ll(outA - v, j - v)) % 3);
        }
    }
    int origin = -1;
    for (int r = 0; r < (int)Z.size(); ++r)
        if (Z[r].first == 0 && Z[r].second == 0) origin = r;
    auto mu_orb = kernel_origin(Mom, origin);
    if (mu_orb.empty()) {
        cout << "  no invariant dual through degree " << kdual << endl;
        return false;
    }
    vector<int> mu(M, 0);
    for (int x = 0; x < M; ++x)
        if (orbit_id[x] >= 0) mu[x] = mu_orb[orbit_id[x]];
    if (mu[0] == 0) {
        cout << "  dual origin zero" << endl;
        return false;
    }
    for (int x = 0; x < M; ++x)
        if (mu[x] && Qa(x)) {
            cout << "  dual support leak" << endl;
            return false;
        }
    vector<int> moments = mu;
    zeta_supersums(moments);
    int checked = 0;
    for (int t = 0; t < M; ++t)
        if (wt(t) <= kdual) {
            if (moments[t] % 3) {
                cout << "  moment fail T=" << t << " val=" << moments[t] << endl;
                return false;
            }
            ++checked;
        }
    cout << "  dual through " << kdual << " verified, moments=" << checked
         << " mu0=" << mu[0] << endl;

    // Separator of degree expect_o
    int ksep = expect_o;
    vector<pair<int, int>> mons;
    for (int u = 0; u <= inA; ++u)
        for (int v = 0; v <= outA; ++v)
            if (u + v <= ksep) mons.push_back({u, v});
    vector<vector<int>> Aeq(Z.size(), vector<int>(mons.size()));
    vector<int> rhs(Z.size());
    for (int r = 0; r < (int)Z.size(); ++r) {
        int i = Z[r].first, j = Z[r].second;
        for (int c = 0; c < (int)mons.size(); ++c)
            Aeq[r][c] = mul3(C3[i][mons[c].first], C3[j][mons[c].second]);
        rhs[r] = (i == 0 && j == 0) ? 1 : 0;
    }
    auto coeff = solve_f3(Aeq, rhs);
    if (coeff.empty()) {
        cout << "  no invariant separator of degree " << ksep << endl;
        return false;
    }
    auto eval_sep = [&](int x) {
        int i = wt(x & a), j = wt(x & ~a);
        int v = 0;
        for (int c = 0; c < (int)mons.size(); ++c)
            v = (v + mul3(coeff[c], mul3(C3[i][mons[c].first], C3[j][mons[c].second]))) % 3;
        return v;
    };
    if (eval_sep(0) != 1) {
        cout << "  separator origin " << eval_sep(0) << endl;
        return false;
    }
    int zcount = 0;
    for (int x = 1; x < M; ++x)
        if (Qa(x) == 0) {
            ++zcount;
            if (eval_sep(x) != 0) {
                cout << "  separator fail at " << x << endl;
                return false;
            }
        }
    cout << "  separator degree " << ksep << " verified on " << zcount << " nonzero zeros\n";
    cout << "  o(Z(Qa))=" << expect_o << " EXACT\n";
    return true;
}

static bool verify_pair() {
    int viol = 0;
    for (int x = 1; x < M; ++x)
        if (q_of(x) == 0 && b_of(x) == 0) ++viol;
    int supp = 0, deg_fail = 0;
    // degree of P: ANF over F3
    vector<int> anf(M);
    for (int x = 0; x < M; ++x) anf[x] = P_of(x);
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) anf[x] = sub3(anf[x], anf[x ^ b]);
    int deg = 0;
    for (int t = 0; t < M; ++t)
        if (anf[t]) deg = max(deg, wt(t));
    for (int x = 0; x < M; ++x)
        if (P_of(x)) ++supp;
    cout << "pair N=" << N << " violations=" << viol << " Pdeg=" << deg
         << " |supp(P)|=" << supp << " P(0)=" << P_of(0) << endl;
    bool pair_ok = (N == 28) ? (viol > 0) : (viol == 0);
    return pair_ok && deg <= 6 && P_of(0) == 1;
}

int main(int argc, char **argv) {
    init_binom();
    int modeN = argc > 1 ? atoi(argv[1]) : 27;
    N = modeN;
    M = 1 << N;
    bool ok = verify_pair();
    if (N == 27) {
        ok &= verify_weight(1, 9, 26);
        ok &= verify_weight(2, 13, 2);
        // 2K+1 for K=6 is 13; w=1 has P=1 and o=9; w=2 has P=0 and o=13
        int a1 = 1, a2 = 3;
        cout << "gap: K<=6 => 2K+1=13; o(w=1)=9 with P=1; o(w=2)=13 with P=0\n";
        (void)a1;
        (void)a2;
    } else if (N == 28) {
        int a1 = 1;
        int rk = polar_rank(a1);
        cout << "N=28 w=1 rank=" << rk << " P(a)=" << P_of(a1) << endl;
        ok &= (rk == 26 && P_of(a1) == 1);
        ok &= verify_weight(2, 14, 2);
        ok &= verify_weight(26, 14, 2);
        cout << "N=28: any degree-6 separator must vanish on weight-2 shifts,"
                " since o=14 > 2*6+1=13\n";
    }
    cout << (ok ? "ALL CHECKS PASSED" : "CHECKS FAILED") << endl;
    return ok ? 0 : 1;
}
