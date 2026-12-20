// Exact F3 origin degree of Z(q) for a binary quadratic, plus a dual
// certificate when degree <= K is impossible. Independent of search code.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using U = uint64_t;

static int N, KMAX;
static vector<int> mons;
static vector<vector<int>> eval; // eval[x][j] = 1 if monomial j divides x

static int pc(int x) { return __builtin_popcount(x); }

static void build_mons(int n, int k) {
    mons.clear();
    for (int m = 0; m < (1 << n); ++m)
        if (pc(m) <= k) mons.push_back(m);
}

static int rank_f3(vector<vector<int>> A) {
    if (A.empty()) return 0;
    int n = (int)A.size(), m = (int)A[0].size(), r = 0;
    for (int c = 0; c < m && r < n; ++c) {
        int piv = -1;
        for (int i = r; i < n; ++i)
            if (A[i][c] % 3) { piv = i; break; }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        if (A[r][c] != 1)
            for (int j = c; j < m; ++j) A[r][j] = (2 * A[r][j]) % 3;
        for (int i = 0; i < n; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j < m; ++j)
                    A[i][j] = (A[i][j] - f * A[r][j] % 3 + 3) % 3;
            }
        ++r;
    }
    return r;
}

static int eval_q(U code, int lin, int x) {
    int v = pc(lin & x) & 1, k = 0;
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((code >> k) & 1)
                if (((x >> i) & 1) && ((x >> j) & 1)) v ^= 1;
    return v;
}

static vector<int> zeros_of(U code, int lin) {
    vector<int> Z;
    Z.push_back(0);
    for (int x = 1; x < (1 << N); ++x)
        if (eval_q(code, lin, x) == 0) Z.push_back(x);
    return Z;
}

static bool separator_exists(const vector<int>& Z, int K, vector<int>* dual_out) {
    vector<int> cols;
    for (int m : mons)
        if (pc(m) <= K) cols.push_back(m);
    int C = (int)cols.size(), R = (int)Z.size();
    vector<vector<int>> B(R, vector<int>(C));
    vector<vector<int>> A(R, vector<int>(C + 1));
    for (int i = 0; i < R; ++i) {
        int x = Z[i];
        for (int j = 0; j < C; ++j) {
            int v = ((x & cols[j]) == cols[j]) ? 1 : 0;
            B[i][j] = v;
            A[i][j] = v;
        }
        A[i][C] = (x == 0 ? 1 : 0);
    }
    int rB = rank_f3(B), rA = rank_f3(A);
    if (rA == rB) return true;
    if (!dual_out) return false;
    // Dual: g on Z, moments 0, g(0)=1. Solve M^T g = 0 with g(0)=1, or
    // homogeneous moments and scale.
    vector<vector<int>> M(C, vector<int>(R + 1, 0));
    for (int j = 0; j < C; ++j)
        for (int i = 0; i < R; ++i)
            M[j][i] = ((Z[i] & cols[j]) == cols[j]) ? 1 : 0;
    // Force g(0)=1: add equation g(0) = 1 as last row.
    M.push_back(vector<int>(R + 1, 0));
    M.back()[0] = 1;
    M.back()[R] = 1;
    int nR = (int)M.size();
    vector<int> where(R, -1);
    int r = 0;
    for (int c = 0; c < R; ++c) {
        int piv = -1;
        for (int i = r; i < nR; ++i)
            if (M[i][c] % 3) { piv = i; break; }
        if (piv < 0) continue;
        swap(M[r], M[piv]);
        if (M[r][c] != 1)
            for (int j = c; j <= R; ++j) M[r][j] = (2 * M[r][j]) % 3;
        for (int i = 0; i < nR; ++i)
            if (i != r && M[i][c]) {
                int f = M[i][c];
                for (int j = c; j <= R; ++j)
                    M[i][j] = (M[i][j] - f * M[r][j] % 3 + 3) % 3;
            }
        where[c] = r++;
        if (r == nR) break;
    }
    for (int i = r; i < nR; ++i)
        if (M[i][R] % 3) return false; // inconsistent, should not happen if ranks differ
    vector<int> g(R, 0);
    for (int c = 0; c < R; ++c)
        if (where[c] >= 0) g[c] = M[where[c]][R];
    dual_out->assign(1 << N, 0);
    for (int i = 0; i < R; ++i) (*dual_out)[Z[i]] = g[i];
    return false;
}

static int origin_degree(const vector<int>& Z, int cap, vector<int>* dual4) {
    for (int K = 0; K <= cap; ++K) {
        vector<int> dummy;
        if (separator_exists(Z, K, K == 4 ? dual4 : nullptr)) return K;
    }
    return cap + 1;
}

int main(int argc, char** argv) {
    N = argc > 1 ? atoi(argv[1]) : 11;
    KMAX = argc > 2 ? atoi(argv[2]) : 6;
    build_mons(N, KMAX);
    U code;
    int lin;
    int n = 0, n_le4 = 0, min_o = 99, max_o = 0;
    while (scanf("%llu%d", &code, &lin) == 2) {
        auto Z = zeros_of(code, lin);
        vector<int> dual;
        int o = origin_degree(Z, KMAX, &dual);
        min_o = min(min_o, o);
        max_o = max(max_o, o);
        printf("%llu %d o=%d |Z|=%zu\n", (unsigned long long)code, lin, o, Z.size());
        if (o <= 4) ++n_le4;
        if (o >= 5 && !dual.empty()) {
            int supp = 0, g0 = dual[0];
            for (int x = 0; x < (1 << N); ++x) if (dual[x]) ++supp;
            printf("  dual g0=%d support=%d\n", g0, supp);
        }
        ++n;
    }
    fprintf(stderr, "forms=%d min_o=%d max_o=%d n_le4=%d\n", n, min_o, max_o, n_le4);
    return n_le4 ? 2 : 0;
}
