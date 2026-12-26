// Exact test: does Z(q) admit an F3 origin separator of degree <= K?
// Coefficient-space elimination. q is given as a predicate.
// Compile: g++ -O3 -std=c++17 scripts/wave17a_exactk.cpp -o /tmp/wave17a_exactk
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

static int N, M, K, D;
static vector<int> monoms; // masks of degree <= K
static vector<int> index_of; // monom mask -> column, or -1

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static void build_mons() {
    monoms.clear();
    index_of.assign(M, -1);
    for (int s = 0; s < M; ++s)
        if (popcnt(s) <= K) {
            index_of[s] = (int)monoms.size();
            monoms.push_back(s);
        }
    D = (int)monoms.size();
}

// Returns true iff a degree-<=K separator exists.
// qval[x] in {0,1}, qval[0]=0.
static bool has_sep(const vector<char> &q) {
    // columns 0..D-2 are monomials of degree >=1; constant fixed to 1.
    // constraint at zero x: sum_{S subset x, |S|<=K, S!=0} c_S = 2
    int cols = D - 1;
    vector<vector<int>> piv(cols);
    vector<char> has(cols, 0);
    vector<int> rhs(cols, 0);
    int rank = 0;
    auto reduce_add = [&](vector<int> row, int b) -> int {
        // row length cols, return 0 if consistent/added or dependent, 1 if inconsistent
        for (int c = 0; c < cols; ++c) {
            if (!row[c] || !has[c]) continue;
            int f = row[c];
            for (int j = c; j < cols; ++j) {
                int v = row[j] - f * piv[c][j];
                v %= 3;
                if (v < 0) v += 3;
                row[j] = v;
            }
            int vb = b - f * rhs[c];
            vb %= 3;
            if (vb < 0) vb += 3;
            b = vb;
        }
        int lead = -1;
        for (int c = 0; c < cols; ++c)
            if (row[c]) {
                lead = c;
                break;
            }
        if (lead < 0) return b ? 1 : 0;
        if (row[lead] == 2) {
            for (int j = lead; j < cols; ++j) row[j] = (2 * row[j]) % 3;
            b = (2 * b) % 3;
        }
        for (int c = 0; c < cols; ++c) {
            if (!has[c] || !piv[c][lead]) continue;
            int f = piv[c][lead];
            for (int j = lead; j < cols; ++j) {
                int v = piv[c][j] - f * row[j];
                v %= 3;
                if (v < 0) v += 3;
                piv[c][j] = v;
            }
            int vb = rhs[c] - f * b;
            vb %= 3;
            if (vb < 0) vb += 3;
            rhs[c] = vb;
        }
        piv[lead] = move(row);
        rhs[lead] = b;
        has[lead] = 1;
        ++rank;
        return 0;
    };

    long long zeros = 0;
    for (int x = 1; x < M; ++x) {
        if (q[x]) continue;
        ++zeros;
        vector<int> row(cols, 0);
        // enumerate submasks of x with popcount <= K, excluding 0
        // iterate submasks
        for (int s = x; s; s = (s - 1) & x) {
            int id = index_of[s];
            if (id > 0) row[id - 1] = 1;
        }
        if (reduce_add(move(row), 2)) {
            printf("INCONSISTENT zeros_seen=%lld rank=%d D=%d\n", zeros, rank, D);
            return false;
        }
    }
    printf("CONSISTENT zeros=%lld rank=%d D=%d\n", zeros, rank, D);
    return true;
}

static int q_sym(int x, int mask) {
    int w = popcnt(x);
    int s = 0;
    for (int k = 1; k <= 4; ++k)
        if (mask >> (k - 1) & 1) s ^= (__builtin_parity((unsigned)0), ([&] {
                                          // C(w,k) mod 2 via Lucas
                                          return (k & ~w) == 0 ? 1 : 0;
                                      })());
    return s;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s N K symmask\n", argv[0]);
        return 2;
    }
    N = atoi(argv[1]);
    K = atoi(argv[2]);
    int mask = atoi(argv[3]);
    M = 1 << N;
    build_mons();
    vector<char> q(M);
    for (int x = 0; x < M; ++x) q[x] = (char)q_sym(x, mask);
    printf("N=%d K=%d mask=%d D=%d q0=%d\n", N, K, mask, D, q[0]);
    bool ok = has_sep(q);
    printf(ok ? "SEP_EXISTS\n" : "SEP_NONE\n");
    return 0;
}
