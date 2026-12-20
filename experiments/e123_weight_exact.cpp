// Exact origin degrees of e1+e2+e3 derivatives, one representative per weight.
// Compile: g++ -O3 -std=c++17 experiments/e123_weight_exact.cpp -o /tmp/e123_weight_exact
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;

static int N, M;
static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int sub3(int a, int b) {
    int s = a - b;
    return s < 0 ? s + 3 : s;
}
static int mul3(int a, int b) { return (a * b) % 3; }

struct Span {
    int z;
    vector<vector<int>> piv;
    vector<char> has;
    explicit Span(int z_) : z(z_), piv(z_), has(z_, 0) {}
    void add(vector<int> row) {
        for (int c = 0; c < z; ++c)
            if (row[c] && has[c]) {
                int f = row[c];
                for (int j = c; j < z; ++j) row[j] = sub3(row[j], mul3(f, piv[c][j]));
            }
        int lead = -1;
        for (int c = 0; c < z; ++c)
            if (row[c]) {
                lead = c;
                break;
            }
        if (lead < 0) return;
        int inv = row[lead];
        if (inv != 1)
            for (int j = lead; j < z; ++j) row[j] = mul3(row[j], inv);
        for (int c = 0; c < z; ++c)
            if (has[c] && piv[c][lead]) {
                int f = piv[c][lead];
                for (int j = lead; j < z; ++j) piv[c][j] = sub3(piv[c][j], mul3(f, row[j]));
            }
        piv[lead] = move(row);
        has[lead] = 1;
    }
    bool contains(vector<int> row) const {
        for (int c = 0; c < z; ++c)
            if (row[c] && has[c]) {
                int f = row[c];
                for (int j = c; j < z; ++j) row[j] = sub3(row[j], mul3(f, piv[c][j]));
            }
        for (int c = 0; c < z; ++c)
            if (row[c]) return false;
        return true;
    }
};

static int origin_degree(const vector<int> &q) {
    vector<int> Z{0};
    for (int x = 1; x < M; ++x)
        if (!q[x]) Z.push_back(x);
    int z = (int)Z.size();
    vector<int> delta(z, 0);
    delta[0] = 1;
    Span sp(z);
    vector<int> order(M);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt(a), wb = wt(b);
        return wa < wb || (wa == wb && a < b);
    });
    int k = 0;
    for (int t : order) {
        while (k < wt(t)) {
            if (sp.contains(delta)) return k;
            ++k;
        }
        vector<int> row(z);
        for (int i = 0; i < z; ++i) row[i] = ((Z[i] & t) == t) ? 1 : 0;
        sp.add(move(row));
    }
    while (k <= N) {
        if (sp.contains(delta)) return k;
        ++k;
    }
    return N;
}

static int q_e123(int x) { return (wt(x) % 4 == 0) ? 0 : 1; }

static vector<int> deriv(int a) {
    vector<int> Qa(M);
    int qa = q_e123(a);
    for (int x = 0; x < M; ++x) Qa[x] = q_e123(x ^ a) ^ q_e123(x) ^ qa;
    return Qa;
}

static int polar_rank(const vector<int> &Qa) {
    vector<uint64_t> basis;
    for (int i = 0; i < N; ++i) {
        uint64_t row = 0;
        for (int j = 0; j < N; ++j) {
            int b = Qa[(1 << i) ^ (1 << j)] ^ Qa[1 << i] ^ Qa[1 << j] ^ Qa[0];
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

static int binom3(int n, int k) {
    if (k < 0 || k > n) return 0;
    int C[32][32] = {};
    for (int i = 0; i <= n; ++i) {
        C[i][0] = 1;
        for (int j = 1; j <= i; ++j) C[i][j] = (C[i - 1][j - 1] + C[i - 1][j]) % 3;
    }
    return C[n][k];
}
static int P_twoE2E3(int w) {
    int b = (2 * binom3(w, 2) + binom3(w, 3)) % 3;
    return (1 - b * b % 3 + 3) % 3;
}

int main(int argc, char **argv) {
    int n0 = argc > 1 ? atoi(argv[1]) : 8;
    int n1 = argc > 2 ? atoi(argv[2]) : 14;
    for (int n = n0; n <= n1; ++n) {
        N = n;
        M = 1 << n;
        vector<int> q(M);
        for (int x = 0; x < M; ++x) q[x] = q_e123(x);
        int K = origin_degree(q);
        cout << "N=" << N << " o(q)=" << K << " 2K=" << 2 * K << " 2K+1=" << 2 * K + 1 << endl;
        int max_o_Pa = -1, max_o_all = -1;
        for (int w = 1; w <= N; ++w) {
            if (!q_e123((1 << w) - 1)) continue;
            int a = (1 << w) - 1;
            auto Qa = deriv(a);
            int o = origin_degree(Qa);
            int rk = polar_rank(Qa);
            int P = P_twoE2E3(w);
            max_o_all = max(max_o_all, o);
            if (P) max_o_Pa = max(max_o_Pa, o);
            cout << "  w=" << w << " rank=" << rk << " P=" << P << " o(Qa)=" << o
                 << (P && o > 2 * K ? "  o>2K" : "")
                 << (P && o > 2 * K + 1 ? "  o>2K+1 FAIL" : "") << endl;
        }
        cout << "  max o on P!=0: " << max_o_Pa << "  max o all pos: " << max_o_all << endl;
    }
    return 0;
}
