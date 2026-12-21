// Independent Wave 7D dual checker. No Gram solve.
// Full: argv n K alpha; stdin qbits then M coefficients.
// Sym:  argv sym n K w; stdin type coefficients in engine orbit order.
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

static int wt(uint32_t x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}
static int chi_of(uint32_t alpha, uint32_t x) {
    return __builtin_parity(x & alpha) ? 2 : 1;
}

static vector<uint32_t> monomials(int n, int K) {
    vector<uint32_t> cols;
    cols.push_back(0);
    vector<int> idx(max(K, 1));
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == n - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return cols;
}

static int check_full(int n, int K, uint32_t alpha, const string &q, const vector<int> &c) {
    auto cols = monomials(n, K);
    if ((int)c.size() != (int)cols.size()) return 0;
    vector<int> index(1u << n, -1), mom(cols.size(), 0);
    for (int i = 0; i < (int)cols.size(); i++) index[cols[i]] = i;
    int total = 0;
    for (int x = 1; x < (1 << n); x++) {
        if (q[x] != '0') continue;
        int bits[32], nb = 0;
        for (int i = 0; i < n; i++)
            if ((x >> i) & 1) bits[nb++] = i;
        int Q = md(c[0]);
        vector<int> active = {0};
        struct Rec {
            static void go(int start, int left, int mask, int nb, const int *bits,
                           const vector<int> &index, const vector<int> &c, int &Q,
                           vector<int> &active) {
                if (mask) {
                    int id = index[mask];
                    if (id >= 0) {
                        Q = md(Q + c[id]);
                        active.push_back(id);
                    }
                }
                if (left == 0) return;
                for (int i = start; i < nb; i++)
                    go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, index, c, Q, active);
            }
        };
        Rec::go(0, K, 0, nb, bits, index, c, Q, active);
        int mu = md(chi_of(alpha, (uint32_t)x) * Q);
        total = md(total + mu);
        for (int id : active) mom[id] = md(mom[id] + mu);
    }
    if (!total) return 0;
    for (int i = 1; i < (int)mom.size(); i++)
        if (mom[i]) return 0;
    return total;
}

struct Type {
    int a, b;
};
static vector<Type> orbit_types(int n, int K, int w) {
    vector<Type> ts;
    ts.push_back({0, 0});
    for (int d = 1; d <= K; d++)
        for (int a = 0; a <= d; a++) {
            int b = d - a;
            if (a <= w && b <= n - w) ts.push_back({a, b});
        }
    return ts;
}

static int check_sym(int n, int K, int w, const vector<int> &ctype) {
    auto ts = orbit_types(n, K, w);
    if ((int)ctype.size() != (int)ts.size()) return 0;
    uint32_t Amask = w ? ((1u << w) - 1u) : 0u;
    vector<vector<int>> C3(n + 1, vector<int>(K + 1, 0));
    for (int u = 0; u <= n; u++) {
        C3[u][0] = 1;
        for (int a = 1; a <= K && a <= u; a++) C3[u][a] = md(C3[u - 1][a - 1] + C3[u - 1][a]);
    }
    vector<uint32_t> reps(ts.size());
    for (int i = 0; i < (int)ts.size(); i++) {
        uint32_t S = 0;
        for (int t = 0; t < ts[i].a; t++) S |= 1u << t;
        for (int t = 0; t < ts[i].b; t++) S |= 1u << (w + t);
        reps[i] = S;
    }
    vector<int> mom(ts.size(), 0);
    int total = 0;
    uint32_t L = 1u << n;
    for (uint32_t x = 1; x < L; x++) {
        if (wt(x) % 4) continue;
        int u = wt(x & Amask);
        int v = wt(x) - u;
        int Q = 0;
        for (int i = 0; i < (int)ts.size(); i++) {
            int a = ts[i].a, b = ts[i].b;
            if (a > u || b > v) continue;
            Q = md(Q + md(ctype[i] * C3[u][a]) * C3[v][b]);
        }
        int mu = md(((u & 1) ? 2 : 1) * Q);
        total = md(total + mu);
        for (int i = 0; i < (int)ts.size(); i++)
            if ((x & reps[i]) == reps[i]) mom[i] = md(mom[i] + mu);
    }
    if (!total) return 0;
    for (int i = 1; i < (int)mom.size(); i++)
        if (mom[i]) return 0;
    return total;
}

int main(int argc, char **argv) {
    if (argc >= 2 && string(argv[1]) == "sym") {
        int n = atoi(argv[2]), K = atoi(argv[3]), w = atoi(argv[4]);
        auto ts = orbit_types(n, K, w);
        vector<int> c(ts.size());
        for (int i = 0; i < (int)ts.size(); i++) {
            if (!(cin >> c[i])) return 1;
            c[i] = md(c[i]);
        }
        int mass = check_sym(n, K, w, c);
        cout << "CHECKSYM ok=" << (mass ? 1 : 0) << " mass=" << mass << "\n";
        return mass ? 0 : 2;
    }
    int n = atoi(argv[1]), K = atoi(argv[2]);
    uint32_t alpha = (uint32_t)strtoul(argv[3], nullptr, 10);
    string q;
    if (!(cin >> q) || (int)q.size() != (1 << n)) return 1;
    auto cols = monomials(n, K);
    vector<int> c(cols.size());
    for (int i = 0; i < (int)cols.size(); i++) {
        if (!(cin >> c[i])) return 1;
        c[i] = md(c[i]);
    }
    int mass = check_full(n, K, alpha, q, c);
    cout << "CHECKDUAL ok=" << (mass ? 1 : 0) << " mass=" << mass << "\n";
    return mass ? 0 : 2;
}
