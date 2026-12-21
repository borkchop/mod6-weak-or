// Independent moment checker for Wave 7B certificates.
// Build: g++ -O3 -march=native -std=c++17 -o /tmp/wave7b_check check.cpp
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

template <class F>
static void foreach_sub(int x, int n, int D, F fn) {
    int bits[32];
    int nb = 0;
    for (int i = 0; i < n; i++) if ((x >> i) & 1) bits[nb++] = i;
    struct Rec {
        static void go(int start, int left, int mask, int nb, const int *bits, F &fn) {
            fn(mask);
            if (left == 0) return;
            for (int i = start; i < nb; i++)
                go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, fn);
        }
    };
    Rec::go(0, D, 0, nb, bits, fn);
}

static vector<int> monomials(int n, int K) {
    vector<int> cols;
    cols.push_back(0);
    for (int d = 1; d <= K; d++)
        for (int m = 1; m < (1 << n); m++)
            if (__builtin_popcount((unsigned)m) == d) cols.push_back(m);
    return cols;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, K, nj;
    if (!(cin >> n >> K >> nj)) return 1;
    string q;
    if (!(cin >> q) || (int)q.size() != (1 << n)) return 1;
    auto cols = monomials(n, K);
    vector<int> index(1 << n, -1);
    for (int i = 0; i < (int)cols.size(); i++) index[cols[i]] = i;
    int M = (int)cols.size();
    for (int t = 0; t < nj; t++) {
        string mode, spec;
        int alpha = 0;
        cin >> mode >> spec;
        if (spec == "char") cin >> alpha;
        else if (spec != "unw") {
            fprintf(stderr, "bad spec\n");
            return 1;
        }
        vector<int> coeff(M);
        for (int i = 0; i < M; i++) {
            if (!(cin >> coeff[i])) return 1;
            coeff[i] = md(coeff[i]);
        }
        vector<int> mom(M, 0);
        int total = 0;
        for (int x = 1; x < (1 << n); x++) {
            if (q[x] != '0') continue;
            int w = 1;
            if (spec == "char") w = (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
            int val = 0;
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) val += coeff[id];
            });
            val = md(val);
            int mu = md(w * val);
            total = md(total + mu);
            if (!mu) continue;
            foreach_sub(x, n, K, [&](int mask) {
                int id = index[mask];
                if (id >= 0) mom[id] = md(mom[id] + mu);
            });
        }
        int ok = 0;
        if (mode == "f") {
            ok = (coeff[0] == 1);
            for (int v : mom) if (v) ok = 0;
        } else if (mode == "dual") {
            ok = (total != 0 && mom[0] == total);
            for (int i = 1; i < M; i++) if (mom[i]) ok = 0;
        }
        printf("CHECK %s %d\n", mode.c_str(), ok);
        if (!ok) return 2;
    }
    return 0;
}
