// Independent moment checker for Wave 6B duals. No rank routine.
// Build: g++ -O3 -std=c++17 -o /tmp/wave6b_dualcheck dualcheck.cpp
// stdin: qbits, then K, kind code, alpha, then M coefficients.
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int md(int x) { x %= 3; return x < 0 ? x + 3 : x; }

static int weight_of(int kind, int alpha, int x) {
    if (kind == 0) return 1;                 // unw
    if (kind == 1) return (wt(x) & 1) ? 2 : 1; // parity
    return ((__builtin_parity((unsigned)(x & alpha))) ? 2 : 1); // char
}

int main() {
    string q;
    int K, kind, alpha;
    if (!(cin >> q >> K >> kind >> alpha)) return 1;
    int n = 0;
    while ((1 << n) < (int)q.size()) n++;
    vector<int> cols;
    cols.push_back(0);
    for (int d = 1; d <= K; d++)
        for (int m = 1; m < (1 << n); m++)
            if (wt(m) == d) cols.push_back(m);
    vector<int> c(cols.size()), index(1 << n, -1), mom(cols.size(), 0);
    for (int i = 0; i < (int)cols.size(); i++) {
        if (!(cin >> c[i])) return 1;
        c[i] = md(c[i]);
        index[cols[i]] = i;
    }
    int total = 0;
    for (int x = 1; x < (int)q.size(); x++) {
        if (q[x] != '0') continue;
        int bits[32], nb = 0;
        for (int i = 0; i < n; i++) if ((x >> i) & 1) bits[nb++] = i;
        int Q = c[0];
        // enumerate nonempty submasks of weight <= K
        vector<int> active = {0};
        // iterative combination
        vector<int> choose;
        struct Rec {
            static void go(int start, int left, int mask, int nb, const int *bits, int K,
                           const vector<int> &index, const vector<int> &c, int &Q, vector<int> &active) {
                if (mask) {
                    int id = index[mask];
                    if (id >= 0) {
                        Q = md(Q + c[id]);
                        active.push_back(id);
                    }
                }
                if (left == 0) return;
                for (int i = start; i < nb; i++)
                    go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, K, index, c, Q, active);
            }
        };
        Rec::go(0, K, 0, nb, bits, K, index, c, Q, active);
        int mu = md(weight_of(kind, alpha, x) * Q);
        total = md(total + mu);
        for (int id : active) mom[id] = md(mom[id] + mu);
    }
    int ok = total != 0;
    for (int i = 1; i < (int)mom.size(); i++) if (mom[i]) ok = 0;
    cout << "DUALCHECK ok=" << ok << " sum=" << total << "\n";
    return ok ? 0 : 2;
}
