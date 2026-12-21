// Independent Wave 7A dual checker. No Gram rank routine.
// Build: g++ -O3 -std=c++17 -march=native -o /tmp/wave7a_dualcheck dualcheck.cpp
// stdin: qbits, then K alpha, then M coefficients.
#include <iostream>
#include <string>
#include <vector>
using namespace std;

static int wt(unsigned x) { return __builtin_popcount(x); }
static int md(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

int main() {
    string q;
    int K, alpha;
    if (!(cin >> q >> K >> alpha)) return 1;
    int n = 0;
    while ((1 << n) < (int)q.size()) n++;
    vector<int> cols;
    cols.push_back(0);
    for (int d = 1; d <= K; d++) {
        vector<int> idx(d);
        for (int i = 0; i < d; i++) idx[i] = i;
        while (true) {
            int m = 0;
            for (int i = 0; i < d; i++) m |= 1 << idx[i];
            cols.push_back(m);
            int t = d - 1;
            while (t >= 0 && idx[t] == n - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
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
        for (int i = 0; i < n; i++)
            if ((x >> i) & 1) bits[nb++] = i;
        int Q = c[0];
        struct Rec {
            static void go(int start, int left, int mask, int nb, const int *bits,
                           const vector<int> &index, const vector<int> &c, int &Q) {
                if (mask) {
                    int id = index[mask];
                    if (id >= 0) Q = md(Q + c[id]);
                }
                if (left == 0) return;
                for (int i = start; i < nb; i++)
                    go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, index, c, Q);
            }
        };
        Rec::go(0, K, 0, nb, bits, index, c, Q);
        int w = (__builtin_parity((unsigned)(x & alpha))) ? 2 : 1;
        int mu = md(w * Q);
        total = md(total + mu);
        mom[0] = md(mom[0] + mu);
        struct Rec2 {
            static void go(int start, int left, int mask, int nb, const int *bits,
                           const vector<int> &index, int mu, vector<int> &mom) {
                if (mask) {
                    int id = index[mask];
                    if (id >= 0) mom[id] = md(mom[id] + mu);
                }
                if (left == 0) return;
                for (int i = start; i < nb; i++)
                    go(i + 1, left - 1, mask | (1 << bits[i]), nb, bits, index, mu, mom);
            }
        };
        Rec2::go(0, K, 0, nb, bits, index, mu, mom);
    }
    int ok = total != 0;
    for (int i = 1; i < (int)mom.size(); i++)
        if (mom[i]) ok = 0;
    cout << "DUALCHECK ok=" << ok << " sum=" << total << "\n";
    return ok ? 0 : 2;
}
