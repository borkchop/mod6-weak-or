// Restricted-S symmetric matching-vector clique search over Z/6Z.
// Usage: search_clique m mode restarts [sample_cap]
// mode 0={1,3,4}, 1={1,2,3}, 2={1,3,5}, 3=any nonzero residue.
#include <algorithm>
#include <iostream>
#include <random>
#include <vector>
using namespace std;

static int ip6(const vector<int>& a, const vector<int>& b) {
    int s = 0;
    for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
    int r = s % 6;
    return r < 0 ? r + 6 : r;
}

int main(int argc, char** argv) {
    int m = argc > 1 ? atoi(argv[1]) : 6;
    int mode = argc > 2 ? atoi(argv[2]) : 0;
    int restarts = argc > 3 ? atoi(argv[3]) : 40;
    int sample_cap = argc > 4 ? atoi(argv[4]) : 0;
    auto inS = [&](int r) {
        if (r == 0) return false;
        if (mode == 0) return r == 1 || r == 3 || r == 4;
        if (mode == 1) return r == 1 || r == 2 || r == 3;
        if (mode == 2) return r == 1 || r == 3 || r == 5;
        return true;
    };
    long long total = 1;
    for (int i = 0; i < m; ++i) total *= 6;
    vector<vector<int>> iso;
    vector<int> v(m, 0);
    for (long long code = 0; code < total; ++code) {
        long long x = code;
        int s = 0;
        for (int i = 0; i < m; ++i) {
            v[i] = (int)(x % 6);
            x /= 6;
            s += v[i] * v[i];
        }
        if (s % 6 == 0) iso.push_back(v);
    }
    mt19937 rng(12345 + m * 17 + mode);
    if (sample_cap > 0 && (int)iso.size() > sample_cap) {
        shuffle(iso.begin(), iso.end(), rng);
        iso.resize(sample_cap);
    }
    int N = (int)iso.size();
    int best = 0;
    vector<int> best_idx;
    for (int r = 0; r < restarts; ++r) {
        vector<int> order(N);
        for (int i = 0; i < N; ++i) order[i] = i;
        shuffle(order.begin(), order.end(), rng);
        vector<int> clique;
        for (int idx : order) {
            bool ok = true;
            for (int j : clique) {
                if (!inS(ip6(iso[idx], iso[j]))) { ok = false; break; }
            }
            if (ok) clique.push_back(idx);
        }
        for (int pass = 0; pass < 2; ++pass) {
            for (int idx = 0; idx < N; ++idx) {
                bool already = false;
                for (int j : clique) if (j == idx) { already = true; break; }
                if (already) continue;
                bool ok = true;
                for (int j : clique) if (!inS(ip6(iso[idx], iso[j]))) { ok = false; break; }
                if (ok) clique.push_back(idx);
            }
        }
        if ((int)clique.size() > best) {
            best = (int)clique.size();
            best_idx = clique;
        }
    }
    cout << "BEST " << best << "\n";
    for (int idx : best_idx) {
        for (int i = 0; i < m; ++i) {
            if (i) cout << ' ';
            cout << iso[idx][i];
        }
        cout << "\n";
    }
    return 0;
}
