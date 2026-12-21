// Exact M=6 w=2 cut search via CRT: C mod 2 linear, C mod 3 arbitrary quadratic over F3.
// Never-zero mod 6  <=>  every nonempty S with even |S cap B| has g(S) != 0 mod 3.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <vector>
using namespace std;

struct Search {
    int N;
    int Bmask;
    vector<int> c, d, g; // g[mask] for masks on current prefix, values 0..2
    long long nodes = 0, checks = 0;
    bool found = false, timeout = false;
    vector<int> wc, wd;
    int wB = 0;
    chrono::steady_clock::time_point t0;
    double tlim = 60;

    int pid(int i, int j) const {
        if (i > j) swap(i, j);
        return i * (2 * N - i - 1) / 2 + (j - i - 1);
    }
    bool evenB(unsigned m) const { return (__builtin_popcount(m & (unsigned)Bmask) & 1) == 0; }
    bool timeup() {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count() > tlim;
    }

    void rec(int v) {
        if (found || timeout) return;
        ++nodes;
        if ((nodes & 0x3FFF) == 0 && timeup()) { timeout = true; return; }
        if (v == N) {
            found = true; wc = c; wd = d; wB = Bmask; return;
        }
        unsigned prev = 1u << v;
        // try c_v and edges to 0..v-1
        int ncfg = 1;
        for (int i = 0; i < v; i++) ncfg *= 3;
        for (int cv = 0; cv < 3; cv++) {
            c[v] = cv;
            for (int cfg = 0; cfg < ncfg; cfg++) {
                int x = cfg;
                for (int i = 0; i < v; i++) { d[pid(i, v)] = x % 3; x /= 3; }
                // fill g on sets containing v
                bool ok = true;
                for (unsigned s = 0; s < prev; s++) {
                    int val = (s == 0 ? 0 : g[s]) + cv;
                    for (int i = 0; i < v; i++) if (s & (1u << i)) val += d[pid(i, v)];
                    val %= 3;
                    unsigned m = s | prev;
                    g[m] = val;
                    ++checks;
                    if (m && evenB(m) && val == 0) { ok = false; break; }
                }
                if (ok) rec(v + 1);
                if (found || timeout) return;
            }
        }
    }

    void runB(int B) {
        Bmask = B;
        c.assign(N, 0);
        d.assign(N * (N - 1) / 2, 0);
        g.assign(1 << N, 0);
        rec(0);
    }
};

int main(int argc, char** argv) {
    int N = argc > 1 ? atoi(argv[1]) : 8;
    int maxA = argc > 2 ? atoi(argv[2]) : 1;
    double tlim = argc > 3 ? atof(argv[3]) : 90;
    Search S; S.N = N; S.tlim = tlim; S.t0 = chrono::steady_clock::now();

    // Place even-C vertices (A) as a suffix; odd vertices first. One representative per |A|.
    for (int A = 0; A <= maxA && !S.found && !S.timeout; A++) {
        int Bmask = (A == N) ? 0 : ((1 << (N - A)) - 1);
        fprintf(stderr, "try N=%d A=%d Bmask=%d\n", N, A, Bmask);
        S.runB(Bmask);
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - S.t0).count();
    if (S.found) {
        printf("SAT N=%d Bmask=%d nodes=%lld checks=%lld t=%.3f\n", N, S.wB, S.nodes, S.checks, sec);
        printf("c"); for (int x : S.wc) printf(" %d", x); printf("\n");
        printf("d"); for (int x : S.wd) printf(" %d", x); printf("\n");
    } else if (S.timeout) {
        printf("TIMEOUT N=%d maxA=%d nodes=%lld checks=%lld t=%.3f\n", N, maxA, S.nodes, S.checks, sec);
    } else {
        printf("UNSAT N=%d maxA=%d nodes=%lld checks=%lld t=%.3f\n", N, maxA, S.nodes, S.checks, sec);
    }
    return 0;
}
