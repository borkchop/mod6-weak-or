// Try to extend a verified cut by one vertex: search a_new and b_{i,new}.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
// NOTE: exhaustive DFS is only for tiny M^N; M=12 uses CP-SAT instead.

int main(int argc, char** argv) {
    // args: M N  a[0..N)  b[pairs]   then searches extension to N+1
    if (argc < 4) return 1;
    int M = atoi(argv[1]);
    int N = atoi(argv[2]);
    vector<int> a(N), b(N * (N - 1) / 2);
    int p = 3;
    for (int i = 0; i < N; i++) a[i] = atoi(argv[p++]);
    for (int i = 0; i < N * (N - 1) / 2; i++) b[i] = atoi(argv[p++]);

    auto eval = [&](const vector<int>& A, const vector<int>& B, int NN, unsigned mask) {
        long long q = 0; int idx = 0;
        for (int i = 0; i < NN; i++) {
            if ((mask >> i) & 1u) q += A[i];
            for (int j = i + 1; j < NN; j++, idx++) {
                int xi = (mask >> i) & 1u, xj = (mask >> j) & 1u;
                if (xi ^ xj) q += B[idx];
            }
        }
        int r = (int)(q % M); if (r < 0) r += M; return r;
    };

    // precompute Q on old vertices
    int LIM = 1 << N;
    vector<int> Qold(LIM);
    for (int m = 0; m < LIM; m++) Qold[m] = eval(a, b, N, m);

    long long tried = 0;
    vector<int> wb(N);
    int wa = -1;
    bool found = false;
    // iterative DFS on new edges
    vector<int> nb(N, 0);
    function<void(int)> rec = [&](int e) {
        if (found) return;
        if (e < N) {
            for (int v = 0; v < M; v++) { nb[e] = v; rec(e + 1); if (found) return; }
            return;
        }
        for (int an = 0; an < M; an++) {
            tried++;
            bool ok = true;
            for (int s = 0; s < LIM && ok; s++) {
                // Q(s union {new}) = Qold(s) + an + sum_{i not in s} b_i,new
                // because XOR with new vertex: old i xor 1 if i not in s? 
                // new vertex x_new=1. For i in s, x_i=1, xor=0. For i not in s, x_i=0, xor=1.
                int q = Qold[s] + an;
                for (int i = 0; i < N; i++) if (((s >> i) & 1) == 0) q += nb[i];
                q %= M; if (q < 0) q += M;
                if (q == 0) ok = false;
            }
            if (ok) { found = true; wa = an; wb = nb; return; }
        }
    };
    rec(0);
    if (found) {
        printf("EXTEND SAT M=%d N=%d -> %d a_new=%d tried=%lld\n", M, N, N + 1, wa, tried);
        printf("b_new"); for (int x : wb) printf(" %d", x); printf("\n");
    } else {
        printf("EXTEND UNSAT M=%d N=%d -> %d tried=%lld\n", M, N, N + 1, tried);
    }
    return 0;
}
