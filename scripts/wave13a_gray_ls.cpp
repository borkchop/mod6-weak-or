// Gray-code local search for cuts / even-cross quadratics.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std;

static int N, M, NP;
static vector<int> a, b; // cut form
static vector<int> Q;    // values on all masks
static int bad;

static int pair_id(int i, int j) {
    if (i > j) swap(i, j);
    return i * (2 * N - i - 1) / 2 + (j - i - 1);
}

static void rebuild_cut() {
    int LIM = 1 << N;
    Q.assign(LIM, 0);
    bad = 0;
    for (int m = 1; m < LIM; m++) {
        int q = 0;
        int idx = 0;
        for (int i = 0; i < N; i++) {
            if ((m >> i) & 1) q += a[i];
            for (int j = i + 1; j < N; j++, idx++) {
                int xi = (m >> i) & 1, xj = (m >> j) & 1;
                if (xi ^ xj) q += b[idx];
            }
        }
        q %= M; if (q < 0) q += M;
        Q[m] = q;
        if (q == 0) bad++;
    }
}

static void rebuild_even() {
    int LIM = 1 << N;
    Q.assign(LIM, 0);
    bad = 0;
    for (int m = 1; m < LIM; m++) {
        int q = 0, idx = 0;
        for (int i = 0; i < N; i++) {
            if ((m >> i) & 1) q += a[i];
            for (int j = i + 1; j < N; j++, idx++) {
                if (((m >> i) & 1) && ((m >> j) & 1)) q += b[idx];
            }
        }
        q %= M; if (q < 0) q += M;
        Q[m] = q;
        if (q == 0) bad++;
    }
}

int main(int argc, char** argv) {
    if (argc < 7) {
        fprintf(stderr, "usage: gray_ls N M restarts steps seed even(0/1)\n");
        return 1;
    }
    N = atoi(argv[1]); M = atoi(argv[2]);
    int restarts = atoi(argv[3]), steps = atoi(argv[4]);
    uint64_t seed = strtoull(argv[5], 0, 10);
    int even = atoi(argv[6]);
    NP = N * (N - 1) / 2;
    mt19937_64 rng(seed);
    uniform_int_distribution<int> UM(0, M - 1);
    vector<int> ev;
    for (int x = 0; x < M; x += 2) ev.push_back(x);
    uniform_int_distribution<int> UE(0, (int)ev.size() - 1);

    int best = 1 << 30;
    vector<int> ba, bb;
    auto rebuild = [&]() { if (even) rebuild_even(); else rebuild_cut(); };

    for (int r = 0; r < restarts; r++) {
        a.assign(N, 0); b.assign(NP, 0);
        for (int i = 0; i < N; i++) a[i] = UM(rng);
        for (int i = 0; i < NP; i++) b[i] = even ? ev[UE(rng)] : UM(rng);
        rebuild();
        int cur = bad;
        for (int s = 0; s < steps && cur > 0; s++) {
            int which = rng() % (N + NP);
            int old, neu;
            if (which < N) { old = a[which]; neu = UM(rng); a[which] = neu; }
            else {
                old = b[which - N];
                neu = even ? ev[UE(rng)] : UM(rng);
                b[which - N] = neu;
            }
            rebuild();
            if (bad <= cur || (rng() % 25 == 0)) cur = bad;
            else {
                if (which < N) a[which] = old; else b[which - N] = old;
                rebuild();
            }
        }
        if (cur < best) { best = cur; ba = a; bb = b; }
        if (best == 0) break;
    }
    printf("GRAY LS N=%d M=%d even=%d best_bad=%d\n", N, M, even, best);
    if (best == 0) {
        printf("a"); for (int x : ba) printf(" %d", x); printf("\n");
        printf("%s", even ? "c" : "b"); for (int x : bb) printf(" %d", x); printf("\n");
    }
    return 0;
}
