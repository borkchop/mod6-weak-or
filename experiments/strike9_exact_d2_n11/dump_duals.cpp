// Emit independent F3 dual certificates for degree-4 origin separators.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U = uint64_t;

static int N = 11, K = 4;

static int eval_q(U code, int lin, int x) {
    int v = __builtin_popcount(lin & x) & 1, k = 0;
    for (int j = 0; j < N; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((code >> k) & 1 && ((x >> i) & 1) && ((x >> j) & 1)) v ^= 1;
    return v;
}

int main(int argc, char** argv) {
    if (argc > 1) N = atoi(argv[1]);
    if (argc > 2) K = atoi(argv[2]);
    vector<int> mons;
    for (int m = 0; m < (1 << N); ++m)
        if (__builtin_popcount(m) <= K) mons.push_back(m);
    unsigned long long code;
    int lin;
    printf("{\"certificates\":[\n");
    bool first = true;
    while (scanf("%llu%d", &code, &lin) == 2) {
        vector<int> Z{0};
        for (int x = 1; x < (1 << N); ++x)
            if (!eval_q(code, lin, x)) Z.push_back(x);
        int R = (int)Z.size(), C = (int)mons.size();
        vector<vector<int>> Mtx(C + 1, vector<int>(R + 1, 0));
        for (int j = 0; j < C; ++j)
            for (int i = 0; i < R; ++i)
                Mtx[j][i] = ((Z[i] & mons[j]) == mons[j]) ? 1 : 0;
        Mtx[C][0] = 1;
        Mtx[C][R] = 1;
        int nR = C + 1;
        vector<int> where(R, -1);
        int r = 0;
        for (int c = 0; c < R; ++c) {
            int piv = -1;
            for (int i = r; i < nR; ++i)
                if (Mtx[i][c] % 3) { piv = i; break; }
            if (piv < 0) continue;
            swap(Mtx[r], Mtx[piv]);
            if (Mtx[r][c] != 1)
                for (int j = c; j <= R; ++j) Mtx[r][j] = (2 * Mtx[r][j]) % 3;
            for (int i = 0; i < nR; ++i)
                if (i != r && Mtx[i][c]) {
                    int f = Mtx[i][c];
                    for (int j = c; j <= R; ++j)
                        Mtx[i][j] = (Mtx[i][j] - f * Mtx[r][j] % 3 + 3) % 3;
                }
            where[c] = r++;
        }
        vector<int> g(R, 0);
        for (int c = 0; c < R; ++c)
            if (where[c] >= 0) g[c] = Mtx[where[c]][R];
        if (!first) printf(",\n");
        first = false;
        printf("{\"code\":%llu,\"linear\":%d,\"g\":{", code, lin);
        bool gf = true;
        for (int i = 0; i < R; ++i)
            if (g[i]) {
                if (!gf) printf(",");
                gf = false;
                printf("\"%d\":%d", Z[i], g[i]);
            }
        printf("}}");
    }
    printf("\n]}\n");
    return 0;
}
