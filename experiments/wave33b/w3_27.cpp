// Exact maximum nonzero run of a degree-<=27 binomial function over F_3 with f(0)=0.
// Enumerates the 2^27 nonzero prefixes f(1)..f(27), which determine the function.
#include <cstdio>
#include <vector>
using namespace std;

static const int D = 27;
static const int LIM = 70;
static int B[LIM + 1][D + 1];

int main() {
    for (int s = 0; s <= LIM; s++) {
        B[s][0] = 1;
        for (int k = 1; k <= D; k++)
            B[s][k] = (!s || k > s) ? 0 : (B[s - 1][k - 1] + B[s - 1][k]) % 3;
    }
    int best = 0, survivors = 0;
    vector<int> c(D + 1), f(D + 1);
    const int N = 1 << 27;
    for (int mask = 0; mask < N; mask++) {
        for (int s = 1; s <= 27; s++) f[s] = ((mask >> (s - 1)) & 1) ? 2 : 1;
        c[0] = 0;
        for (int s = 1; s <= 27; s++) {
            int v = 0;
            for (int k = 1; k < s; k++) v += c[k] * B[s][k];
            v %= 3;
            c[s] = (f[s] - v) % 3;
            if (c[s] < 0) c[s] += 3;
        }
        int W = 27;
        for (int s = 28; s <= LIM; s++) {
            int v = 0;
            for (int k = 1; k <= D; k++) v += c[k] * B[s][k];
            if (v % 3 == 0) break;
            W = s;
        }
        if (W > best) best = W;
        if (W >= 54) survivors++;
    }
    printf("W3_27 best=%d survivors_ge_54=%d\n", best, survivors);
    return best == 54 && survivors == 2 ? 0 : 1;
}
