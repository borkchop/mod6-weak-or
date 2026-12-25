// Exact equal-degree symmetric W(d): longest prefix [1,W] jointly covered by
// a degree-d binomial pair over F_2 and F_3, both zero at weight 0.
#include <bits/stdc++.h>
using namespace std;

static int binom_mod(int n, int k, int p) {
    // Lucas
    int r = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 1; i <= ki; i++) c = c * (ni - ki + i) / i;
        r = r * (c % p) % p;
        n /= p;
        k /= p;
    }
    return r;
}

int main(int argc, char** argv) {
    int dmax = argc > 1 ? atoi(argv[1]) : 9;
    int limit = 400;
    vector<vector<int>> B2(limit, vector<int>(dmax + 1)), B3(limit, vector<int>(dmax + 1));
    for (int s = 0; s < limit; s++)
        for (int k = 0; k <= dmax; k++) {
            B2[s][k] = binom_mod(s, k, 2);
            B3[s][k] = binom_mod(s, k, 3);
        }
    for (int d = 1; d <= dmax; d++) {
        int best = 0;
        vector<int> bestq(d + 1), bestF(d + 1);
        int totalF = 1;
        for (int i = 0; i < d; i++) totalF *= 3;
        for (int maskF = 0; maskF < totalF; maskF++) {
            vector<int> F(d + 1, 0);
            int t = maskF;
            for (int k = 1; k <= d; k++) {
                F[k] = t % 3;
                t /= 3;
            }
            // For weights where F vanishes, q must be 1: linear system over F_2.
            vector<int> basis(d + 1, 0), rhs(d + 1, 0), have(d + 1, 0);
            int W = limit - 1;
            bool dead = false;
            for (int s = 1; s < limit; s++) {
                int fv = 0;
                for (int k = 1; k <= d; k++) fv += F[k] * B3[s][k];
                fv %= 3;
                if (fv) continue;
                int row = 0;
                for (int k = 1; k <= d; k++)
                    if (B2[s][k]) row |= 1 << (k - 1);
                int bit = 1;
                int r = row, b = bit;
                bool inserted = false;
                for (int h = d - 1; h >= 0; h--) {
                    if ((r >> h) & 1) {
                        if (have[h]) {
                            r ^= basis[h];
                            b ^= rhs[h];
                        } else {
                            basis[h] = r;
                            rhs[h] = b;
                            have[h] = 1;
                            inserted = true;
                            break;
                        }
                    }
                }
                if (!inserted && r == 0 && b == 1) {
                    W = s - 1;
                    dead = true;
                    break;
                }
            }
            if (!dead) W = limit - 1;
            if (W > best) {
                best = W;
                bestF = F;
            }
        }
        printf("W d=%d W=%d W/d^2=%.4f\n", d, best, best / double(d * d));
    }
    return 0;
}
