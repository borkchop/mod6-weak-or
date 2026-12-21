/* Integer two-block polynomials of degree <= 3, small coefficients,
 * values never 0 mod 6 on nonzero block-weight pairs. */
#include <cstdio>
#include <cstdlib>

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    int v = 1;
    for (int t = 1; t <= k; t++) v = v * (n - k + t) / t;
    return v;
}

static int eval(const int *c, int i, int j) {
    /* 10,01,20,11,02,30,21,12,03 */
    return c[0] * i + c[1] * j + c[2] * binom(i, 2) + c[3] * i * j +
           c[4] * binom(j, 2) + c[5] * binom(i, 3) + c[6] * binom(i, 2) * j +
           c[7] * i * binom(j, 2) + c[8] * binom(j, 3);
}

static int bad(int a, int b, const int *c) {
    int nbad = 0;
    for (int i = 0; i <= a; i++)
        for (int j = 0; j <= b; j++) {
            if (!i && !j) continue;
            int v = eval(c, i, j);
            if (v % 6 == 0) nbad++;
        }
    return nbad;
}

int main() {
    const int lo = -1, hi = 4;
    const int span = hi - lo + 1;
    int bestN = 0, bestc[9] = {0}, besta = 0, bestb = 0;
    int target_hits_28 = 0, target_hits_37d4 = 0;
    /* degree <= 3 scan at N=28 all splits, coeffs in [-1,4] : 6^9 = 10,077,696 */
    int Ns[2] = {27, 28};
    for (int ni = 0; ni < 2; ni++) {
        int N = Ns[ni];
        int hits = 0;
        for (int a = 1; a <= N / 2; a++) {
            int b = N - a;
            int c[9];
            long long total = 1;
            for (int k = 0; k < 9; k++) total *= span;
            for (long long mask = 0; mask < total; mask++) {
                long long t = mask;
                for (int k = 0; k < 9; k++) {
                    c[k] = lo + (int)(t % span);
                    t /= span;
                }
                if (bad(a, b, c) == 0) {
                    hits++;
                    if (N > bestN) {
                        bestN = N;
                        besta = a;
                        bestb = b;
                        for (int k = 0; k < 9; k++) bestc[k] = c[k];
                    }
                    break;
                }
            }
        }
        printf("QUADINT d<=3 N=%d splits_with_hit=%d\n", N, hits);
        if (N == 28) target_hits_28 = hits;
    }
    printf("QUADINT bestN=%d split=(%d,%d) c=", bestN, besta, bestb);
    for (int k = 0; k < 9; k++) printf("%d%s", bestc[k], k == 8 ? "\n" : ",");
    printf("QUADINT N28 hits=%d\n", target_hits_28);
    (void)target_hits_37d4;
    return 0;
}
