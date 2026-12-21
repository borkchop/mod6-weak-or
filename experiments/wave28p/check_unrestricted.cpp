/* Full-cube bad-count for an unrestricted degree-d pair.
 * Input:
 *   N d
 *   nmon
 *   nmon lines: mask qcoeff fcoeff
 * Output: bad=<n> origin_q=<q> origin_F=<F> first_bad=<mask or -1>
 *
 * Build: g++ -O3 -march=native -std=c++17 -o check_unrestricted check_unrestricted.cpp
 */
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

int main() {
    int N, d;
    if (scanf("%d %d", &N, &d) != 2) return 1;
    if (N <= 0 || N > 28) {
        fprintf(stderr, "N must be in 1..28 for exhaustive cube check\n");
        return 1;
    }
    int nmon;
    if (scanf("%d", &nmon) != 1) return 1;
    int L = 1 << N;
    std::vector<uint8_t> q(L, 0), f(L, 0);
    for (int i = 0; i < nmon; i++) {
        unsigned mask;
        int qc, fc;
        if (scanf("%u %d %d", &mask, &qc, &fc) != 3) return 1;
        int wt = __builtin_popcount(mask);
        if (wt == 0 || wt > d || mask >= (unsigned)L) {
            fprintf(stderr, "bad monomial %u\n", mask);
            return 1;
        }
        q[mask] = (uint8_t)(qc & 1);
        f[mask] = (uint8_t)((fc % 3 + 3) % 3);
    }
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) {
            if (m & bit) {
                q[m] ^= q[m ^ bit];
                int t = (int)f[m] + (int)f[m ^ bit];
                if (t >= 3) t -= 3;
                f[m] = (uint8_t)t;
            }
        }
    }
    int bad = 0;
    int first = -1;
    for (int m = 1; m < L; m++) {
        if (q[m] == 0 && f[m] == 0) {
            bad++;
            if (first < 0) first = m;
        }
    }
    printf("bad=%d origin_q=%d origin_F=%d first_bad=%d\n", bad, (int)q[0],
           (int)f[0], first);
    return (bad == 0 && q[0] == 0 && f[0] == 0) ? 0 : 2;
}
