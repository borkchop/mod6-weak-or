/* Independent brute-force verifier for a degree-<=3 weak-OR pair.
 *
 * Zero dependencies beyond ISO C.  Reads the same polynomial text format as
 * check_fast.cpp, reconstructs evaluations by a separately written subset-sum
 * transform, and inspects every nonzero point of {0,1}^n.
 *
 * Exit 0 iff there are 0 violations on all 2^n - 1 nonzero points.
 *
 *   cc -O3 -o verify verify.c
 *   ./verify poly.txt
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static void fail(const char *msg) {
    fprintf(stderr, "%s\n", msg);
    exit(2);
}

int main(int argc, char **argv) {
    if (argc != 2) fail("usage: verify poly.txt");
    FILE *fp = fopen(argv[1], "r");
    if (!fp) fail("cannot open polynomial file");

    int n = 0, nmon = 0;
    if (fscanf(fp, "%d %d", &n, &nmon) != 2) fail("bad header");
    if (n < 1 || n > 28) fail("n out of range");

    uint64_t NP = 1ULL << n;
    uint8_t *q = (uint8_t *)calloc((size_t)NP, 1);
    uint8_t *b = (uint8_t *)calloc((size_t)NP, 1);
    if (!q || !b) fail("allocation failed");

    for (int i = 0; i < nmon; i++) {
        unsigned mask;
        int qc, bc;
        if (fscanf(fp, "%u %d %d", &mask, &qc, &bc) != 3) fail("truncated polynomial");
        if (mask == 0 || mask >= NP) fail("bad mask");
        unsigned w = 0, t = mask;
        while (t) {
            w += t & 1u;
            t >>= 1;
        }
        if (w < 1 || w > 3) fail("monomial weight out of range");
        q[mask] = (uint8_t)(qc & 1);
        int bb = bc % 3;
        if (bb < 0) bb += 3;
        b[mask] = (uint8_t)bb;
    }
    fclose(fp);

    /* Independent zeta: for bit i, add the value of the partner with bit i off. */
    for (int i = 0; i < n; i++) {
        uint64_t bit = 1ULL << i;
        for (uint64_t x = 0; x < NP; x++) {
            if (x & bit) {
                uint64_t y = x ^ bit;
                q[x] = (uint8_t)(q[x] ^ q[y]);
                unsigned s = (unsigned)b[x] + (unsigned)b[y];
                b[x] = (uint8_t)(s % 3u);
            }
        }
    }

    uint64_t viol = 0;
    uint64_t first = 0;
    for (uint64_t x = 1; x < NP; x++) {
        if (q[x] == 0 && b[x] == 0) {
            viol++;
            if (!first) first = x;
        }
    }

    printf("independent n=%d scanned=%llu violations=%llu",
           n, (unsigned long long)(NP - 1), (unsigned long long)viol);
    if (viol) printf(" first=%llu", (unsigned long long)first);
    printf("\n");

    free(q);
    free(b);
    return viol == 0 ? 0 : 1;
}
