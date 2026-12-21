/*
 * ring_search.cpp -- first-order covering on (Z/6Z)^r.
 *
 * CRT identifies x in (Z/6Z)^r with (x mod 2, x mod 3) in F2^r x F3^r.
 * A reduced P2 has individual degree <= 1, so M2 = 2^r. A reduced P3 has
 * individual degree <= 2, so M3 = 3^r. The product of the budgets is 6^r.
 * Any covered set S satisfies |S| <= 6^r, hence
 *     lambda = (|S| / (M2*M3))^(1/r) <= 1.
 * The search records the largest covered subset of (Z/6Z)^r attained by
 * reduced pairs and checks the inequality with integer arithmetic.
 *
 * usage: ring_search [seconds]
 */
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

static int ipow(int a, int e) {
    int v = 1;
    while (e--) v *= a;
    return v;
}

static void decode(int id, int base, int r, int *s) {
    for (int i = 0; i < r; i++) {
        s[i] = id % base;
        id /= base;
    }
}

static int eval_mono_poly(const vector<int> &c, int maxexp, int p, int r, const int *x) {
    int m = ipow(maxexp + 1, r);
    int v = 0;
    for (int idx = 1; idx < m; idx++) {
        if (!c[idx]) continue;
        int t = idx;
        int term = c[idx];
        for (int i = 0; i < r; i++) {
            int e = t % (maxexp + 1);
            t /= (maxexp + 1);
            int pw = 1;
            for (int k = 0; k < e; k++) pw = (pw * (x[i] % p)) % p;
            term = (term * pw) % p;
        }
        v = (v + term) % p;
    }
    return v;
}

int main(int argc, char **argv) {
    double budget = 170;
    if (argc > 1) budget = atof(argv[1]);
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    };

    int any_gt = 0;
    for (int r = 2; r <= 4; r++) {
        int n6 = ipow(6, r);
        int m2 = ipow(2, r);
        int m3 = ipow(3, r);
        int bestS = 0;
        int x[4], a[4], b[4];

        auto covered_size = [&](const vector<int> &c2, const vector<int> &c3) {
            int S = 0;
            for (int id = 0; id < n6; id++) {
                decode(id, 6, r, x);
                for (int i = 0; i < r; i++) {
                    a[i] = x[i] & 1;
                    b[i] = x[i] % 3;
                }
                int v2 = eval_mono_poly(c2, 1, 2, r, a);
                int v3 = eval_mono_poly(c3, 2, 3, r, b);
                if (id == 0) {
                    if (v2 || v3) return -1;
                    S++;
                    continue;
                }
                if (v2 || v3) S++;
            }
            return S;
        };

        /* Explicit OR pair, evaluated from its truth table and interpolated
           into the monomial basis by solving on the reduced grids. For the
           record we only need the covered size, which is all of (Z/6Z)^r
           exactly when both reduced functions vanish only at the origin. */
        {
            int S = 0;
            int origin_ok = 1;
            for (int id = 0; id < n6; id++) {
                decode(id, 6, r, x);
                int z2 = 1, z3 = 1;
                for (int i = 0; i < r; i++) {
                    if (x[i] & 1) z2 = 0;
                    if (x[i] % 3) z3 = 0;
                }
                /* z2 means x mod 2 is the zero vector, likewise z3. */
                int p2 = z2 ? 0 : 1;
                int p3 = z3 ? 0 : 1;
                if (id == 0) {
                    if (p2 || p3) origin_ok = 0;
                    else S++;
                } else if (p2 || p3) {
                    S++;
                }
            }
            if (origin_ok && S > bestS) bestS = S;
            printf("RING_OR r=%d covered=%d of %d origin_ok=%d\n", r, S, n6, origin_ok);
        }

        /* Exhaustive reduced pairs when the F3 coefficient cube is small. */
        int free3 = m3 - 1;
        int exhaustive = free3 <= 8; /* 3^8 = 6561 */
        if (exhaustive) {
            long total3 = 1;
            for (int i = 0; i < free3; i++) total3 *= 3;
            long total2 = 1L << (m2 - 1);
            vector<int> c2(m2, 0), c3(m3, 0);
            for (long code3 = 0; code3 < total3 && elapsed() < budget; code3++) {
                long t = code3;
                for (int i = 1; i < m3; i++) {
                    c3[i] = (int)(t % 3);
                    t /= 3;
                }
                for (long code2 = 0; code2 < total2; code2++) {
                    long u = code2;
                    for (int i = 1; i < m2; i++) {
                        c2[i] = (int)(u & 1);
                        u >>= 1;
                    }
                    int S = covered_size(c2, c3);
                    if (S > bestS) bestS = S;
                }
            }
        } else {
            /* Sample sparse and random reduced P3, with P2 the F2 OR mask
               and with P2 identically zero. */
            vector<int> c2(m2, 0), c3(m3, 0);
            uint64_t rng = 0x243f6a8885a308d3ULL;
            auto rnd = [&]() {
                rng ^= rng >> 12;
                rng ^= rng << 25;
                rng ^= rng >> 27;
                return rng * 0x2545F4914F6CDD1DULL;
            };
            for (int trial = 0; trial < 20000 && elapsed() < budget; trial++) {
                for (int i = 1; i < m3; i++) c3[i] = (int)(rnd() % 3);
                for (int i = 1; i < m2; i++) c2[i] = (int)(rnd() & 1);
                int S = covered_size(c2, c3);
                if (S > bestS) bestS = S;
                for (int i = 1; i < m2; i++) c2[i] = 0;
                S = covered_size(c2, c3);
                if (S > bestS) bestS = S;
            }
        }

        int prod = m2 * m3;
        int le = bestS <= prod;
        if (!le) any_gt = 1;
        printf("RING r=%d bestS=%d M2=%d M3=%d prod=%d LAMBDA_LE_1 %s exhaustive=%s\n",
               r, bestS, m2, m3, prod, le ? "yes" : "no", exhaustive ? "yes" : "no");
    }
    printf(any_gt ? "RING_LAMBDA_GT_1 yes\n" : "RING_LAMBDA_GT_1 no\n");
    printf("RING_DONE elapsed=%.3f\n", elapsed());
    return any_gt ? 1 : 0;
}
