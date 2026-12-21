// Independent standalone verifier for Wave 30A.
// Recomputes standing weak-OR witnesses and rejects a 1-coefficient tamper.
// Does not link engine.cpp. No new capture is claimed.
// Compile: g++ -O3 -march=native -std=c++17 verify.cpp -o verify

#include <cstdint>
#include <cstdio>
#include <vector>

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; ++i) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int popcnt(unsigned x) { return __builtin_popcount(x); }

// Symmetric evaluations depend only on Hamming weight.
static int eval_sym_f2(int w, const int *c, int d) {
    int s = 0;
    for (int k = 1; k <= d; ++k) s ^= (c[k] & 1) & binom_mod(w, k, 2);
    return s & 1;
}

static int eval_sym_f3(int w, const int *c, int d) {
    int s = 0;
    for (int k = 1; k <= d; ++k) s += c[k] * binom_mod(w, k, 3);
    s %= 3;
    if (s < 0) s += 3;
    return s;
}

static int deg_sym_f2(const int *c, int d) {
    int deg = 0;
    for (int k = 1; k <= d; ++k)
        if (c[k] & 1) deg = k;
    return deg;
}

static int deg_sym_f3(const int *c, int d) {
    int deg = 0;
    for (int k = 1; k <= d; ++k)
        if (c[k] % 3) deg = k;
    return deg;
}

static bool check_symmetric(int n, int d, const int *cq, const int *cF, int *bad_out) {
    if (eval_sym_f2(0, cq, d) != 0) return false;
    if (eval_sym_f3(0, cF, d) != 0) return false;
    if (deg_sym_f2(cq, d) > d || deg_sym_f3(cF, d) > d) return false;
    int bad = 0;
    for (int w = 1; w <= n; ++w) {
        if (eval_sym_f2(w, cq, d) == 0 && eval_sym_f3(w, cF, d) == 0) ++bad;
    }
    if (bad_out) *bad_out = bad;
    return bad == 0;
}

// Matching on 5 pairs, N=10. Coordinates 2i,2i+1 form pair i.
static int matching_q(unsigned x) {
    int s = 0;
    for (int i = 0; i < 10; ++i) s ^= (x >> i) & 1;
    for (int i = 0; i < 5; ++i) {
        int a = (x >> (2 * i)) & 1;
        int b = (x >> (2 * i + 1)) & 1;
        s ^= a & b;
    }
    return s & 1;
}

static int matching_F(unsigned x) {
    int s = 0;
    for (int i = 0; i < 10; ++i) s += (x >> i) & 1;
    for (int i = 0; i < 5; ++i) {
        int a = (x >> (2 * i)) & 1;
        int b = (x >> (2 * i + 1)) & 1;
        s += 2 * (a & b);
    }
    return s % 3;
}

static bool check_matching10(int tamper_pair_f3, int *bad_out) {
    int bad = 0;
    if (matching_q(0) != 0 || matching_F(0) != 0) return false;
    for (unsigned x = 1; x < (1u << 10); ++x) {
        int q = matching_q(x);
        int F = matching_F(x);
        if (tamper_pair_f3) {
            // Flip the F3 coefficient of the first matching pair from 2 to 1.
            int a = x & 1;
            int b = (x >> 1) & 1;
            F = (F - 2 * (a & b) + 1 * (a & b)) % 3;
            if (F < 0) F += 3;
        }
        if (q == 0 && F == 0) ++bad;
    }
    if (bad_out) *bad_out = bad;
    return bad == 0;
}

// Two-block d=2 N=10: q = OR(par_A, par_B), F = wA^2 + wB^2.
static bool check_twoblock10(int tamper, int *bad_out) {
    int bad = 0;
    for (unsigned x = 0; x < (1u << 10); ++x) {
        int wa = popcnt(x & 31u);
        int wb = popcnt(x >> 5);
        int q = (wa & 1) | (wb & 1);
        int F = (wa * wa + wb * wb) % 3;
        if (tamper) F = (wa * wa + 2 * wb * wb) % 3; // flip one quadratic block coefficient
        if (x == 0) {
            if (q != 0 || (wa * wa + wb * wb) % 3 != 0) return false;
            continue;
        }
        if (q == 0 && F == 0) ++bad;
    }
    if (bad_out) *bad_out = bad;
    return bad == 0;
}

int main() {
    int checks = 0, pass = 0;
    auto record = [&](const char *name, bool ok) {
        ++checks;
        if (ok) ++pass;
        std::printf("%s %s\n", ok ? "OK" : "FAIL", name);
    };

    // Standing ceilings used as BBR sanity, not as new records.
    int cq3[8] = {0, 1, 1, 1};
    int cF3[8] = {0, 0, 2, 1};          // 2 e2 + e3
    int cF3b[8] = {0, 0, 1, 2};         // e2 + 2 e3
    int cq4[8] = {0, 1, 1, 1, 1};
    int cF4[8] = {0, 0, 1, 1, 1};       // e2+e3+e4
    int bad = 0;

    record("d=2 N=10 matching pair", check_matching10(0, &bad) && bad == 0);
    record("d=2 N=10 two-block pair", check_twoblock10(0, &bad) && bad == 0);
    record("d=3 N=27 symmetric 2e2+e3", check_symmetric(27, 3, cq3, cF3, &bad) && bad == 0);
    record("d=3 N=27 symmetric e2+2e3", check_symmetric(27, 3, cq3, cF3b, &bad) && bad == 0);
    record("d=4 N=36 symmetric e2+e3+e4", check_symmetric(36, 4, cq4, cF4, &bad) && bad == 0);

    // Exact degrees and origin values.
    bool deg_ok = deg_sym_f2(cq3, 3) == 3 && deg_sym_f3(cF3, 3) == 3 &&
                  deg_sym_f2(cq4, 4) == 4 && deg_sym_f3(cF4, 4) == 4 &&
                  eval_sym_f2(0, cq3, 3) == 0 && eval_sym_f3(0, cF3, 3) == 0;
    record("exact degrees and origin zeros", deg_ok);

    // Symmetric seeds fail one past the standing symmetric ceilings.
    bool fail28 = !check_symmetric(28, 3, cq3, cF3, &bad);
    bool fail37 = !check_symmetric(37, 4, cq4, cF4, &bad);
    record("d=3 N=28 symmetric seed fails", fail28);
    record("d=4 N=37 symmetric seed fails", fail37);

    bool bbr = (pass == checks);
    if (pass != checks) {
        std::printf("VERIFY_FAILED %d/%d\n", pass, checks);
        return 1;
    }
    std::printf("VERIFIED %d/%d\n", pass, checks);
    if (bbr) std::printf("BBR_SANITY_OK\n");

    // Tamper: one-coefficient flips must be rejected.
    int tamper_rejects = 0, tamper_total = 0;
    auto tamper = [&](const char *name, bool still_valid) {
        ++tamper_total;
        if (!still_valid) {
            ++tamper_rejects;
            std::printf("TAMPER_OK %s\n", name);
        } else {
            std::printf("TAMPER_MISS %s\n", name);
        }
    };
    tamper("matching F pair coefficient 2->1", check_matching10(1, &bad));
    tamper("two-block F second-block square", check_twoblock10(1, &bad));
    int cF3_bad[8] = {0, 0, 2, 2}; // e3 coefficient 1 -> 2
    tamper("d=3 F triple coefficient 1->2", check_symmetric(27, 3, cq3, cF3_bad, &bad));
    int cq3_bad[8] = {0, 1, 1, 0}; // drop e3
    tamper("d=3 q drop e3", check_symmetric(27, 3, cq3_bad, cF3, &bad));
    int cF4_bad[8] = {0, 0, 1, 1, 2}; // e4 coefficient 1 -> 2
    tamper("d=4 F quartic coefficient 1->2", check_symmetric(36, 4, cq4, cF4_bad, &bad));

    if (tamper_rejects != tamper_total) {
        std::printf("TAMPER_FAILED %d/%d\n", tamper_rejects, tamper_total);
        return 1;
    }
    std::printf("TAMPER_REJECTED\n");
    std::printf("NO_CAPTURE\n");
    return 0;
}
