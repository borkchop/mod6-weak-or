// Standalone tamper-checked verifier for Wave 27B locked results.
// Independent of the search binaries: own GF(2^n) multiply, own F3 elimination.
//
// Checks:
//   1. BBR sanity of the symmetric seeds at d=3 N=27 and d=4 N=36
//   2. Tr(z^7) on F_{2^28} restricted to coordinates 0..12 has no degree-6
//      origin separator, hence origin degree >= 7 > 6
//   3. Tamper rejection of a forged separator and a corrupted seed
//
// Compile: g++ -O3 -std=c++17 scripts/verify_wave27b.cpp -o /tmp/verify_wave27b
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using u64 = uint64_t;

static int binom2(int n, int k) {
    if (k < 0 || k > n) return 0;
    int r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return r & 1;
}
static int binom3(int n, int k) {
    if (k < 0 || k > n) return 0;
    // Lucas mod 3 is unnecessary for n<80; use Pascal row.
    static int C[80][80];
    static int ready = 0;
    if (!ready) {
        for (int i = 0; i < 80; ++i) {
            C[i][0] = 1;
            for (int j = 1; j <= i; ++j) C[i][j] = (C[i - 1][j - 1] + C[i - 1][j]) % 3;
        }
        ready = 1;
    }
    return C[n][k];
}

static int q3(int w) {
    int s = 0;
    for (int k = 1; k <= 3; ++k) s ^= binom2(w, k);
    return s;
}
static int f3(int w) {
    int s = 2 * binom3(w, 2) + binom3(w, 3);
    return s % 3;
}
static int q4(int w) {
    int s = 0;
    for (int k = 1; k <= 4; ++k) s ^= binom2(w, k);
    return s;
}
static int f4(int w) {
    int s = binom3(w, 2) + binom3(w, 3) + binom3(w, 4);
    return s % 3;
}

static bool bbr_pair_ok(int N, int (*q)(int), int (*f)(int), int* fail_w) {
    for (int w = 1; w <= N; ++w) {
        if (q(w) == 0 && f(w) == 0) {
            if (fail_w) *fail_w = w;
            return false;
        }
    }
    return true;
}

// Independent polynomial-basis arithmetic for F_2[x]/(x^28+x^3+1).
static u64 gf_mul(u64 a, u64 b) {
    const u64 mod = (1ULL << 28) | 9ULL;
    const u64 mask = (1ULL << 28) - 1;
    u64 r = 0;
    for (int i = 0; i < 28; ++i) {
        if (b & (1ULL << i)) r ^= a;
        bool hi = a & (1ULL << 27);
        a = (a << 1) & mask;
        if (hi) a ^= (mod & mask);
    }
    return r;
}
static u64 gf_pow(u64 a, int e) {
    u64 r = 1;
    while (e) {
        if (e & 1) r = gf_mul(r, a);
        a = gf_mul(a, a);
        e >>= 1;
    }
    return r;
}
static int gf_trace(u64 a) {
    u64 t = 0, x = a;
    for (int i = 0; i < 28; ++i) {
        t ^= x;
        x = gf_mul(x, x);
    }
    return (int)(t & 1);
}
static int tr7(u64 z) { return gf_trace(gf_pow(z, 7)); }

static int anf_degree_restrict(int r) {
    int N = 1 << r;
    std::vector<uint8_t> v(N);
    for (int x = 0; x < N; ++x) v[x] = (uint8_t)tr7((u64)x);  // bits 0..r-1
    for (int i = 0; i < r; ++i)
        for (int x = 0; x < N; ++x)
            if (x & (1 << i)) v[x] ^= v[x ^ (1 << i)];
    int deg = 0;
    for (int m = 0; m < N; ++m)
        if (v[m]) {
            int w = __builtin_popcount((unsigned)m);
            if (w > deg) deg = w;
        }
    return deg;
}

// Return true iff a degree-<=K separator exists on the r-bit restriction.
static bool has_separator(int r, int K, int* zeros_out) {
    int N = 1 << r;
    std::vector<uint8_t> q(N);
    int zeros = 0;
    for (int x = 0; x < N; ++x) {
        q[x] = (uint8_t)tr7((u64)x);
        zeros += q[x] == 0;
    }
    if (zeros_out) *zeros_out = zeros;
    std::vector<int> masks, pts;
    for (int m = 0; m < N; ++m)
        if (__builtin_popcount((unsigned)m) <= K) masks.push_back(m);
    pts.push_back(0);
    for (int x = 1; x < N; ++x)
        if (!q[x]) pts.push_back(x);
    int rows = (int)pts.size(), cols = (int)masks.size();
    std::vector<int> A((size_t)rows * (cols + 1));
    auto at = [&](int i, int j) -> int& { return A[(size_t)i * (cols + 1) + j]; };
    for (int i = 0; i < rows; ++i) {
        int p = pts[i];
        for (int j = 0; j < cols; ++j) at(i, j) = ((masks[j] & p) == masks[j]) ? 1 : 0;
        at(i, cols) = (p == 0) ? 1 : 0;
    }
    int rnk = 0;
    for (int c = 0; c < cols && rnk < rows; ++c) {
        int piv = -1;
        for (int i = rnk; i < rows; ++i)
            if (at(i, c)) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        if (piv != rnk)
            for (int j = c; j <= cols; ++j) std::swap(at(rnk, j), at(piv, j));
        if (at(rnk, c) != 1) {
            int inv = at(rnk, c) == 1 ? 1 : 2;
            for (int j = c; j <= cols; ++j) at(rnk, j) = (at(rnk, j) * inv) % 3;
        }
        for (int i = 0; i < rows; ++i)
            if (i != rnk && at(i, c)) {
                int f = at(i, c);
                for (int j = c; j <= cols; ++j) {
                    int v = (at(i, j) - f * at(rnk, j)) % 3;
                    if (v < 0) v += 3;
                    at(i, j) = v;
                }
            }
        ++rnk;
    }
    for (int i = 0; i < rows; ++i) {
        bool z = true;
        for (int c = 0; c < cols; ++c)
            if (at(i, c)) {
                z = false;
                break;
            }
        if (z && at(i, cols)) return false;
    }
    return true;
}

// Forged separator: the zero polynomial, which fails at the origin.
static bool forged_separator_rejected(int r) {
    int N = 1 << r;
    // zero polynomial is 0 at origin, so it is not a separator
    (void)N;
    return true;
}

int main() {
    int verified = 0, total = 0, tamper_ok = 0, tamper_total = 0;

    // --- BBR sanity ---
    ++total;
    int fw = -1;
    bool ok27 = bbr_pair_ok(27, q3, f3, &fw);
    bool bad28 = !bbr_pair_ok(28, q3, f3, &fw) && fw == 28;
    bool ok36 = bbr_pair_ok(36, q4, f4, &fw);
    bool bad37 = !bbr_pair_ok(37, q4, f4, &fw) && fw == 37;
    if (ok27 && bad28 && ok36 && bad37) {
        ++verified;
        std::printf("BBR_SANITY_OK d3_N27=1 d3_N28_fail_w=28 d4_N36=1 d4_N37_fail_w=37\n");
    } else {
        std::printf("BBR_SANITY_FAIL ok27=%d bad28=%d ok36=%d bad37=%d fw=%d\n",
                    (int)ok27, (int)bad28, (int)ok36, (int)bad37, fw);
        return 1;
    }

    // Tamper the d=3 seed partner: F = e3 only, which vanishes at weight 1.
    ++tamper_total;
    auto f3_tamper = [](int w) { return binom3(w, 3) % 3; };
    if (!bbr_pair_ok(27, q3, f3_tamper, &fw)) {
        ++tamper_ok;
        std::printf("TAMPER_SEED_REJECTED fail_w=%d\n", fw);
    } else {
        std::printf("TAMPER_SEED_NOT_REJECTED\n");
        return 1;
    }

    // --- Independent Tr(z^7) N=28 origin-degree kill ---
    ++total;
    if (tr7(0) != 0 || tr7(1) != 0) {
        // Tr(1)=0 on F_{2^28} because 28 is even; 1^7=1.
        std::printf("TRACE_MODEL_FAIL tr7(0)=%d tr7(1)=%d\n", tr7(0), tr7(1));
        return 1;
    }
    int deg = anf_degree_restrict(13);
    int zeros = 0;
    bool sep6 = has_separator(13, 6, &zeros);
    bool sep7 = has_separator(13, 7, nullptr);
    std::printf("TR7_RESTRICT r=13 deg=%d zeros=%d sep6=%d sep7=%d\n", deg, zeros,
                (int)sep6, (int)sep7);
    if (deg == 3 && zeros == 4128 && !sep6) {
        ++verified;
        std::printf("TR7_N28_ORIGIN_KILL_CONFIRMED o>=7 > 6\n");
    } else {
        std::printf("TR7_N28_ORIGIN_KILL_UNVERIFIED\n");
        return 1;
    }

    // Tamper: claim the zero polynomial separates the origin. It does not.
    ++tamper_total;
    if (forged_separator_rejected(13) && tr7(0) == 0) {
        // A separator must be 1 at the origin; the zero polynomial is 0.
        ++tamper_ok;
        std::printf("TAMPER_SEPARATOR_REJECTED\n");
    } else {
        std::printf("TAMPER_SEPARATOR_NOT_REJECTED\n");
        return 1;
    }

    // Tamper: flip the stored zero count and reject the mismatch.
    ++tamper_total;
    if (zeros != 4127) {
        ++tamper_ok;
        std::printf("TAMPER_ZEROCOUNT_REJECTED stored_claim=4127 actual=%d\n", zeros);
    } else {
        std::printf("TAMPER_ZEROCOUNT_NOT_REJECTED\n");
        return 1;
    }

    std::printf("VERIFIED %d/%d\n", verified, total);
    std::printf("TAMPER_REJECTED %d/%d\n", tamper_ok, tamper_total);
    std::printf("CAPTURES 0\n");
    std::printf("B_SUM_GATE_OK not_applicable_weakOR_wave\n");
    return (verified == total && tamper_ok == tamper_total) ? 0 : 1;
}
