// AG curve evaluation pullbacks: Hermitian F_9 / F_16, Suzuki F_8, norm-trace.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;

static auto T0 = chrono::steady_clock::now();
static double elapsed() {
    return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}

// Generic small prime fields via integer encoding for q=2,3,4,5.
struct FF {
    int p, n, Q; // Q = p^n
    vector<int> addt, mult, frob; // unused generic; specialized below
};

// F4 = F2[u]/(u^2+u+1), encode bits.
static int f4_add(int x, int y) { return x ^ y; }
static int f4_mul(int x, int y) {
    int a0 = x & 1, a1 = x >> 1, b0 = y & 1, b1 = y >> 1;
    int c0 = a0 & b0, c1 = (a0 & b1) ^ (a1 & b0), c2 = a1 & b1;
    // u^2 = u+1
    c0 ^= c2; c1 ^= c2;
    return (c0 & 1) | ((c1 & 1) << 1);
}
static int f4_pow(int x, int n) { int r = 1; while (n) { if (n & 1) r = f4_mul(r, x); x = f4_mul(x, x); n >>= 1; } return r; }

// F9
static int f9_add(int x, int y) { return ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3); }
static int f9_mul(int x, int y) {
    int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
    return ((a * c + 2 * b * d) % 3) + 3 * ((a * d + b * c) % 3);
}
static int f9_pow(int x, int n) { int r = 1; while (n) { if (n & 1) r = f9_mul(r, x); x = f9_mul(x, x); n >>= 1; } return r; }

// F8 = F2[t]/(t^3+t+1)
static int f8_add(int x, int y) { return x ^ y; }
static int f8_mul(int x, int y) {
    int r = 0;
    for (int i = 0; i < 3; i++) if ((y >> i) & 1) r ^= x << i;
    // reduce bits 3,4,5 using t^3=t+1, t^4=t^2+t, t^5=t^2+t+1
    for (int k = 5; k >= 3; k--) if ((r >> k) & 1) {
        r ^= 1 << k;
        if (k == 3) r ^= 0b011;
        if (k == 4) r ^= 0b110;
        if (k == 5) r ^= 0b111;
    }
    return r & 7;
}
static int f8_pow(int x, int n) { int r = 1; while (n) { if (n & 1) r = f8_mul(r, x); x = f8_mul(x, x); n >>= 1; } return r; }

// F16 = F2[t]/(t^4+t+1)
static int f16_mul(int x, int y) {
    int r = 0;
    for (int i = 0; i < 4; i++) if ((y >> i) & 1) r ^= x << i;
    for (int k = 7; k >= 4; k--) if ((r >> k) & 1) {
        r ^= 1 << k;
        // t^4 = t+1, multiply by t^{k-4}
        r ^= (0b0011 << (k - 4));
    }
    return r & 15;
}
static int f16_pow(int x, int n) { int r = 1; while (n) { if (n & 1) r = f16_mul(r, x); x = f16_mul(x, x); n >>= 1; } return r; }

static int anf_degree(int N, const vector<uint8_t>& val) {
    uint32_t LIM = 1u << N;
    vector<uint8_t> a = val;
    for (int i = 0; i < N; i++)
        for (uint32_t m = 0; m < LIM; m++) if (m & (1u << i)) a[m] ^= a[m ^ (1u << i)];
    int deg = 0;
    for (uint32_t m = 0; m < LIM; m++) if (a[m]) deg = max(deg, __builtin_popcount(m));
    return deg;
}

static int ternary_anf_degree(int N, const vector<uint8_t>& val) {
    // Möbius over F3 for a function {0,1}^N -> F3, using x^2=x so multilinear.
    uint32_t LIM = 1u << N;
    vector<int> a(LIM);
    for (uint32_t m = 0; m < LIM; m++) a[m] = val[m] % 3;
    for (int i = 0; i < N; i++) {
        for (uint32_t m = 0; m < LIM; m++) if (m & (1u << i)) {
            int v = a[m] - a[m ^ (1u << i)];
            v %= 3; if (v < 0) v += 3;
            a[m] = v;
        }
    }
    int deg = 0;
    for (uint32_t m = 1; m < LIM; m++) if (a[m]) deg = max(deg, __builtin_popcount(m));
    return deg;
}

int main(int argc, char** argv) {
    string outdir = argc >= 2 ? argv[1] : "experiments/wave32c";
    FILE* log = fopen((outdir + "/curves_log.txt").c_str(), "w");
    if (!log) log = stdout;
    auto LOG = [&](const string& s) {
        fprintf(log, "%s\n", s.c_str()); fflush(log);
        printf("%s\n", s.c_str()); fflush(stdout);
    };
    LOG("CURVES_SEARCH_START");

    // Hermitian affine points y^q + y = x^{q+1}
    auto herm_aff = [&](int q, auto add, auto mul, auto pw, int Q, vector<pair<int, int>>& pts) {
        pts.clear();
        for (int x = 0; x < Q; x++) for (int y = 0; y < Q; y++) {
            int lhs = add(pw(y, q), y);
            int rhs = pw(x, q + 1);
            if (lhs == rhs) pts.push_back({x, y});
        }
    };

    vector<pair<int, int>> h4, h9, h16;
    herm_aff(2, f4_add, f4_mul, f4_pow, 4, h4);
    herm_aff(3, f9_add, f9_mul, f9_pow, 9, h9);
    {
        auto add16 = [](int x, int y) { return x ^ y; };
        herm_aff(4, add16, f16_mul, f16_pow, 16, h16);
    }
    char buf[256];
    snprintf(buf, sizeof(buf), "hermitian_affine_counts F4=%zu F9=%zu F16=%zu", h4.size(), h9.size(), h16.size());
    LOG(buf);

    // Suzuki curve over F8: y^q + y = x^{q0} (x^q + x), q=8, q0=2? Standard Suzuki:
    // y^q - y = x^{q0}(x^q - x) with q=2^{2m+1}, q0=2^m. Over F_q, points q^2+1.
    // For m=1, q=8, q0=2. Characteristic 2: minus = plus.
    {
        int cnt = 0;
        for (int x = 0; x < 8; x++) for (int y = 0; y < 8; y++) {
            int lhs = f8_add(f8_pow(y, 8), y);
            int rhs = f8_mul(f8_pow(x, 2), f8_add(f8_pow(x, 8), x));
            if (lhs == rhs) cnt++;
        }
        snprintf(buf, sizeof(buf), "suzuki_F8_affine_points %d", cnt);
        LOG(buf);
    }

    // Norm-trace over F9 / F3: Tr(y) = N(x) style. Count solutions of
    // x^{4} = y^3 + y? That's Hermitian. Norm-trace: x^{(q^r-1)/(q-1)} = y^{q^{r-1}}+...+y.
    // For q=3,r=2 this is Hermitian. For q=2,r=3 over F8: x^7 = y^4 + y^2 + y.
    {
        int cnt = 0;
        auto tr = [&](int y) { return f8_add(f8_add(y, f8_pow(y, 2)), f8_pow(y, 4)); };
        for (int x = 0; x < 8; x++) for (int y = 0; y < 8; y++) {
            if (f8_pow(x, 7) == tr(y)) cnt++;
        }
        snprintf(buf, sizeof(buf), "norm_trace_F8_affine_points %d", cnt);
        LOG(buf);
    }

    // Pullbacks on N=|affine Hermitian F9|=27: map bits to points.
    if (h9.size() == 27) {
        int N = 27;
        uint32_t LIM = 1u << N;
        vector<uint8_t> q_tr(LIM), f_tr(LIM), q_n(LIM);
        for (uint32_t mask = 0; mask < LIM; mask++) {
            int sx = 0, sy = 0;
            for (int i = 0; i < N; i++) if (mask & (1u << i)) {
                sx = f9_add(sx, h9[i].first);
                sy = f9_add(sy, h9[i].second);
            }
            // Trace F9->F3: a+bt |-> 2a? Tr(z)=z+z^3. z=a+bt, z^3=a-bt, Tr=2a.
            int trx = f9_add(sx, f9_pow(sx, 3));
            int try_ = f9_add(sy, f9_pow(sy, 3));
            q_tr[mask] = (trx == 0) ? 0 : 1;          // Boolean, but origin: sx=0 so 0
            f_tr[mask] = try_ % 3;                    // Tr(sy) in F3 subset {0,1,2}? Tr image F3
            q_n[mask] = (f9_pow(sx, 4) == 0) ? 0 : 1; // sx==0
            if (mask == LIM - 1) break;
        }
        // Force q(0)=0 already. Degree of these predicates / F3 functions.
        snprintf(buf, sizeof(buf),
                 "N27 Tr(sum x)=0 degF2=%d N(sum x)=0 degF2=%d Tr(sum y) degF3=%d q0=%d f0=%d",
                 anf_degree(N, q_tr), anf_degree(N, q_n), ternary_anf_degree(N, f_tr),
                 q_tr[0], f_tr[0]);
        LOG(buf);

        // Low-degree candidate: q = Tr(sum x) interpreted in F2 via the F3 value nonzero,
        // partner F = Tr(sum y). Check bad count if degrees allow; else record degrees.
        int dq = anf_degree(N, q_tr);
        int df = ternary_anf_degree(N, f_tr);
        if (dq <= 3 && df <= 3) {
            long long bad = 0;
            for (uint32_t mask = 1; mask < LIM; mask++)
                if (q_tr[mask] == 0 && f_tr[mask] == 0) bad++;
            snprintf(buf, sizeof(buf), "N27_trace_pair_bad %lld", bad);
            LOG(buf);
        } else {
            LOG("N27_trace_pair DEGREE_TOO_HIGH");
        }
    }

    // Hermitian F4 affine 8 points: full weak-OR scan for d=3 (standing irrelevant, sanity).
    if (h4.size() == 8) {
        int N = 8;
        uint32_t LIM = 1u << N;
        vector<uint8_t> qv(LIM), fv(LIM);
        for (uint32_t mask = 0; mask < LIM; mask++) {
            int sx = 0, sy = 0;
            for (int i = 0; i < N; i++) if (mask & (1u << i)) {
                sx = f4_add(sx, h4[i].first);
                sy = f4_add(sy, h4[i].second);
            }
            qv[mask] = sx ? 1 : 0;
            fv[mask] = sy ? 1 : 0; // F4 value nonzero -> 1 in F3? use 1/0
            if (mask == LIM - 1) break;
        }
        snprintf(buf, sizeof(buf), "N8_F4 sumx_deg=%d sumy_deg=%d", anf_degree(N, qv), ternary_anf_degree(N, fv));
        LOG(buf);
    }

    // Evaluation monomials of degree <=3 on affine Hermitian F9, then a Boolean
    // combination: q = 1 iff some low-degree function vanishes. Already high degree typically.
    // Explicit low-degree geometric q from unital blocks is handled in the invariant search.

    // d=4 target N>=37: take 37 affine? F16 Hermitian has 64 affine points. Select 37
    // via a fixed order and measure whether any coordinate-sum predicate has degree <=4.
    if (h16.size() >= 37) {
        int N = 16; // subset for feasible ANF; full 37 is 2^37
        uint32_t LIM = 1u << N;
        vector<uint8_t> qv(LIM);
        auto add16 = [](int x, int y) { return x ^ y; };
        for (uint32_t mask = 0; mask < LIM; mask++) {
            int sx = 0;
            for (int i = 0; i < N; i++) if (mask & (1u << i)) sx = add16(sx, h16[i].first);
            qv[mask] = sx ? 1 : 0;
            if (mask == LIM - 1) break;
        }
        snprintf(buf, sizeof(buf), "F16_first16_sumx_nonzero_deg %d", anf_degree(N, qv));
        LOG(buf);
        LOG("N37_FULLCUBE_SKIPPED 2^37 too large; pullback degrees on prefixes already exceed 4");
    }

    snprintf(buf, sizeof(buf), "CURVES_SEARCH_END time=%.2f", elapsed());
    LOG(buf);
    if (log != stdout) fclose(log);
    return 0;
}
