/* Independent tamper-checked verifier for Wave 38D.
   Recomputes witnesses, coupled zero sets, origin degrees, and the
   Hilbert-budget comparison. Does not read the engine log.

   Build: g++ -O3 -std=c++17 -o verify verify.cpp
*/
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

static int popc(uint32_t x) { return __builtin_popcount(x); }
static int modp(int x, int p) { x %= p; if (x < 0) x += p; return x; }

static long long binom(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    if (k > n - k) k = n - k;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return c;
}
static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p; k /= p;
    }
    return res;
}
static long long binom_sum(int n, int k) {
    long long s = 0;
    for (int j = 0; j <= k && j <= n; j++) s += binom(n, j);
    return s;
}
static int min_degree_for_dim(int N, long long dim) {
    int K = 0;
    while (K < N && binom_sum(N, K) < dim) K++;
    return K;
}

static void list_monomials(int N, int K, std::vector<uint32_t> &cols) {
    cols.clear();
    for (int m = 0; m < (1 << N); m++)
        if (popc((uint32_t)m) <= K) cols.push_back((uint32_t)m);
    std::sort(cols.begin(), cols.end(), [](uint32_t a, uint32_t b) {
        int da = popc(a), db = popc(b);
        if (da != db) return da < db;
        return a < b;
    });
}

static int origin_degree_f3(const std::vector<uint8_t> &inZ, int N, int Kmax) {
    int L = 1 << N;
    if (!inZ[0]) return -2;
    int others = 0;
    for (int z = 1; z < L; z++) others += inZ[z];
    if (!others) return 0;
    std::vector<uint32_t> cols;
    for (int K = 1; K <= Kmax; K++) {
        list_monomials(N, K, cols);
        int C = (int)cols.size();
        int cap = 0;
        for (int z = 0; z < L; z++) cap += inZ[z];
        std::vector<uint8_t> basis((size_t)cap * (size_t)(C + 1));
        std::vector<int> piv(cap);
        std::vector<uint8_t> row(C + 1);
        int rank = 0, consistent = 1;
        for (int z = 0; z < L; z++) {
            if (!inZ[z]) continue;
            for (int j = 0; j < C; j++)
                row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
            row[C] = (z == 0) ? 1 : 0;
            for (int r = 0; r < rank; r++) {
                int pc = piv[r];
                int f = row[pc];
                if (!f) continue;
                const uint8_t *b = &basis[(size_t)r * (size_t)(C + 1)];
                for (int j = pc; j <= C; j++)
                    row[j] = (uint8_t)modp((int)row[j] - f * (int)b[j], 3);
            }
            int pc = -1;
            for (int j = 0; j < C; j++) if (row[j]) { pc = j; break; }
            if (pc < 0) {
                if (row[C]) { consistent = 0; break; }
                continue;
            }
            if (row[pc] == 2)
                for (int j = pc; j <= C; j++) row[j] = (uint8_t)modp(2 * (int)row[j], 3);
            std::memcpy(&basis[(size_t)rank * (size_t)(C + 1)], row.data(), (size_t)(C + 1));
            piv[rank++] = pc;
        }
        if (consistent) return K;
    }
    return -1;
}

static int hilbert_leq_f3(const std::vector<uint8_t> &inS, int N, int K) {
    std::vector<uint32_t> cols;
    list_monomials(N, K, cols);
    int C = (int)cols.size(), L = 1 << N, card = 0;
    for (int z = 0; z < L; z++) card += inS[z];
    int cap = std::min(card, C);
    if (cap == 0) return 0;
    std::vector<uint8_t> basis((size_t)cap * (size_t)C), row(C);
    std::vector<int> piv(cap);
    int rank = 0;
    for (int z = 0; z < L; z++) {
        if (!inS[z]) continue;
        for (int j = 0; j < C; j++)
            row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        for (int r = 0; r < rank; r++) {
            int pc = piv[r], f = row[pc];
            if (!f) continue;
            const uint8_t *b = &basis[(size_t)r * (size_t)C];
            for (int j = pc; j < C; j++)
                row[j] = (uint8_t)modp((int)row[j] - f * (int)b[j], 3);
        }
        int pc = -1;
        for (int j = 0; j < C; j++) if (row[j]) { pc = j; break; }
        if (pc < 0) continue;
        if (row[pc] == 2)
            for (int j = pc; j < C; j++) row[j] = (uint8_t)modp(2 * (int)row[j], 3);
        std::memcpy(&basis[(size_t)rank * (size_t)C], row.data(), (size_t)C);
        piv[rank++] = pc;
        if (rank == cap) break;
    }
    return rank;
}

static void fill_parity(int N, std::vector<uint8_t> &q, std::vector<int8_t> &F) {
    int L = 1 << N;
    q.assign(L, 0); F.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int w = popc((uint32_t)x);
        q[x] = (uint8_t)(w & 1);
        F[x] = (int8_t)(w % 3);
    }
}
static void fill_twoblock(int a, int b, std::vector<uint8_t> &q, std::vector<int8_t> &F) {
    int N = a + b, L = 1 << N;
    uint32_t maskA = (1u << a) - 1u;
    q.assign(L, 0); F.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int wa = popc((uint32_t)x & maskA);
        int wb = popc((uint32_t)x >> a);
        q[x] = (uint8_t)((wa & 1) | (wb & 1));
        F[x] = (int8_t)modp(wa * wa + wb * wb, 3);
    }
}
static void fill_sym(int N, int d, const int *a3, std::vector<uint8_t> &q, std::vector<int8_t> &F) {
    int L = 1 << N;
    q.assign(L, 0); F.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int w = popc((uint32_t)x), qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= binom_mod(w, k, 2);
            fv = modp(fv + a3[k] * binom_mod(w, k, 3), 3);
        }
        q[x] = (uint8_t)qv;
        F[x] = (int8_t)fv;
    }
}
static uint32_t rng_next(uint32_t &s) { s = s * 1664525u + 1013904223u; return s; }
static void fill_random(int N, int d, uint32_t seed, std::vector<uint8_t> &q) {
    int L = 1 << N;
    std::vector<uint8_t> coeff(L, 0);
    uint32_t s = seed ? seed : 1u;
    int forced = 0;
    for (int m = 1; m < L; m++) {
        if (popc((uint32_t)m) <= d) coeff[m] = (uint8_t)(rng_next(s) & 1u);
        if (popc((uint32_t)m) == d && coeff[m]) forced = 1;
    }
    if (!forced) for (int m = 1; m < L; m++) if (popc((uint32_t)m) == d) { coeff[m] = 1; break; }
    q.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int v = 0;
        for (int m = 1; m < L; m++) if (coeff[m] && ((x & m) == m)) v ^= 1;
        q[x] = (uint8_t)v;
    }
}

static int weak_bad(const std::vector<uint8_t> &q, const std::vector<int8_t> &F) {
    int bad = 0;
    for (size_t x = 1; x < q.size(); x++) if (!q[x] && !F[x]) bad++;
    return bad;
}
static int common_qF(const std::vector<uint8_t> &q, const std::vector<int8_t> &F) {
    int c = 0;
    for (size_t x = 0; x < q.size(); x++) if (!q[x] && !F[x]) c++;
    return c;
}
static int common_qsep(const std::vector<uint8_t> &q, const std::vector<int8_t> &F) {
    int c = 0;
    for (size_t x = 0; x < q.size(); x++) {
        int sep = modp(1 - (int)F[x] * (int)F[x], 3);
        if (!q[x] && sep == 0) c++;
    }
    return c;
}
static int zcount_q(const std::vector<uint8_t> &q) {
    int c = 0;
    for (uint8_t v : q) c += (v == 0);
    return c;
}
static void zeros_q(const std::vector<uint8_t> &q, std::vector<uint8_t> &Z) {
    Z.resize(q.size());
    for (size_t i = 0; i < q.size(); i++) Z[i] = (q[i] == 0);
}
static int sep_ok(const std::vector<uint8_t> &q, const std::vector<int8_t> &F) {
    if (modp(1 - (int)F[0] * (int)F[0], 3) != 1) return 0;
    for (size_t x = 1; x < q.size(); x++) {
        if (q[x]) continue;
        if (modp(1 - (int)F[x] * (int)F[x], 3) != 0) return 0;
    }
    return 1;
}
static int lift_zeros(const std::vector<uint8_t> &q, const std::vector<int8_t> &g) {
    int c = 0;
    for (size_t x = 0; x < q.size(); x++)
        if (modp(3 * (int)q[x] + 4 * (int)g[x], 6) == 0) c++;
    return c;
}
static int sym_fail_weight(int N, int d, const int *a3) {
    for (int w = 1; w <= N; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= binom_mod(w, k, 2);
            fv = modp(fv + a3[k] * binom_mod(w, k, 3), 3);
        }
        if (!qv && !fv) return w;
    }
    return 0;
}
static long long sym_zeros(int N, int d) {
    long long z = 0;
    for (int w = 0; w <= N; w++) {
        int qv = 0;
        for (int k = 1; k <= d; k++) qv ^= binom_mod(w, k, 2);
        if (!qv) z += binom(N, w);
    }
    return z;
}
static int twoblock_bad(int a, int b) {
    for (int wa = 0; wa <= a; wa++)
        for (int wb = 0; wb <= b; wb++) {
            if (!wa && !wb) continue;
            if (!((wa & 1) | (wb & 1)) && modp(wa * wa + wb * wb, 3) == 0) return 1;
        }
    return 0;
}

static int g_checks = 0, g_fail = 0;
static void expect(int cond, const char *msg) {
    g_checks++;
    if (!cond) {
        g_fail++;
        std::printf("FAIL %s\n", msg);
    }
}

int main() {
    std::vector<uint8_t> q;
    std::vector<int8_t> F;
    int a3_3[8] = {0}; a3_3[2] = 1; a3_3[3] = 2;
    int a3_4[8] = {0}; a3_4[2] = 1; a3_4[3] = 1; a3_4[4] = 1;

    /* Gate A: degree 1. */
    fill_parity(5, q, F);
    expect(weak_bad(q, F) == 0, "parity5 weak-OR");
    expect(5 <= 6 * 1 + 1, "parity5 within 6d+1");
    expect(sep_ok(q, F), "parity5 separator");
    expect(common_qF(q, F) == 1, "parity5 common (q,F) is origin");
    expect(common_qsep(q, F) == zcount_q(q) - 1, "parity5 common (q,1-F^2) is Z(q) minus origin");
    expect(common_qsep(q, F) != 1, "parity5 (q,1-F^2) is not {0}");
    fill_parity(6, q, F);
    expect(weak_bad(q, F) > 0, "parity6 fails");

    /* Gate B: BBR-scale witnesses. */
    fill_twoblock(5, 5, q, F);
    expect(twoblock_bad(5, 5) == 0 && weak_bad(q, F) == 0, "two-block N=10");
    expect(twoblock_bad(6, 6) == 1, "two-block 6+6 fails");
    expect(sep_ok(q, F), "two-block separator");
    expect(common_qF(q, F) == 1, "two-block common (q,F)");
    expect(common_qsep(q, F) == zcount_q(q) - 1, "two-block common (q,1-F^2)");
    std::vector<int8_t> sep(q.size());
    for (size_t x = 0; x < q.size(); x++) sep[x] = (int8_t)modp(1 - F[x] * F[x], 3);
    expect(lift_zeros(q, F) == 1, "two-block lift 3q+4F vanishes only at 0");
    expect(lift_zeros(q, sep) == zcount_q(q) - 1, "two-block lift 3q+4(1-F^2) is not a point");
    std::vector<uint8_t> Z;
    zeros_q(q, Z);
    int o10 = origin_degree_f3(Z, 10, 6);
    expect(o10 == 4, "two-block origin degree 4");
    expect(o10 <= 4, "two-block K<=2d");

    expect(sym_fail_weight(27, 3, a3_3) == 0, "d=3 N=27 witness");
    expect(sym_fail_weight(28, 3, a3_3) == 28, "d=3 N=28 fails at weight 28");
    expect(sym_fail_weight(36, 4, a3_4) == 0, "d=4 N=36 witness");
    expect(sym_fail_weight(37, 4, a3_4) == 37, "d=4 N=37 fails at weight 37");
    expect(10 <= 4 * 2 + 2 && 27 <= 4 * 3 + 15 && 36 <= 4 * 4 + 20, "witnesses sit inside recorded BBR sizes");

    fill_sym(12, 3, a3_3, q, F);
    expect(weak_bad(q, F) == 0 && sep_ok(q, F), "e123 N=12 pair");
    expect(common_qF(q, F) == 1, "e123 N=12 common (q,F)");
    expect(common_qsep(q, F) == zcount_q(q) - 1, "e123 N=12 common (q,1-F^2)");
    zeros_q(q, Z);
    int o12 = origin_degree_f3(Z, 12, 6);
    expect(o12 == 3, "e123 N=12 origin degree 3");
    int hf3 = hilbert_leq_f3(Z, 12, 3);
    int hf5 = hilbert_leq_f3(Z, 12, 5);
    expect(hf3 < zcount_q(q), "e123 N=12 degree-3 functions do not span Z(q)");
    expect(hf5 == zcount_q(q), "e123 N=12 F3 Hilbert saturates at degree 5");
    expect(o12 < 5, "origin degree strictly below saturation degree");

    fill_sym(8, 3, a3_3, q, F);
    zeros_q(q, Z);
    expect(origin_degree_f3(Z, 8, 4) == 2, "e123 N=8 origin degree 2");
    expect(hilbert_leq_f3(Z, 8, 3) < zcount_q(q), "e123 N=8 not saturated at degree 3");
    expect(hilbert_leq_f3(Z, 8, 4) == zcount_q(q), "e123 N=8 saturated at degree 4");

    /* Coupled point Hilbert function: common zeros of (q,F) are {0}. */
    std::vector<uint8_t> point(1 << 8, 0);
    point[0] = 1;
    expect(hilbert_leq_f3(point, 8, 0) == 1 && hilbert_leq_f3(point, 8, 3) == 1,
           "point Hilbert function stays 1");

    /* Large witnesses: separator budget 2d is far below Hilbert saturation. */
    long long z27 = sym_zeros(27, 3);
    long long z36 = sym_zeros(36, 4);
    expect(z27 == 33550336LL, "e123 N=27 zero count");
    expect(z27 > binom_sum(27, 6), "N=27 degree-6 monomials cannot span Z(q)");
    expect(min_degree_for_dim(27, z27) == 12, "N=27 saturation lower bound 12");
    expect(min_degree_for_dim(27, z27) > 6, "N=27 saturation bound exceeds separator degree 6");
    expect(z36 > binom_sum(36, 8), "N=36 degree-8 monomials cannot span Z(q)");
    expect(min_degree_for_dim(36, z36) > 8, "N=36 saturation bound exceeds separator degree 8");

    /* Gate C: random cubic at N=12 is more expensive than the symmetric seed. */
    fill_random(12, 3, 1u * 17u + 3u * 101u + 12u, q);
    zeros_q(q, Z);
    int o_rand = origin_degree_f3(Z, 12, 8);
    expect(o_rand == 6, "random cubic N=12 seed 1 origin degree 6");
    expect(o_rand > o12, "random cubic origin degree exceeds e123");
    fill_random(12, 4, 1u * 17u + 4u * 101u + 12u, q);
    zeros_q(q, Z);
    int o_rand4 = origin_degree_f3(Z, 12, 8);
    expect(o_rand4 >= 6, "random quartic N=12 seed 1 origin degree at least 6");

    /* Tamper checks: altered witnesses must be rejected. */
    int tamper_rejected = 0, tamper_total = 0;
    fill_parity(6, q, F);
    tamper_total++;
    if (weak_bad(q, F) != 0) tamper_rejected++;
    else { g_fail++; std::printf("FAIL tamper parity6 accepted\n"); }
    tamper_total++;
    if (twoblock_bad(6, 6) != 0) tamper_rejected++;
    else { g_fail++; std::printf("FAIL tamper two-block 6+6 accepted\n"); }
    tamper_total++;
    if (sym_fail_weight(28, 3, a3_3) != 0) tamper_rejected++;
    else { g_fail++; std::printf("FAIL tamper N=28 accepted\n"); }
    tamper_total++;
    if (sym_fail_weight(37, 4, a3_4) != 0) tamper_rejected++;
    else { g_fail++; std::printf("FAIL tamper N=37 accepted\n"); }
    fill_twoblock(5, 5, q, F);
    tamper_total++;
    if (common_qsep(q, F) != 1) tamper_rejected++;
    else { g_fail++; std::printf("FAIL tamper claimed (q,1-F^2) zeros = {0}\n"); }
    tamper_total++;
    /* A forged origin degree 1 for the N=10 witness is false. */
    zeros_q(q, Z);
    if (origin_degree_f3(Z, 10, 6) != 1) tamper_rejected++;
    else { g_fail++; std::printf("FAIL tamper origin degree 1 accepted\n"); }

    int gate_a = (5 <= 6 * 1 + 1);
    int gate_b = (o10 <= 4) && sym_fail_weight(27, 3, a3_3) == 0 && sym_fail_weight(36, 4, a3_4) == 0;
    int gate_c = (o_rand > o12);
    int muse = gate_a && gate_b && gate_c && g_fail == 0;

    if (g_fail == 0) std::printf("VERIFIED %d/%d\n", g_checks, g_checks);
    else std::printf("VERIFIED_FAIL %d/%d\n", g_checks - g_fail, g_checks);

    if (tamper_rejected == tamper_total) std::printf("TAMPER_REJECTED\n");
    else std::printf("TAMPER_FAILED %d/%d\n", tamper_rejected, tamper_total);

    if (gate_b) std::printf("BBR_SANITY_OK\n");
    else std::printf("BBR_SANITY_FAIL\n");

    if (muse) std::printf("MUSE_3_GATES_OK\n");
    else std::printf("MUSE_3_GATES_FAIL\n");

    /* No universal bound N <= C alpha^d with alpha<2 was obtained. */
    std::printf("BASE_CRUSHED no\n");
    return (g_fail == 0 && tamper_rejected == tamper_total && muse) ? 0 : 1;
}
