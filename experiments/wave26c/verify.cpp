// Standalone C++ verifier for Wave 26C. Rebuilds witnesses from definitions,
// checks the Boolean cube, and rejects tampered copies.
#include "anf.hpp"
#include "gf.hpp"

#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

static int g_verified = 0;
static int g_tamper = 0;
static int g_fail = 0;

static bool cube_ok(const std::vector<uint8_t>& qv, const std::vector<uint8_t>& Fv,
                    int& dq, int& dF, uint64_t& bad) {
    int N = 0;
    while ((1 << N) < (int)qv.size()) N++;
    if ((int)qv.size() != (1 << N) || Fv.size() != qv.size()) return false;
    if (qv[0] || Fv[0]) return false;
    bad = 0;
    for (int x = 1; x < (1 << N); x++)
        if (!qv[x] && !Fv[x]) bad++;
    dq = anf_degree_f2(qv, N);
    dF = anf_degree_f3(Fv, N);
    return bad == 0;
}

static void check_witness(const std::string& name, std::vector<uint8_t> qv,
                          std::vector<uint8_t> Fv, int dmax) {
    int dq = 0, dF = 0;
    uint64_t bad = 0;
    bool ok = cube_ok(qv, Fv, dq, dF, bad);
    if (ok && std::max(dq, dF) <= dmax) {
        std::cout << "VERIFIED " << name << " deg=(" << dq << "," << dF << ")\n";
        g_verified++;
    } else {
        std::cout << "FAIL " << name << " bad=" << bad << " deg=(" << dq << "," << dF << ")\n";
        g_fail++;
    }
    qv[1] = 0;
    Fv[1] = 0;
    bool ok2 = cube_ok(qv, Fv, dq, dF, bad);
    if (!ok2) {
        std::cout << "TAMPER_REJECTED " << name << "\n";
        g_tamper++;
    } else {
        std::cout << "TAMPER_SURVIVED " << name << "\n";
        g_fail++;
    }
}

static void fill_revpair(int N, int a, int b, std::vector<uint8_t>& qv,
                         std::vector<uint8_t>& Fv) {
    qv.assign(1 << N, 0);
    Fv.assign(1 << N, 0);
    for (int x = 0; x < (1 << N); x++) {
        int s = 0, pr = 0;
        for (int i = 0; i < N; i++) s += (x >> i) & 1;
        for (int i = 0; i < N; i++) {
            int j = N - 1 - i;
            if (i < j) pr += ((x >> i) & 1) & ((x >> j) & 1);
        }
        int P = a * s + b * pr;
        qv[x] = (uint8_t)((P % 2 + 2) % 2);
        Fv[x] = (uint8_t)((P % 3 + 3) % 3);
    }
}

static void fill_circulant(int N, int lin, const std::vector<int>& qc, int mod,
                           std::vector<uint8_t>& tab) {
    tab.assign(1 << N, 0);
    for (int x = 0; x < (1 << N); x++) {
        int v = 0;
        for (int i = 0; i < N; i++)
            if ((x >> i) & 1) v += lin;
        for (int i = 0; i < N; i++) {
            if (!((x >> i) & 1)) continue;
            for (int j = i + 1; j < N; j++) {
                if (!((x >> j) & 1)) continue;
                int dist = j - i;
                int k = dist < N - dist ? dist : N - dist;
                v += qc[k];
            }
        }
        tab[x] = (uint8_t)((v % mod + mod) % mod);
    }
}

static long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static bool sym_ok(int N) {
    for (int w = 1; w <= N; w++) {
        int q = (int)((binom(w, 1) + binom(w, 2) + binom(w, 3)) & 1);
        int F = (int)((2 * binom(w, 2) + binom(w, 3)) % 3);
        if (q == 0 && F == 0) return false;
    }
    return true;
}

int main() {
    {
        std::vector<uint8_t> qv, Fv;
        fill_revpair(10, 1, 5, qv, Fv);
        check_witness("revpair_d2_n10", qv, Fv, 2);
    }
    {
        const int N = 10;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int wA = popcnt64(x & 31);
            int wB = popcnt64((x >> 5) & 31);
            qv[x] = (uint8_t)((wA & 1) | (wB & 1));
            Fv[x] = (uint8_t)((wA * wA + wB * wB) % 3);
        }
        check_witness("two_block_d2_n10", qv, Fv, 2);
    }
    {
        std::vector<int> qc = {0, 0, 0, 0, 0, 1};
        std::vector<int> fc = {0, 0, 0, 0, 0, 1};
        std::vector<uint8_t> qv, Fv;
        fill_circulant(10, 1, qc, 2, qv);
        fill_circulant(10, 2, fc, 3, Fv);
        check_witness("circulant_d2_n10", qv, Fv, 2);
    }
    {
        if (sym_ok(27) && !sym_ok(28)) {
            std::cout << "VERIFIED sym_d3_n27_weight\n";
            g_verified++;
        } else {
            std::cout << "FAIL sym_d3_n27_weight\n";
            g_fail++;
        }
        bool tamper_survives = true;
        for (int w = 1; w <= 27; w++) {
            int q = (int)((binom(w, 1) + binom(w, 2) + binom(w, 3)) & 1);
            int F = (int)((binom(w, 2) + binom(w, 3)) % 3);
            if (q == 0 && F == 0) tamper_survives = false;
        }
        if (!tamper_survives) {
            std::cout << "TAMPER_REJECTED sym_d3_n27_weight\n";
            g_tamper++;
        } else {
            std::cout << "TAMPER_SURVIVED sym_d3_n27_weight\n";
            g_fail++;
        }
    }
    {
        int hits = 0;
        for (int a = 0; a < 6; a++)
            for (int b = 0; b < 6; b++) {
                std::vector<uint8_t> qv, Fv;
                fill_revpair(11, a, b, qv, Fv);
                int dq, dF;
                uint64_t bad = 0;
                if (cube_ok(qv, Fv, dq, dF, bad) && std::max(dq, dF) <= 2) hits++;
            }
        if (hits == 0) {
            std::cout << "VERIFIED revpair_coeff_n11_hits_0\n";
            g_verified++;
        } else {
            std::cout << "FAIL revpair N=11 hits=" << hits << "\n";
            g_fail++;
        }
        int hits10 = 0;
        for (int a = 0; a < 6; a++)
            for (int b = 0; b < 6; b++) {
                std::vector<uint8_t> qv, Fv;
                fill_revpair(10, a, b, qv, Fv);
                int dq, dF;
                uint64_t bad = 0;
                if (cube_ok(qv, Fv, dq, dF, bad) && std::max(dq, dF) <= 2) hits10++;
            }
        if (hits10 > 0) {
            std::cout << "TAMPER_REJECTED revpair_scan_must_hit_n10\n";
            g_tamper++;
        } else {
            std::cout << "TAMPER_SURVIVED revpair scan lost N=10 hits\n";
            g_fail++;
        }
    }
    {
        const int N = 11, H = 5;
        int hits = 0, checked = 0;
        for (int qm = 0; qm < (1 << (H + 1)); qm++) {
            int linq = qm & 1;
            std::vector<int> qc(H + 1, 0);
            for (int k = 1; k <= H; k++) qc[k] = (qm >> k) & 1;
            std::vector<uint8_t> qv;
            fill_circulant(N, linq, qc, 2, qv);
            int fcount = 1;
            for (int i = 0; i < H + 1; i++) fcount *= 3;
            for (int fm = 0; fm < fcount; fm++) {
                int t = fm;
                int linf = t % 3;
                t /= 3;
                std::vector<int> fc(H + 1, 0);
                for (int k = 1; k <= H; k++) {
                    fc[k] = t % 3;
                    t /= 3;
                }
                std::vector<uint8_t> Fv;
                fill_circulant(N, linf, fc, 3, Fv);
                checked++;
                int dq, dF;
                uint64_t bad = 0;
                if (cube_ok(qv, Fv, dq, dF, bad)) hits++;
            }
        }
        if (checked == 46656 && hits == 0) {
            std::cout << "VERIFIED circulant_d2_n11_hits_0 checked=46656\n";
            g_verified++;
        } else {
            std::cout << "FAIL circulant N=11 checked=" << checked << " hits=" << hits << "\n";
            g_fail++;
        }
        std::vector<int> qc = {0, 0, 0, 0, 0, 1};
        std::vector<uint8_t> qv, Fv;
        fill_circulant(11, 1, qc, 2, qv);
        fill_circulant(11, 2, qc, 3, Fv);
        qv[1] = 0;
        Fv[1] = 0;
        int dq, dF;
        uint64_t bad = 0;
        if (!cube_ok(qv, Fv, dq, dF, bad)) {
            std::cout << "TAMPER_REJECTED circulant_n11_forced_common_zero\n";
            g_tamper++;
        } else {
            std::cout << "TAMPER_SURVIVED circulant_n11_forced_common_zero\n";
            g_fail++;
        }
    }
    {
        // Absolute norm pullback on the polynomial basis has degree N.
        for (int k = 3; k <= 5; k++) {
            GF2k F(k);
            int N = k;
            std::vector<uint8_t> qv(1 << N);
            for (int x = 0; x < (1 << N); x++) qv[x] = (uint8_t)F.norm((uint32_t)x);
            int dq = anf_degree_f2(qv, N);
            if (dq == N) {
                std::cout << "VERIFIED abs_norm_degree k=" << k << " deg=" << dq << "\n";
                g_verified++;
            } else {
                std::cout << "FAIL abs_norm_degree k=" << k << " deg=" << dq << "\n";
                g_fail++;
            }
            qv[1] ^= 1;
            int dq2 = anf_degree_f2(qv, N);
            if (dq2 != N) {
                std::cout << "TAMPER_REJECTED abs_norm_table k=" << k << "\n";
                g_tamper++;
            } else {
                std::cout << "TAMPER_SURVIVED abs_norm_table k=" << k << "\n";
                g_fail++;
            }
        }
    }

    std::cout << "VERIFIED " << g_verified << "\n";
    std::cout << "TAMPER_REJECTED " << g_tamper << "\n";
    std::cout << "FAIL " << g_fail << "\n";
    return g_fail ? 1 : 0;
}
