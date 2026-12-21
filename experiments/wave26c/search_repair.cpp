// Repair near-miss AG / block pairs, and hunt d=2 N=11, d=3 N=28.
#include "anf.hpp"
#include "gf.hpp"

#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using Clock = std::chrono::steady_clock;
static Clock::time_point DEADLINE;
static bool timed_out() { return Clock::now() > DEADLINE; }

static uint64_t common_zeros(const std::vector<uint8_t>& qv, const std::vector<uint8_t>& Fv) {
    uint64_t bad = 0;
    for (size_t x = 1; x < qv.size(); x++)
        if (!qv[x] && !Fv[x]) bad++;
    return bad;
}

static void report_if_ok(const std::string& fam, int N, std::vector<uint8_t>& qv,
                         std::vector<uint8_t>& Fv, int cap) {
    if (qv[0] || Fv[0]) return;
    uint64_t bad = common_zeros(qv, Fv);
    if (bad) return;
    int dq = anf_degree_f2(qv, N);
    int dF = anf_degree_f3(Fv, N);
    int D = std::max(dq, dF);
    if (D <= cap) {
        std::cout << "REPAIR_OK family=" << fam << " N=" << N << " deg=(" << dq << "," << dF
                  << ")\n";
    }
}

// Two blocks with extra linear/quadratic F3 terms on the long block.
static void repair_two_block() {
    for (int a = 3; a <= 8; a++) {
        for (int b = 3; b <= 8; b++) {
            if (timed_out()) return;
            int N = a + b;
            if (N < 10 || N > 14) continue;
            uint32_t maskA = (1u << a) - 1;
            // Base q = OR of parities.
            std::vector<uint8_t> qv(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                int wA = popcnt64(x & maskA);
                int wB = popcnt64(x >> a);
                qv[x] = (uint8_t)((wA & 1) | (wB & 1));
            }
            // Try F = wA^2 + wB^2 + c * (sum of first t bits of B) + pair terms.
            for (int t = 0; t <= b; t++) {
                for (int c = 0; c <= 2; c++) {
                    std::vector<uint8_t> Fv(1 << N);
                    for (int x = 0; x < (1 << N); x++) {
                        int wA = popcnt64(x & maskA);
                        int wB = popcnt64(x >> a);
                        int s = 0;
                        for (int i = 0; i < t; i++) s += (x >> (a + i)) & 1;
                        Fv[x] = (uint8_t)((wA * wA + wB * wB + c * s) % 3);
                    }
                    report_if_ok("two_block_linB_t" + std::to_string(t) + "_c" + std::to_string(c),
                                 N, qv, Fv, 2);
                }
            }
            // F = wA^2 + wB^2 + wA*wB
            {
                std::vector<uint8_t> Fv(1 << N);
                for (int x = 0; x < (1 << N); x++) {
                    int wA = popcnt64(x & maskA);
                    int wB = popcnt64(x >> a);
                    Fv[x] = (uint8_t)((wA * wA + wB * wB + wA * wB) % 3);
                }
                report_if_ok("two_block_cross", N, qv, Fv, 2);
            }
            // q repaired: OR of parities XOR (all bits of B). degree 2? all-bits AND is degree b.
            // Instead q ^= product of two specific bits, one in each block: still degree 2.
            for (int i = 0; i < a; i++) {
                for (int j = 0; j < b; j++) {
                    if (timed_out()) return;
                    std::vector<uint8_t> q2 = qv;
                    for (int x = 0; x < (1 << N); x++) {
                        int bi = (x >> i) & 1;
                        int bj = (x >> (a + j)) & 1;
                        q2[x] ^= (uint8_t)(bi & bj);
                    }
                    std::vector<uint8_t> Fv(1 << N);
                    for (int x = 0; x < (1 << N); x++) {
                        int wA = popcnt64(x & maskA);
                        int wB = popcnt64(x >> a);
                        Fv[x] = (uint8_t)((wA * wA + wB * wB) % 3);
                    }
                    report_if_ok("two_block_qxor_cross", N, q2, Fv, 2);
                }
            }
        }
    }
}

// Extend reverse-pair N=10 by one bit; local-search the new coefficients.
static void extend_revpair() {
    std::mt19937 rng(11);
    const int N0 = 10, N = 11;
    // Build base tables on 10 bits, then search extensions.
    auto baseP = [&](int x) {
        int s = 0, pr = 0;
        for (int i = 0; i < N0; i++) s += (x >> i) & 1;
        for (int i = 0; i < N0; i++) {
            int j = N0 - 1 - i;
            if (i < j) pr += ((x >> i) & 1) & ((x >> j) & 1);
        }
        return s + 5 * pr;
    };

    // Coefficients for new bit: q linear, q pairs with 10 bits; F linear, F pairs.
    // Local search.
    int best_bad = 1 << 20;
    for (int restart = 0; restart < 80 && !timed_out(); restart++) {
        int qL = rng() & 1;
        int qP[10];
        int fL = rng() % 3;
        int fP[10];
        for (int i = 0; i < 10; i++) {
            qP[i] = rng() & 1;
            fP[i] = rng() % 3;
        }
        auto build = [&](std::vector<uint8_t>& qv, std::vector<uint8_t>& Fv) {
            qv.assign(1 << N, 0);
            Fv.assign(1 << N, 0);
            for (int x = 0; x < (1 << N); x++) {
                int xl = (x >> 10) & 1;
                int P = baseP(x & 1023);
                int q = P & 1;
                int F = P % 3;
                if (xl) {
                    q ^= qL;
                    F += fL;
                    for (int i = 0; i < 10; i++)
                        if ((x >> i) & 1) {
                            q ^= qP[i];
                            F += fP[i];
                        }
                }
                qv[x] = (uint8_t)(q & 1);
                Fv[x] = (uint8_t)((F % 3 + 3) % 3);
            }
        };
        std::vector<uint8_t> qv, Fv;
        build(qv, Fv);
        int bad = (int)common_zeros(qv, Fv);
        int stall = 0;
        while (bad > 0 && stall < 200 && !timed_out()) {
            int which = rng() % 22;
            int old;
            if (which == 0) {
                old = qL;
                qL ^= 1;
            } else if (which <= 10) {
                old = qP[which - 1];
                qP[which - 1] ^= 1;
            } else if (which == 11) {
                old = fL;
                fL = (fL + 1 + (rng() & 1)) % 3;
            } else {
                old = fP[which - 12];
                fP[which - 12] = (fP[which - 12] + 1 + (rng() & 1)) % 3;
            }
            build(qv, Fv);
            int nb = (int)common_zeros(qv, Fv);
            if (nb <= bad) {
                stall = (nb < bad) ? 0 : stall + 1;
                bad = nb;
            } else {
                if (which == 0) qL = old;
                else if (which <= 10) qP[which - 1] = old;
                else if (which == 11) fL = old;
                else fP[which - 12] = old;
                stall++;
            }
        }
        if (bad < best_bad) {
            best_bad = bad;
            std::cout << "EXT_REVPAIR best_bad=" << best_bad << " restart=" << restart << "\n";
        }
        if (bad == 0) {
            build(qv, Fv);
            report_if_ok("ext_revpair_n11", N, qv, Fv, 2);
            return;
        }
    }
    std::cout << "EXT_REVPAIR final_best_bad=" << best_bad << "\n";
}

// d=3: symmetric seed on 27, try adding one bit with cubic couplings by local search
// on a reduced ansatz: new bit z, q ^= z * L(x) for linear L, F similarly.
static void extend_sym_d3() {
    // Full N=28 cube is 268M; evaluating a sparse cubic is OK, local search many
    // restarts may be tight. Cap restarts.
    std::mt19937 rng(28);
    const int N = 28;
    const int LIM = 1 << N; // 268435456
    auto binom = [](int n, int k) -> long long {
        if (k < 0 || k > n) return 0;
        long long r = 1;
        for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
        return r;
    };
    auto base_q = [&](int w) {
        return (int)((binom(w, 1) + binom(w, 2) + binom(w, 3)) & 1);
    };
    auto base_F = [&](int w) {
        return (int)((2 * binom(w, 2) + binom(w, 3)) % 3);
    };

    // Ansatz: q(x,z) = q0(x) XOR z * (a0 + sum_{i in A} x_i)
    // F(x,z) = F0(x) + z * (b0 + sum b_i x_i)  with b_i in {0,1,2} but restrict b_i in {0,1}
    // Search masks A and coefficients. 2^27 masks impossible; sample structured masks
    // and random masks.
    int best_bad = LIM;
    auto count_bad = [&](int a0, uint32_t mask, int b0, uint32_t fmask, int fscale) {
        int bad = 0;
        // Enumerate x in 27 bits, z in {0,1}. Weight-only base depends on popcount.
        for (int x = 0; x < (1 << 27); x++) {
            int w = popcnt64(x);
            int q0 = base_q(w);
            int F0 = base_F(w);
            // z=0
            if (x != 0) {
                if (q0 == 0 && F0 == 0) bad++;
            }
            // z=1
            int L = a0 ^ (popcnt64(x & mask) & 1);
            int q = q0 ^ L;
            int lin = b0 + fscale * popcnt64(x & fmask);
            int F = (F0 + lin) % 3;
            if (q == 0 && F == 0) bad++;
            if (bad > best_bad) return bad; // early
        }
        return bad;
    };

    // First confirm N=27 base on the 27-cube with z forced 0: already known.
    // Try a0,b0 and masks that are intervals / residues.
    std::vector<uint32_t> masks;
    masks.push_back(0);
    masks.push_back(0x7ffffff);
    masks.push_back(0x0001fff);
    masks.push_back(0x7fff000);
    masks.push_back(0x5555555);
    masks.push_back(0x2aaaaaa);
    for (int t = 0; t < 40; t++) masks.push_back(rng() & 0x7ffffff);

    int trials = 0;
    for (uint32_t mask : masks) {
        for (uint32_t fmask : masks) {
            for (int a0 = 0; a0 <= 1; a0++)
                for (int b0 = 0; b0 <= 2; b0++)
                    for (int sc = 1; sc <= 2; sc++) {
                        if (timed_out()) {
                            std::cout << "EXT_D3 timeout best_bad=" << best_bad
                                      << " trials=" << trials << "\n";
                            return;
                        }
                        int bad = count_bad(a0, mask, b0, fmask, sc);
                        trials++;
                        if (bad < best_bad) {
                            best_bad = bad;
                            std::cout << "EXT_D3 best_bad=" << best_bad << " a0=" << a0
                                      << " b0=" << b0 << " sc=" << sc << " mask=" << mask
                                      << " fmask=" << fmask << "\n";
                        }
                        if (bad == 0) {
                            std::cout << "EXT_D3 FOUND N=28\n";
                            return;
                        }
                    }
            if (trials > 200) break;
        }
        if (trials > 200) break;
    }
    std::cout << "EXT_D3 final_best_bad=" << best_bad << " trials=" << trials << "\n";
}

// Quadratic character + repaired reverse pair at N=11..13.
static void repair_qc() {
    for (int N = 10; N <= 14; N++) {
        if (timed_out()) return;
        for (int l = 2; l <= 4; l++) {
            GF3l F3(l);
            std::vector<int> beta(N);
            for (int i = 0; i < N; i++) {
                beta[i] = F3.pow(F3.exp[1], (i * i + 1) % (F3.Q - 1));
                if (!beta[i]) beta[i] = 1;
            }
            std::vector<uint8_t> qv(1 << N), Fv(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                int s = 0, pr = 0, t = 0;
                for (int i = 0; i < N; i++) s ^= (x >> i) & 1;
                for (int i = 0; i < N; i++) {
                    int j = N - 1 - i;
                    if (i < j) pr ^= (((x >> i) & 1) & ((x >> j) & 1));
                    if ((x >> i) & 1) t = F3.add(t, beta[i]);
                }
                qv[x] = (uint8_t)(s ^ pr);
                Fv[x] = (uint8_t)F3.quadratic_char(t);
            }
            uint64_t bad = common_zeros(qv, Fv);
            std::cout << "QC_REV N=" << N << " l=" << l << " bad=" << bad
                      << " dF=" << anf_degree_f3(Fv, N) << "\n";
            report_if_ok("qc_rev", N, qv, Fv, 4);
        }
    }
}

int main(int argc, char** argv) {
    int seconds = 170;
    if (argc > 1) seconds = std::atoi(argv[1]);
    DEADLINE = Clock::now() + std::chrono::seconds(seconds);
    repair_two_block();
    extend_revpair();
    repair_qc();
    extend_sym_d3();
    std::cout << "REPAIR_TIMEOUT " << (timed_out() ? 1 : 0) << "\n";
    return 0;
}
