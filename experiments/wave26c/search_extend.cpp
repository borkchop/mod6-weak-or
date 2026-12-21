// Stronger extension search: d=2 N=11 reverse-pair / circulant seeds, and
// d=3 N=28 one-bit extensions of the symmetric seed with quadratic couplings.
#include "anf.hpp"
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using Clock = std::chrono::steady_clock;
static Clock::time_point DEADLINE;
static bool timed_out() { return Clock::now() > DEADLINE; }

static uint64_t bad_count(const std::vector<uint8_t>& q, const std::vector<uint8_t>& F) {
    uint64_t bad = 0;
    for (size_t x = 1; x < q.size(); x++)
        if (!q[x] && !F[x]) bad++;
    return bad;
}

// Exhaustive one-bit extension of the N=10 reverse-pair integer seed is too big
// for both sides; exhaust q-side bits and F linear, sample F pairs.
static void extend_n11() {
    const int N = 11;
    auto base = [&](int x, int& q, int& F) {
        int s = 0, pr = 0;
        for (int i = 0; i < 10; i++) s += (x >> i) & 1;
        for (int i = 0; i < 10; i++) {
            int j = 9 - i;
            if (i < j) pr += ((x >> i) & 1) & ((x >> j) & 1);
        }
        int P = s + 5 * pr;
        q = P & 1;
        F = P % 3;
    };
    std::mt19937 rng(111);
    int best = 1 << 20;
    // q new coeffs: lin + 10 pairs = 11 bits, 2048
    // F new: lin in 0..2, 10 pair coeffs in 0..2 = 3^11 = 177147, product too big.
    // Exhaust q bits and F lin, and for pairs use random + hillclimb, plus all-equal pair coeffs.
    for (int qmask = 0; qmask < 2048 && !timed_out(); qmask++) {
        for (int pattern = 0; pattern < 12; pattern++) {
            int fL = pattern % 3;
            int fPeq = pattern / 3; // 0..3 -> use 0,1,2 and mixed
            std::vector<uint8_t> qv(1 << N), Fv(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                int q, F;
                base(x & 1023, q, F);
                if ((x >> 10) & 1) {
                    q ^= (qmask & 1);
                    F += fL;
                    for (int i = 0; i < 10; i++)
                        if ((x >> i) & 1) {
                            q ^= (qmask >> (i + 1)) & 1;
                            int c = (fPeq <= 2) ? fPeq : ((i * 2 + pattern) % 3);
                            F += c;
                        }
                }
                qv[x] = (uint8_t)(q & 1);
                Fv[x] = (uint8_t)((F % 3 + 3) % 3);
            }
            int bad = (int)bad_count(qv, Fv);
            if (bad < best) {
                best = bad;
                std::cout << "N11 best_bad=" << best << " qmask=" << qmask << " pattern=" << pattern
                          << "\n";
            }
            if (bad == 0) {
                int dq = anf_degree_f2(qv, N), dF = anf_degree_f3(Fv, N);
                std::cout << "N11_FOUND deg=(" << dq << "," << dF << ")\n";
                return;
            }
        }
        (void)rng;
    }
    std::cout << "N11 final_best_bad=" << best << "\n";
}

// N=28: q = q0(x) XOR z*(a0 + sum_{i in A} x_i + sum_{(i,j) in E} x_i x_j)
// Keep E a matching or a star to stay degree 3.
static void extend_n28() {
    const int N = 28;
    auto binom = [](int n, int k) -> long long {
        if (k < 0 || k > n) return 0;
        long long r = 1;
        for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
        return r;
    };
    auto q0 = [&](int w) { return (int)((binom(w, 1) + binom(w, 2) + binom(w, 3)) & 1); };
    auto F0 = [&](int w) { return (int)((2 * binom(w, 2) + binom(w, 3)) % 3); };

    std::mt19937 rng(2828);
    int best = 1 << 30;
    // Precompute base on 27 bits
    const int M = 1 << 27;
    std::vector<uint8_t> bq(M), bF(M);
    for (int x = 0; x < M; x++) {
        int w = popcnt64(x);
        bq[x] = (uint8_t)q0(w);
        bF[x] = (uint8_t)F0(w);
    }

    auto trial = [&](int a0, uint32_t linmask, int star, int b0, int blin, uint32_t fmask) {
        int bad = 0;
        for (int x = 0; x < M; x++) {
            // z=0
            if (x && bq[x] == 0 && bF[x] == 0) bad++;
            // z=1
            int L = a0 ^ (popcnt64(x & linmask) & 1);
            if (star >= 0 && ((x >> star) & 1)) {
                // star times parity of linmask, keeps degree 3? z * x_star * (sum) is degree 3
                L ^= (popcnt64(x & linmask) & 1);
            }
            int q = bq[x] ^ L;
            int F = (bF[x] + b0 + blin * popcnt64(x & fmask)) % 3;
            if (q == 0 && F == 0) bad++;
            if (best < (1 << 29) && bad > best) return bad;
        }
        return bad;
    };

    std::vector<uint32_t> masks = {0, 1, 0x7ffffff, 0x1ffffff, 0x5555555, 0x0ffffff, 0x7f7f7f7};
    for (int t = 0; t < 30; t++) masks.push_back(rng() & 0x7ffffff);

    int trials = 0;
    for (uint32_t lm : masks) {
        for (uint32_t fm : masks) {
            for (int a0 = 0; a0 <= 1; a0++)
                for (int star = -1; star < 3; star++)
                    for (int b0 = 0; b0 <= 2; b0++)
                        for (int bl = 0; bl <= 2; bl++) {
                            if (timed_out()) {
                                std::cout << "N28 timeout best_bad=" << best << " trials=" << trials
                                          << "\n";
                                return;
                            }
                            int bad = trial(a0, lm, star, b0, bl, fm);
                            trials++;
                            if (bad < best) {
                                best = bad;
                                std::cout << "N28 best_bad=" << best << " trials=" << trials
                                          << " a0=" << a0 << " star=" << star << " b0=" << b0
                                          << " bl=" << bl << "\n";
                            }
                            if (bad == 0) {
                                std::cout << "N28_FOUND\n";
                                return;
                            }
                        }
        }
    }
    std::cout << "N28 final_best_bad=" << best << " trials=" << trials << "\n";
}

int main(int argc, char** argv) {
    int seconds = 170;
    if (argc > 1) seconds = std::atoi(argv[1]);
    DEADLINE = Clock::now() + std::chrono::seconds(seconds);
    extend_n11();
    extend_n28();
    std::cout << "EXT_TIMEOUT " << (timed_out() ? 1 : 0) << "\n";
    return 0;
}
