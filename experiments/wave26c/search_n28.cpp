// Sampled then full-cube scan of AG pairs at the d=3 N=28 and d=4 N=24 walls.
// A sample miss is never treated as a record; only a full-cube pass is kept.
#include "gf.hpp"
#include "anf.hpp"

#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <vector>

using Clock = std::chrono::steady_clock;
static Clock::time_point DEADLINE;
static bool timed_out() { return Clock::now() > DEADLINE; }

struct Spec {
    int N, k, l, qr, fr, mode; // mode 0: F=Tr(t^fr); 1: F=quad_char; 2: F=weight; 3: F=e2
};

static void build_alpha_beta(const Spec& sp, std::vector<uint32_t>& alpha, std::vector<int>& beta,
                             GF2k& F2, GF3l& F3) {
    alpha.resize(sp.N);
    beta.resize(sp.N);
    for (int i = 0; i < sp.N; i++) {
        alpha[i] = F2.pow(F2.exp[1], (i * i + 3 * i + 1) % ((1 << sp.k) - 1));
        if (!alpha[i]) alpha[i] = 1;
        beta[i] = F3.pow(F3.exp[1], (i * i + 1) % (F3.Q - 1));
        if (!beta[i]) beta[i] = 1;
    }
}

static void eval_point(const Spec& sp, uint64_t x, const std::vector<uint32_t>& alpha,
                       const std::vector<int>& beta, GF2k& F2, GF3l& F3, uint8_t& q,
                       uint8_t& F) {
    uint32_t s = 0;
    int t = 0;
    int w = 0;
    for (int i = 0; i < sp.N; i++)
        if (x & (1ull << i)) {
            s ^= alpha[i];
            t = F3.add(t, beta[i]);
            w++;
        }
    q = (uint8_t)F2.trace(F2.pow(s, sp.qr));
    if (sp.mode == 0) F = (uint8_t)F3.trace(F3.pow(t, sp.fr));
    else if (sp.mode == 1) F = (uint8_t)F3.quadratic_char(t);
    else if (sp.mode == 2) F = (uint8_t)(w % 3);
    else {
        F = (uint8_t)(((w * (w - 1) / 2) % 3 + 3) % 3);
    }
}

static bool sample_clean(const Spec& sp, int samples, std::mt19937_64& rng) {
    GF2k F2(sp.k);
    GF3l F3(sp.l);
    std::vector<uint32_t> alpha;
    std::vector<int> beta;
    build_alpha_beta(sp, alpha, beta, F2, F3);
    uint8_t q0, f0;
    eval_point(sp, 0, alpha, beta, F2, F3, q0, f0);
    if (q0 || f0) return false;
    std::uniform_int_distribution<uint64_t> U(1, (sp.N == 64) ? ~0ull : ((1ull << sp.N) - 1));
    for (int i = 0; i < samples; i++) {
        uint64_t x = U(rng);
        uint8_t q, F;
        eval_point(sp, x, alpha, beta, F2, F3, q, F);
        if (!q && !F) return false;
    }
    return true;
}

static bool full_check(const Spec& sp, int& dq, int& dF, uint64_t& bad) {
    if (sp.N > 24) {
        // Full tables of size 2^28 fit; degree via Möbius on 2^28 is heavy but OK once.
    }
    GF2k F2(sp.k);
    GF3l F3(sp.l);
    std::vector<uint32_t> alpha;
    std::vector<int> beta;
    build_alpha_beta(sp, alpha, beta, F2, F3);
    const uint64_t LIM = 1ull << sp.N;
    std::vector<uint8_t> qv(LIM), Fv(LIM);
    bad = 0;
    for (uint64_t x = 0; x < LIM; x++) {
        eval_point(sp, x, alpha, beta, F2, F3, qv[x], Fv[x]);
        if (x && !qv[x] && !Fv[x]) bad++;
    }
    if (qv[0] || Fv[0]) return false;
    if (sp.N <= 22) {
        dq = anf_degree_f2(qv, sp.N);
        dF = anf_degree_f3(Fv, sp.N);
    } else {
        // Degree lower bound from random 16-bit restrictions; exact degree needs full ANF.
        dq = dF = 0;
        std::mt19937 rng(1);
        for (int trial = 0; trial < 8; trial++) {
            std::vector<int> coords(sp.N);
            for (int i = 0; i < sp.N; i++) coords[i] = i;
            for (int i = sp.N - 1; i > 0; i--) std::swap(coords[i], coords[rng() % (i + 1)]);
            int m = 16;
            std::vector<uint8_t> qr(1 << m), Fr(1 << m);
            for (int y = 0; y < (1 << m); y++) {
                uint64_t x = 0;
                for (int b = 0; b < m; b++)
                    if ((y >> b) & 1) x |= 1ull << coords[b];
                qr[y] = qv[x];
                Fr[y] = Fv[x];
            }
            dq = std::max(dq, anf_degree_f2(qr, m));
            dF = std::max(dF, anf_degree_f3(Fr, m));
        }
    }
    return bad == 0;
}

int main(int argc, char** argv) {
    int seconds = 170;
    if (argc > 1) seconds = std::atoi(argv[1]);
    DEADLINE = Clock::now() + std::chrono::seconds(seconds);
    std::mt19937_64 rng(2828);
    int tested = 0, sampled_ok = 0, full_ok = 0;

    std::vector<Spec> specs;
    for (int N : {20, 22, 24, 27, 28}) {
        for (int k : {5, 6, 7, 8}) {
            for (int l : {2, 3, 4}) {
                for (int qr : {3, 5, 7, 11, 13, 15}) {
                    for (int mode = 0; mode <= 3; mode++) {
                        Spec sp{N, k, l, qr, 2, mode};
                        specs.push_back(sp);
                        sp.fr = 3;
                        specs.push_back(sp);
                    }
                }
            }
        }
    }

    for (const Spec& sp : specs) {
        if (timed_out()) break;
        tested++;
        if (!sample_clean(sp, 20000, rng)) continue;
        sampled_ok++;
        std::cout << "SAMPLE_CLEAN N=" << sp.N << " k=" << sp.k << " l=" << sp.l
                  << " qr=" << sp.qr << " fr=" << sp.fr << " mode=" << sp.mode << "\n";
        if (sp.N <= 28) {
            int dq = -1, dF = -1;
            uint64_t bad = 0;
            bool ok = full_check(sp, dq, dF, bad);
            std::cout << "FULL N=" << sp.N << " ok=" << ok << " bad=" << bad << " deg>=" << dq
                      << "," << dF << "\n";
            if (ok) full_ok++;
        }
    }
    std::cout << "N28_TESTED " << tested << " SAMPLE_CLEAN " << sampled_ok << " FULL_OK " << full_ok
              << " TIMEOUT " << (timed_out() ? 1 : 0) << "\n";
    return 0;
}
