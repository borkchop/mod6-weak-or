// Wave 26C: algebraic-geometric / norm-form / trace-pullback search
// for mod-6 weak-OR pairs. Time-capped. Writes JSON witnesses and a TSV log.
#include "gf.hpp"
#include "anf.hpp"

#include <chrono>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>

using Clock = std::chrono::steady_clock;
static Clock::time_point DEADLINE;
static bool timed_out() { return Clock::now() > DEADLINE; }

struct PairEval {
    int N = 0;
    int d = 0;
    int deg_q = -1;
    int deg_F = -1;
    uint64_t bad = 0;       // nonempty common zeros
    uint64_t zeros_q = 0;
    bool ok = false;
    std::string family;
    std::string detail;
};

static std::vector<PairEval> BEST; // best N for each d=1..8 stored separately
static int BEST_N[9];
static std::ofstream LOG;
static std::ofstream WIT;

static void note_best(const PairEval& p) {
    if (!p.ok) return;
    int D = std::max(p.deg_q, p.deg_F);
    if (D < 1 || D > 8) return;
    if (p.N > BEST_N[D]) {
        BEST_N[D] = p.N;
        std::cout << "BEST d=" << D << " N=" << p.N << " family=" << p.family
                  << " deg=(" << p.deg_q << "," << p.deg_F << ") " << p.detail
                  << "\n";
        WIT << "{\"N\":" << p.N << ",\"d\":" << D << ",\"deg_q\":" << p.deg_q
            << ",\"deg_F\":" << p.deg_F << ",\"family\":\"" << p.family
            << "\",\"detail\":\"" << p.detail << "\"}\n";
        WIT.flush();
    }
}

// Full-cube check. qval/Fval indexed by mask. N<=22 preferred; N<=24 allowed.
static PairEval check_tables(int N, const std::vector<uint8_t>& qv,
                             const std::vector<uint8_t>& Fv,
                             const std::string& family, const std::string& detail,
                             int deg_cap_q = 99, int deg_cap_F = 99) {
    PairEval p;
    p.N = N;
    p.family = family;
    p.detail = detail;
    const int LIM = 1 << N;
    if ((int)qv.size() != LIM || (int)Fv.size() != LIM) return p;
    if (qv[0] != 0 || Fv[0] != 0) {
        p.detail += " nonzero_origin";
        return p;
    }
    uint64_t bad = 0, zq = 0;
    for (int x = 1; x < LIM; x++) {
        if (qv[x] == 0) {
            zq++;
            if (Fv[x] == 0) bad++;
        }
    }
    p.zeros_q = zq;
    p.bad = bad;
    if (bad != 0) {
        p.deg_q = -1;
        p.deg_F = -1;
        p.ok = false;
        LOG << family << "\t" << N << "\t-1\t-1\t" << bad << "\t" << zq << "\tNO\t" << detail
            << "\n";
        return p;
    }
    p.deg_q = anf_degree_f2(qv, N);
    p.deg_F = anf_degree_f3(Fv, N);
    p.d = std::max(p.deg_q, p.deg_F);
    p.ok = (bad == 0 && p.deg_q <= deg_cap_q && p.deg_F <= deg_cap_F && p.d >= 1);
    LOG << family << "\t" << N << "\t" << p.deg_q << "\t" << p.deg_F << "\t" << bad
        << "\t" << zq << "\t" << (p.ok ? "OK" : "NO") << "\t" << detail << "\n";
    if (p.ok) note_best(p);
    return p;
}

// ---------- calibration ----------
static void calibrate() {
    // Reverse-pair integer polynomial P = sum x_i + 5 sum x_i x_{N-1-i}.
    for (int N = 4; N <= 16; N++) {
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int s = 0, pr = 0;
            for (int i = 0; i < N; i++) s += (x >> i) & 1;
            for (int i = 0; i < N; i++) {
                int j = N - 1 - i;
                if (i < j) pr += ((x >> i) & 1) & ((x >> j) & 1);
            }
            int P = s + 5 * pr;
            qv[x] = (uint8_t)(P & 1);
            Fv[x] = (uint8_t)(P % 3);
        }
        auto r = check_tables(N, qv, Fv, "reverse_pair_int", "N=" + std::to_string(N), 2, 2);
        if (N == 10) {
            std::cout << "CALIB reverse_pair N=10 ok=" << r.ok << " bad=" << r.bad
                      << " deg=(" << r.deg_q << "," << r.deg_F << ")\n";
        }
    }

    // Two-block d=2 N=10: q = OR(parA, parB), F = wA^2 + wB^2.
    {
        int N = 10;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int wA = popcnt64(x & 31);
            int wB = popcnt64((x >> 5) & 31);
            int pA = wA & 1, pB = wB & 1;
            qv[x] = (uint8_t)(pA | pB); // OR, and over F2: pA+pB+pA pB
            int FA = (wA * wA) % 3;
            int FB = (wB * wB) % 3;
            Fv[x] = (uint8_t)((FA + FB) % 3);
        }
        auto r = check_tables(N, qv, Fv, "two_block_d2", "blocks=5+5", 2, 2);
        std::cout << "CALIB two_block N=10 ok=" << r.ok << " bad=" << r.bad
                  << " deg=(" << r.deg_q << "," << r.deg_F << ")\n";
    }

    // Symmetric d=3 N=27: q = e1+e2+e3, F = 2 e2 + e3.
    {
        int N = 16; // full 27 is later; here a slice check that N=16 works
        (void)N;
    }
    {
        int N = 12;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int w = popcnt64(x);
            auto C2 = [&](int n, int k) -> int {
                if (k < 0 || k > n) return 0;
                int r = 1;
                for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
                return r;
            };
            int e1 = C2(w, 1), e2 = C2(w, 2), e3 = C2(w, 3);
            qv[x] = (uint8_t)((e1 + e2 + e3) & 1);
            Fv[x] = (uint8_t)((2 * e2 + e3) % 3);
        }
        auto r = check_tables(N, qv, Fv, "sym_d3", "N=12_slice", 3, 3);
        std::cout << "CALIB sym_d3 N=12 ok=" << r.ok << " bad=" << r.bad << "\n";
    }
}

// Symmetric d=3 at N=27 by weight, not full ANF on 27 bits (degree known).
static void calib_sym27() {
    bool ok = true;
    auto C = [](int n, int k) -> long long {
        if (k < 0 || k > n) return 0;
        long long r = 1;
        for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
        return r;
    };
    for (int w = 1; w <= 27; w++) {
        int q = (int)((C(w, 1) + C(w, 2) + C(w, 3)) & 1);
        int F = (int)((2 * C(w, 2) + C(w, 3)) % 3);
        if (q == 0 && F == 0) ok = false;
    }
    std::cout << "CALIB sym_d3 N=27 weight_ok=" << ok << "\n";
    LOG << "sym_d3\t27\t3\t3\t" << (ok ? 0 : 1) << "\t-1\t" << (ok ? "OK" : "NO")
        << "\tweight_check\n";
    if (ok && 27 > BEST_N[3]) {
        BEST_N[3] = 27;
        WIT << "{\"N\":27,\"d\":3,\"deg_q\":3,\"deg_F\":3,\"family\":\"sym_d3\","
               "\"detail\":\"e1+e2+e3 / 2e2+e3\"}\n";
    }
}

// ---------- reverse-pair and block generalizations ----------
static void search_blocks() {
    // B blocks of size m, q = OR of parities (degree B), F = sum w_b^2.
    for (int B = 2; B <= 4; B++) {
        for (int m = 2; m <= 9; m++) {
            if (timed_out()) return;
            int N = B * m;
            if (N > 20) continue;
            std::vector<uint8_t> qv(1 << N), Fv(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                int orp = 0, fs = 0;
                bool all_even = true;
                for (int b = 0; b < B; b++) {
                    int w = 0;
                    for (int i = 0; i < m; i++) w += (x >> (b * m + i)) & 1;
                    int p = w & 1;
                    orp |= p;
                    if (p) all_even = false;
                    fs += (w * w) % 3;
                }
                qv[x] = (uint8_t)orp;
                Fv[x] = (uint8_t)(fs % 3);
                (void)all_even;
            }
            check_tables(N, qv, Fv, "block_or_parity_sq",
                         "B=" + std::to_string(B) + ",m=" + std::to_string(m), B, 2);
        }
    }

    // Unequal two blocks, d=2: q = pA pB + pA + pB, F = wA^2 + c wB^2 + lin.
    for (int a = 2; a <= 10; a++) {
        for (int b = 2; b <= 10; b++) {
            if (timed_out()) return;
            int N = a + b;
            if (N > 20) continue;
            for (int c = 1; c <= 2; c++) {
                std::vector<uint8_t> qv(1 << N), Fv(1 << N);
                uint32_t maskA = (1u << a) - 1;
                for (int x = 0; x < (1 << N); x++) {
                    int wA = popcnt64(x & maskA);
                    int wB = popcnt64(x >> a);
                    int pA = wA & 1, pB = wB & 1;
                    qv[x] = (uint8_t)(pA | pB);
                    Fv[x] = (uint8_t)(((wA * wA) + c * (wB * wB)) % 3);
                }
                check_tables(N, qv, Fv, "unequal_two_block",
                             "a=" + std::to_string(a) + ",b=" + std::to_string(b) +
                                 ",c=" + std::to_string(c),
                             2, 2);
            }
        }
    }

    // Three parities, d=3, F cubic from weights.
    for (int a = 2; a <= 7; a++)
        for (int b = 2; b <= 7; b++)
            for (int c = 2; c <= 7; c++) {
                if (timed_out()) return;
                int N = a + b + c;
                if (N > 18) continue;
                std::vector<uint8_t> qv(1 << N), Fv(1 << N);
                for (int x = 0; x < (1 << N); x++) {
                    int w1 = popcnt64(x & ((1 << a) - 1));
                    int w2 = popcnt64((x >> a) & ((1 << b) - 1));
                    int w3 = popcnt64(x >> (a + b));
                    int p1 = w1 & 1, p2 = w2 & 1, p3 = w3 & 1;
                    qv[x] = (uint8_t)(p1 | p2 | p3);
                    // F = w1^2 + w2^2 + w3^2 + w1 w2 + ...
                    int F = (w1 * w1 + w2 * w2 + w3 * w3 + w1 * w2 + w2 * w3 + w3 * w1) % 3;
                    Fv[x] = (uint8_t)F;
                }
                check_tables(N, qv, Fv, "three_block_parity",
                             std::to_string(a) + "," + std::to_string(b) + "," +
                                 std::to_string(c),
                             3, 3);
            }
}

// ---------- F2 embedding + trace powers ----------
static uint32_t embed_s(uint64_t x, const std::vector<uint32_t>& alpha) {
    uint32_t s = 0;
    for (int i = 0; i < (int)alpha.size(); i++)
        if (x & (1ull << i)) s ^= alpha[i];
    return s;
}

static void fill_trace_power_q(int N, const GF2k& Fld, const std::vector<uint32_t>& alpha,
                               uint32_t beta, int r, std::vector<uint8_t>& qv) {
    const int LIM = 1 << N;
    qv.assign(LIM, 0);
    for (int x = 0; x < LIM; x++) {
        uint32_t s = embed_s(x, alpha);
        uint32_t p = Fld.pow(s, r);
        qv[x] = (uint8_t)Fld.trace(Fld.mul(beta, p));
    }
}

static void search_trace_powers() {
    std::mt19937 rng(2603);
    for (int k = 3; k <= 7; k++) {
        GF2k Fld(k);
        uint32_t g = Fld.exp[1];
        for (int N = k; N <= std::min(18, k + 8); N++) {
            if (timed_out()) return;
            // embeddings
            std::vector<std::pair<std::string, std::vector<uint32_t>>> embs;
            {
                std::vector<uint32_t> a(N);
                for (int i = 0; i < N; i++) a[i] = Fld.pow(g, i % ((1 << k) - 1));
                embs.push_back({"powers", a});
            }
            {
                std::vector<uint32_t> a(N);
                for (int i = 0; i < N; i++) a[i] = Fld.pow(g, (i * i) % ((1 << k) - 1));
                embs.push_back({"sidon_exp", a});
            }
            {
                std::vector<uint32_t> a(N);
                for (int i = 0; i < N; i++) a[i] = (uint32_t)((i + 1) & Fld.mask);
                embs.push_back({"ints", a});
            }
            {
                std::vector<uint32_t> a(N);
                for (int i = 0; i < N; i++) a[i] = Fld.pow(g, (3 * i + 1) % ((1 << k) - 1));
                embs.push_back({"arith", a});
            }

            std::vector<int> rs;
            int order = (1 << k) - 1;
            for (int r = 1; r <= order; r++) {
                int wt = popcnt64(r);
                if (wt >= 1 && wt <= 4) rs.push_back(r);
            }

            for (auto& emb : embs) {
                if (timed_out()) return;
                // skip zero alphas
                bool z = false;
                for (auto v : emb.second)
                    if (v == 0) z = true;
                if (z) continue;
                for (int r : rs) {
                    for (uint32_t beta : {1u, g, Fld.pow(g, 3)}) {
                        std::vector<uint8_t> qv;
                        fill_trace_power_q(N, Fld, emb.second, beta, r, qv);
                        // Cheap degree gate: wt(r) is an upper bound for Tr(s^r)
                        // pullbacks of linear s, but twisted embeddings can drop.
                        int dq_ub = popcnt64(r);
                        if (dq_ub == 0 || dq_ub > 6) continue;
                        int dq = dq_ub;
                        // Partner candidates from weight and from a F3 embedding of same bits.
                        // 1) F = weight mod 3
                        {
                            std::vector<uint8_t> Fv(1 << N);
                            for (int x = 0; x < (1 << N); x++)
                                Fv[x] = (uint8_t)(popcnt64(x) % 3);
                            check_tables(N, qv, Fv, "trace_power+weight",
                                         "k=" + std::to_string(k) + ",emb=" + emb.first +
                                             ",r=" + std::to_string(r) +
                                             ",beta=" + std::to_string(beta),
                                         4, 1);
                        }
                        // 2) F = e2 mod 3
                        if (dq <= 4) {
                            std::vector<uint8_t> Fv(1 << N);
                            for (int x = 0; x < (1 << N); x++) {
                                int w = popcnt64(x);
                                Fv[x] = (uint8_t)(((w * (w - 1) / 2) % 3 + 3) % 3);
                            }
                            check_tables(N, qv, Fv, "trace_power+e2",
                                         "k=" + std::to_string(k) + ",emb=" + emb.first +
                                             ",r=" + std::to_string(r),
                                         4, 2);
                        }
                    }
                }
            }
            (void)rng;
        }
    }
}

// Gold / quadratic trace pullbacks with a matching F3 quadratic.
static void search_gold() {
    for (int k = 3; k <= 6; k++) {
        GF2k Fld(k);
        uint32_t g = Fld.exp[1];
        for (int N = 6; N <= 16; N++) {
            if (timed_out()) return;
            std::vector<uint32_t> alpha(N);
            for (int i = 0; i < N; i++) alpha[i] = Fld.pow(g, i % ((1 << k) - 1));
            for (int a = 1; a < k; a++) {
                int r = (1 << a) + 1;
                std::vector<uint8_t> qv;
                fill_trace_power_q(N, Fld, alpha, 1, r, qv);
                // add linear trace
                std::vector<uint8_t> q2 = qv;
                for (int x = 0; x < (1 << N); x++) {
                    uint32_t s = embed_s(x, alpha);
                    q2[x] ^= (uint8_t)Fld.trace(s);
                }
                for (auto* Q : {&qv, &q2}) {
                    int dq = anf_degree_f2(*Q, N);
                    if (dq == 0 || dq > 3) continue;
                    // F from quadratic form of parities of coordinates
                    std::vector<uint8_t> Fv(1 << N);
                    for (int x = 0; x < (1 << N); x++) {
                        int w = popcnt64(x);
                        int F = (w + w * w) % 3; // degree 2
                        Fv[x] = (uint8_t)F;
                    }
                    check_tables(N, *Q, Fv, "gold+w_w2",
                                 "k=" + std::to_string(k) + ",a=" + std::to_string(a), 3, 2);

                    // F = sum_{i<j} x_i x_j * c(i,j) with c from field mul trace? skip
                    // Pairwise reverse products over F3
                    std::vector<uint8_t> F2(1 << N);
                    for (int x = 0; x < (1 << N); x++) {
                        int F = 0;
                        for (int i = 0; i < N; i++) F += (x >> i) & 1;
                        for (int i = 0; i < N; i++) {
                            int j = N - 1 - i;
                            if (i < j) F += 2 * (((x >> i) & 1) & ((x >> j) & 1));
                        }
                        F2[x] = (uint8_t)(F % 3);
                    }
                    check_tables(N, *Q, F2, "gold+reverse_pair_F3",
                                 "k=" + std::to_string(k) + ",a=" + std::to_string(a), 3, 2);
                }
            }
        }
    }
}

// Dual linear sketches: s in F2^k, t in F3^l, low-degree detectors.
static int embed_t(uint64_t x, const std::vector<int>& beta, const GF3l& Fld) {
    int t = 0;
    for (int i = 0; i < (int)beta.size(); i++)
        if (x & (1ull << i)) t = Fld.add(t, beta[i]);
    return t;
}

static void search_dual_sketch() {
    for (int k = 3; k <= 6; k++) {
        GF2k F2(k);
        uint32_t g2 = F2.exp[1];
        for (int l = 2; l <= 3; l++) {
            GF3l F3(l);
            int g3 = F3.exp[1];
            for (int N = 6; N <= 16; N++) {
                if (timed_out()) return;
                std::vector<uint32_t> alpha(N);
                std::vector<int> beta(N);
                for (int i = 0; i < N; i++) {
                    alpha[i] = F2.pow(g2, i % ((1 << k) - 1));
                    beta[i] = F3.pow(g3, i % (F3.Q - 1));
                    if (beta[i] == 0) beta[i] = 1;
                }
                // q = Tr(s^{3}) or Gold; F = Tr(t^2) or quadratic char if low deg
                std::vector<int> qrs = {3, 5, 7, (1 << 1) + 1};
                std::vector<int> Frs = {2, 3, 4};
                for (int qr : qrs) {
                    std::vector<uint8_t> qv;
                    fill_trace_power_q(N, F2, alpha, 1, qr, qv);
                    int dq = popcnt64(qr);
                    if (dq == 0 || dq > 4) continue;
                    for (int fr : Frs) {
                        std::vector<uint8_t> Fv(1 << N);
                        for (int x = 0; x < (1 << N); x++) {
                            int t = embed_t(x, beta, F3);
                            int p = F3.pow(t, fr);
                            Fv[x] = (uint8_t)F3.trace(p);
                        }
                        check_tables(N, qv, Fv, "dual_trace_power",
                                     "k=" + std::to_string(k) + ",l=" + std::to_string(l) +
                                         ",qr=" + std::to_string(qr) +
                                         ",fr=" + std::to_string(fr),
                                     4, 4);
                    }
                    // quadratic character of t
                    {
                        std::vector<uint8_t> Fv(1 << N);
                        for (int x = 0; x < (1 << N); x++) {
                            int t = embed_t(x, beta, F3);
                            Fv[x] = (uint8_t)F3.quadratic_char(t);
                        }
                        check_tables(N, qv, Fv, "dual_quad_char",
                                     "k=" + std::to_string(k) + ",l=" + std::to_string(l) +
                                         ",qr=" + std::to_string(qr),
                                     4, 4);
                    }
                }
            }
        }
    }
}

// Norm-form pullbacks: relative quadratic norm on paired bits, and field norm.
static void search_norms() {
    // Pair bits as F4 elements: (x_{2i}, x_{2i+1}) -> x + y ω, norm = x^2 + xy + y^2 over F2.
    // q = sum of pair norms, degree 2. F = sum of pair weights^2 or similar.
    for (int pairs = 2; pairs <= 8; pairs++) {
        if (timed_out()) return;
        int N = 2 * pairs;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int q = 0, F = 0;
            for (int p = 0; p < pairs; p++) {
                int a = (x >> (2 * p)) & 1;
                int b = (x >> (2 * p + 1)) & 1;
                int nrm = a ^ b ^ (a & b); // a^2 + ab + b^2 over F2
                q ^= nrm;
                int w = a + b;
                F += (w * w) % 3;
            }
            qv[x] = (uint8_t)q;
            Fv[x] = (uint8_t)(F % 3);
        }
        check_tables(N, qv, Fv, "f4_pair_norm_sum", "pairs=" + std::to_string(pairs), 2, 2);

        // q = OR of pair norms? degree grows. Product of (1+norm) ...
        // q = sum_p norm_p + sum_{p<r} norm_p norm_r  (elementary, degree 4)
    }

    // Hermitian-style: interpret  bits as coordinates, q = Tr(s * s^{2^{k/2}}) for even k.
    for (int k = 4; k <= 6; k += 2) {
        GF2k Fld(k);
        uint32_t g = Fld.exp[1];
        int half = 1 << (k / 2);
        for (int N = k; N <= 16; N++) {
            if (timed_out()) return;
            std::vector<uint32_t> alpha(N);
            for (int i = 0; i < N; i++) alpha[i] = Fld.pow(g, i % ((1 << k) - 1));
            std::vector<uint8_t> qv(1 << N);
            for (int x = 0; x < (1 << N); x++) {
                uint32_t s = embed_s(x, alpha);
                uint32_t nrm = Fld.mul(s, Fld.pow(s, half)); // s^{1+2^{k/2}}
                qv[x] = (uint8_t)Fld.trace(nrm);
            }
            int dq = anf_degree_f2(qv, N);
            LOG << "herm_norm_degree\t" << N << "\t" << dq << "\t-1\t-1\t-1\tDEG\tk=" << k
                << "\n";
            if (dq >= 1 && dq <= 4) {
                std::vector<uint8_t> Fv(1 << N);
                for (int x = 0; x < (1 << N); x++) {
                    int w = popcnt64(x);
                    Fv[x] = (uint8_t)((w * w) % 3);
                }
                check_tables(N, qv, Fv, "hermitian_norm+w2",
                             "k=" + std::to_string(k), 4, 2);
            }
        }
    }

    // Absolute field norm pullback degree (expect high).
    for (int k = 3; k <= 5; k++) {
        GF2k Fld(k);
        int N = k;
        std::vector<uint32_t> alpha(N);
        for (int i = 0; i < N; i++) alpha[i] = 1u << i; // polynomial basis
        std::vector<uint8_t> qv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            uint32_t s = embed_s(x, alpha);
            qv[x] = (uint8_t)Fld.norm(s); // 0 only at 0, so q=norm is OR, degree N
        }
        int dq = anf_degree_f2(qv, N);
        std::cout << "NORM_PULLBACK k=" << k << " N=" << N << " deg=" << dq << "\n";
        LOG << "abs_norm_degree\t" << N << "\t" << dq << "\t-1\t-1\t-1\tDEG\tk=" << k << "\n";
    }
}

// Projective / affine incidence on small geometries.
static void search_incidence() {
    // PG(2,2): 7 points = nonzero vectors of F2^3. Variable i <-> point i+1.
    // Lines are triples with a+b+c=0.
    {
        int N = 7;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        // q = sum over lines of product of the three bits (degree 3)
        std::vector<std::tuple<int, int, int>> lines;
        for (int a = 1; a < 8; a++)
            for (int b = a + 1; b < 8; b++) {
                int c = a ^ b;
                if (c > b) lines.push_back({a, b, c});
            }
        for (int x = 0; x < (1 << N); x++) {
            int q = 0;
            for (auto [a, b, c] : lines) {
                int ba = (x >> (a - 1)) & 1;
                int bb = (x >> (b - 1)) & 1;
                int bc = (x >> (c - 1)) & 1;
                q ^= (ba & bb & bc);
            }
            qv[x] = (uint8_t)q;
            int w = popcnt64(x);
            Fv[x] = (uint8_t)((2 * (w * (w - 1) / 2) + (w * (w - 1) * (w - 2) / 6)) % 3);
        }
        check_tables(N, qv, Fv, "fano_line_products", "PG(2,2)", 3, 3);
    }

    // AG(3,2): 8 points. q = product structure from coordinates.
    {
        int N = 8;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            // identify point bits with F2^3
            // q = parity of bits, degree 1 — too weak; use quadratic
            int q = 0;
            for (int i = 0; i < 8; i++)
                for (int j = i + 1; j < 8; j++) {
                    // adjacent if Hamming distance 1
                    if (popcnt64(i ^ j) == 1) q ^= (((x >> i) & 1) & ((x >> j) & 1));
                }
            qv[x] = (uint8_t)q;
            int w = popcnt64(x);
            Fv[x] = (uint8_t)((w * w) % 3);
        }
        check_tables(N, qv, Fv, "ag32_cube_quad", "AG(3,2)", 2, 2);
    }

    // PG(3,2): 15 points. N=15. q = sum of plane-incidence products is high degree.
    // Use quadratic: bits i,j paired if <p_i, p_j> = 0 for a fixed polarity.
    {
        int N = 15;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        auto dot = [](int a, int b) {
            return popcnt64(a & b) & 1;
        };
        for (int x = 0; x < (1 << N); x++) {
            int q = 0;
            for (int i = 1; i <= 15; i++) {
                if ((x >> (i - 1)) & 1) q ^= 0; // linear 0
                for (int j = i + 1; j <= 15; j++) {
                    if (dot(i, j) == 0) {
                        q ^= (((x >> (i - 1)) & 1) & ((x >> (j - 1)) & 1));
                    }
                }
            }
            qv[x] = (uint8_t)q;
            // F: weight of selected points mod 3 plus pair terms from F3 dot
            int F = 0;
            for (int i = 1; i <= 15; i++)
                if ((x >> (i - 1)) & 1) F += 1;
            Fv[x] = (uint8_t)(F % 3);
        }
        check_tables(N, qv, Fv, "pg32_polarity_quad+weight", "PG(3,2)", 2, 1);
        // partner e2
        for (int x = 0; x < (1 << N); x++) {
            int w = popcnt64(x);
            Fv[x] = (uint8_t)(((w * (w - 1) / 2) % 3 + 3) % 3);
        }
        check_tables(N, qv, Fv, "pg32_polarity_quad+e2", "PG(3,2)", 2, 2);
    }
}

// Kloosterman-zero indicator degree probe (expect high).
static void probe_kloosterman() {
    for (int k = 3; k <= 5; k++) {
        GF2k Fld(k);
        int Q = 1 << k;
        std::vector<int> K(Q, 0);
        for (int a = 0; a < Q; a++) {
            int s = 0;
            for (int x = 1; x < Q; x++) {
                uint32_t inv = Fld.inv(x);
                uint32_t arg = (uint32_t)x ^ Fld.mul(a, inv); // x + a/x
                int tr = Fld.trace(arg);
                s += tr ? -1 : 1;
            }
            K[a] = s;
        }
        int N = k;
        std::vector<uint8_t> qv(1 << N);
        for (int a = 0; a < Q; a++) qv[a] = (K[a] == 0) ? 0 : 1; // 0 on Kloosterman zeros
        // force q(0)=0 by using indicator of nonzero K, then... K(0) is not the issue
        // Use q(a) = 0 if K(a)==0 else 1, then subtract q(0)
        uint8_t q0 = qv[0];
        for (int a = 0; a < Q; a++) qv[a] ^= q0;
        int dq = anf_degree_f2(qv, N);
        int zeros = 0;
        for (int a = 0; a < Q; a++)
            if (K[a] == 0) zeros++;
        std::cout << "KLOOSTERMAN k=" << k << " zeros=" << zeros << " indicator_deg=" << dq
                  << " K0=" << K[0] << "\n";
        LOG << "kloosterman\t" << N << "\t" << dq << "\t-1\t-1\t" << zeros << "\tDEG\tk=" << k
            << "\n";
    }
}

// Weil / quadratic-character encoding over F3: degree probe.
static void probe_weil_char() {
    for (int l = 2; l <= 3; l++) {
        GF3l Fld(l);
        int N = std::min(12, Fld.Q - 1);
        std::vector<int> beta(N);
        for (int i = 0; i < N; i++) beta[i] = Fld.exp[i + 1];
        std::vector<uint8_t> Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int t = embed_t(x, beta, Fld);
            Fv[x] = (uint8_t)Fld.quadratic_char(t);
        }
        int dF = anf_degree_f3(Fv, N);
        std::cout << "WEIL_CHAR l=" << l << " N=" << N << " deg=" << dF
                  << " F0=" << (int)Fv[0] << "\n";
        LOG << "weil_char_degree\t" << N << "\t-1\t" << dF << "\t-1\t-1\tDEG\tl=" << l << "\n";
    }
}

// Twisted traces Tr(beta * s^r) summed, d<=4, partner from F3 twisted trace.
static void search_twisted_sums() {
    std::mt19937 rng(77);
    for (int k = 4; k <= 6; k++) {
        GF2k Fld(k);
        uint32_t g = Fld.exp[1];
        for (int N = 8; N <= 16; N++) {
            if (timed_out()) return;
            std::vector<uint32_t> alpha(N);
            for (int i = 0; i < N; i++) alpha[i] = Fld.pow(g, (i * i + 1) % ((1 << k) - 1));
            // q = Tr(s^3) + Tr(g s^5)
            std::vector<uint8_t> qv(1 << N, 0), qtmp;
            fill_trace_power_q(N, Fld, alpha, 1, 3, qtmp);
            for (int x = 0; x < (1 << N); x++) qv[x] ^= qtmp[x];
            fill_trace_power_q(N, Fld, alpha, g, 5, qtmp);
            for (int x = 0; x < (1 << N); x++) qv[x] ^= qtmp[x];
            int dq = anf_degree_f2(qv, N);
            if (dq >= 1 && dq <= 4) {
                GF3l F3(2);
                std::vector<int> beta(N);
                for (int i = 0; i < N; i++) beta[i] = F3.exp[(i + 1) % (F3.Q - 1)];
                std::vector<uint8_t> Fv(1 << N);
                for (int x = 0; x < (1 << N); x++) {
                    int t = embed_t(x, beta, F3);
                    Fv[x] = (uint8_t)F3.trace(F3.pow(t, 2));
                }
                check_tables(N, qv, Fv, "twisted_trace_sum",
                             "k=" + std::to_string(k), 4, 4);
            }
            (void)rng;
        }
    }
}

// Quadratic-character partners against Gold / reverse-pair / block q.
static void search_quad_char_pairs() {
    for (int l = 2; l <= 4; l++) {
        GF3l F3(l);
        int g3 = F3.exp[1];
        for (int N = 6; N <= 18; N++) {
            if (timed_out()) return;
            std::vector<std::vector<int>> betas;
            {
                std::vector<int> b(N);
                for (int i = 0; i < N; i++) b[i] = F3.pow(g3, i % (F3.Q - 1));
                betas.push_back(b);
            }
            {
                std::vector<int> b(N);
                for (int i = 0; i < N; i++) b[i] = F3.pow(g3, (i * i + 1) % (F3.Q - 1));
                betas.push_back(b);
            }
            {
                std::vector<int> b(N);
                for (int i = 0; i < N; i++) {
                    int v = (i + 1) % F3.Q;
                    b[i] = v ? v : 1;
                }
                betas.push_back(b);
            }
            for (size_t bi = 0; bi < betas.size(); bi++) {
                std::vector<uint8_t> Fv(1 << N);
                for (int x = 0; x < (1 << N); x++)
                    Fv[x] = (uint8_t)F3.quadratic_char(embed_t(x, betas[bi], F3));
                // q candidates
                // reverse pair over F2
                {
                    std::vector<uint8_t> qv(1 << N);
                    for (int x = 0; x < (1 << N); x++) {
                        int s = 0, pr = 0;
                        for (int i = 0; i < N; i++) s ^= (x >> i) & 1;
                        for (int i = 0; i < N; i++) {
                            int j = N - 1 - i;
                            if (i < j) pr ^= (((x >> i) & 1) & ((x >> j) & 1));
                        }
                        qv[x] = (uint8_t)(s ^ pr);
                    }
                    check_tables(N, qv, Fv, "revpair_q+quad_char",
                                 "l=" + std::to_string(l) + ",b=" + std::to_string(bi), 2, 4);
                }
                // Gold k=4
                {
                    GF2k F2(4);
                    std::vector<uint32_t> alpha(N);
                    for (int i = 0; i < N; i++) alpha[i] = F2.pow(F2.exp[1], i % 15);
                    std::vector<uint8_t> qv;
                    fill_trace_power_q(N, F2, alpha, 1, 3, qv);
                    check_tables(N, qv, Fv, "gold_q+quad_char",
                                 "l=" + std::to_string(l) + ",b=" + std::to_string(bi), 3, 4);
                }
            }
        }
    }
}

// Chevalley-Warning residue avoiding: q is a product/OR of residue parities,
// F detects the complementary ternary residue of the same linear sketches.
static void search_cw_residue() {
    // Two F2 linear forms L1, L2 from embeddings; q = L1 OR L2 (degree 2).
    // F = Tr(t)^2 or similar.
    for (int N = 6; N <= 16; N++) {
        if (timed_out()) return;
        GF2k F2(4);
        GF3l F3(2);
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            uint32_t s = 0;
            int t = 0;
            for (int i = 0; i < N; i++)
                if ((x >> i) & 1) {
                    s ^= F2.pow(F2.exp[1], i % 15);
                    t = F3.add(t, F3.exp[(i + 1) % 8]);
                }
            int L1 = F2.trace(s);
            int L2 = F2.trace(F2.mul(F2.exp[1], s));
            qv[x] = (uint8_t)(L1 | L2);
            int tr = F3.trace(t);
            Fv[x] = (uint8_t)((tr * tr) % 3);
        }
        check_tables(N, qv, Fv, "cw_two_trace+trsq", "k=4,l=2", 2, 2);
    }

    // Three binary traces, q = e1+e2+e3 of the three bits, F from F9 trace powers.
    for (int N = 8; N <= 18; N++) {
        if (timed_out()) return;
        GF2k F2(5);
        GF3l F3(3);
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            uint32_t s = 0;
            int t = 0;
            for (int i = 0; i < N; i++)
                if ((x >> i) & 1) {
                    s ^= F2.pow(F2.exp[1], i % 31);
                    t = F3.add(t, F3.pow(F3.exp[1], i % 26));
                }
            int b0 = F2.trace(s);
            int b1 = F2.trace(F2.mul(2, s));
            int b2 = F2.trace(F2.mul(4, s));
            int e1 = b0 ^ b1 ^ b2;
            int e2 = (b0 & b1) ^ (b1 & b2) ^ (b2 & b0);
            int e3 = b0 & b1 & b2;
            qv[x] = (uint8_t)(e1 ^ e2 ^ e3);
            Fv[x] = (uint8_t)F3.trace(F3.pow(t, 2));
        }
        check_tables(N, qv, Fv, "cw_three_trace_cubic+tr_t2", "k=5,l=3", 3, 3);
    }
}

// Paley / quadratic-residue graph on Z_p, p=1 mod 4, N=p.
static void search_paley() {
    auto is_qr = [](int a, int p) {
        a %= p;
        if (a < 0) a += p;
        if (a == 0) return false;
        for (int x = 1; x < p; x++)
            if ((x * x) % p == a) return true;
        return false;
    };
    for (int p : {5, 13, 17}) {
        if (timed_out()) return;
        int N = p;
        if (N > 18) continue;
        std::vector<uint8_t> qv(1 << N), Fv(1 << N);
        for (int x = 0; x < (1 << N); x++) {
            int q = 0, F = 0;
            for (int i = 0; i < p; i++) {
                int bi = (x >> i) & 1;
                F += bi;
                for (int j = i + 1; j < p; j++) {
                    int bj = (x >> j) & 1;
                    if (bi && bj && is_qr(j - i, p)) {
                        q ^= 1;
                        F += 1;
                    }
                }
            }
            qv[x] = (uint8_t)q;
            Fv[x] = (uint8_t)(F % 3);
        }
        check_tables(N, qv, Fv, "paley_graph", "p=" + std::to_string(p), 2, 2);
    }
}

int main(int argc, char** argv) {
    int seconds = 170;
    if (argc > 1) seconds = std::atoi(argv[1]);
    DEADLINE = Clock::now() + std::chrono::seconds(seconds);
    for (int i = 0; i < 9; i++) BEST_N[i] = 0;

    LOG.open("experiments/wave26c/search_ag.tsv");
    WIT.open("experiments/wave26c/witnesses.jsonl");
    LOG << "family\tN\tdeg_q\tdeg_F\tbad\tzeros_q\tstatus\tdetail\n";

    calibrate();
    calib_sym27();
    search_blocks();
    search_trace_powers();
    search_gold();
    search_dual_sketch();
    search_norms();
    search_incidence();
    probe_kloosterman();
    probe_weil_char();
    search_twisted_sums();
    search_quad_char_pairs();
    search_cw_residue();
    search_paley();

    std::cout << "TIMEOUT " << (timed_out() ? 1 : 0) << "\n";
    std::cout << "BEST_TABLE";
    for (int d = 1; d <= 8; d++) std::cout << " d" << d << "=" << BEST_N[d];
    std::cout << "\n";
    LOG.close();
    WIT.close();
    return 0;
}
