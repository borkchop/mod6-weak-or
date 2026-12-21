// Wave 27B finite-field trace and norm-form scan.
// Compile: g++ -O3 -std=c++17 -fopenmp trace_scan.cpp -o trace_scan
#include "common.hpp"
#ifdef _OPENMP
#include <omp.h>
#endif

static const double T_LIMIT = 170.0;
static double T0;

static const u64 POLY28 = (1ULL << 28) | (1ULL << 3) | 1ULL;
static const u64 POLY37 = (1ULL << 37) | 0x3FULL;  // x^37+x^5+...+1

static int anf_degree_of_trace(const GF2& F, int expn) {
    int n = F.n;
    if (n > 16) return -1;
    u64 N = 1ULL << n;
    std::vector<uint8_t> v(N);
    for (u64 z = 0; z < N; ++z) v[z] = (uint8_t)F.trace_pow(z, expn);
    for (int i = 0; i < n; ++i) {
        u64 bit = 1ULL << i;
        for (u64 x = 0; x < N; ++x)
            if (x & bit) v[x] ^= v[x ^ bit];
    }
    int deg = 0;
    for (u64 mask = 0; mask < N; ++mask)
        if (v[mask]) deg = std::max(deg, wt(mask));
    return deg;
}

static int restricted_degree(const GF2& F, int expn, int r) {
    // ANF degree of the restriction to the first r coordinates.
    u64 N = 1ULL << r;
    std::vector<uint8_t> v(N);
    for (u64 z = 0; z < N; ++z) v[z] = (uint8_t)F.trace_pow(z, expn);
    for (int i = 0; i < r; ++i) {
        u64 bit = 1ULL << i;
        for (u64 x = 0; x < N; ++x)
            if (x & bit) v[x] ^= v[x ^ bit];
    }
    int deg = 0;
    for (u64 mask = 0; mask < N; ++mask)
        if (v[mask]) deg = std::max(deg, wt(mask));
    return deg;
}

static bool cube_zero(const GF2& F, int expn, const std::vector<int>& ch) {
    int kk = (int)ch.size();
    for (u64 m = 1; m < (1ULL << kk); ++m) {
        u64 z = 0;
        for (int b = 0; b < kk; ++b)
            if (m & (1ULL << b)) z |= 1ULL << ch[b];
        if (F.trace_pow(z, expn) != 0) return false;
    }
    return true;
}

static int greedy_zero_cube(const GF2& F, int expn, int trials, std::mt19937_64& rng) {
    int n = F.n, best = 0;
    std::vector<int> idx(n);
    for (int i = 0; i < n; ++i) idx[i] = i;
    for (int t = 0; t < trials; ++t) {
        std::shuffle(idx.begin(), idx.end(), rng);
        std::vector<int> ch;
        for (int i = 0; i < n; ++i) {
            ch.push_back(idx[i]);
            if (!cube_zero(F, expn, ch)) ch.pop_back();
        }
        best = std::max(best, (int)ch.size());
        if (now_sec() - T0 > T_LIMIT) return best;
    }
    return best;
}

static bool dfs_zero_cube(const GF2& F, int expn, int target, double tlim) {
    int n = F.n;
    std::vector<int> ch;
    std::vector<int> stack_i;
    int i = 0;
    stack_i.push_back(0);
    while (!stack_i.empty()) {
        if (now_sec() - T0 > tlim) return false;
        if ((int)ch.size() >= target) return true;
        if (stack_i.back() >= n) {
            stack_i.pop_back();
            if (!ch.empty()) ch.pop_back();
            if (!stack_i.empty()) stack_i.back()++;
            continue;
        }
        int coord = stack_i.back();
        ch.push_back(coord);
        if (cube_zero(F, expn, ch)) {
            stack_i.push_back(coord + 1);
        } else {
            ch.pop_back();
            stack_i.back()++;
        }
    }
    return false;
}

// Search a linear image: q(Az) on the first k new coordinates.
static int linear_zero_space(const GF2& F, int expn, int k, int trials,
                             std::mt19937_64& rng) {
    int n = F.n;
    int best = 0;
    for (int t = 0; t < trials; ++t) {
        // random n x n invertible via elementary ops on identity, apply to coords
        std::vector<u64> cols(n);
        for (int i = 0; i < n; ++i) cols[i] = 1ULL << i;
        for (int s = 0; s < 3 * n; ++s) {
            int i = (int)(rng() % n), j = (int)(rng() % n);
            if (i != j) cols[i] ^= cols[j];
        }
        int dim = 0;
        for (int d = 1; d <= k; ++d) {
            bool ok = true;
            for (u64 m = 1; m < (1ULL << d); ++m) {
                u64 z = 0;
                for (int b = 0; b < d; ++b)
                    if (m & (1ULL << b)) z ^= cols[b];
                if (F.trace_pow(z, expn) != 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) dim = d;
            else break;
        }
        best = std::max(best, dim);
        if (best >= k) return best;
        if (now_sec() - T0 > T_LIMIT) return best;
    }
    return best;
}

static u64 count_bad_symF(const GF2& F, int expn, const int* b, int d, u64 abort_after) {
    int n = F.n;
    u64 lim = 1ULL << n;
    u64 bad = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : bad) schedule(static)
#endif
    for (u64 z = 1; z < lim; ++z) {
        if (abort_after && bad >= abort_after) continue;
        int q = F.trace_pow(z, expn);
        int f = eval_sym3(b, d, wt(z));
        if (q == 0 && f == 0) ++bad;
    }
    return bad;
}

static u64 count_bad_circulant(const GF2& F, int expn, int d, const int* lin,
                               const int* pair_d, const int* trip, u64 abort_after) {
    // F = lin[0]*e1 + sum_{k=1}^{floor n/2} pair_d[k] * (sum_i x_i x_{i+k})
    //    + trip[0]*sum_i x_i x_{i+1} x_{i+2} + trip[1]*sum_i x_i x_{i+1} x_{i+3}
    int n = F.n;
    u64 lim = 1ULL << n;
    u64 bad = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : bad) schedule(static)
#endif
    for (u64 z = 1; z < lim; ++z) {
        if (abort_after && bad >= abort_after) continue;
        int q = F.trace_pow(z, expn);
        if (q != 0) continue;
        int f = 0;
        int w = wt(z);
        f += lin[0] * (w % 3);
        int half = n / 2;
        for (int k = 1; k <= half; ++k) {
            if (!pair_d[k]) continue;
            int s = 0;
            for (int i = 0; i < n; ++i) {
                int j = i + k;
                if (j >= n) j -= n;
                if (((z >> i) & 1) && ((z >> j) & 1)) ++s;
            }
            f += pair_d[k] * (s % 3);
        }
        if (d >= 3 && trip[0]) {
            int s = 0;
            for (int i = 0; i < n; ++i) {
                int j = (i + 1) % n, k = (i + 2) % n;
                if (((z >> i) & 1) && ((z >> j) & 1) && ((z >> k) & 1)) ++s;
            }
            f += trip[0] * (s % 3);
        }
        if (d >= 3 && trip[1]) {
            int s = 0;
            for (int i = 0; i < n; ++i) {
                int j = (i + 1) % n, k = (i + 3) % n;
                if (((z >> i) & 1) && ((z >> j) & 1) && ((z >> k) & 1)) ++s;
            }
            f += trip[1] * (s % 3);
        }
        f %= 3;
        if (f == 0) ++bad;
    }
    return bad;
}

// Quadratic / cubic norm-form style: interpret first d coordinates of a
// sliding window. Olson-type: F = sum_j (sum_i V[i][j] x_i)^2 over F3.
static u64 count_bad_norm(const GF2& F, int expn, int d, const std::vector<int>& V,
                          u64 sample_or_full, bool full, u64 abort_after) {
    int n = F.n;
    u64 lim = full ? (1ULL << n) : sample_or_full;
    u64 bad = 0;
    std::mt19937_64 rng(99);
    for (u64 t = 1; t < lim; ++t) {
        u64 z = full ? t : (rng() & ((1ULL << n) - 1));
        if (!z) continue;
        int q = F.trace_pow(z, expn);
        if (q != 0) continue;
        int f = 0;
        for (int j = 0; j < d; ++j) {
            int s = 0;
            for (int i = 0; i < n; ++i)
                if ((z >> i) & 1) s += V[i * d + j];
            s %= 3;
            f += s * s;  // s^2 in F3
        }
        f %= 3;
        // degree of s^2 is 2 after multilinearity? (sum v x)^2 = sum v^2 x_i + 2 sum ...
        // over F3, x_i^2=x_i on Boolean, so this F has degree <= 2.
        if (f == 0) {
            ++bad;
            if (abort_after && bad >= abort_after) return bad;
        }
    }
    return bad;
}

static u64 count_bad_comb_sym(const GF2& F, const u64* c, const int* e, int t,
                              const int* b, int d, u64 abort_after) {
    int n = F.n;
    u64 lim = 1ULL << n;
    u64 bad = 0;
    for (u64 z = 1; z < lim; ++z) {
        int q = 0;
        for (int i = 0; i < t; ++i)
            if (c[i]) q ^= F.trace(F.mul(c[i], F.pow(z, (u64)e[i])));
        int f = eval_sym3(b, d, wt(z));
        if (q == 0 && f == 0) {
            ++bad;
            if (abort_after && bad >= abort_after) return bad;
        }
    }
    return bad;
}

int main() {
    init_binom();
    T0 = now_sec();
    std::mt19937_64 rng(20261221);

    std::printf("IRRED28 %d IRRED37 %d\n", (int)irreducible(POLY28, 28),
                (int)irreducible(POLY37, 37));
    if (!irreducible(POLY28, 28) || !irreducible(POLY37, 37)) {
        std::printf("FIELD_MODEL_FAIL\n");
        return 1;
    }

    GF2 F8{8, 0x11B, 0xFF};
    GF2 F16{16, 0x1002D, 0xFFFF};
    std::printf("DEG Tr7 m=8 %d  Tr15 m=8 %d  Tr7 m=16 %d  Tr15 m=16 %d\n",
                anf_degree_of_trace(F8, 7), anf_degree_of_trace(F8, 15),
                anf_degree_of_trace(F16, 7), anf_degree_of_trace(F16, 15));

    GF2 F28{28, POLY28, (1ULL << 28) - 1};
    GF2 F37{37, POLY37, (1ULL << 37) - 1};
    std::printf("RESTRICT_DEG N=28 Tr7 r=16 %d  N=37 Tr15 r=16 %d\n",
                restricted_degree(F28, 7, 16), restricted_degree(F37, 15, 16));

    int g28 = greedy_zero_cube(F28, 7, 80, rng);
    std::printf("GREEDY_ZEROCUBE Tr7 N=28 dim>=%d\n", g28);
    bool cube7 = dfs_zero_cube(F28, 7, 7, std::min(T0 + 40.0, T0 + T_LIMIT));
    std::printf("DFS_ZEROCUBE Tr7 N=28 dim7=%d\n", (int)cube7);
    int lin28 = linear_zero_space(F28, 7, 8, 400, rng);
    std::printf("LINEAR_ZERO_SPACE Tr7 N=28 dim>=%d\n", lin28);

    int g37 = greedy_zero_cube(F37, 15, 30, rng);
    std::printf("GREEDY_ZEROCUBE Tr15 N=37 dim>=%d\n", g37);
    bool cube9 = dfs_zero_cube(F37, 15, 9, std::min(now_sec() + 25.0, T0 + T_LIMIT));
    std::printf("DFS_ZEROCUBE Tr15 N=37 dim9=%d\n", (int)cube9);
    int lin37 = linear_zero_space(F37, 15, 10, 80, rng);
    std::printf("LINEAR_ZERO_SPACE Tr15 N=37 dim>=%d\n", lin37);

    // Origin-degree kill: a zero cube of dimension > 2d forces o > 2d.
    if (cube7 || g28 >= 7 || lin28 >= 7)
        std::printf("KILL Tr7 N=28 d=3 by zero-cube origin-degree > 6\n");
    else
        std::printf("NO_CUBE_KILL Tr7 N=28 d=3 (need dim>=7, saw greedy %d lin %d)\n",
                    g28, lin28);
    if (cube9 || g37 >= 9 || lin37 >= 9)
        std::printf("KILL Tr15 N=37 d=4 by zero-cube origin-degree > 8\n");
    else
        std::printf("NO_CUBE_KILL Tr15 N=37 d=4 (need dim>=9, saw greedy %d lin %d)\n",
                    g37, lin37);

    // Symmetric F partners at N=28, d=3
    u64 minbad = ~0ULL;
    int bestb[8] = {};
    int B = 27;
    for (int bm = 1; bm < B; ++bm) {
        int b[8] = {};
        int t = bm;
        for (int k = 1; k <= 3; ++k) {
            b[k] = t % 3;
            t /= 3;
        }
        u64 bad = count_bad_symF(F28, 7, b, 3, minbad);
        if (bad < minbad) {
            minbad = bad;
            for (int k = 1; k <= 3; ++k) bestb[k] = b[k];
            std::printf("SYM_F UPDATE Tr7 N=28 bad=%llu b=%d%d%d\n",
                        (unsigned long long)bad, b[1], b[2], b[3]);
            std::fflush(stdout);
        }
        if (now_sec() - T0 > T_LIMIT) break;
    }
    std::printf("MINBAD_SYM_F Tr7 N=28 bad=%llu b=%d%d%d\n",
                (unsigned long long)minbad, bestb[1], bestb[2], bestb[3]);

    // Circulant F scan, random + small exhaustive on pair distances 1..3
    u64 minc = ~0ULL;
    int lin[1], pair[16], trip[2];
    for (int t = 0; t < 80 && now_sec() - T0 < T_LIMIT; ++t) {
        lin[0] = (int)(rng() % 3);
        for (int k = 0; k < 16; ++k) pair[k] = 0;
        for (int k = 1; k <= 14; ++k) pair[k] = (int)(rng() % 3);
        trip[0] = (int)(rng() % 3);
        trip[1] = (int)(rng() % 3);
        if (!lin[0] && !trip[0] && !trip[1]) {
            bool any = false;
            for (int k = 1; k <= 14; ++k) any |= pair[k] != 0;
            if (!any) continue;
        }
        u64 bad = count_bad_circulant(F28, 7, 3, lin, pair, trip, minc);
        if (bad < minc) {
            minc = bad;
            std::printf("CIRC UPDATE Tr7 N=28 bad=%llu lin=%d trip=%d,%d\n",
                        (unsigned long long)bad, lin[0], trip[0], trip[1]);
            std::fflush(stdout);
        }
        if (bad == 0) {
            std::printf("CAPTURE_CANDIDATE trace circulant d=3 N=28\n");
            break;
        }
    }
    std::printf("MINBAD_CIRC Tr7 N=28 bad=%llu\n", (unsigned long long)minc);

    // Norm-form quadratic F (degree <=2) — expected weak partner; record min bad
    u64 minn = ~0ULL;
    for (int t = 0; t < 20 && now_sec() - T0 < T_LIMIT; ++t) {
        std::vector<int> V(28 * 3);
        for (int& v : V) v = (int)(rng() % 3);
        u64 bad = count_bad_norm(F28, 7, 3, V, 0, true, minn);
        if (bad < minn) {
            minn = bad;
            std::printf("NORM UPDATE Tr7 N=28 bad=%llu\n", (unsigned long long)bad);
        }
        if (bad == 0) std::printf("CAPTURE_CANDIDATE norm d=3 N=28\n");
    }
    std::printf("MINBAD_NORM Tr7 N=28 bad=%llu\n", (unsigned long long)minn);

    // Combinations Tr(c1 z + c3 z^3 + c5 z^5 + c7 z^7), c_i in {0,1}
    int exps[4] = {1, 3, 5, 7};
    u64 mincomb = ~0ULL;
    int seedb[8] = {0, 0, 2, 1};
    for (int mask = 1; mask < 16 && now_sec() - T0 < T_LIMIT; ++mask) {
        u64 c[4];
        for (int i = 0; i < 4; ++i) c[i] = (mask >> i) & 1;
        if (!c[3] && !c[2] && !c[1]) continue;  // keep degree potentially 3
        u64 bad = count_bad_comb_sym(F28, c, exps, 4, seedb, 3, mincomb);
        if (bad < mincomb) {
            mincomb = bad;
            std::printf("COMB UPDATE mask=%d bad=%llu\n", mask,
                        (unsigned long long)bad);
        }
    }
    std::printf("MINBAD_COMB N=28 bad=%llu\n", (unsigned long long)mincomb);

    // N=37: sample then, if a candidate survives sampling, we would full-scan.
    // Symmetric F of degree 4 against Tr(z^15), sampled 2^22 points plus the
    // weight-1 axis. Full 2^37 is reserved for a bad=0 sample survivor.
    u64 min37 = ~0ULL;
    int B4 = 81;
    std::mt19937_64 rng2(7);
    for (int bm = 1; bm < B4 && now_sec() - T0 < T_LIMIT; ++bm) {
        int b[8] = {};
        int t = bm;
        for (int k = 1; k <= 4; ++k) {
            b[k] = t % 3;
            t /= 3;
        }
        u64 bad = 0;
        bool hit = false;
        for (int s = 0; s < (1 << 20); ++s) {
            u64 z = rng2() & ((1ULL << 37) - 1);
            if (!z) continue;
            int q = F37.trace_pow(z, 15);
            int f = eval_sym3(b, 4, wt(z));
            if (q == 0 && f == 0) {
                ++bad;
                hit = true;
                break;
            }
        }
        if (!hit) {
            std::printf("SAMPLE_SURVIVOR d=4 N=37 b=%d%d%d%d\n", b[1], b[2], b[3],
                        b[4]);
            min37 = 0;
        } else if (min37) {
            min37 = 1;  // at least one sampled bad point for every symmetric F
        }
    }
    std::printf("SYM_F N=37 sample_all_hit=%d\n", (int)(min37 != 0));

    // Circulant sample at N=37
    int surv37 = 0;
    for (int t = 0; t < 30 && now_sec() - T0 < T_LIMIT; ++t) {
        lin[0] = (int)(rng() % 3);
        for (int k = 0; k < 16; ++k) pair[k] = 0;
        trip[0] = (int)(rng() % 3);
        trip[1] = (int)(rng() % 3);
        bool found_bad = false;
        for (int s = 0; s < (1 << 18); ++s) {
            u64 z = rng() & ((1ULL << 37) - 1);
            if (!z) continue;
            if (F37.trace_pow(z, 15) != 0) continue;
            int f = lin[0] * (wt(z) % 3);
            int ss = 0;
            for (int i = 0; i < 37; ++i) {
                int j = (i + 1) % 37;
                if (((z >> i) & 1) && ((z >> j) & 1)) ++ss;
            }
            f = (f + trip[0] * (ss % 3)) % 3;
            if (f == 0) {
                found_bad = true;
                break;
            }
        }
        if (!found_bad) ++surv37;
    }
    std::printf("CIRC_SAMPLE N=37 survivors=%d/30\n", surv37);

    std::printf("TRACE_DONE elapsed=%.2f minbad_sym=%llu minbad_circ=%llu "
                "minbad_norm=%llu minbad_comb=%llu\n",
                now_sec() - T0, (unsigned long long)minbad,
                (unsigned long long)minc, (unsigned long long)minn,
                (unsigned long long)mincomb);
    if (minbad == 0 || minc == 0 || minn == 0 || mincomb == 0)
        std::printf("ADVANCE trace\n");
    else
        std::printf("NO_CAPTURE trace\n");
    return 0;
}
