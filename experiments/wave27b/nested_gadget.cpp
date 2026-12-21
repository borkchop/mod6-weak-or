// Wave 27B nested asymmetric gadget scan.
// Families:
//   S0  literal  q = q1(x) + x0*q2(y),  F = F1(x) + y0*F2(x)
//   S1  coupled  q = q1(x) + l(x)*q2(y), F = F1(x)+F2(y)+l'(y)*F3(x)
// Inner pairs are the symmetric seeds (and their restrictions).
// Compile: g++ -O3 -std=c++17 -fopenmp nested_gadget.cpp -o nested_gadget
#include "common.hpp"
#ifdef _OPENMP
#include <omp.h>
#endif

static const double T_LIMIT = 170.0;
static double T0;

static int seed_a[5][8];
static int seed_b[5][8];
static int seed_N[5];

static void load_seeds() {
    // d=3: q=e1+e2+e3, F=2 e2 + e3, N=27
    seed_N[3] = 27;
    seed_a[3][1] = seed_a[3][2] = seed_a[3][3] = 1;
    seed_b[3][2] = 2;
    seed_b[3][3] = 1;
    // d=4: q=e1+e2+e3+e4, F=e2+e3+e4, N=36
    seed_N[4] = 36;
    seed_a[4][1] = seed_a[4][2] = seed_a[4][3] = seed_a[4][4] = 1;
    seed_b[4][2] = seed_b[4][3] = seed_b[4][4] = 1;
}

static int q_seed(int d, int w) { return eval_sym2(seed_a[d], d, w); }
static int f_seed(int d, int w) { return eval_sym3(seed_b[d], d, w); }

static bool isolating_sym(const int* b, int d, int m) {
    for (int w = 1; w <= m; ++w)
        if (eval_sym3(b, d, w) == 0) return false;
    return true;
}

static std::vector<std::vector<int>> all_isolating(int d, int m) {
    std::vector<std::vector<int>> out;
    int B = 1;
    for (int i = 0; i < d; ++i) B *= 3;
    std::vector<int> b(d + 1, 0);
    for (int bm = 1; bm < B; ++bm) {
        int t = bm;
        for (int k = 1; k <= d; ++k) {
            b[k] = t % 3;
            t /= 3;
        }
        if (isolating_sym(b.data(), d, m)) out.push_back(b);
    }
    return out;
}

struct Cand {
    int d = 0, n = 0, m = 0, N = 0;
    int l_kind = 0;     // 0: l=0, 1: parity(x), 2: x0, 3: random mask
    u64 l_mask = 0;
    int q2[8] = {};     // symmetric q2 on y, degree <= d-1, F2 coeffs
    int F2[8] = {};
    int lp_kind = 0;    // 0: 0, 1: parity(y), 2: y0
    int F3[8] = {};     // symmetric F3 on x
    int F3deg = 0;
    const char* family = "";
};

static int ell_x(const Cand& c, u64 x) {
    if (c.l_kind == 0) return 0;
    if (c.l_kind == 1) return wt(x) & 1;
    return __builtin_parityll(x & c.l_mask);
}
static int ell_y(const Cand& c, u64 y) {
    if (c.lp_kind == 0) return 0;
    if (c.lp_kind == 1) return wt(y) & 1;
    return (int)(y & 1);
}

static void eval_coupled(const Cand& c, u64 x, u64 y, int& q, int& f) {
    int wx = wt(x), wy = wt(y);
    int q1 = q_seed(c.d, wx);
    int q2 = eval_sym2(c.q2, c.d - 1, wy);
    q = q1 ^ (ell_x(c, x) & q2);
    int f1 = f_seed(c.d, wx);
    int f2 = eval_sym3(c.F2, c.d, wy);
    int f3 = eval_sym3(c.F3, c.F3deg, wx);
    f = (f1 + f2 + ell_y(c, y) * f3) % 3;
}

static u64 count_bad_coupled_full(const Cand& c, u64 abort_after) {
    int n = c.n, m = c.m;
    u64 nx = 1ULL << n, ny = 1ULL << m;
    u64 bad = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : bad) schedule(static)
#endif
    for (u64 x = 0; x < nx; ++x) {
        if (abort_after && bad >= abort_after) continue;
        for (u64 y = 0; y < ny; ++y) {
            if (x == 0 && y == 0) continue;
            int q, f;
            eval_coupled(c, x, y, q, f);
            if (q == 0 && f == 0) ++bad;
        }
    }
    return bad;
}

// 2-block weight count: valid when l and l' are symmetric (kind 0 or 1).
static u64 count_bad_coupled_weights(const Cand& c) {
    u64 bad = 0;
    for (int wx = 0; wx <= c.n; ++wx) {
        for (int wy = 0; wy <= c.m; ++wy) {
            if (wx == 0 && wy == 0) continue;
            u64 mult = 1;
            // binomials
            auto bin = [](int N, int k) -> u64 {
                if (k < 0 || k > N) return 0ULL;
                u64 r = 1;
                for (int i = 1; i <= k; ++i) r = r * (u64)(N - k + i) / (u64)i;
                return r;
            };
            mult = bin(c.n, wx) * bin(c.m, wy);
            int q1 = q_seed(c.d, wx);
            int q2 = eval_sym2(c.q2, c.d - 1, wy);
            int ell = 0;
            if (c.l_kind == 1) ell = wx & 1;
            int q = q1 ^ (ell & q2);
            int f1 = f_seed(c.d, wx);
            int f2 = eval_sym3(c.F2, c.d, wy);
            int lp = (c.lp_kind == 1) ? (wy & 1) : 0;
            int f3 = eval_sym3(c.F3, c.F3deg, wx);
            int f = (f1 + f2 + lp * f3) % 3;
            if (q == 0 && f == 0) bad += mult;
        }
    }
    return bad;
}

static u64 first_bad_coupled(const Cand& c, u64& point) {
    u64 nx = 1ULL << c.n, ny = 1ULL << c.m;
    for (u64 x = 0; x < nx; ++x) {
        for (u64 y = 0; y < ny; ++y) {
            if (x == 0 && y == 0) continue;
            int q, f;
            eval_coupled(c, x, y, q, f);
            if (q == 0 && f == 0) {
                point = x | (y << c.n);
                return 1;
            }
        }
    }
    point = 0;
    return 0;
}

// Literal simple gadget, m bits in y, F2 depends on x only (symmetric).
static u64 count_bad_simple(int d, int n, int m, int x0bit, const int* F2x,
                            int F2deg, u64 abort_after) {
    u64 nx = 1ULL << n, ny = 1ULL << m;
    u64 bad = 0;
    for (u64 x = 0; x < nx; ++x) {
        int q1 = q_seed(d, wt(x));
        int f1 = f_seed(d, wt(x));
        int x0 = (int)((x >> x0bit) & 1);
        int f2 = eval_sym3(F2x, F2deg, wt(x));
        for (u64 y = 0; y < ny; ++y) {
            if (x == 0 && y == 0) continue;
            int q2 = wt(y) & 1;  // q2 = e1(y)
            int q = q1 ^ (x0 & q2);
            int y0 = (int)(y & 1);
            int f = (f1 + y0 * f2) % 3;
            if (q == 0 && f == 0) {
                ++bad;
                if (abort_after && bad >= abort_after) return bad;
            }
        }
    }
    return bad;
}

struct Best {
    u64 bad = ~0ULL;
    Cand c;
    u64 witness = 0;
    bool have = false;
};

static void consider(Best& b, const Cand& c, u64 bad, bool symmetric_weights) {
    if (bad < b.bad) {
        b.bad = bad;
        b.c = c;
        b.have = true;
        if (!symmetric_weights && c.family && c.family[0] == 'c' &&
            c.n + c.m <= 28) {
            u64 pt = 0;
            first_bad_coupled(c, pt);
            b.witness = pt;
        } else {
            b.witness = 0;
        }
        std::printf(
            "UPDATE family=%s d=%d N=%d n=%d m=%d bad=%llu l=%d lp=%d "
            "F3deg=%d\n",
            c.family, c.d, c.N, c.n, c.m, (unsigned long long)bad, c.l_kind,
            c.lp_kind, c.F3deg);
        std::fflush(stdout);
        if (bad == 0) {
            std::printf("CAPTURE_CANDIDATE d=%d N=%d\n", c.d, c.N);
            std::fflush(stdout);
        }
    }
}

static void scan_block_symmetric(int d, int N, Best& best) {
    int nmax = seed_N[d];
    for (int m = 1; m <= 2 * d && m < N; ++m) {
        int n = N - m;
        if (n < 1 || n > nmax) continue;
        auto isol = all_isolating(d, m);
        if (isol.empty()) {
            std::printf("NO_SYM_ISOLATOR d=%d m=%d\n", d, m);
            continue;
        }
        // q2 symmetric of degree <= d-1
        int Q = 1 << (d - 1);
        for (int lkind : {0, 1}) {
            for (int lpkind : {0, 1}) {
                int f3deg = (lpkind == 0) ? 0 : (d - 1);
                int F3B = 1;
                for (int i = 0; i < f3deg; ++i) F3B *= 3;
                if (f3deg == 0) F3B = 1;
                for (int qm = 0; qm < Q; ++qm) {
                    Cand c;
                    c.d = d;
                    c.n = n;
                    c.m = m;
                    c.N = N;
                    c.l_kind = lkind;
                    c.lp_kind = lpkind;
                    c.F3deg = f3deg;
                    c.family = "coupled-2block";
                    for (int k = 1; k <= d - 1; ++k) c.q2[k] = (qm >> (k - 1)) & 1;
                    for (const auto& F2 : isol) {
                        for (int k = 1; k <= d; ++k) c.F2[k] = F2[k];
                        int f3max = (f3deg == 0) ? 1 : F3B;
                        for (int fm = 0; fm < f3max; ++fm) {
                            int t = fm;
                            for (int k = 1; k <= f3deg; ++k) {
                                c.F3[k] = t % 3;
                                t /= 3;
                            }
                            u64 bad = count_bad_coupled_weights(c);
                            consider(best, c, bad, true);
                            if (best.bad == 0) return;
                            if (now_sec() - T0 > T_LIMIT) return;
                        }
                    }
                }
            }
        }
    }
}

static void scan_nonsym_l(int d, int N, Best& best, std::mt19937_64& rng) {
    if (N != 28 || d != 3) return;  // full cube only at the d=3 frontier
    int nmax = seed_N[d];
    for (int m : {1, 2, 6}) {
        int n = N - m;
        if (n < 1 || n > nmax) continue;
        auto isol = all_isolating(d, m);
        if (isol.empty()) continue;
        std::vector<std::vector<int>> q2s;
        {
            std::vector<int> a(d, 0);
            a[1] = 1;
            q2s.push_back(a);
            std::vector<int> b(d, 0);
            b[d - 1] = 1;
            q2s.push_back(b);
        }
        std::vector<u64> masks;
        masks.push_back(1ULL << 0);
        masks.push_back(1ULL << (n - 1));
        masks.push_back((1ULL << n) - 1);
        for (int t = 0; t < 6; ++t) {
            u64 mk = 0;
            int w = 2 + (int)(rng() % 4);
            for (int j = 0; j < w; ++j) mk |= 1ULL << (rng() % n);
            masks.push_back(mk);
        }
        // keep one isolating F2 of each type, at most 2
        if ((int)isol.size() > 2) isol.resize(2);
        for (u64 mk : masks) {
            for (const auto& q2 : q2s) {
                for (const auto& F2 : isol) {
                    for (int lpkind : {0, 2}) {
                        Cand c;
                        c.d = d;
                        c.n = n;
                        c.m = m;
                        c.N = N;
                        c.l_kind = 2;
                        c.l_mask = mk;
                        c.lp_kind = lpkind;
                        c.F3deg = lpkind ? (d - 1) : 0;
                        c.family = "coupled-nonsym-l";
                        for (int k = 1; k < d; ++k) c.q2[k] = q2[k];
                        for (int k = 1; k <= d; ++k) c.F2[k] = F2[k];
                        for (int mode = 0; mode < 2; ++mode) {
                            for (int k = 0; k < 8; ++k) c.F3[k] = 0;
                            if (mode == 1 && c.F3deg >= 2) {
                                c.F3[1] = 1;
                                c.F3[2] = 1;
                            }
                            u64 abort = best.have ? best.bad : 0;
                            u64 bad = count_bad_coupled_full(c, abort);
                            consider(best, c, bad, false);
                            if (best.bad == 0) return;
                            if (now_sec() - T0 > T_LIMIT) return;
                        }
                    }
                    if (now_sec() - T0 > T_LIMIT) return;
                }
            }
        }
    }
}

static void scan_simple(int d, int N, Best& best) {
    int n = N - 1, m = 1;
    if (n > seed_N[d] || n < 1) return;
    int F2[8] = {};
    F2[1] = 1;  // F2(x) = e1(x)
    u64 bad = 0;
    if (N <= 28) {
        bad = count_bad_simple(d, n, m, 0, F2, 1, 0);
    } else {
        // exhibit the forced bad point (x=0,y=1): q=0, F=1*F2(0)=0
        bad = 1;
    }
    Cand c;
    c.d = d;
    c.n = n;
    c.m = m;
    c.N = N;
    c.family = "simple-literal";
    consider(best, c, bad, N > 28);
    std::printf("SIMPLE_LITERAL d=%d N=%d bad=%llu forced_point_x0_y1=1\n", d, N,
                (unsigned long long)bad);
}

static void print_best(const Best& b, int d, int N) {
    std::printf("MINBAD d=%d N=%d bad=%llu family=%s n=%d m=%d l=%d lp=%d\n", d, N,
                (unsigned long long)b.bad, b.have ? b.c.family : "none",
                b.have ? b.c.n : 0, b.have ? b.c.m : 0, b.have ? b.c.l_kind : 0,
                b.have ? b.c.lp_kind : 0);
    if (b.bad == 0) std::printf("BAD0 d=%d N=%d\n", d, N);
}

int main() {
    init_binom();
    load_seeds();
    T0 = now_sec();
    std::mt19937_64 rng(20261221);

    std::printf("SEED d=3 N=%d  d=4 N=%d\n", seed_N[3], seed_N[4]);
    for (int d : {3, 4}) {
        for (int m = 1; m <= 2 * d + 1; ++m) {
            auto isol = all_isolating(d, m);
            std::printf("SYM_ISOLATE d=%d m=%d count=%zu cap=%d\n", d, m,
                        isol.size(), 2 * d);
        }
    }

    // Asymptotic cap: |x|<=N_max(d), |y|<=2d, so N<=N_max(d)+2d.
    std::printf("ASYMPTOTIC_CAP d=3 N<=%d  d=4 N<=%d  (uses current seed N_max)\n",
                seed_N[3] + 6, seed_N[4] + 8);
    std::printf("RATIO_IF_CAP d=3 %.4f  d=4 %.4f\n",
                (seed_N[3] + 6) / 9.0, (seed_N[4] + 8) / 16.0);

    Best global3, global4;
    global3.bad = global4.bad = ~0ULL;

    for (int N = 28; N <= 32; ++N) {
        if (now_sec() - T0 > T_LIMIT) break;
        Best best;
        best.bad = ~0ULL;
        scan_simple(3, N, best);
        scan_block_symmetric(3, N, best);
        scan_nonsym_l(3, N, best, rng);
        print_best(best, 3, N);
        if (best.bad < global3.bad) global3 = best;
        if (best.bad == 0) {
            std::printf("ADVANCE d=3 N=%d\n", N);
        }
    }
    for (int N = 37; N <= 45; ++N) {
        if (now_sec() - T0 > T_LIMIT) break;
        Best best;
        best.bad = ~0ULL;
        scan_simple(4, N, best);
        scan_block_symmetric(4, N, best);
        print_best(best, 4, N);
        if (best.bad < global4.bad) global4 = best;
        if (best.bad == 0) std::printf("ADVANCE d=4 N=%d\n", N);
    }

    std::printf("GLOBAL_MIN d=3 bad=%llu N=%d\n", (unsigned long long)global3.bad,
                global3.have ? global3.c.N : 0);
    std::printf("GLOBAL_MIN d=4 bad=%llu N=%d\n", (unsigned long long)global4.bad,
                global4.have ? global4.c.N : 0);
    std::printf("NESTED_DONE elapsed=%.2f\n", now_sec() - T0);
    if (global3.bad == 0 || global4.bad == 0) return 0;
    std::printf("NO_CAPTURE nested\n");
    return 0;
}
