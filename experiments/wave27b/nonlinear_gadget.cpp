// Higher-degree nonlinear coupled gadgets, outside Family 1 (deg l = 1).
// q(x,y) = q1(x) + l(x) * q2(y) with deg(l) >= 2
// F(x,y) = F1(x) + F2(y) + lp(y) * F3(x)
// Also a 3-block coupling q = qA + qB + qC + x0*y0*z0 style terms.
#include "common.hpp"
#ifdef _OPENMP
#include <omp.h>
#endif

static const double TLIM = 160.0;
static double T0;

static int SA3[8] = {0, 1, 1, 1};
static int SB3[8] = {0, 0, 2, 1};
static int SA4[8] = {0, 1, 1, 1, 1};
static int SB4[8] = {0, 0, 1, 1, 1};

static int qseed(int d, int w) {
    return eval_sym2(d == 3 ? SA3 : SA4, d, w);
}
static int fseed(int d, int w) {
    return eval_sym3(d == 3 ? SB3 : SB4, d, w);
}

static u64 binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    u64 r = 1;
    for (int i = 1; i <= k; ++i) r = r * (u64)(n - k + i) / (u64)i;
    return r;
}

// Symmetric nonlinear: l(x) = e2(x) or e1+e2, q2 = e1(y)
static u64 bad_sym_nl(int d, int n, int m, int lmode, int q2mode, const int* F2,
                      int lpdeg_on, const int* F3, int F3deg) {
    u64 bad = 0;
    for (int wx = 0; wx <= n; ++wx) {
        int e1 = wx & 1;
        int e2 = C2[wx][2];
        int ell = 0;
        if (lmode == 2) ell = e2;            // deg 2
        else if (lmode == 3) ell = e1 ^ e2;  // deg 2
        else if (lmode == 4) ell = C2[wx][3];
        int q1 = qseed(d, wx);
        int f1 = fseed(d, wx);
        int f3 = eval_sym3(F3, F3deg, wx);
        for (int wy = 0; wy <= m; ++wy) {
            if (!wx && !wy) continue;
            int q2 = 0;
            if (q2mode == 1) q2 = wy & 1;
            else if (q2mode == 2) q2 = (wy & 1) ^ C2[wy][2];
            int q = q1 ^ (ell & q2);
            int f2 = eval_sym3(F2, d, wy);
            int lp = 0;
            if (lpdeg_on == 1) lp = wy & 1;
            else if (lpdeg_on == 2) lp = C2[wy][2];
            int f = (f1 + f2 + lp * f3) % 3;
            if (q == 0 && f == 0) bad += binom(n, wx) * binom(m, wy);
        }
    }
    return bad;
}

static bool isol(const int* b, int d, int m) {
    for (int w = 1; w <= m; ++w)
        if (!eval_sym3(b, d, w)) return false;
    return true;
}

// Non-symmetric quadratic l = x0*x1, full cube, N<=28
static u64 bad_quad_l(int d, int n, int m, u64 abort_after) {
    u64 nx = 1ULL << n, ny = 1ULL << m, bad = 0;
#ifdef _OPENMP
#pragma omp parallel for reduction(+ : bad) schedule(static)
#endif
    for (u64 x = 0; x < nx; ++x) {
        if (abort_after && bad >= abort_after) continue;
        int wx = wt(x);
        int q1 = qseed(d, wx);
        int f1 = fseed(d, wx);
        int ell = (int)((x & 1) & ((x >> 1) & 1));  // x0 x1
        for (u64 y = 0; y < ny; ++y) {
            if (!x && !y) continue;
            int q2 = wt(y) & 1;
            int q = q1 ^ (ell & q2);
            int f2 = (wt(y) % 3) ? 1 : 0;  // placeholder replaced below
            (void)f2;
            // F2 = e1(y) over F3, isolating for m=1 only if m small; use seed-like
            int F2v = 0;
            int wy = wt(y);
            // isolating attempt: for d=3 use (1,2,1) if m<=6
            int b3[8] = {0, 1, 2, 1};
            int b4[8] = {0, 1, 0, 1, 2};
            F2v = eval_sym3(d == 3 ? b3 : b4, d, wy);
            int lp = wy & 1;
            int f3 = (wx % 3);  // e1
            int f = (f1 + F2v + lp * f3) % 3;
            if (q == 0 && f == 0) ++bad;
        }
    }
    return bad;
}

// 3-block: N = a+b+c, q = qA+qB+qC + (parity A)*(parity B)*(parity C) wait degree 3
static u64 bad_3block(int d, int a, int b, int c) {
    u64 bad = 0;
    for (int wa = 0; wa <= a; ++wa)
        for (int wb = 0; wb <= b; ++wb)
            for (int wc = 0; wc <= c; ++wc) {
                if (!wa && !wb && !wc) continue;
                int q = qseed(d, wa) ^ qseed(d, wb) ^ qseed(d, wc);
                // nonlinear coupling of degree 3: e1(A)e1(B)e1(C)
                q ^= (wa & 1) & (wb & 1) & (wc & 1);
                int f = (fseed(d, wa) + fseed(d, wb) + fseed(d, wc)) % 3;
                // add coupling term of degree <=d: for d=3, e1(A)e1(B)
                f = (f + ((wa & 1) & (wb & 1))) % 3;
                if (q == 0 && f == 0) bad += binom(a, wa) * binom(b, wb) * binom(c, wc);
            }
    return bad;
}

int main() {
    init_binom();
    T0 = now_sec();
    std::printf("NONLINEAR start\n");

    u64 min3 = ~0ULL, min4 = ~0ULL;
    // d=3 N=28..32, splits with m<=6
    for (int N = 28; N <= 32; ++N) {
        u64 best = ~0ULL;
        for (int m = 1; m <= 6 && m < N; ++m) {
            int n = N - m;
            if (n < 4 || n > 27) continue;
            int B = 27;
            for (int bm = 1; bm < B; ++bm) {
                int F2[8] = {};
                int t = bm;
                for (int k = 1; k <= 3; ++k) {
                    F2[k] = t % 3;
                    t /= 3;
                }
                if (!isol(F2, 3, m)) continue;
                for (int lmode : {2, 3, 4}) {
                    if (lmode == 4 && 3 > 3) continue;
                    for (int q2mode : {1, 2}) {
                        for (int lp : {0, 1, 2}) {
                            int F3deg = 0;
                            if (lp == 1) F3deg = 2;
                            if (lp == 2) F3deg = 1;  // deg(lp)=2 => F3 deg<=1
                            int F3B = 1;
                            for (int i = 0; i < F3deg; ++i) F3B *= 3;
                            if (!F3deg) F3B = 1;
                            for (int fm = 0; fm < F3B; ++fm) {
                                int F3[8] = {};
                                int u = fm;
                                for (int k = 1; k <= F3deg; ++k) {
                                    F3[k] = u % 3;
                                    u /= 3;
                                }
                                u64 bad = bad_sym_nl(3, n, m, lmode, q2mode, F2, lp, F3,
                                                     F3deg);
                                if (bad < best) {
                                    best = bad;
                                    std::printf(
                                        "NL3 UPDATE N=%d n=%d m=%d bad=%llu lmode=%d "
                                        "q2=%d lp=%d\n",
                                        N, n, m, (unsigned long long)bad, lmode, q2mode,
                                        lp);
                                    std::fflush(stdout);
                                }
                                if (bad == 0) {
                                    std::printf("CAPTURE nonlinear d=3 N=%d\n", N);
                                    return 0;
                                }
                            }
                        }
                    }
                }
            }
            if (now_sec() - T0 > TLIM) break;
        }
        std::printf("MINBAD_NL d=3 N=%d bad=%llu\n", N, (unsigned long long)best);
        if (best < min3) min3 = best;
        if (now_sec() - T0 > TLIM) break;
    }

    // non-symmetric quadratic l at d=3 N=28, m=1 and m=2
    if (now_sec() - T0 < TLIM) {
        for (int m : {1, 2, 6}) {
            int n = 28 - m;
            u64 bad = bad_quad_l(3, n, m, min3);
            std::printf("NL_QUADL d=3 N=28 m=%d bad=%llu\n", m, (unsigned long long)bad);
            if (bad < min3) min3 = bad;
            if (bad == 0) {
                std::printf("CAPTURE nonlinear quad-l d=3 N=28\n");
                return 0;
            }
        }
    }

    // 3-block nonlinear at N=28
    if (now_sec() - T0 < TLIM) {
        u64 best = ~0ULL;
        for (int a = 1; a <= 26; ++a)
            for (int b = 1; b <= 27 - a; ++b) {
                int c = 28 - a - b;
                if (c < 1) continue;
                if (a > b || b > c) continue;  // ordered
                u64 bad = bad_3block(3, a, b, c);
                if (bad < best) {
                    best = bad;
                    std::printf("NL3BLOCK UPDATE a=%d b=%d c=%d bad=%llu\n", a, b, c,
                                (unsigned long long)bad);
                }
                if (bad == 0) {
                    std::printf("CAPTURE 3block d=3 N=28\n");
                    return 0;
                }
            }
        std::printf("MINBAD_3BLOCK d=3 N=28 bad=%llu\n", (unsigned long long)best);
        if (best < min3) min3 = best;
    }

    // d=4 N=37..45 symmetric nonlinear, n<=36, m<=7 (m=8 no symmetric isolator)
    for (int N = 37; N <= 45; ++N) {
        if (now_sec() - T0 > TLIM) break;
        u64 best = ~0ULL;
        for (int m = 1; m <= 7 && m < N; ++m) {
            int n = N - m;
            if (n < 4 || n > 36) continue;
            int B = 81;
            for (int bm = 1; bm < B; ++bm) {
                int F2[8] = {};
                int t = bm;
                for (int k = 1; k <= 4; ++k) {
                    F2[k] = t % 3;
                    t /= 3;
                }
                if (!isol(F2, 4, m)) continue;
                for (int lmode : {2, 3, 4}) {
                    for (int q2mode : {1, 2}) {
                        for (int lp : {0, 1, 2}) {
                            int F3deg = lp == 0 ? 0 : (lp == 1 ? 3 : 2);
                            int F3B = 1;
                            for (int i = 0; i < F3deg; ++i) F3B *= 3;
                            if (!F3deg) F3B = 1;
                            // subsample F3 if huge
                            int step = (F3B > 27) ? 3 : 1;
                            for (int fm = 0; fm < F3B; fm += step) {
                                int F3[8] = {};
                                int u = fm;
                                for (int k = 1; k <= F3deg; ++k) {
                                    F3[k] = u % 3;
                                    u /= 3;
                                }
                                u64 bad =
                                    bad_sym_nl(4, n, m, lmode, q2mode, F2, lp, F3, F3deg);
                                if (bad < best) {
                                    best = bad;
                                    std::printf(
                                        "NL4 UPDATE N=%d n=%d m=%d bad=%llu lmode=%d\n",
                                        N, n, m, (unsigned long long)bad, lmode);
                                    std::fflush(stdout);
                                }
                                if (bad == 0) {
                                    std::printf("CAPTURE nonlinear d=4 N=%d\n", N);
                                    return 0;
                                }
                            }
                        }
                    }
                }
            }
        }
        std::printf("MINBAD_NL d=4 N=%d bad=%llu\n", N, (unsigned long long)best);
        if (best < min4) min4 = best;
    }

    std::printf("GLOBAL_NL d=3 bad=%llu d=4 bad=%llu elapsed=%.2f\n",
                (unsigned long long)min3, (unsigned long long)min4, now_sec() - T0);
    if (min3 == 0 || min4 == 0) std::printf("ADVANCE nonlinear\n");
    else std::printf("NO_CAPTURE nonlinear\n");
    return 0;
}
