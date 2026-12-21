/* Wave 28P: direct Z/6Z, Hensel-lift, two-block, and product searches
 * for mod-6 weak-OR polynomials.
 *
 * A witness is a multilinear P over Z/6Z (equivalently a pair (q,F)
 * over F2 x F3) of degree <= d with P(0)=0 and P(x) != 0 (mod 6) for
 * every nonzero Boolean x.  bad counts nonzero Boolean zeros of P.
 *
 * Build:
 *   g++ -O3 -march=native -std=c++17 -o search search.cpp
 */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static int C2[64][8];
static int C3[64][8];
static int C6[64][8];

static void init_binom() {
    for (int n = 0; n < 64; n++) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        C6[n][0] = 1;
        for (int k = 1; k < 8; k++) {
            if (k > n) {
                C2[n][k] = C3[n][k] = C6[n][k] = 0;
            } else {
                long long v = 1;
                for (int i = 1; i <= k; i++) v = v * (n - k + i) / i;
                C2[n][k] = (int)(v % 2);
                C3[n][k] = (int)(v % 3);
                C6[n][k] = (int)(v % 6);
            }
        }
    }
}

/* ---------- symmetric scan: P(w) = sum_{k=1}^d c_k C(w,k) ---------- */

static int eval_sym6(const int *c, int d, int w) {
    int s = 0;
    for (int k = 1; k <= d; k++) s += c[k] * C6[w][k];
    return s % 6;
}

static int bad_sym6(const int *c, int d, int N) {
    int bad = 0;
    for (int w = 1; w <= N; w++)
        if (eval_sym6(c, d, w) == 0) bad++;
    return bad;
}

static int maxN_sym6(int d, int Ncap, int *best_c) {
    int maxN = 0;
    int c[8] = {0};
    int total = 1;
    for (int k = 1; k <= d; k++) total *= 6;
    for (int mask = 0; mask < total; mask++) {
        int t = mask;
        bool nonzero = false;
        for (int k = 1; k <= d; k++) {
            c[k] = t % 6;
            t /= 6;
            if (c[k]) nonzero = true;
        }
        if (!nonzero) continue;
        int N = 0;
        for (int w = 1; w <= Ncap; w++) {
            if (eval_sym6(c, d, w) == 0) break;
            N = w;
        }
        if (N > maxN) {
            maxN = N;
            memcpy(best_c, c, sizeof(int) * 8);
        }
    }
    return maxN;
}

/* Hensel: integer coefficients in 0..M-1, values never 0 mod 6.
 * Values mod 6 depend only on coefficients mod 6, so the reachable N
 * cannot exceed the Z/6Z symmetric maximum. */
static int maxN_hensel_sym(int d, int M, int Ncap) {
    int maxN = 0;
    int c[8] = {0};
    long long total = 1;
    for (int k = 1; k <= d; k++) {
        total *= M;
        if (total > 20000000LL) return -1; /* refuse huge enumerations */
    }
    for (long long mask = 0; mask < total; mask++) {
        long long t = mask;
        for (int k = 1; k <= d; k++) {
            c[k] = (int)(t % M);
            t /= M;
        }
        int N = 0;
        for (int w = 1; w <= Ncap; w++) {
            long long s = 0;
            for (int k = 1; k <= d; k++) {
                long long bin = 1;
                if (k <= w) {
                    for (int i = 1; i <= k; i++) bin = bin * (w - k + i) / i;
                } else
                    bin = 0;
                s += (long long)c[k] * bin;
            }
            if (s % 6 == 0) break;
            N = w;
        }
        if (N > maxN) maxN = N;
    }
    return maxN;
}

/* Leading-term cancellation: 3a+2b ≡ 0 (mod 6) with a in {0,1}, b in {0,1,2}
 * forces a=b=0.  Direct Z/6Z cannot drop degree below max(deg q, deg F). */
static int cancellation_exceptions() {
    int bad = 0;
    for (int a = 0; a < 2; a++)
        for (int b = 0; b < 3; b++) {
            int h = (3 * a + 2 * b) % 6;
            if (h == 0 && (a != 0 || b != 0)) bad++;
        }
    return bad;
}

/* ---------- two-block ---------- */

struct Type2 {
    int r, s;
};

static std::vector<Type2> types2(int a, int b, int d) {
    std::vector<Type2> t;
    for (int r = 0; r <= a && r <= d; r++)
        for (int s = 0; s <= b && s <= d; s++)
            if (r + s >= 1 && r + s <= d) t.push_back({r, s});
    return t;
}

static int eval2_mod(const std::vector<Type2> &T, const int *c, int i, int j,
                     int mod, int (*C)[8]) {
    int s = 0;
    for (size_t k = 0; k < T.size(); k++)
        s += c[k] * C[i][T[k].r] * C[j][T[k].s];
    return s % mod;
}

static int bad_two_block_pair(int a, int b, int d, const int *qc, const int *fc) {
    auto T = types2(a, b, d);
    int bad = 0;
    for (int i = 0; i <= a; i++)
        for (int j = 0; j <= b; j++) {
            if (i == 0 && j == 0) continue;
            int q = eval2_mod(T, qc, i, j, 2, C2);
            int f = eval2_mod(T, fc, i, j, 3, C3);
            if (q == 0 && f == 0) bad++;
        }
    return bad;
}

static int bad_two_block_z6(int a, int b, int d, const int *hc) {
    auto T = types2(a, b, d);
    int bad = 0;
    for (int i = 0; i <= a; i++)
        for (int j = 0; j <= b; j++) {
            if (i == 0 && j == 0) continue;
            if (eval2_mod(T, hc, i, j, 6, C6) == 0) bad++;
        }
    return bad;
}

/* Exhaustive two-block pair search.  Returns max N found for this d,
 * writing the best witness if N exceeds *bestN. */
struct TwoWitness {
    int N, a, b, d, bad;
    std::vector<Type2> T;
    std::vector<int> qc, fc, hc;
};

static bool search_two_block_d3(int N, TwoWitness *out) {
    const int d = 3;
    for (int a = 1; a <= N / 2; a++) {
        int b = N - a;
        auto T = types2(a, b, d);
        int nt = (int)T.size();
        if (nt > 9) continue;
        int nq = 1 << nt;
        int nf = 1;
        for (int k = 0; k < nt; k++) nf *= 3;

        /* Precompute q and F evaluation tables: [mask][i][j] */
        std::vector<uint8_t> qv((size_t)nq * (a + 1) * (b + 1));
        std::vector<uint8_t> fv((size_t)nf * (a + 1) * (b + 1));
        auto qidx = [&](int m, int i, int j) {
            return ((size_t)m * (a + 1) + i) * (b + 1) + j;
        };
        int qc[32], fc[32];
        for (int m = 0; m < nq; m++) {
            for (int k = 0; k < nt; k++) qc[k] = (m >> k) & 1;
            for (int i = 0; i <= a; i++)
                for (int j = 0; j <= b; j++)
                    qv[qidx(m, i, j)] = (uint8_t)eval2_mod(T, qc, i, j, 2, C2);
        }
        for (int m = 0; m < nf; m++) {
            int t = m;
            for (int k = 0; k < nt; k++) {
                fc[k] = t % 3;
                t /= 3;
            }
            for (int i = 0; i <= a; i++)
                for (int j = 0; j <= b; j++)
                    fv[qidx(m, i, j)] = (uint8_t)eval2_mod(T, fc, i, j, 3, C3);
        }

        std::vector<std::pair<int, int>> cells;
        for (int i = 0; i <= a; i++)
            for (int j = 0; j <= b; j++)
                if (i || j) cells.push_back({i, j});

        for (int qm = 1; qm < nq; qm++) {
            /* Collect zeros of q; skip if q never zero (then F=0 works,
             * but that is a pure F2 weak-OR, impossible for N>1 at d=3). */
            int zeros[1024];
            int nz = 0;
            for (auto [i, j] : cells)
                if (qv[qidx(qm, i, j)] == 0) zeros[nz++] = qidx(0, i, j);
            bool foundF = false;
            int foundFm = 0;
            if (nz >= 1024) {
                fprintf(stderr, "zeros overflow N=%d a=%d nz=%d\n", N, a, nz);
                return false;
            }
            if (nz == 0) {
                foundF = true;
                foundFm = 0;
            } else {
                for (int fm = 0; fm < nf; fm++) {
                    bool ok = true;
                    size_t base = (size_t)fm * (a + 1) * (b + 1);
                    for (int z = 0; z < nz; z++) {
                        if (fv[base + zeros[z]] == 0) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) {
                        foundF = true;
                        foundFm = fm;
                        break;
                    }
                }
            }
            if (foundF) {
                out->N = N;
                out->a = a;
                out->b = b;
                out->d = d;
                out->T = T;
                out->qc.assign(nt, 0);
                out->fc.assign(nt, 0);
                out->hc.assign(nt, 0);
                int t = foundFm;
                for (int k = 0; k < nt; k++) {
                    out->qc[k] = (qm >> k) & 1;
                    out->fc[k] = t % 3;
                    t /= 3;
                    out->hc[k] = (3 * out->qc[k] + 2 * out->fc[k]) % 6;
                }
                out->bad = bad_two_block_pair(a, b, d, out->qc.data(), out->fc.data());
                return out->bad == 0;
            }
        }
    }
    return false;
}

/* Direct Z/6Z exhaustive for small two-block (d=2, modest N) as an
 * equivalence check against the pair search. */
static int maxN_two_block_z6_d2(int Ncap) {
    int best = 0;
    for (int N = 2; N <= Ncap; N++) {
        bool hit = false;
        for (int a = 1; a <= N / 2 && !hit; a++) {
            int b = N - a;
            auto T = types2(a, b, 2);
            int nt = (int)T.size();
            if (nt > 6) continue;
            int total = 1;
            for (int k = 0; k < nt; k++) total *= 6;
            int hc[32];
            for (int mask = 0; mask < total && !hit; mask++) {
                int t = mask;
                for (int k = 0; k < nt; k++) {
                    hc[k] = t % 6;
                    t /= 6;
                }
                if (bad_two_block_z6(a, b, 2, hc) == 0) hit = true;
            }
        }
        if (hit) best = N;
        else break;
    }
    return best;
}

static int maxN_two_block_pair_d2(int Ncap) {
    int best = 0;
    for (int N = 2; N <= Ncap; N++) {
        bool hit = false;
        for (int a = 1; a <= N / 2 && !hit; a++) {
            int b = N - a;
            auto T = types2(a, b, 2);
            int nt = (int)T.size();
            int nq = 1 << nt;
            int nf = 1;
            for (int k = 0; k < nt; k++) nf *= 3;
            int qc[32], fc[32];
            for (int qm = 0; qm < nq && !hit; qm++) {
                for (int k = 0; k < nt; k++) qc[k] = (qm >> k) & 1;
                for (int fm = 0; fm < nf && !hit; fm++) {
                    int t = fm;
                    for (int k = 0; k < nt; k++) {
                        fc[k] = t % 3;
                        t /= 3;
                    }
                    if (bad_two_block_pair(a, b, 2, qc, fc) == 0) hit = true;
                }
            }
        }
        if (hit) best = N;
        else break;
    }
    return best;
}

/* ---------- integer products of linear / quadratic forms ---------- */

/* Homogeneous linear forms with coefficients in a small alphabet.
 * Product vanishes mod 6 as soon as any factor is 0, so each form must
 * be nonzero on every nonzero Boolean input: no nonempty subset of
 * coefficients may sum to 0. */
static bool subset_sums_miss_zero(const std::vector<int> &a) {
    int N = (int)a.size();
    if (N > 20) return false;
    int L = 1 << N;
    for (int m = 1; m < L; m++) {
        int s = 0;
        for (int i = 0; i < N; i++)
            if ((m >> i) & 1) s += a[i];
        if (s == 0) return false;
    }
    return true;
}

static int product_linear_maxN(int d, int Ntry) {
    /* All-ones form: L = weight.  Product L^d = w^d ≢ 0 (mod 6) iff
     * w is not divisible by 2 and by 3, i.e. w not divisible by 6.
     * So N_max = 5 for every d, matching the identity/BBR start. */
    int best = 0;
    for (int N = 1; N <= Ntry; N++) {
        std::vector<int> ones(N, 1);
        if (!subset_sums_miss_zero(ones) && N <= 20) {
            /* weight hits 0 only at empty; subset_sums_miss_zero is about
             * the SUM equalling 0, and all-ones never sums to 0. */
        }
        bool ok = true;
        for (int w = 1; w <= N; w++) {
            long long p = 1;
            for (int k = 0; k < d; k++) p *= w;
            if (p % 6 == 0) {
                ok = false;
                break;
            }
        }
        if (ok) best = N;
        else break;
    }
    return best;
}

/* Two-block weighted sums: L = alpha * wA + beta * wB. */
static int bad_product_weighted(int a, int b, int d, const int *alpha,
                               const int *beta) {
    int bad = 0;
    for (int i = 0; i <= a; i++)
        for (int j = 0; j <= b; j++) {
            if (!i && !j) continue;
            long long p = 1;
            for (int k = 0; k < d; k++) p *= (long long)alpha[k] * i + (long long)beta[k] * j;
            if (p % 6 == 0) bad++;
        }
    return bad;
}

static bool search_product_two_block(int d, int N, int coeff_lo, int coeff_hi,
                                    TwoWitness *out) {
    int span = coeff_hi - coeff_lo + 1;
    int nforms = 1;
    for (int k = 0; k < 2 * d; k++) nforms *= span;
    /* nforms = span^{2d}; for d=3, span=5: 5^6=15625; d=4 span=5: 390625 */
    if (nforms > 2000000) return false;
    for (int a = 1; a <= N / 2; a++) {
        int b = N - a;
        int alpha[8], beta[8];
        for (int mask = 0; mask < nforms; mask++) {
            int t = mask;
            for (int k = 0; k < d; k++) {
                alpha[k] = coeff_lo + (t % span);
                t /= span;
                beta[k] = coeff_lo + (t % span);
                t /= span;
            }
            if (bad_product_weighted(a, b, d, alpha, beta) == 0) {
                out->N = N;
                out->a = a;
                out->b = b;
                out->d = d;
                out->bad = 0;
                out->qc.assign(alpha, alpha + d);
                out->fc.assign(beta, beta + d);
                return true;
            }
        }
    }
    return false;
}

/* Quadratic two-block integer polynomial:
 * P = c20 C(wA,2) + c02 C(wB,2) + c11 wA wB + c10 wA + c01 wB
 * plus optional cubic terms.  Scan small integer coeffs, reduce values mod 6. */
static int eval_quad_int(const int *c, int i, int j) {
    /* c: 10, 01, 20, 11, 02, 30, 21, 12, 03 */
    auto bin = [](int n, int k) -> int {
        if (k < 0 || k > n) return 0;
        int v = 1;
        for (int t = 1; t <= k; t++) v = v * (n - k + t) / t;
        return v;
    };
    return c[0] * i + c[1] * j + c[2] * bin(i, 2) + c[3] * i * j + c[4] * bin(j, 2) +
           c[5] * bin(i, 3) + c[6] * bin(i, 2) * j + c[7] * i * bin(j, 2) +
           c[8] * bin(j, 3);
}

static int bad_quad_int(int a, int b, const int *c) {
    int bad = 0;
    for (int i = 0; i <= a; i++)
        for (int j = 0; j <= b; j++) {
            if (!i && !j) continue;
            if (eval_quad_int(c, i, j) % 6 == 0) bad++;
        }
    return bad;
}

/* ---------- modular composition: inner symmetric on blocks ---------- */

/* Partition N into m blocks of size s (N = m*s).  Inner: each block
 * contributes a bit that is 0 iff the block weight is 0 mod p.
 * Outer: a symmetric weak-OR on the m block-bits.  Degree multiplies.
 * We only RECORD the construction; it is the BBR shape and stays
 * Theta(sqrt N) when optimised. */
static void report_bbr_composition() {
    printf("BBR_COMPOSITION note: outer degree d_out on m blocks, inner "
           "symmetric modulus 2^a or 3^b on blocks of size < modulus, "
           "product degree Theta(sqrt N) at the balanced choice.\n");
}

int main(int argc, char **argv) {
    init_binom();
    std::string mode = argc > 1 ? argv[1] : "all";

    if (mode == "cancel" || mode == "all") {
        int ex = cancellation_exceptions();
        printf("CANCEL exceptions=%d (0 means 3a+2b=0 mod 6 implies a=b=0)\n", ex);
    }

    if (mode == "sym" || mode == "all") {
        for (int d = 1; d <= 6; d++) {
            int best_c[8] = {0};
            int N = maxN_sym6(d, 80, best_c);
            int badN = bad_sym6(best_c, d, N);
            int badN1 = (N < 80) ? bad_sym6(best_c, d, N + 1) : -1;
            printf("SYM d=%d maxN=%d bad_at_max=%d bad_at_max+1=%d coeffs=", d, N,
                   badN, badN1);
            for (int k = 1; k <= d; k++) printf("%d%s", best_c[k], k == d ? "" : ",");
            printf("\n");
        }
    }

    if (mode == "hensel" || mode == "all") {
        for (int d = 1; d <= 4; d++) {
            int best_c[8] = {0};
            int Nz6 = maxN_sym6(d, 80, best_c);
            int N12 = maxN_hensel_sym(d, 12, 80);
            int N18 = maxN_hensel_sym(d, 18, 80);
            int N36 = (d <= 3) ? maxN_hensel_sym(d, 36, 80) : -2;
            printf("HENSEL d=%d Z6=%d mod12=%d mod18=%d mod36=%d\n", d, Nz6, N12,
                   N18, N36);
        }
    }

    if (mode == "equiv" || mode == "all") {
        int Nz = maxN_two_block_z6_d2(12);
        int Np = maxN_two_block_pair_d2(12);
        printf("EQUIV two-block d=2 maxN Z6=%d pair=%d match=%d\n", Nz, Np,
               Nz == Np);
    }

    if (mode == "twoblock3" || mode == "all") {
        int bestN = 0;
        TwoWitness best{};
        for (int N = 20; N <= 32; N++) {
            TwoWitness w{};
            bool hit = search_two_block_d3(N, &w);
            printf("TWOBLOCK d=3 N=%d hit=%d", N, hit ? 1 : 0);
            if (hit) {
                printf(" split=(%d,%d) bad=%d q=", w.a, w.b, w.bad);
                for (size_t k = 0; k < w.T.size(); k++)
                    printf("%s(%d,%d):%d", k ? "," : "", w.T[k].r, w.T[k].s, w.qc[k]);
                printf(" F=");
                for (size_t k = 0; k < w.T.size(); k++)
                    printf("%s(%d,%d):%d", k ? "," : "", w.T[k].r, w.T[k].s, w.fc[k]);
                printf(" H=");
                for (size_t k = 0; k < w.T.size(); k++)
                    printf("%s(%d,%d):%d", k ? "," : "", w.T[k].r, w.T[k].s, w.hc[k]);
                bestN = N;
                best = w;
            }
            printf("\n");
            if (!hit && N > 27) break;
        }
        printf("TWOBLOCK d=3 bestN=%d\n", bestN);
        if (bestN >= 28) {
            FILE *f = fopen("witness_d3_twoblock.txt", "w");
            if (f) {
                fprintf(f, "kind two-block\nd 3\nN %d\na %d\nb %d\nbad %d\n", best.N,
                        best.a, best.b, best.bad);
                fprintf(f, "types");
                for (auto t : best.T) fprintf(f, " %d,%d", t.r, t.s);
                fprintf(f, "\nq");
                for (int x : best.qc) fprintf(f, " %d", x);
                fprintf(f, "\nF");
                for (int x : best.fc) fprintf(f, " %d", x);
                fprintf(f, "\nH");
                for (int x : best.hc) fprintf(f, " %d", x);
                fprintf(f, "\n");
                fclose(f);
            }
        }
    }

    if (mode == "product" || mode == "all") {
        for (int d = 2; d <= 4; d++) {
            int N = product_linear_maxN(d, 20);
            printf("PRODUCT all-ones linear d=%d maxN=%d (weight^d)\n", d, N);
        }
        TwoWitness w{};
        for (int d = 3; d <= 4; d++) {
            int target = (d == 3) ? 28 : 37;
            bool hit = search_product_two_block(d, target, -2, 3, &w);
            printf("PRODUCT two-block weighted d=%d N=%d hit=%d\n", d, target,
                   hit ? 1 : 0);
            /* also scan downward from target to see the product ceiling */
            int ceilN = 0;
            for (int N = 2; N <= target; N++) {
                TwoWitness tmp{};
                if (search_product_two_block(d, N, -2, 3, &tmp)) ceilN = N;
                else if (N > 8) break;
            }
            printf("PRODUCT two-block weighted d=%d ceilingN=%d\n", d, ceilN);
        }
    }

    if (mode == "compose" || mode == "all") report_bbr_composition();

    return 0;
}
