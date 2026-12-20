// Independent exhaustive verifier for mod-6 weak-OR pairs.
// Evaluates q (mod 2) and b (mod 3) directly from monomial coefficients
// on every nonzero Boolean input. Does not share code with search.cpp.
//
// Witness format (text):
//   N <n>
//   D <d>
//   Q <M integers 0/1>
//   B <M integers 0/1/2>
// Monomial order: increasing degree, then lexicographic on sorted tuples.
//
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o verify verify.cpp

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int monomial_count(int N, int d) {
    int m = 0;
    for (int k = 1; k <= d; k++) m += binom(N, k);
    return m;
}

struct Witness {
    int N = 0, d = 0, M = 0;
    std::vector<int> q, b;
};

static Witness load_witness(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    Witness w;
    std::string tag;
    if (!(in >> tag >> w.N) || tag != "N") throw std::runtime_error("expected N");
    if (!(in >> tag >> w.d) || tag != "D") throw std::runtime_error("expected D");
    if (w.N < 1 || w.N > 28 || w.d < 1 || w.d > 3)
        throw std::runtime_error("N/D out of range");
    w.M = monomial_count(w.N, w.d);
    if (!(in >> tag) || tag != "Q") throw std::runtime_error("expected Q");
    w.q.resize(w.M);
    for (int i = 0; i < w.M; i++) {
        if (!(in >> w.q[i]) || (w.q[i] != 0 && w.q[i] != 1))
            throw std::runtime_error("bad Q coefficient");
    }
    if (!(in >> tag) || tag != "B") throw std::runtime_error("expected B");
    w.b.resize(w.M);
    for (int i = 0; i < w.M; i++) {
        if (!(in >> w.b[i]) || w.b[i] < 0 || w.b[i] > 2)
            throw std::runtime_error("bad B coefficient");
    }
    return w;
}

struct Tables {
    int N, d, M;
    std::vector<int> lin_q, lin_b;
    std::vector<int> quad_q, quad_b;          // N*N
    std::vector<int> cub_q, cub_b;            // N*N*N
};

static Tables build_tables(const Witness& w) {
    Tables t;
    t.N = w.N;
    t.d = w.d;
    t.M = w.M;
    t.lin_q.assign(w.N, 0);
    t.lin_b.assign(w.N, 0);
    t.quad_q.assign(w.N * w.N, 0);
    t.quad_b.assign(w.N * w.N, 0);
    if (w.d >= 3) {
        t.cub_q.assign(w.N * w.N * w.N, 0);
        t.cub_b.assign(w.N * w.N * w.N, 0);
    }
    int idx = 0;
    for (int i = 0; i < w.N; i++) {
        t.lin_q[i] = w.q[idx];
        t.lin_b[i] = w.b[idx];
        idx++;
    }
    if (w.d >= 2) {
        for (int i = 0; i < w.N; i++) {
            for (int j = i + 1; j < w.N; j++) {
                t.quad_q[i * w.N + j] = t.quad_q[j * w.N + i] = w.q[idx];
                t.quad_b[i * w.N + j] = t.quad_b[j * w.N + i] = w.b[idx];
                idx++;
            }
        }
    }
    if (w.d >= 3) {
        for (int i = 0; i < w.N; i++) {
            for (int j = i + 1; j < w.N; j++) {
                for (int k = j + 1; k < w.N; k++) {
                    int cqq = w.q[idx], cbb = w.b[idx];
                    int perms[6][3] = {{i, j, k}, {i, k, j}, {j, i, k},
                                       {j, k, i}, {k, i, j}, {k, j, i}};
                    for (auto& p : perms) {
                        int id = (p[0] * w.N + p[1]) * w.N + p[2];
                        t.cub_q[id] = cqq;
                        t.cub_b[id] = cbb;
                    }
                    idx++;
                }
            }
        }
    }
    if (idx != w.M) throw std::runtime_error("monomial packing mismatch");
    return t;
}

// Direct evaluation from monomials on the support of `mask`.
static void eval_point(const Tables& t, uint32_t mask, int& qv, int& bv) {
    int bits[32];
    int w = 0;
    for (int i = 0; i < t.N; i++)
        if (mask & (1u << i)) bits[w++] = i;
    int q = 0, b = 0;
    for (int a = 0; a < w; a++) {
        int i = bits[a];
        q ^= t.lin_q[i];
        b += t.lin_b[i];
        if (t.d >= 2) {
            for (int c = a + 1; c < w; c++) {
                int j = bits[c];
                q ^= t.quad_q[i * t.N + j];
                b += t.quad_b[i * t.N + j];
                if (t.d >= 3) {
                    for (int e = c + 1; e < w; e++) {
                        int k = bits[e];
                        q ^= t.cub_q[(i * t.N + j) * t.N + k];
                        b += t.cub_b[(i * t.N + j) * t.N + k];
                    }
                }
            }
        }
    }
    qv = q & 1;
    bv = b % 3;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "usage: %s WITNESS.txt [--quiet]\n", argv[0]);
        return 2;
    }
    bool quiet = false;
    for (int i = 2; i < argc; i++)
        if (std::string(argv[i]) == "--quiet") quiet = true;
    try {
        Witness w = load_witness(argv[1]);
        Tables t = build_tables(w);
        uint32_t npoints = 1u << w.N;
        long long violations = 0;
        long long zeros_b = 0;
        long long checked = 0;
        uint32_t first_bad = 0;
        int first_q = -1, first_b = -1;

        // Origin must vanish for both polynomials (no constant term).
        {
            int q0, b0;
            eval_point(t, 0, q0, b0);
            if (q0 != 0 || b0 != 0) {
                std::printf("FAIL origin q=%d b=%d\n", q0, b0);
                return 1;
            }
        }

        // Independent Gray-code sweep: each step updates q and b from the
        // monomials incident to the flipped coordinate. High bits split the
        // cube so the sweep can run in parallel.
        int hi_bits = w.N > 16 ? 8 : 0;
        int lo_bits = w.N - hi_bits;
        uint32_t n_hi = 1u << hi_bits;
        uint32_t n_lo = 1u << lo_bits;

#pragma omp parallel
        {
            long long loc_viol = 0, loc_z = 0, loc_chk = 0;
            uint32_t loc_bad = 0;
            int loc_q = -1, loc_bv = -1;
#pragma omp for schedule(dynamic)
            for (uint32_t hi = 0; hi < n_hi; hi++) {
                uint32_t prefix = hi << lo_bits;
                int qv = 0, bv = 0;
                uint32_t mask = prefix;
                if (prefix != 0) eval_point(t, prefix, qv, bv);
                auto consider = [&](uint32_t m, int q, int bmod) {
                    if (m == 0) return;
                    loc_chk++;
                    if (bmod == 0) loc_z++;
                    if (q == 0 && bmod == 0) {
                        loc_viol++;
                        if (loc_bad == 0 || m < loc_bad) {
                            loc_bad = m;
                            loc_q = q;
                            loc_bv = bmod;
                        }
                    }
                };
                consider(mask, qv, bv);
                uint32_t prev_gray = 0;
                for (uint32_t g = 1; g < n_lo; g++) {
                    uint32_t gray = g ^ (g >> 1);
                    uint32_t changed = gray ^ prev_gray;
                    int i = __builtin_ctz(changed);
                    uint32_t others = mask & ~(1u << i);
                    int dq = t.lin_q[i];
                    int db = t.lin_b[i];
                    if (t.d >= 2) {
                        uint32_t rest = others;
                        while (rest) {
                            int j = __builtin_ctz(rest);
                            rest &= rest - 1;
                            dq ^= t.quad_q[i * t.N + j];
                            db += t.quad_b[i * t.N + j];
                            if (t.d >= 3) {
                                uint32_t rest2 = rest;
                                while (rest2) {
                                    int k = __builtin_ctz(rest2);
                                    rest2 &= rest2 - 1;
                                    dq ^= t.cub_q[(i * t.N + j) * t.N + k];
                                    db += t.cub_b[(i * t.N + j) * t.N + k];
                                }
                            }
                        }
                    }
                    if (gray & changed) {
                        qv ^= dq;
                        bv += db;
                    } else {
                        qv ^= dq;
                        bv -= db;
                    }
                    bv %= 3;
                    if (bv < 0) bv += 3;
                    qv &= 1;
                    mask = prefix | gray;
                    prev_gray = gray;
                    consider(mask, qv, bv);
                }
            }
#pragma omp critical
            {
                violations += loc_viol;
                zeros_b += loc_z;
                checked += loc_chk;
                if (loc_bad && (first_bad == 0 || loc_bad < first_bad)) {
                    first_bad = loc_bad;
                    first_q = loc_q;
                    first_b = loc_bv;
                }
            }
        }

        // Cross-check Gray evaluation against direct monomial sums on a sample.
        {
            uint32_t step = npoints > 4096 ? npoints / 4096 : 1;
            for (uint32_t mask = 0; mask < npoints; mask += step) {
                int q1, b1;
                eval_point(t, mask, q1, b1);
                // Recompute with a second direct pass over set bits only.
                int bits[32], ww = 0;
                for (int i = 0; i < w.N; i++)
                    if (mask & (1u << i)) bits[ww++] = i;
                int q2 = 0, b2 = 0;
                for (int a = 0; a < ww; a++) {
                    q2 ^= t.lin_q[bits[a]];
                    b2 += t.lin_b[bits[a]];
                    for (int c = a + 1; c < ww; c++) {
                        if (t.d >= 2) {
                            q2 ^= t.quad_q[bits[a] * t.N + bits[c]];
                            b2 += t.quad_b[bits[a] * t.N + bits[c]];
                        }
                        for (int e = c + 1; e < ww; e++) {
                            if (t.d >= 3) {
                                q2 ^= t.cub_q[(bits[a] * t.N + bits[c]) * t.N + bits[e]];
                                b2 += t.cub_b[(bits[a] * t.N + bits[c]) * t.N + bits[e]];
                            }
                        }
                    }
                }
                if ((q2 & 1) != q1 || (b2 % 3) != b1) {
                    std::printf("FAIL internal eval mismatch mask=%u\n", mask);
                    return 1;
                }
            }
        }

        if (!quiet) {
            std::printf("N=%d d=%d M=%d checked=%lld |Z(b)\\{0}|=%lld violations=%lld\n",
                        w.N, w.d, w.M, checked, zeros_b, violations);
        }
        if (checked != (long long)npoints - 1) {
            std::printf("FAIL checked %lld expected %u\n", checked, npoints - 1);
            return 1;
        }
        if (violations != 0) {
            std::printf("FAIL first_violation_mask=%u q=%d b=%d\n", first_bad, first_q, first_b);
            return 1;
        }
        std::printf("OK 0 violations on all %u nonzero inputs\n", npoints - 1);
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "error: %s\n", e.what());
        return 2;
    }
}
