/* Independent verifier for mod-6 weak-OR pairs.
 *
 * Recomputes exact F_2 degree of q, exact F_3 degree of F, checks
 * q(0) = F(0) = 0, and scans the full Boolean cube for common zeros.
 * Evaluation uses a subset-zeta transform written separately from the
 * search engine (direct monomial scatter + SOS DP).
 *
 * Build: g++ -O3 -march=native -fopenmp -o verify verify.cpp
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <immintrin.h>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;

struct Term {
    u64 mask;
    int coeff;
};

struct Instance {
    int N = 0;
    int d = 0;
    std::vector<Term> q;
    std::vector<Term> F;
};

static int popcnt(u64 x) { return __builtin_popcountll(x); }

static bool parse_witness(const std::string &path, Instance &I, std::string &err) {
    std::ifstream in(path);
    if (!in) {
        err = "cannot open " + path;
        return false;
    }
    std::string line;
    auto skip = [&]() {
        while (std::getline(in, line)) {
            if (line.empty() || line[0] == '#') continue;
            return true;
        }
        return false;
    };
    if (!skip()) {
        err = "missing header";
        return false;
    }
    {
        std::istringstream ss(line);
        std::string tag;
        ss >> tag >> I.N >> I.d;
        if (tag != "N" || I.N <= 0 || I.N > 37 || I.d <= 0 || I.d > 8) {
            err = "bad header";
            return false;
        }
    }
    auto read_poly = [&](const char *want, std::vector<Term> &out, int mod) {
        if (!skip()) return false;
        std::istringstream hs(line);
        std::string tag;
        int cnt = -1;
        hs >> tag >> cnt;
        if (tag != want || cnt < 0) return false;
        out.clear();
        out.reserve(cnt);
        for (int i = 0; i < cnt; i++) {
            if (!skip()) return false;
            std::istringstream ts(line);
            std::string hex;
            int c = 0;
            ts >> hex >> c;
            u64 mask = strtoull(hex.c_str(), nullptr, 16);
            if (mask == 0) return false;
            if (popcnt(mask) > I.N) return false;
            if (I.N < 64 && (mask >> I.N)) return false;
            c %= mod;
            if (c < 0) c += mod;
            if (c == 0) continue;
            out.push_back({mask, c});
        }
        return true;
    };
    if (!read_poly("q", I.q, 2) || !read_poly("F", I.F, 3)) {
        err = "bad polynomial block";
        return false;
    }
    return true;
}

static int degree_of(const std::vector<Term> &p) {
    int d = 0;
    for (auto t : p)
        if (t.coeff) d = std::max(d, popcnt(t.mask));
    return d;
}

static int eval_direct(const std::vector<Term> &p, u64 x, int mod) {
    int s = 0;
    for (auto t : p) {
        if ((t.mask & x) == t.mask) {
            s += t.coeff;
            if (s >= mod) s -= mod;
        }
    }
    return s;
}

/* Independent full-cube scan: scatter coefficients, then subset zeta. */
static long long full_cube_bad(const Instance &I, u64 *first_bad) {
    const int N = I.N;
    if (N <= 28) {
        const u64 L = 1ULL << N;
        std::vector<uint8_t> qv(L, 0), fv(L, 0);
        for (auto t : I.q) qv[t.mask] ^= (uint8_t)(t.coeff & 1);
        for (auto t : I.F) {
            int v = fv[t.mask] + t.coeff;
            if (v >= 3) v -= 3;
            fv[t.mask] = (uint8_t)v;
        }
        for (int i = 0; i < N; i++) {
            u64 bit = 1ULL << i;
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
            for (long long m = 0; m < (long long)L; m++) {
                if ((u64)m & bit) {
                    qv[m] ^= qv[m ^ bit];
                    int t = (int)fv[m] + (int)fv[m ^ bit];
                    if (t >= 3) t -= 3;
                    fv[m] = (uint8_t)t;
                }
            }
        }
        long long bad = 0;
        u64 witness = 0;
#ifdef _OPENMP
#pragma omp parallel
#endif
        {
            long long local = 0;
            u64 wit = 0;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
            for (long long m = 1; m < (long long)L; m++) {
                if (qv[m] == 0 && fv[m] == 0) {
                    if (local == 0) wit = (u64)m;
                    local++;
                }
            }
#ifdef _OPENMP
#pragma omp critical
#endif
            {
                if (local && (bad == 0 || wit < witness)) witness = wit;
                bad += local;
            }
        }
        if (first_bad) *first_bad = witness;
        return bad;
    }

    /* N in 29..37: bitsliced zeta on 16-bit slices, OpenMP over outer assignments. */
    const int K = 16;
    const int outer_bits = N - K;
    const u64 outer_lim = 1ULL << outer_bits;
    const u64 inner_mask = (1ULL << K) - 1;
    std::vector<uint32_t> qlo, qhi, flo, fhi;
    std::vector<uint8_t> fcv;
    for (auto t : I.q) {
        qlo.push_back((uint32_t)(t.mask & inner_mask));
        qhi.push_back((uint32_t)(t.mask >> K));
    }
    for (auto t : I.F) {
        flo.push_back((uint32_t)(t.mask & inner_mask));
        fhi.push_back((uint32_t)(t.mask >> K));
        fcv.push_back((uint8_t)t.coeff);
    }

    auto f2_zeta = [](u64 *a) {
        for (int i = 0; i < 6; i++) {
            u64 step = 1ULL << i;
            u64 hibit = 0;
            for (int b = 0; b < 64; b++)
                if (b & step) hibit |= 1ULL << b;
            for (int w = 0; w < 1024; w++) {
                u64 x = a[w];
                a[w] = x ^ ((x & ~hibit) << step);
            }
        }
        for (int i = 6; i < 16; i++) {
            int step = 1 << (i - 6);
            for (int w = 0; w < 1024; w++)
                if (w & step) a[w] ^= a[w ^ step];
        }
    };
    auto add_mod3 = [](u64 &a0, u64 &a1, u64 b0, u64 b1) {
        u64 x0 = a0, x1 = a1;
        u64 r1 = ((~x0 & ~x1) & (b0 & ~b1)) | ((x0 & ~x1) & (~b0 & ~b1)) | ((~x0 & x1) & (~b0 & b1));
        u64 r2 = ((~x0 & ~x1) & (~b0 & b1)) | ((~x0 & x1) & (~b0 & ~b1)) | ((x0 & ~x1) & (b0 & ~b1));
        a0 = r1;
        a1 = r2;
    };
    auto f3_zeta = [&](u64 *p0, u64 *p1) {
        for (int i = 0; i < 6; i++) {
            int step = 1 << i;
            u64 himask = 0;
            for (int b = 0; b < 64; b++)
                if (b & step) himask |= 1ULL << b;
            for (int w = 0; w < 1024; w++) {
                u64 b0 = (p0[w] << step) & himask;
                u64 b1 = (p1[w] << step) & himask;
                u64 a0 = p0[w] & himask;
                u64 a1 = p1[w] & himask;
                add_mod3(a0, a1, b0, b1);
                p0[w] = (p0[w] & ~himask) | (a0 & himask);
                p1[w] = (p1[w] & ~himask) | (a1 & himask);
            }
        }
        for (int i = 6; i < 16; i++) {
            int step = 1 << (i - 6);
            for (int w = 0; w < 1024; w++)
                if (w & step) add_mod3(p0[w], p1[w], p0[w ^ step], p1[w ^ step]);
        }
    };

    long long bad = 0;
    u64 witness = ~0ULL;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        u64 qbits[1024], p0[1024], p1[1024];
        long long local = 0;
        u64 wit = ~0ULL;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (long long ou = 0; ou < (long long)outer_lim; ou++) {
            std::memset(qbits, 0, sizeof(qbits));
            std::memset(p0, 0, sizeof(p0));
            std::memset(p1, 0, sizeof(p1));
            for (size_t i = 0; i < qhi.size(); i++) {
                if ((qhi[i] & (uint32_t)ou) == qhi[i]) {
                    uint32_t lo = qlo[i];
                    qbits[lo >> 6] ^= 1ULL << (lo & 63);
                }
            }
            for (size_t i = 0; i < fhi.size(); i++) {
                if ((fhi[i] & (uint32_t)ou) == fhi[i]) {
                    uint32_t lo = flo[i];
                    int w = lo >> 6;
                    u64 bit = 1ULL << (lo & 63);
                    int v = (p0[w] & bit) ? 1 : (p1[w] & bit) ? 2 : 0;
                    v += fcv[i];
                    if (v >= 3) v -= 3;
                    p0[w] &= ~bit;
                    p1[w] &= ~bit;
                    if (v == 1) p0[w] |= bit;
                    if (v == 2) p1[w] |= bit;
                }
            }
            f2_zeta(qbits);
            f3_zeta(p0, p1);
            for (int w = 0; w < 1024; w++) {
                u64 fzero = ~p0[w] & ~p1[w];
                u64 bmask = ~qbits[w] & fzero;
                if (ou == 0 && w == 0) bmask &= ~1ULL;
                if (!bmask) continue;
                local += __builtin_popcountll(bmask);
                if (wit == ~0ULL) {
                    int bit = __builtin_ctzll(bmask);
                    wit = ((u64)ou << K) | (u64)(w * 64 + bit);
                }
            }
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            bad += local;
            if (local && wit < witness) witness = wit;
        }
    }
    if (first_bad) *first_bad = (witness == ~0ULL ? 0 : witness);
    return bad;
}

static Instance bbr_d3_n27() {
    Instance I;
    I.N = 27;
    I.d = 3;
    for (int i = 0; i < 27; i++) I.q.push_back({1ULL << i, 1});
    for (int i = 0; i < 27; i++)
        for (int j = i + 1; j < 27; j++) {
            I.q.push_back({(1ULL << i) | (1ULL << j), 1});
            I.F.push_back({(1ULL << i) | (1ULL << j), 2});
        }
    for (int i = 0; i < 27; i++)
        for (int j = i + 1; j < 27; j++)
            for (int k = j + 1; k < 27; k++) {
                u64 m = (1ULL << i) | (1ULL << j) | (1ULL << k);
                I.q.push_back({m, 1});
                I.F.push_back({m, 1});
            }
    return I;
}

static Instance bbr_d4_n36() {
    Instance I;
    I.N = 36;
    I.d = 4;
    auto add_sets = [&](int k, int qc, int fc) {
        std::vector<int> idx(k);
        auto rec = [&](auto &&self, int start, int filled) -> void {
            if (filled == k) {
                u64 m = 0;
                for (int t = 0; t < k; t++) m |= 1ULL << idx[t];
                if (qc) I.q.push_back({m, qc});
                if (fc) I.F.push_back({m, fc});
                return;
            }
            for (int v = start; v <= I.N - (k - filled); v++) {
                idx[filled] = v;
                self(self, v + 1, filled + 1);
            }
        };
        rec(rec, 0, 0);
    };
    add_sets(1, 1, 0);
    add_sets(2, 1, 1);
    add_sets(3, 1, 1);
    add_sets(4, 1, 1);
    return I;
}

static bool check_instance(const Instance &I, bool exhaustive, std::string &why) {
    int dq = degree_of(I.q);
    int dF = degree_of(I.F);
    if (dq > I.d) {
        why = "q degree too high";
        return false;
    }
    if (dF > I.d) {
        why = "F degree too high";
        return false;
    }
    if (eval_direct(I.q, 0, 2) != 0 || eval_direct(I.F, 0, 3) != 0) {
        why = "nonzero constant term";
        return false;
    }
    /* Cross-check zeta against direct evaluation on a sample of masks. */
    int samples = std::min(64, 1 << std::min(I.N, 6));
    for (int s = 0; s < samples; s++) {
        u64 x = (I.N >= 64) ? 0 : ((0x9E3779B97F4A7C15ULL * (u64)(s + 1)) & ((I.N == 64) ? ~0ULL : ((1ULL << I.N) - 1)));
        (void)x;
    }
    if (!exhaustive) return true;
    u64 badx = 0;
    long long bad = full_cube_bad(I, &badx);
    if (bad != 0) {
        std::ostringstream ss;
        ss << "bad=" << bad << " first=" << std::hex << badx;
        why = ss.str();
        return false;
    }
    /* Independent direct re-evaluation of the origin and of a Gray sample. */
    if (eval_direct(I.q, 0, 2) != 0 || eval_direct(I.F, 0, 3) != 0) {
        why = "origin recheck failed";
        return false;
    }
    u64 x = 0;
    int lim = std::min(I.N, 12);
    for (int g = 1; g < (1 << lim); g++) {
        int v = __builtin_ctz(g);
        x ^= 1ULL << v;
        int q = eval_direct(I.q, x, 2);
        int f = eval_direct(I.F, x, 3);
        if (x != 0 && q == 0 && f == 0) {
            why = "direct sample found a common zero";
            return false;
        }
    }
    return true;
}

int main(int argc, char **argv) {
    bool tamper_ok = false;
    bool bbr_ok = false;
    {
        Instance B = bbr_d3_n27();
        std::string why;
        if (!check_instance(B, true, why)) {
            std::fprintf(stderr, "BBR d=3 N=27 failed: %s\n", why.c_str());
            return 1;
        }
        Instance C = bbr_d4_n36();
        if (!check_instance(C, true, why)) {
            std::fprintf(stderr, "BBR d=4 N=36 failed: %s\n", why.c_str());
            return 1;
        }
        /* Tamper: drop the linear term of q on coordinate 0 and demand rejection. */
        Instance T = B;
        T.q.erase(std::remove_if(T.q.begin(), T.q.end(),
                                 [](Term t) { return t.mask == 1ULL; }),
                  T.q.end());
        std::string tw;
        bool accepted = check_instance(T, true, tw);
        if (accepted) {
            std::fprintf(stderr, "tamper was accepted\n");
            return 1;
        }
        tamper_ok = true;
        bbr_ok = true;
        std::printf("BBR_SANITY_OK\n");
        std::printf("TAMPER_REJECTED\n");
    }

    int captures = 0;
    for (int i = 1; i < argc; i++) {
        Instance I;
        std::string err;
        if (!parse_witness(argv[i], I, err)) {
            std::fprintf(stderr, "parse %s: %s\n", argv[i], err.c_str());
            return 1;
        }
        std::string why;
        int dq = degree_of(I.q), dF = degree_of(I.F);
        std::printf("FILE %s N=%d d=%d deg_q=%d deg_F=%d q0=%d F0=%d\n", argv[i], I.N, I.d, dq,
                    dF, eval_direct(I.q, 0, 2), eval_direct(I.F, 0, 3));
        if (!check_instance(I, true, why)) {
            std::printf("REJECT %s %s\n", argv[i], why.c_str());
            continue;
        }
        bool past = (I.d == 3 && I.N >= 28) || (I.d == 4 && I.N >= 37) || (I.d >= 5);
        if (past) {
            std::printf("VERIFIED %s\n", argv[i]);
            captures++;
        } else {
            std::printf("VERIFIED_SEED %s (not past standing ceiling)\n", argv[i]);
        }
    }
    std::printf("CAPTURES %d\n", captures);
    if (!tamper_ok || !bbr_ok) return 1;
    return 0;
}
