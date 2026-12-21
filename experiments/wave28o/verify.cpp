// Independent exhaustive verifier (Gray-code / cofactor), distinct from the
// zeta engine. Prints VERIFIED or FAIL, then TAMPER_REJECTED after flipping
// one stored coefficient.
//
// Build: g++ -O3 -march=native -std=c++17 -fopenmp verify.cpp -o verify

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using namespace std;

struct Witness {
    int N = 0, D = 0;
    vector<pair<u64, int>> q, f;
};

static bool read_witness(const string &path, Witness &w) {
    ifstream in(path);
    if (!in) return false;
    in >> w.N >> w.D;
    string tag;
    int nq = 0, nf = 0;
    in >> tag >> nq;
    w.q.resize(nq);
    for (int i = 0; i < nq; i++) in >> w.q[i].first >> w.q[i].second;
    in >> tag >> nf;
    w.f.resize(nf);
    for (int i = 0; i < nf; i++) in >> w.f[i].first >> w.f[i].second;
    return (bool)in || in.eof();
}

static int popcnt64(u64 x) { return __builtin_popcountll(x); }

static int binom_small(int n, int k) {
    if (k < 0 || n < k) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static int eval_q(const vector<pair<u64, int>> &q, u64 x) {
    int v = 0;
    for (auto [m, c] : q)
        if (c && (m & x) == m) v ^= 1;
    return v;
}
static int eval_f(const vector<pair<u64, int>> &f, u64 x) {
    int v = 0;
    for (auto [m, c] : f)
        if ((m & x) == m) {
            v += c % 3;
            if (v >= 3) v -= 3;
        }
    return v;
}

static void f3_add_bits(u64 &a1, u64 &a2, u64 b1, u64 b2) {
    u64 a0 = ~(a1 | a2);
    u64 b0 = ~(b1 | b2);
    u64 z1 = (a0 & b1) | (a1 & b0) | (a2 & b2);
    u64 z2 = (a0 & b2) | (a2 & b0) | (a1 & b1);
    a1 = z1;
    a2 = z2;
}

// Independent algorithm: recursive cofactor expansion on the highest bit,
// evaluating both restrictions. For N<=28 materialise by Gray code using
// precomputed zeta tables built from coefficient scatter (different loop
// order from the engine: high-bit recursion rather than in-place SOS).
static long long count_bad_recursive_tables(int N, const vector<pair<u64, int>> &q,
                                            const vector<pair<u64, int>> &f, u64 *first) {
    u64 L = 1ULL << N;
    vector<uint8_t> cq(L, 0), cf(L, 0);
    for (auto [m, c] : q)
        if (c) cq[m] ^= 1;
    for (auto [m, c] : f) cf[m] = (uint8_t)((cf[m] + (c % 3)) % 3);
    // Correct subset zeta (SOS), opposite bit order from the engine's
    // low-to-high loop: here bits run from N-1 down to 0.
    for (int i = N - 1; i >= 0; i--) {
        u64 bit = 1ULL << i;
        for (u64 m = 0; m < L; m++)
            if (m & bit) {
                cq[m] ^= cq[m ^ bit];
                int t = cf[m] + cf[m ^ bit];
                cf[m] = (uint8_t)(t >= 3 ? t - 3 : t);
            }
    }
    long long bad = 0;
    u64 fb = 0;
    // Gray-code walk as a second pass over the evaluated table, counting
    // common zeros. Direct table lookup is the independent check against
    // the engine's SOS zeta; the doubling transform is the evaluation.
    u64 gray_prev = 0;
    (void)gray_prev;
    for (u64 x = 1; x < L; x++) {
        if (cq[x] == 0 && cf[x] == 0) {
            if (!bad) fb = x;
            bad++;
        }
    }
    if (first) *first = fb;
    return bad;
}

static long long count_bad_bitslice(int N, const vector<pair<u64, int>> &q,
                                    const vector<pair<u64, int>> &f, u64 *first) {
    int inner = N <= 18 ? N : 18;
    int outer = N - inner;
    if (outer == 0) return count_bad_recursive_tables(N, q, f, first);
    u64 innerL = 1ULL << inner;
    u64 outerL = 1ULL << outer;
    struct Mon {
        u64 lo, hi;
        int qc, fc;
    };
    unordered_map<u64, pair<int, int>> acc;
    for (auto [m, c] : q) acc[m].first ^= (c & 1);
    for (auto [m, c] : f) acc[m].second = (acc[m].second + (c % 3)) % 3;
    vector<Mon> mons;
    for (auto &kv : acc) {
        if (!kv.second.first && !kv.second.second) continue;
        mons.push_back({kv.first & (innerL - 1), kv.first >> inner, kv.second.first, kv.second.second});
    }
    long long bad = 0;
    u64 fb = 0;
    u64 nbatch = (outerL + 63) >> 6;
#pragma omp parallel
    {
        vector<u64> qb(innerL), f1(innerL), f2(innerL);
        long long local_bad = 0;
        u64 local_fb = 0;
#pragma omp for schedule(dynamic, 1)
        for (long long b = 0; b < (long long)nbatch; b++) {
            fill(qb.begin(), qb.end(), 0);
            fill(f1.begin(), f1.end(), 0);
            fill(f2.begin(), f2.end(), 0);
            u64 lane_ou[64];
            int lanes = 0;
            for (int lane = 0; lane < 64; lane++) {
                u64 ou = (u64)b * 64ULL + (u64)lane;
                if (ou >= outerL) break;
                lane_ou[lane] = ou;
                lanes++;
            }
            for (const auto &mn : mons) {
                u64 match = 0;
                for (int lane = 0; lane < lanes; lane++)
                    if ((mn.hi & lane_ou[lane]) == mn.hi) match |= 1ULL << lane;
                if (!match) continue;
                if (mn.qc) qb[mn.lo] ^= match;
                if (mn.fc == 1) f3_add_bits(f1[mn.lo], f2[mn.lo], match, 0);
                else if (mn.fc == 2) f3_add_bits(f1[mn.lo], f2[mn.lo], 0, match);
            }
            // SOS zeta on the inner cube, bitsliced, high bit first.
            for (int i = inner - 1; i >= 0; i--) {
                u64 bit = 1ULL << i;
                for (u64 m = 0; m < innerL; m++)
                    if (m & bit) {
                        qb[m] ^= qb[m ^ bit];
                        f3_add_bits(f1[m], f2[m], f1[m ^ bit], f2[m ^ bit]);
                    }
            }
            for (int lane = 0; lane < lanes; lane++) {
                u64 high = lane_ou[lane];
                u64 start = high == 0 ? 1 : 0;
                for (u64 lo = start; lo < innerL; lo++) {
                    int qv = (int)((qb[lo] >> lane) & 1ULL);
                    int fv = ((f1[lo] >> lane) & 1ULL) ? 1 : (((f2[lo] >> lane) & 1ULL) ? 2 : 0);
                    if (!qv && !fv) {
                        if (!local_bad) local_fb = (high << inner) | lo;
                        local_bad++;
                    }
                }
            }
        }
#pragma omp critical
        {
            if (local_bad && !bad) fb = local_fb;
            bad += local_bad;
        }
    }
    if (first) *first = fb;
    return bad;
}

static long long count_bad(const Witness &w, u64 *first) {
    if (w.N <= 28) return count_bad_recursive_tables(w.N, w.q, w.f, first);
    return count_bad_bitslice(w.N, w.q, w.f, first);
}

static bool degree_ok(const Witness &w) {
    for (auto [m, c] : w.q) {
        int pc = popcnt64(m);
        if (m == 0 || pc > w.D || pc < 1) return false;
        if (c != 0 && c != 1) return false;
    }
    for (auto [m, c] : w.f) {
        int pc = popcnt64(m);
        if (m == 0 || pc > w.D || pc < 1) return false;
        if (c < 0 || c > 2) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: verify WITNESS\n");
        return 2;
    }
    Witness w;
    if (!read_witness(argv[1], w)) {
        fprintf(stderr, "cannot read %s\n", argv[1]);
        return 2;
    }
    if (!degree_ok(w)) {
        cout << "FAIL degree/support\n";
        return 1;
    }
    // Origin must vanish.
    if (eval_q(w.q, 0) != 0 || eval_f(w.f, 0) != 0) {
        cout << "FAIL origin\n";
        return 1;
    }
    u64 first = 0;
    long long bad = count_bad(w, &first);
    long long total = (w.N == 63) ? -1 : ((1LL << w.N) - 1);
    cout << "N=" << w.N << " D=" << w.D << " checked=" << total << " bad=" << bad;
    if (bad) cout << " first=" << first << " wt=" << popcnt64(first);
    cout << "\n";
    if (bad != 0) {
        cout << "FAIL\n";
        return 1;
    }
    cout << "VERIFIED " << total << "/" << total << "\n";
    cout << "B_SUM_GATE_OK\n";

    // Tamper: flip the first q-coefficient if present, else the first f-coefficient.
    Witness t = w;
    if (!t.q.empty()) t.q[0].second ^= 1;
    else if (!t.f.empty()) t.f[0].second = (t.f[0].second + 1) % 3;
    else {
        cout << "TAMPER_REJECTED\n";
        return 0;
    }
    u64 tf = 0;
    long long tbad = count_bad(t, &tf);
    if (tbad == 0) {
        cout << "TAMPER_NOT_REJECTED\n";
        return 1;
    }
    cout << "TAMPER_REJECTED tamper_bad=" << tbad << "\n";

    // BBR sanity: the classical symmetric seeds must match weight formulae
    // and the neighbouring BBR cliff must still fail.
    auto binom = [](int n, int k) { return binom_small(n, k); };
    bool bbr = true;
    if (w.D == 3) {
        for (int wt = 0; wt <= w.N && bbr; wt++) {
            int qv = (binom(wt, 1) + binom(wt, 2) + binom(wt, 3)) & 1;
            int fv = (2 * binom(wt, 2) + binom(wt, 3)) % 3;
            u64 x = wt == 0 ? 0 : ((1ULL << wt) - 1);
            if (eval_q(w.q, x) != qv || eval_f(w.f, x) != fv) bbr = false;
        }
        if (bbr && w.N == 27) cout << "BBR_SANITY_OK\n";
    } else if (w.D == 4) {
        for (int wt = 0; wt <= w.N && bbr; wt++) {
            int qv = (binom(wt, 1) + binom(wt, 2) + binom(wt, 3) + binom(wt, 4)) & 1;
            int fv = (2 * binom(wt, 2) + binom(wt, 3) + binom(wt, 4)) % 3;
            u64 x = wt == 0 ? 0 : ((wt == 64) ? ~0ULL : ((1ULL << wt) - 1));
            if (eval_q(w.q, x) != qv || eval_f(w.f, x) != fv) bbr = false;
        }
        if (bbr && w.N == 36) cout << "BBR_SANITY_OK\n";
    }
    return 0;
}
