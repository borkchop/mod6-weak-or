// Wave 30D: non-symmetric extra-variable perturbations of standing
// two-block / symmetric mod-6 weak-OR witnesses.
// Compile: g++ -O3 -march=native -fopenmp -o perturb_search perturb_search.cpp
//
// Extra variables are treated individually. Original swap blocks stay
// symmetric. Cross monomials mix extra bits with block elementary
// polynomials, degree at most d.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using Clock = std::chrono::steady_clock;

static double now_sec() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

static int C2(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    return ((k & n) == k) ? 1 : 0;
}

static int C3tab[96][16];

static void init_c3() {
    for (int n = 0; n < 96; ++n) {
        C3tab[n][0] = 1;
        for (int k = 1; k < 16; ++k) C3tab[n][k] = 0;
        for (int i = 1; i <= n; ++i) {
            for (int k = std::min(i, 15); k >= 1; --k) {
                C3tab[i][k] = (C3tab[i - 1][k] + C3tab[i - 1][k - 1]) % 3;
            }
            C3tab[i][0] = 1;
        }
    }
}

static int C3(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (n < 96 && k < 16) return C3tab[n][k];
    int r = 1;
    while (n > 0 || k > 0) {
        int ni = n % 3, ki = k % 3;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; ++i) c = c * (ni - i) / (i + 1);
        r = (r * (c % 3)) % 3;
        n /= 3;
        k /= 3;
    }
    return r;
}

struct Mono {
    int extra = 0;
    int e[4] = {0, 0, 0, 0};
    int deg = 0;
};

struct State {
    int w[4] = {0, 0, 0, 0};
    int mask = 0;
    bool origin = false;
};

struct Instance {
    int d = 0;
    int B = 0;
    int sizes[4] = {0, 0, 0, 0};
    int kextra = 0;
    int N = 0;
    std::vector<Mono> monos;
    std::vector<State> states;
    std::vector<uint8_t> val2;  // [state * M + mono]
    std::vector<uint8_t> val3;
    int M = 0;
    int S = 0;
};

static void enumerate_block_degrees(int B, const int sizes[4], int maxdeg,
                                    std::vector<std::vector<int>>& out) {
    std::vector<int> cur(B, 0);
    std::function<void(int, int)> rec = [&](int idx, int left) {
        if (idx == B) {
            out.push_back(cur);
            return;
        }
        int cap = std::min(sizes[idx], left);
        for (int v = 0; v <= cap; ++v) {
            cur[idx] = v;
            rec(idx + 1, left - v);
        }
    };
    rec(0, maxdeg);
}

static Instance build_instance(int d, int B, const int sizes[4], int kextra) {
    Instance I;
    I.d = d;
    I.B = B;
    I.kextra = kextra;
    I.N = kextra;
    for (int b = 0; b < B; ++b) {
        I.sizes[b] = sizes[b];
        I.N += sizes[b];
    }
    int nmask = 1 << kextra;
    for (int extra = 0; extra < nmask; ++extra) {
        int pc = __builtin_popcount((unsigned)extra);
        if (pc > d) continue;
        std::vector<std::vector<int>> degs;
        enumerate_block_degrees(B, sizes, d - pc, degs);
        for (auto& e : degs) {
            int s = pc;
            for (int b = 0; b < B; ++b) s += e[b];
            if (s < 1 || s > d) continue;
            Mono m;
            m.extra = extra;
            m.deg = s;
            for (int b = 0; b < B; ++b) m.e[b] = e[b];
            I.monos.push_back(m);
        }
    }
    I.M = (int)I.monos.size();

    std::vector<int> w(B, 0);
    std::function<void(int)> recs = [&](int idx) {
        if (idx == B) {
            for (int mask = 0; mask < nmask; ++mask) {
                State st;
                st.mask = mask;
                st.origin = (mask == 0);
                for (int b = 0; b < B; ++b) {
                    st.w[b] = w[b];
                    if (w[b] != 0) st.origin = false;
                }
                I.states.push_back(st);
            }
            return;
        }
        for (int v = 0; v <= sizes[idx]; ++v) {
            w[idx] = v;
            recs(idx + 1);
        }
    };
    recs(0);
    I.S = (int)I.states.size();
    I.val2.assign((size_t)I.S * I.M, 0);
    I.val3.assign((size_t)I.S * I.M, 0);
    for (int s = 0; s < I.S; ++s) {
        const State& st = I.states[s];
        for (int m = 0; m < I.M; ++m) {
            const Mono& mo = I.monos[m];
            uint8_t v2 = 1, v3 = 1;
            if ((mo.extra & st.mask) != mo.extra) {
                v2 = 0;
                v3 = 0;
            } else {
                for (int b = 0; b < B; ++b) {
                    v2 = (uint8_t)(v2 & C2(st.w[b], mo.e[b]));
                    v3 = (uint8_t)((v3 * C3(st.w[b], mo.e[b])) % 3);
                    if (!v2 && !v3) break;
                }
            }
            I.val2[(size_t)s * I.M + m] = v2;
            I.val3[(size_t)s * I.M + m] = v3;
        }
    }
    return I;
}

struct Coeff {
    std::vector<uint8_t> q;
    std::vector<uint8_t> f;
};

static void eval_all(const Instance& I, const Coeff& c, std::vector<uint8_t>& qv,
                     std::vector<uint8_t>& fv) {
    qv.assign(I.S, 0);
    fv.assign(I.S, 0);
    for (int s = 0; s < I.S; ++s) {
        int q = 0, f = 0;
        const uint8_t* v2 = &I.val2[(size_t)s * I.M];
        const uint8_t* v3 = &I.val3[(size_t)s * I.M];
        for (int m = 0; m < I.M; ++m) {
            if (c.q[m] && v2[m]) q ^= 1;
            if (c.f[m] && v3[m]) f += c.f[m] * v3[m];
        }
        qv[s] = (uint8_t)q;
        fv[s] = (uint8_t)(f % 3);
    }
}

static int orbit_bad(const Instance& I, const std::vector<uint8_t>& qv,
                     const std::vector<uint8_t>& fv) {
    int bad = 0;
    for (int s = 0; s < I.S; ++s) {
        if (I.states[s].origin) continue;
        if (qv[s] == 0 && fv[s] == 0) ++bad;
    }
    return bad;
}

static int degree_of(const Instance& I, const std::vector<uint8_t>& c, int p) {
    int d = 0;
    for (int m = 0; m < I.M; ++m)
        if (c[m] % p) d = std::max(d, I.monos[m].deg);
    return d;
}

// Standing witnesses -------------------------------------------------------

static const int types6[][2] = {
    {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {1, 0}, {1, 1},
    {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 0}, {2, 1}, {2, 2}, {2, 3},
    {2, 4}, {3, 0}, {3, 1}, {3, 2}, {3, 3}, {4, 0}, {4, 1}, {4, 2}};
static const int q6[] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0,
                         1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1};
static const int f6[] = {1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1,
                         2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0};

static const int types7[][2] = {
    {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 0}, {1, 1},
    {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}, {2, 0}, {2, 1}, {2, 2}, {2, 3},
    {2, 4}, {2, 5}, {3, 0}, {3, 1}, {3, 2}, {3, 3}, {3, 4}, {4, 0}, {4, 1},
    {4, 2}, {4, 3}, {5, 0}, {5, 1}, {5, 2}, {6, 0}, {6, 1}};
static const int q7[] = {1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1,
                         0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0};
static const int f7[] = {2, 0, 1, 2, 2, 2, 1, 1, 2, 2, 0, 0, 1, 0, 0, 2, 0,
                         1, 2, 1, 1, 1, 0, 0, 0, 2, 2, 0, 0, 1, 1, 0, 2, 2};

static Coeff seed_symmetric_d5(const Instance& I) {
    Coeff c;
    c.q.assign(I.M, 0);
    c.f.assign(I.M, 0);
    const int fq[6] = {0, 1, 1, 1, 1, 1};
    const int ff[6] = {0, 1, 0, 1, 2, 1};
    for (int m = 0; m < I.M; ++m) {
        if (I.monos[m].extra != 0) continue;
        int e = I.monos[m].e[0];
        if (e >= 1 && e <= 5) {
            c.q[m] = (uint8_t)fq[e];
            c.f[m] = (uint8_t)ff[e];
        }
    }
    return c;
}

static Coeff seed_twoblock(const Instance& I, const int types[][2], const int* q,
                           const int* f, int nt) {
    Coeff c;
    c.q.assign(I.M, 0);
    c.f.assign(I.M, 0);
    for (int m = 0; m < I.M; ++m) {
        if (I.monos[m].extra != 0) continue;
        int i = I.monos[m].e[0], j = I.monos[m].e[1];
        for (int t = 0; t < nt; ++t) {
            if (types[t][0] == i && types[t][1] == j) {
                c.q[m] = (uint8_t)q[t];
                c.f[m] = (uint8_t)f[t];
                break;
            }
        }
    }
    return c;
}

static Coeff seed_for(int d, const Instance& I) {
    if (d == 5) return seed_symmetric_d5(I);
    if (d == 6) return seed_twoblock(I, types6, q6, f6, 24);
    return seed_twoblock(I, types7, q7, f7, 34);
}

static void dump_witness(const std::string& path, int d, const Instance& I,
                         const Coeff& c) {
    std::ofstream out(path);
    out << "{\n  \"d\": " << d << ",\n  \"N\": " << I.N << ",\n  \"blocks\": [";
    for (int b = 0; b < I.B; ++b) {
        if (b) out << ", ";
        out << I.sizes[b];
    }
    out << "],\n  \"n_free\": " << I.kextra << ",\n  \"monos\": [\n";
    for (int m = 0; m < I.M; ++m) {
        out << "    {\"extra\": " << I.monos[m].extra << ", \"e\": [";
        for (int b = 0; b < I.B; ++b) {
            if (b) out << ", ";
            out << I.monos[m].e[b];
        }
        out << "]}";
        if (m + 1 < I.M) out << ",";
        out << "\n";
    }
    out << "  ],\n  \"q\": [";
    for (int m = 0; m < I.M; ++m) {
        if (m) out << ", ";
        out << (int)c.q[m];
    }
    out << "],\n  \"f\": [";
    for (int m = 0; m < I.M; ++m) {
        if (m) out << ", ";
        out << (int)c.f[m];
    }
    out << "]\n}\n";
}

// Tabu / memetic -----------------------------------------------------------

struct SearchBest {
    int bad = 1 << 30;
    Coeff c;
};

static void apply_q_flip(const Instance& I, std::vector<uint8_t>& qv, int m) {
    for (int s = 0; s < I.S; ++s)
        if (I.val2[(size_t)s * I.M + m]) qv[s] ^= 1;
}

static void apply_f_change(const Instance& I, std::vector<uint8_t>& fv, int m, int newv,
                           int oldv) {
    int diff = (newv - oldv) % 3;
    if (diff < 0) diff += 3;
    if (diff == 0) return;
    for (int s = 0; s < I.S; ++s) {
        int v = I.val3[(size_t)s * I.M + m];
        if (v) fv[s] = (uint8_t)((fv[s] + diff * v) % 3);
    }
}

static SearchBest tabu_search(const Instance& I, Coeff start, int iters, uint64_t seed,
                              double deadline) {
    std::mt19937_64 rng(seed);
    Coeff c = start;
    std::vector<uint8_t> qv, fv;
    eval_all(I, c, qv, fv);
    int bad = orbit_bad(I, qv, fv);
    SearchBest best;
    best.bad = bad;
    best.c = c;
    int M = I.M;
    std::vector<int> tabu_q(M, 0);
    std::vector<int> tabu_f(M, 0);
    int tenure = 7 + (M % 11);
    for (int it = 1; it <= iters; ++it) {
        if (now_sec() > deadline) break;
        if (best.bad == 0) break;
        int best_kind = -1, best_m = -1, best_nv = -1;
        int best_delta = 1 << 30;
        int q_trials = M;
        int f_trials = M;
        std::vector<int> qidx(M), fidx(M);
        std::iota(qidx.begin(), qidx.end(), 0);
        std::iota(fidx.begin(), fidx.end(), 0);
        if (M > 80) {
            std::shuffle(qidx.begin(), qidx.end(), rng);
            std::shuffle(fidx.begin(), fidx.end(), rng);
            q_trials = 80;
            f_trials = 80;
        }
        for (int t = 0; t < q_trials; ++t) {
            int m = qidx[t];
            int delta = 0;
            for (int s = 0; s < I.S; ++s) {
                if (!I.val2[(size_t)s * I.M + m] || I.states[s].origin) continue;
                bool was = (qv[s] == 0 && fv[s] == 0);
                uint8_t nq = qv[s] ^ 1;
                bool now = (nq == 0 && fv[s] == 0);
                if (was != now) delta += now ? 1 : -1;
            }
            bool is_tabu = tabu_q[m] > it;
            if (is_tabu && bad + delta >= best.bad) continue;
            if (delta < best_delta || (delta == best_delta && (rng() & 1))) {
                best_delta = delta;
                best_kind = 0;
                best_m = m;
            }
        }
        for (int t = 0; t < f_trials; ++t) {
            int m = fidx[t];
            int oldv = c.f[m];
            for (int nv = 0; nv < 3; ++nv) {
                if (nv == oldv) continue;
                int diff = (nv - oldv) % 3;
                if (diff < 0) diff += 3;
                int delta = 0;
                for (int s = 0; s < I.S; ++s) {
                    int v = I.val3[(size_t)s * I.M + m];
                    if (!v || I.states[s].origin) continue;
                    bool was = (qv[s] == 0 && fv[s] == 0);
                    uint8_t nf = (uint8_t)((fv[s] + diff * v) % 3);
                    bool now = (qv[s] == 0 && nf == 0);
                    if (was != now) delta += now ? 1 : -1;
                }
                bool is_tabu = tabu_f[m] > it;
                if (is_tabu && bad + delta >= best.bad) continue;
                if (delta < best_delta || (delta == best_delta && (rng() & 1))) {
                    best_delta = delta;
                    best_kind = 1;
                    best_m = m;
                    best_nv = nv;
                }
            }
        }
        if (best_kind < 0) {
            int m = (int)(rng() % M);
            c.q[m] ^= 1;
            tabu_q[m] = it + tenure;
            eval_all(I, c, qv, fv);
            bad = orbit_bad(I, qv, fv);
            continue;
        }
        if (best_kind == 0) {
            apply_q_flip(I, qv, best_m);
            c.q[best_m] ^= 1;
            tabu_q[best_m] = it + tenure;
        } else {
            int oldv = c.f[best_m];
            apply_f_change(I, fv, best_m, best_nv, oldv);
            c.f[best_m] = (uint8_t)best_nv;
            tabu_f[best_m] = it + tenure;
        }
        bad += best_delta;
        if (bad < best.bad) {
            best.bad = bad;
            best.c = c;
        }
        if ((it % 40) == 0) {
            eval_all(I, c, qv, fv);
            bad = orbit_bad(I, qv, fv);
            if (bad > best.bad + 4) {
                c = best.c;
                eval_all(I, c, qv, fv);
                bad = orbit_bad(I, qv, fv);
                int m = (int)(rng() % M);
                if (rng() & 1)
                    c.q[m] ^= 1;
                else
                    c.f[m] = (uint8_t)((c.f[m] + 1 + (rng() % 2)) % 3);
                eval_all(I, c, qv, fv);
                bad = orbit_bad(I, qv, fv);
            }
        }
    }
    eval_all(I, best.c, qv, fv);
    best.bad = orbit_bad(I, qv, fv);
    return best;
}

static Coeff random_coeff(const Instance& I, std::mt19937_64& rng, const Coeff* seed) {
    Coeff c;
    c.q.assign(I.M, 0);
    c.f.assign(I.M, 0);
    for (int m = 0; m < I.M; ++m) {
        if (seed && (rng() % 100) < 70) {
            c.q[m] = seed->q[m];
            c.f[m] = seed->f[m];
            if (I.monos[m].extra && (rng() % 100) < 35) {
                c.q[m] = (uint8_t)(rng() & 1);
                c.f[m] = (uint8_t)(rng() % 3);
            }
        } else {
            c.q[m] = (uint8_t)(rng() & 1);
            c.f[m] = (uint8_t)(rng() % 3);
        }
    }
    return c;
}

static SearchBest memetic(const Instance& I, const Coeff& seed, double deadline,
                          uint64_t seed0) {
    SearchBest global;
    global.c = seed;
    std::vector<uint8_t> qv, fv;
    eval_all(I, seed, qv, fv);
    global.bad = orbit_bad(I, qv, fv);

    const int POP = 8;
    std::vector<Coeff> pop(POP);
    std::mt19937_64 rng(seed0);
    pop[0] = seed;
    for (int i = 1; i < POP; ++i) pop[i] = random_coeff(I, rng, &seed);

#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        std::mt19937_64 trng(seed0 + 1009 * (tid + 1));
        while (now_sec() < deadline && global.bad != 0) {
            int idx = (int)(trng() % POP);
            Coeff start;
#ifdef _OPENMP
#pragma omp critical
#endif
            { start = pop[idx]; }
            if ((trng() & 3) == 0) {
                Coeff other;
#ifdef _OPENMP
#pragma omp critical
#endif
                { other = pop[(idx + 1 + tid) % POP]; }
                for (int m = 0; m < I.M; ++m) {
                    if (trng() & 1) start.q[m] = other.q[m];
                    if (trng() & 1) start.f[m] = other.f[m];
                }
            }
            SearchBest loc = tabu_search(I, start, 80, seed0 + 17 * tid + (uint64_t)(trng()),
                                         deadline);
#ifdef _OPENMP
#pragma omp critical
#endif
            {
                pop[idx] = loc.c;
                if (loc.bad < global.bad) {
                    global = loc;
                    std::printf("    memetic improve N=%d orbit_bad=%d\n", I.N, global.bad);
                    std::fflush(stdout);
                }
            }
        }
    }
    return global;
}

// CEGAR / SAT --------------------------------------------------------------

struct CNF {
    int nvars = 0;
    std::vector<std::vector<int>> cls;
    int new_var() { return ++nvars; }
    void add(std::vector<int> c) { cls.push_back(std::move(c)); }
    void add2(int a, int b) { add({a, b}); }
    void add3(int a, int b, int c) { add({a, b, c}); }
};

static int encode_xor(CNF& cnf, const std::vector<int>& lits, int out_true_lit_unused) {
    (void)out_true_lit_unused;
    if (lits.empty()) {
        int z = cnf.new_var();
        cnf.add({-z});
        return z;
    }
    if (lits.size() == 1) return lits[0];
    int acc = lits[0];
    for (size_t i = 1; i < lits.size(); ++i) {
        int nxt = cnf.new_var();
        int b = lits[i];
        // nxt <=> acc XOR b
        cnf.add({-nxt, -acc, -b});
        cnf.add({-nxt, acc, b});
        cnf.add({nxt, -acc, b});
        cnf.add({nxt, acc, -b});
        acc = nxt;
    }
    return acc;
}

static int encode_and(CNF& cnf, int a, int b) {
    int z = cnf.new_var();
    cnf.add({-z, a});
    cnf.add({-z, b});
    cnf.add({z, -a, -b});
    return z;
}

static int encode_or(CNF& cnf, int a, int b) {
    int z = cnf.new_var();
    cnf.add({z, -a});
    cnf.add({z, -b});
    cnf.add({-z, a, b});
    return z;
}

static int encode_or3(CNF& cnf, int a, int b, int c) {
    return encode_or(cnf, encode_or(cnf, a, b), c);
}

static void encode_state(CNF& cnf, const Instance& I, int s, const std::vector<int>& Q,
                         const std::vector<int>& F0, const std::vector<int>& F1,
                         const std::vector<int>& F2) {
    std::vector<int> qbits;
    for (int m = 0; m < I.M; ++m)
        if (I.val2[(size_t)s * I.M + m]) qbits.push_back(Q[m]);
    int qv = encode_xor(cnf, qbits, 0);

    // running one-hot sum mod 3; constants for start: S0=true
    int S0 = cnf.new_var();
    int S1 = cnf.new_var();
    int S2 = cnf.new_var();
    cnf.add({S0});
    cnf.add({-S1});
    cnf.add({-S2});
    for (int m = 0; m < I.M; ++m) {
        int v = I.val3[(size_t)s * I.M + m];
        if (!v) continue;
        int T0 = F0[m];
        int T1 = (v == 1) ? F1[m] : F2[m];
        int T2 = (v == 1) ? F2[m] : F1[m];
        int n0 = encode_or3(cnf, encode_and(cnf, S0, T0), encode_and(cnf, S1, T2),
                            encode_and(cnf, S2, T1));
        int n1 = encode_or3(cnf, encode_and(cnf, S0, T1), encode_and(cnf, S1, T0),
                            encode_and(cnf, S2, T2));
        int n2 = encode_or3(cnf, encode_and(cnf, S0, T2), encode_and(cnf, S1, T1),
                            encode_and(cnf, S2, T0));
        S0 = n0;
        S1 = n1;
        S2 = n2;
    }
    int fnz = encode_or(cnf, S1, S2);
    cnf.add({qv, fnz});
}

static bool write_cnf(const std::string& path, const CNF& cnf) {
    std::ofstream out(path);
    if (!out) return false;
    out << "p cnf " << cnf.nvars << " " << cnf.cls.size() << "\n";
    for (auto& cl : cnf.cls) {
        for (int lit : cl) out << lit << " ";
        out << "0\n";
    }
    return true;
}

static int run_solver(const std::string& solver, const std::string& cnf,
                      const std::string& outp, int seconds) {
    std::ostringstream cmd;
    if (solver.find("kissat") != std::string::npos)
        cmd << solver << " --time=" << seconds << " " << cnf << " > " << outp << " 2>/dev/null";
    else
        cmd << solver << " -t " << seconds << " " << cnf << " > " << outp << " 2>/dev/null";
    int rc = std::system(cmd.str().c_str());
    (void)rc;
    std::ifstream in(outp);
    std::string line;
    int status = 0;  // 0 unknown, 10 sat, 20 unsat
    while (std::getline(in, line)) {
        if (line.rfind("s SATISFIABLE", 0) == 0) status = 10;
        if (line.rfind("s UNSATISFIABLE", 0) == 0) status = 20;
    }
    return status;
}

static bool parse_model(const std::string& outp, std::vector<int>& assign) {
    std::ifstream in(outp);
    std::string tok;
    assign.assign(assign.size(), 0);
    bool seen = false;
    while (in >> tok) {
        if (tok == "v") {
            seen = true;
            continue;
        }
        if (!seen) continue;
        int lit = std::atoi(tok.c_str());
        if (lit == 0) continue;
        int v = std::abs(lit);
        if (v >= (int)assign.size()) assign.resize(v + 1, 0);
        assign[v] = lit > 0 ? 1 : -1;
    }
    return seen;
}

static SearchBest cegar_sat(const Instance& I, const Coeff& seed, double deadline,
                            const std::string& cadical, const std::string& kissat,
                            const std::string& workdir) {
    SearchBest best;
    std::vector<uint8_t> qv, fv;
    eval_all(I, seed, qv, fv);
    best.bad = orbit_bad(I, qv, fv);
    best.c = seed;

    std::vector<int> working;
    if (I.S <= 900) {
        for (int s = 0; s < I.S; ++s)
            if (!I.states[s].origin) working.push_back(s);
    } else {
        for (int s = 0; s < I.S; ++s) {
            if (I.states[s].origin) continue;
            if (qv[s] == 0 && fv[s] == 0) working.push_back(s);
        }
        for (int s = 0; s < I.S && (int)working.size() < 64; s += std::max(1, I.S / 64)) {
            if (!I.states[s].origin) working.push_back(s);
        }
    }
    std::sort(working.begin(), working.end());
    working.erase(std::unique(working.begin(), working.end()), working.end());

    int round = 0;
    while (now_sec() < deadline) {
        ++round;
        CNF cnf;
        std::vector<int> Q(I.M), F0(I.M), F1(I.M), F2(I.M);
        for (int m = 0; m < I.M; ++m) {
            Q[m] = cnf.new_var();
            F0[m] = cnf.new_var();
            F1[m] = cnf.new_var();
            F2[m] = cnf.new_var();
            cnf.add({F0[m], F1[m], F2[m]});
            cnf.add2(-F0[m], -F1[m]);
            cnf.add2(-F0[m], -F2[m]);
            cnf.add2(-F1[m], -F2[m]);
        }
        for (int s : working) encode_state(cnf, I, s, Q, F0, F1, F2);

        std::string cnf_path = workdir + "/cegar.cnf";
        std::string out_path = workdir + "/cegar.out";
        write_cnf(cnf_path, cnf);
        int remain = std::max(1, (int)(deadline - now_sec()));
        int slice = (working.size() + 1 >= (size_t)I.S) ? remain : std::min(remain, 8);
        const std::string& solver = (round % 2) ? cadical : kissat;
        int st = run_solver(solver, cnf_path, out_path, slice);
        std::printf("    CEGAR round %d working=%zu solver=%s status=%d\n", round,
                    working.size(), solver.c_str(), st);
        std::fflush(stdout);
        if (st == 20) {
            std::printf("    CEGAR UNSAT on working set of %zu states\n", working.size());
            best.bad = -1;  // unsat flag for this ansatz
            return best;
        }
        if (st != 10) break;
        std::vector<int> assign(cnf.nvars + 1, 0);
        if (!parse_model(out_path, assign)) break;
        Coeff c;
        c.q.assign(I.M, 0);
        c.f.assign(I.M, 0);
        for (int m = 0; m < I.M; ++m) {
            c.q[m] = assign[Q[m]] > 0 ? 1 : 0;
            if (assign[F1[m]] > 0) c.f[m] = 1;
            else if (assign[F2[m]] > 0) c.f[m] = 2;
            else c.f[m] = 0;
        }
        eval_all(I, c, qv, fv);
        int bad = orbit_bad(I, qv, fv);
        if (bad < best.bad) {
            best.bad = bad;
            best.c = c;
        }
        if (bad == 0) return best;
        int added = 0;
        std::unordered_set<int> have(working.begin(), working.end());
        for (int s = 0; s < I.S; ++s) {
            if (I.states[s].origin) continue;
            if (qv[s] == 0 && fv[s] == 0 && !have.count(s)) {
                working.push_back(s);
                ++added;
            }
        }
        if (!added) break;
    }
    return best;
}

static bool self_test() {
    bool ok = true;
    {
        int sizes[4] = {53, 0, 0, 0};
        Instance I = build_instance(5, 1, sizes, 0);
        Coeff c = seed_symmetric_d5(I);
        std::vector<uint8_t> qv, fv;
        eval_all(I, c, qv, fv);
        int bad = orbit_bad(I, qv, fv);
        int dq = degree_of(I, c.q, 2), df = degree_of(I, c.f, 3);
        std::printf("SELF d=5 N=53 bad=%d deg=(%d,%d) q0=%d f0=%d M=%d S=%d\n",
                    bad, dq, df, qv[0], fv[0], I.M, I.S);
        if (bad != 0 || dq > 5 || df > 5) ok = false;
        // N=54 symmetric must fail
        int sizes2[4] = {54, 0, 0, 0};
        Instance J = build_instance(5, 1, sizes2, 0);
        Coeff c2 = seed_symmetric_d5(J);
        eval_all(J, c2, qv, fv);
        int bad2 = orbit_bad(J, qv, fv);
        std::printf("SELF d=5 N=54 symmetric pad bad=%d\n", bad2);
        if (bad2 == 0) ok = false;
    }
    {
        int sizes[4] = {4, 62, 0, 0};
        Instance I = build_instance(6, 2, sizes, 0);
        Coeff c = seed_for(6, I);
        std::vector<uint8_t> qv, fv;
        eval_all(I, c, qv, fv);
        int bad = orbit_bad(I, qv, fv);
        std::printf("SELF d=6 N=66 bad=%d deg=(%d,%d) M=%d S=%d\n", bad,
                    degree_of(I, c.q, 2), degree_of(I, c.f, 3), I.M, I.S);
        if (bad != 0) ok = false;
    }
    {
        int sizes[4] = {6, 71, 0, 0};
        Instance I = build_instance(7, 2, sizes, 0);
        Coeff c = seed_for(7, I);
        std::vector<uint8_t> qv, fv;
        eval_all(I, c, qv, fv);
        int bad = orbit_bad(I, qv, fv);
        std::printf("SELF d=7 N=77 bad=%d deg=(%d,%d) M=%d S=%d\n", bad,
                    degree_of(I, c.q, 2), degree_of(I, c.f, 3), I.M, I.S);
        if (bad != 0) ok = false;
    }
    std::printf(ok ? "SELF_TEST_OK\n" : "SELF_TEST_FAIL\n");
    return ok;
}

int main(int argc, char** argv) {
    init_c3();
    double tlimit = 170.0;
    std::string workdir = ".";
    std::string cadical = "/tmp/cadical/build/cadical";
    std::string kissat = "/tmp/kissat/build/kissat";
    bool test_only = false;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--seconds" && i + 1 < argc) tlimit = std::atof(argv[++i]);
        else if (a == "--workdir" && i + 1 < argc) workdir = argv[++i];
        else if (a == "--cadical" && i + 1 < argc) cadical = argv[++i];
        else if (a == "--kissat" && i + 1 < argc) kissat = argv[++i];
        else if (a == "--self-test") test_only = true;
    }
    if (!self_test()) return 2;
    if (test_only) return 0;

    double t0 = now_sec();
    double deadline_all = t0 + tlimit;
    std::ofstream tsv(workdir + "/perturb_results.tsv");
    tsv << "d\tk\tN\tM\tS\tbest_orbit_bad\tstatus\n";

    struct Target {
        int d, B, sizes[4], standing;
    };
    Target targets[] = {
        {5, 1, {53, 0, 0, 0}, 53},
        {6, 2, {4, 62, 0, 0}, 66},
        {7, 2, {6, 71, 0, 0}, 77},
    };

    bool capture = false;
    for (auto& tg : targets) {
        for (int k = 1; k <= 4; ++k) {
            if (now_sec() > deadline_all - 2) break;
            Instance I = build_instance(tg.d, tg.B, tg.sizes, k);
            Coeff seed = seed_for(tg.d, I);
            std::vector<uint8_t> qv, fv;
            eval_all(I, seed, qv, fv);
            int seed_bad = orbit_bad(I, qv, fv);
            std::printf("SEARCH d=%d k=%d N=%d M=%d S=%d seed_bad=%d\n", tg.d, k, I.N,
                        I.M, I.S, seed_bad);
            std::fflush(stdout);

            double remain = deadline_all - now_sec();
            double slice = std::min(remain / 3.0, 8.0);
            double local_deadline = now_sec() + slice;
            SearchBest best = memetic(I, seed, local_deadline, 0xC0FFEEULL + 100 * tg.d + k);
            std::printf("  memetic best orbit_bad=%d\n", best.bad);

            if (best.bad != 0 && now_sec() < deadline_all - 2) {
                double cegar_budget = (I.S <= 900) ? 18.0 : 10.0;
                double cegar_deadline = std::min(deadline_all, now_sec() + std::min(cegar_budget, deadline_all - now_sec()));
                SearchBest sat = cegar_sat(I, best.c, cegar_deadline, cadical, kissat, workdir);
                if (sat.bad == -1) {
                    std::printf("  CEGAR proved UNSAT for this extra-variable ansatz\n");
                    tsv << tg.d << "\t" << k << "\t" << I.N << "\t" << I.M << "\t" << I.S
                        << "\t" << best.bad << "\tUNSAT\n";
                    continue;
                }
                if (sat.bad < best.bad) best = sat;
                std::printf("  CEGAR best orbit_bad=%d\n", best.bad);
            }

            const char* status = "NO_HIT";
            if (best.bad == 0 && I.N > tg.standing) {
                status = "CAPTURE";
                capture = true;
                std::string path = workdir + "/capture_d" + std::to_string(tg.d) + "_N" +
                                   std::to_string(I.N) + ".json";
                dump_witness(path, tg.d, I, best.c);
                std::printf("CAPTURE d=%d N=%d written %s\n", tg.d, I.N, path.c_str());
            }
            tsv << tg.d << "\t" << k << "\t" << I.N << "\t" << I.M << "\t" << I.S << "\t"
                << best.bad << "\t" << status << "\n";
            tsv.flush();
        }
    }
    std::printf(capture ? "PERTURB_CAPTURE\n" : "PERTURB_NO_CAPTURE\n");
    return 0;
}
