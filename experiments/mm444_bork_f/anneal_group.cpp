// Group-invariant annealing for C5, C5 x Z2, and D5, with full flattening.
#include "f16.hpp"

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>

using namespace f16;

struct Term { uint16_t u, v, w; };

static Action ACT;
static uint16_t INV[1 << 16];
static uint16_t TR[1 << 16];

// Optional extra involution. mode: 0 = C5 only, 1 = C5 x Z2, 2 = D5.
static int MODE = 0;
static uint16_t ZP = 4958, ZQ = 4958, ZR = 4958;
static uint16_t JMAT = 29802;

static Term actP(Term t, uint16_t P) {
    uint16_t Pt = TR[P];
    return {mmul(mmul(INV[Pt], t.u), Pt), mmul(mmul(INV[Pt], t.v), Pt), mmul(mmul(P, t.w), INV[P])};
}

static Term z2(Term t) {
    // sigma0 then sandwich(ZP,ZQ,ZR): verified commuting involution.
    Term s{TR[t.v], TR[t.u], TR[t.w]};
    return {
        mmul(mmul(INV[TR[ZP]], s.u), TR[ZQ]),
        mmul(mmul(INV[TR[ZQ]], s.v), TR[ZR]),
        mmul(mmul(ZP, s.w), INV[ZR]),
    };
}

static bool eq(Term a, Term b) { return a.u == b.u && a.v == b.v && a.w == b.w; }

static std::vector<Term> orbit(Term t) {
    std::vector<Term> out{t};
    auto push = [&](Term x) {
        for (auto y : out) if (eq(y, x)) return;
        out.push_back(x);
    };
    for (size_t i = 0; i < out.size(); i++) {
        push(actP(out[i], ACT.T));
        if (MODE == 1) push(z2(out[i]));
        if (MODE == 2) push(actP(out[i], JMAT));
    }
    return out;
}

static int span_rank(const std::vector<uint16_t>& mats) {
    uint16_t basis[16] = {};
    int r = 0;
    for (uint16_t v : mats) {
        for (int b = 15; b >= 0 && v; b--) {
            if (((v >> b) & 1) == 0) continue;
            if (basis[b]) v ^= basis[b];
            else { basis[b] = v; r++; break; }
        }
    }
    return r;
}

static int residual(const std::vector<Term>& terms) {
    int bad = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                for (int l = 0; l < 4; l++)
                    for (int p = 0; p < 4; p++)
                        for (int q = 0; q < 4; q++) {
                            int target = (j == k && i == p && l == q) ? 1 : 0;
                            int s = 0;
                            for (auto t : terms) {
                                s ^= ((t.u >> (4 * i + j)) & 1) & ((t.v >> (4 * k + l)) & 1) &
                                     ((t.w >> (4 * p + q)) & 1);
                            }
                            if (s != target) bad++;
                        }
    return bad;
}

static int flattening_ok(const std::vector<Term>& terms) {
    std::vector<uint16_t> U, V, W;
    for (auto t : terms) {
        if (!t.u || !t.v || !t.w) return 0;
        U.push_back(t.u); V.push_back(t.v); W.push_back(t.w);
    }
    return span_rank(U) == 16 && span_rank(V) == 16 && span_rank(W) == 16;
}

static uint16_t rand_nz(std::mt19937& rng) {
    return (uint16_t)std::uniform_int_distribution<int>(1, 65535)(rng);
}

int main(int argc, char** argv) {
    for (int m = 0; m < (1 << 16); m++) TR[m] = mtrans((uint16_t)m);
    for (int m = 1; m < (1 << 16); m++) {
        try { INV[m] = minv((uint16_t)m); } catch (...) { INV[m] = 0; }
    }
    MODE = argc > 1 ? atoi(argv[1]) : 0;
    int target = argc > 2 ? atoi(argv[2]) : 46;
    int steps = argc > 3 ? atoi(argv[3]) : 200000;
    uint32_t seed = argc > 4 ? (uint32_t)atoi(argv[4]) : 1;
    const char* logpath = argc > 5 ? argv[5] : "logs/anneal_group.jsonl";

    std::mt19937 rng(seed);
    std::vector<Term> reps, terms;
    auto rebuild = [&]() {
        terms.clear();
        for (Term r : reps) {
            auto o = orbit(r);
            terms.insert(terms.end(), o.begin(), o.end());
        }
    };

    bool seeded = false;
    // Collect group-fixed terms so rank 46 can be filled exactly.
    std::vector<Term> fixed_pool;
    for (int ui = 1; ui < 16; ui++)
        for (int vi = 1; vi < 16; vi++)
            for (int wi = 1; wi < 16; wi++) {
                Term t{ACT.UV[ui], ACT.UV[vi], ACT.K[wi]};
                if (orbit(t).size() == 1) fixed_pool.push_back(t);
            }
    fprintf(stderr, "mode %d fixed pool %zu\n", MODE, fixed_pool.size());
    for (int attempt = 0; attempt < 4000 && !seeded; attempt++) {
        reps.clear();
        std::vector<Term> pool = fixed_pool;
        std::shuffle(pool.begin(), pool.end(), rng);
        // Fill with as many size-10 orbits as fit, then fixed terms.
        int tens = 0;
        int want_tens = target / 10;
        for (int guard = 0; guard < 20000 && tens < want_tens; guard++) {
            Term t{rand_nz(rng), rand_nz(rng), rand_nz(rng)};
            if ((int)orbit(t).size() == 10) {
                reps.push_back(t);
                tens++;
            }
        }
        rebuild();
        int need = target - (int)terms.size();
        if (need < 0 || need > (int)pool.size()) continue;
        for (int i = 0; i < need; i++) reps.push_back(pool[i]);
        rebuild();
        if ((int)terms.size() == target && flattening_ok(terms)) seeded = true;
    }
    if (!seeded) {
        fprintf(stderr, "seed failed mode %d size %zu\n", MODE, terms.size());
        return 2;
    }

    int cur_bad = residual(terms);
    int best_bad = cur_bad;
    auto best = terms;
    std::uniform_real_distribution<double> unif(0.0, 1.0);
    double temp = 6.0;
    FILE* log = fopen(logpath, "w");
    fprintf(stderr, "mode %d seed residual %d terms %zu\n", MODE, cur_bad, terms.size());
    for (int step = 0; step < steps; step++) {
        auto next = reps;
        if (next.empty()) break;
        int oi = (int)(rng() % next.size());
        // Do not destroy a size-1 fixed representative by a random bit flip
        // that leaves the fixed field; allow it, the orbit rebuild will tell.
        int bit = (int)(rng() % 16);
        int slot = (int)(rng() % 3);
        if ((rng() & 3) == 0) next[oi] = {rand_nz(rng), rand_nz(rng), rand_nz(rng)};
        else if (slot == 0) next[oi].u ^= (uint16_t)(1u << bit);
        else if (slot == 1) next[oi].v ^= (uint16_t)(1u << bit);
        else next[oi].w ^= (uint16_t)(1u << bit);
        std::vector<Term> nt;
        bool badrep = false;
        for (Term r : next) {
            if (!r.u || !r.v || !r.w) { badrep = true; break; }
            auto o = orbit(r);
            nt.insert(nt.end(), o.begin(), o.end());
        }
        if (badrep || (int)nt.size() != target || !flattening_ok(nt)) continue;
        int nb = residual(nt);
        int delta = nb - cur_bad;
        if (delta <= 0 || unif(rng) < std::exp(-delta / temp)) {
            reps = next;
            terms = nt;
            cur_bad = nb;
            if (nb < best_bad) {
                best_bad = nb;
                best = nt;
                fprintf(log, "{\"step\":%d,\"best\":%d}\n", step, best_bad);
                fflush(log);
            }
        }
        temp *= 0.9999;
        if (temp < 0.04) temp = 0.04;
        if (best_bad == 0) break;
    }
    fprintf(log, "{\"done\":1,\"best\":%d,\"mode\":%d,\"rank\":%d,\"seed\":%u}\n",
            best_bad, MODE, target, seed);
    fclose(log);
    char cert[128];
    snprintf(cert, sizeof(cert), "certs/anneal_mode%d_best.txt", MODE);
    FILE* cf = fopen(cert, "w");
    for (auto t : best) fprintf(cf, "%u %u %u\n", t.u, t.v, t.w);
    fclose(cf);
    printf("mode %d best_residual %d rank %d\n", MODE, best_bad, target);
    return 0;
}
