// D5-equivariant annealing for <4,4,4> over GF(2).
// D5 = <T, J>, J^2 = I, J T J^{-1} = T^{-1}, J = 29802.
// Moves keep every flattening span at rank 16.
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
static const uint16_t JMAT = 29802;

static Term actP(Term t, uint16_t P) {
    uint16_t Pt = mtrans(P);
    uint16_t Pinv = INV[P];
    uint16_t Ptinv = INV[Pt];
    return {
        mmul(mmul(Ptinv, t.u), Pt),
        mmul(mmul(Ptinv, t.v), Pt),
        mmul(mmul(P, t.w), Pinv),
    };
}

static int span_rank(const std::vector<uint16_t>& mats) {
    uint16_t basis[16] = {};
    int r = 0;
    for (uint16_t v : mats) {
        for (int b = 15; b >= 0 && v; b--) {
            if (((v >> b) & 1) == 0) continue;
            if (basis[b]) v ^= basis[b];
            else {
                basis[b] = v;
                r++;
                break;
            }
        }
    }
    return r;
}

static std::vector<Term> orbit(Term t) {
    std::vector<Term> out;
    auto seen = [&](Term x) {
        for (auto y : out)
            if (y.u == x.u && y.v == x.v && y.w == x.w) return true;
        return false;
    };
    std::vector<Term> stack = {t};
    out.push_back(t);
    while (!stack.empty()) {
        Term cur = stack.back();
        stack.pop_back();
        for (uint16_t P : {ACT.T, JMAT}) {
            Term nxt = actP(cur, P);
            if (!seen(nxt)) {
                out.push_back(nxt);
                stack.push_back(nxt);
            }
        }
    }
    return out;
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
                                int ub = (t.u >> (4 * i + j)) & 1;
                                int vb = (t.v >> (4 * k + l)) & 1;
                                int wb = (t.w >> (4 * p + q)) & 1;
                                s ^= ub & vb & wb;
                            }
                            if (s != target) bad++;
                        }
    return bad;
}

static int flattening_ok(const std::vector<Term>& terms) {
    std::vector<uint16_t> U, V, W;
    for (auto t : terms) {
        if (!t.u || !t.v || !t.w) return 0;
        U.push_back(t.u);
        V.push_back(t.v);
        W.push_back(t.w);
    }
    return span_rank(U) == 16 && span_rank(V) == 16 && span_rank(W) == 16;
}

static uint16_t rand_nz(std::mt19937& rng) {
    return (uint16_t)std::uniform_int_distribution<int>(1, 65535)(rng);
}

int main(int argc, char** argv) {
    for (int m = 1; m < (1 << 16); m++) {
        try { INV[m] = minv((uint16_t)m); } catch (...) { INV[m] = 0; }
    }
    if (INV[JMAT] == 0 || mmul(JMAT, JMAT) != mid()) {
        fprintf(stderr, "J is not an involution\n");
        return 2;
    }
    int steps = argc > 1 ? atoi(argv[1]) : 200000;
    uint32_t seed = argc > 2 ? (uint32_t)atoi(argv[2]) : 1;
    const char* logpath = argc > 3 ? argv[3] : "logs/anneal_d5.jsonl";
    int target_rank = 46;

    std::mt19937 rng(seed);
    // Seed 46 = 4 size-10 orbits + 6 distinct D5-fixed terms.
    std::vector<Term> fixed_pool;
    for (int ui = 1; ui < 16; ui++)
        for (int vi = 1; vi < 16; vi++)
            for (int wi = 1; wi < 16; wi++) {
                Term t{ACT.UV[ui], ACT.UV[vi], ACT.K[wi]};
                Term tT = actP(t, ACT.T);
                Term tJ = actP(t, JMAT);
                if (tT.u == t.u && tT.v == t.v && tT.w == t.w &&
                    tJ.u == t.u && tJ.v == t.v && tJ.w == t.w)
                    fixed_pool.push_back(t);
            }
    fprintf(stderr, "D5 fixed pool %zu\n", fixed_pool.size());
    if (fixed_pool.size() < 6) return 2;

    std::vector<Term> reps;
    std::vector<Term> terms;
    auto rebuild = [&]() {
        terms.clear();
        for (Term r : reps) {
            auto o = orbit(r);
            terms.insert(terms.end(), o.begin(), o.end());
        }
    };
    bool seeded = false;
    for (int attempt = 0; attempt < 2000 && !seeded; attempt++) {
        reps.clear();
        std::vector<int> idx(fixed_pool.size());
        for (size_t i = 0; i < idx.size(); i++) idx[i] = (int)i;
        std::shuffle(idx.begin(), idx.end(), rng);
        for (int i = 0; i < 6; i++) reps.push_back(fixed_pool[idx[i]]);
        int tens = 0;
        for (int guard = 0; guard < 5000 && tens < 4; guard++) {
            Term t{rand_nz(rng), rand_nz(rng), rand_nz(rng)};
            if (orbit(t).size() == 10) {
                reps.push_back(t);
                tens++;
            }
        }
        rebuild();
        if ((int)terms.size() == target_rank && flattening_ok(terms)) seeded = true;
    }
    if (!seeded) {
        fprintf(stderr, "failed to seed a rank-%d D5 scheme, size %zu\n", target_rank, terms.size());
        return 2;
    }

    int cur_bad = residual(terms);
    int best_bad = cur_bad;
    auto best_terms = terms;
    auto best_reps = reps;
    std::uniform_real_distribution<double> unif(0.0, 1.0);
    double temp = 8.0;
    FILE* log = fopen(logpath, "w");
    fprintf(stderr, "D5 seed residual %d orbits %zu\n", cur_bad, reps.size());

    for (int step = 0; step < steps; step++) {
        auto next_reps = reps;
        int mv = rng() % 3;
        if (mv == 0 && !next_reps.empty()) {
            int oi = rng() % (int)next_reps.size();
            int bit = rng() % 16;
            int slot = rng() % 3;
            if (slot == 0) next_reps[oi].u ^= (uint16_t)(1u << bit);
            else if (slot == 1) next_reps[oi].v ^= (uint16_t)(1u << bit);
            else next_reps[oi].w ^= (uint16_t)(1u << bit);
        } else if (!next_reps.empty()) {
            int oi = rng() % (int)next_reps.size();
            next_reps[oi] = {rand_nz(rng), rand_nz(rng), rand_nz(rng)};
        }
        std::vector<Term> nt;
        for (Term r : next_reps) {
            if (!r.u || !r.v || !r.w) { nt.clear(); break; }
            auto o = orbit(r);
            nt.insert(nt.end(), o.begin(), o.end());
        }
        if ((int)nt.size() != target_rank) continue;
        if (!flattening_ok(nt)) continue;
        int nb = residual(nt);
        int delta = nb - cur_bad;
        if (delta <= 0 || unif(rng) < std::exp(-delta / temp)) {
            reps = next_reps;
            terms = nt;
            cur_bad = nb;
            if (nb < best_bad) {
                best_bad = nb;
                best_terms = nt;
                best_reps = next_reps;
                fprintf(log, "{\"step\":%d,\"best\":%d}\n", step, best_bad);
                fflush(log);
                fprintf(stderr, "step %d best %d\n", step, best_bad);
            }
        }
        temp *= 0.99995;
        if (temp < 0.05) temp = 0.05;
        if (best_bad == 0) break;
    }
    fprintf(log, "{\"done\":1,\"best\":%d,\"seed\":%u,\"rank\":%d}\n", best_bad, seed, target_rank);
    fclose(log);
    FILE* cert = fopen("certs/anneal_d5_best.txt", "w");
    for (auto t : best_terms) fprintf(cert, "%u %u %u\n", t.u, t.v, t.w);
    fclose(cert);
    printf("best_residual %d rank %d\n", best_bad, target_rank);
    return 0;
}
