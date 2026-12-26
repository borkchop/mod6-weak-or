// Exhaustive? No: randomized plus structured census of D5 and C5xZ2 orbit sizes.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>

using namespace f16;

struct Term { uint16_t u, v, w; };

static Action ACT;
static uint16_t INV[1 << 16];
static uint16_t TR[1 << 16];
static uint16_t JMAT = 29802;
static uint16_t ZP = 4958;

static Term actP(Term t, uint16_t P) {
    uint16_t Pt = TR[P];
    return {mmul(mmul(INV[Pt], t.u), Pt), mmul(mmul(INV[Pt], t.v), Pt), mmul(mmul(P, t.w), INV[P])};
}

static Term z2(Term t) {
    Term s{TR[t.v], TR[t.u], TR[t.w]};
    uint16_t Pt = TR[ZP];
    return {
        mmul(mmul(INV[Pt], s.u), Pt),
        mmul(mmul(INV[Pt], s.v), Pt),
        mmul(mmul(ZP, s.w), INV[ZP]),
    };
}

static bool eq(Term a, Term b) { return a.u == b.u && a.v == b.v && a.w == b.w; }

static int orbit_size(Term t, int mode) {
    std::vector<Term> out{t};
    auto push = [&](Term x) {
        for (auto y : out) if (eq(y, x)) return;
        out.push_back(x);
    };
    for (size_t i = 0; i < out.size(); i++) {
        push(actP(out[i], ACT.T));
        if (mode == 1) push(z2(out[i]));
        if (mode == 2) push(actP(out[i], JMAT));
    }
    return (int)out.size();
}

int main() {
    for (int m = 0; m < (1 << 16); m++) TR[m] = mtrans((uint16_t)m);
    for (int m = 1; m < (1 << 16); m++) {
        try { INV[m] = minv((uint16_t)m); } catch (...) { INV[m] = 0; }
    }
    // Structured census: every term whose three factors lie in K, F_2[T^T],
    // or the order-2 generators. This finds the small orbits that random
    // sampling misses.
    std::vector<uint16_t> pool;
    for (int i = 0; i < 16; i++) {
        pool.push_back(ACT.K[i]);
        pool.push_back(ACT.UV[i]);
    }
    pool.push_back(JMAT);
    pool.push_back(ZP);
    pool.push_back(ACT.T);
    // unique nonzero
    std::vector<uint16_t> vals;
    for (auto m : pool) {
        if (!m) continue;
        bool seen = false;
        for (auto v : vals) if (v == m) seen = true;
        if (!seen) vals.push_back(m);
    }
    std::unordered_map<int, long long> d5, z2c, c5;
    long long checked = 0;
    for (auto U : vals) for (auto V : vals) for (auto W : vals) {
        Term t{U, V, W};
        c5[orbit_size(t, 0)]++;
        z2c[orbit_size(t, 1)]++;
        d5[orbit_size(t, 2)]++;
        checked++;
    }
    // Random sample of general terms.
    uint32_t rng = 1;
    auto next = [&]() {
        rng = 1664525u * rng + 1013904223u;
        uint16_t x = (uint16_t)(rng >> 16);
        return x ? x : (uint16_t)1;
    };
    std::unordered_map<int, long long> d5r, z2r;
    for (int i = 0; i < 200000; i++) {
        Term t{next(), next(), next()};
        z2r[orbit_size(t, 1)]++;
        d5r[orbit_size(t, 2)]++;
    }
    printf("structured_terms %lld pool %zu\n", checked, vals.size());
    printf("structured_c5");
    for (auto& kv : c5) printf(" %d:%lld", kv.first, kv.second);
    printf("\nstructured_c5z2");
    for (auto& kv : z2c) printf(" %d:%lld", kv.first, kv.second);
    printf("\nstructured_d5");
    for (auto& kv : d5) printf(" %d:%lld", kv.first, kv.second);
    printf("\nrandom_c5z2");
    for (auto& kv : z2r) printf(" %d:%lld", kv.first, kv.second);
    printf("\nrandom_d5");
    for (auto& kv : d5r) printf(" %d:%lld", kv.first, kv.second);
    printf("\n");
    return 0;
}
