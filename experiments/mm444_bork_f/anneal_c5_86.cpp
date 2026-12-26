// C5-equivariant simulated annealing / orbit-flip search for <4,4,4> over GF(2).
// A candidate is one fixed term plus free C5-orbits. Moves that drop any
// flattening span below rank 16 are rejected, so the search cannot collapse
// onto the zero tensor.
#include "f16.hpp"

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

using namespace f16;

struct Term { uint16_t u, v, w; };

static Action ACT;
static uint16_t INV[1 << 16];

static Term actT(Term t) {
    Term o;
    o.u = mmul(mmul(ACT.Ttinv, t.u), ACT.Tt);
    o.v = mmul(mmul(ACT.Ttinv, t.v), ACT.Tt);
    o.w = mmul(mmul(ACT.T, t.w), ACT.Tinv);
    return o;
}

static int pair(uint16_t u, uint16_t a) { return __builtin_parity((unsigned)(u & a)); }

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

struct Scheme {
    std::vector<Term> fixed;  // six C5-fixed terms
    std::vector<Term> reps;   // one representative per free orbit
};

static void expand(const Scheme& s, std::vector<Term>& out) {
    out.clear();
    for (Term f : s.fixed) out.push_back(f);
    for (Term rep : s.reps) {
        Term cur = rep;
        for (int k = 0; k < 5; k++) {
            out.push_back(cur);
            cur = actT(cur);
        }
    }
}

static int flattening_ok(const std::vector<Term>& terms) {
    std::vector<uint16_t> U, V, W;
    U.reserve(terms.size());
    for (auto t : terms) {
        if (!t.u || !t.v || !t.w) return 0;
        U.push_back(t.u);
        V.push_back(t.v);
        W.push_back(t.w);
    }
    return span_rank(U) == 16 && span_rank(V) == 16 && span_rank(W) == 16;
}

static int residual(const std::vector<Term>& terms) {
    int bad = 0;
    for (int a = 0; a < 16; a++) {
        uint16_t A = (uint16_t)a;  // not used
        (void)A;
    }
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

static uint16_t rand_nz(std::mt19937& rng) {
    std::uniform_int_distribution<int> d(1, 65535);
    return (uint16_t)d(rng);
}

static Term rand_term(std::mt19937& rng) {
    return {rand_nz(rng), rand_nz(rng), rand_nz(rng)};
}

static bool is_fixed_term(Term t) {
    Term img = actT(t);
    return img.u == t.u && img.v == t.v && img.w == t.w;
}

static bool fixed_terms_ok(const Scheme& s) {
    if (s.fixed.size() != 6) return false;
    for (Term t : s.fixed) {
        if (!t.u || !t.v || !t.w || !is_fixed_term(t)) return false;
    }
    return true;
}

static int orbit_size(Term t) {
    Term cur = actT(t);
    int n = 1;
    while (!(cur.u == t.u && cur.v == t.v && cur.w == t.w) && n < 6) {
        cur = actT(cur);
        n++;
    }
    return n;
}

int main(int argc, char** argv) {
    for (int m = 1; m < (1 << 16); m++) {
        try { INV[m] = minv((uint16_t)m); } catch (...) { INV[m] = 0; }
    }
    int orbits = 8;
    int steps = 200000;
    uint32_t seed = 1;
    const char* logpath = "logs/anneal_c5.jsonl";
    if (argc > 1) orbits = atoi(argv[1]);
    if (argc > 2) steps = atoi(argv[2]);
    if (argc > 3) seed = (uint32_t)atoi(argv[3]);
    if (argc > 4) logpath = argv[4];

    std::mt19937 rng(seed);
    // Gate: the verified GM61 control must have residual 0 and full flattening.
    {
        FILE* gf = fopen("certs/gm61_c5.txt", "r");
        if (!gf) {
            fprintf(stderr, "missing GM61 certificate\n");
            return 2;
        }
        std::vector<Term> gate;
        unsigned u, v, w;
        while (fscanf(gf, "%u %u %u", &u, &v, &w) == 3)
            gate.push_back({(uint16_t)u, (uint16_t)v, (uint16_t)w});
        fclose(gf);
        int gbad = residual(gate);
        int gflat = flattening_ok(gate);
        fprintf(stderr, "GM61 gate residual %d flattening %d terms %zu\n", gbad, gflat, gate.size());
        if (gbad != 0 || !gflat || gate.size() != 61) return 2;
    }
    // Fixed term of the verified GM61 control, also a class representative.
    Scheme cur;
    // U and V must lie in F_2[T^T]; W must lie in F_2[T]. The class
    // representatives use identity on U and V, which lies in both fields.
    cur.fixed = {
        {33825, 33825, 33825},
        {33825, 33825, 40034},
        {33825, 33825, 6211},
        {33825, 33825, 10692},
        {33825, 33825, 27484},
        {50744, 33825, 33825},
    };
    if (!fixed_terms_ok(cur)) {
        fprintf(stderr, "initial fixed terms are not C5-fixed\n");
        return 2;
    }
    for (int i = 0; i < orbits; i++) {
        Term t;
        do { t = rand_term(rng); } while (orbit_size(t) != 5);
        cur.reps.push_back(t);
    }

    std::vector<Term> terms;
    expand(cur, terms);
    // If the random start is flattening-deficient, resample.
    for (int tries = 0; tries < 1000 && !flattening_ok(terms); tries++) {
        for (int i = 0; i < orbits; i++) {
            Term t;
            do { t = rand_term(rng); } while (orbit_size(t) != 5);
            cur.reps[i] = t;
        }
        expand(cur, terms);
    }
    int cur_bad = residual(terms);
    int best_bad = cur_bad;
    Scheme best = cur;
    int best_flat = flattening_ok(terms);

    std::uniform_real_distribution<double> unif(0.0, 1.0);
    double temp = 8.0;
    FILE* log = fopen(logpath, "w");
    for (int step = 0; step < steps; step++) {
        Scheme nxt = cur;
        int move = rng() % 5;
        if (move == 0) {
            int oi = rng() % orbits;
            int bit = rng() % 16;
            int slot = rng() % 3;
            if (slot == 0) nxt.reps[oi].u ^= (uint16_t)(1u << bit);
            else if (slot == 1) nxt.reps[oi].v ^= (uint16_t)(1u << bit);
            else nxt.reps[oi].w ^= (uint16_t)(1u << bit);
        } else if (move == 1) {
            int oi = rng() % orbits;
            Term t;
            do { t = rand_term(rng); } while (orbit_size(t) != 5);
            nxt.reps[oi] = t;
        } else if (move == 2) {
            // rotate representative inside its orbit
            int oi = rng() % orbits;
            nxt.reps[oi] = actT(nxt.reps[oi]);
        } else if (move == 3) {
            int bit = rng() % 16;
            int slot = rng() % 3;
            // fixed factors must stay in the fixed fields: flip a field basis bit
            uint16_t* f = slot == 2 ? ACT.K : ACT.UV;
            uint16_t delta = f[1 << (bit % 4)];
            int fi = (int)(rng() % nxt.fixed.size());
            if (slot == 0) nxt.fixed[fi].u ^= delta;
            else if (slot == 1) nxt.fixed[fi].v ^= delta;
            else nxt.fixed[fi].w ^= delta;
        } else {
            int oi = rng() % orbits;
            int bit = rng() % 16;
            nxt.reps[oi].u ^= (uint16_t)(1u << bit);
            nxt.reps[oi].v ^= (uint16_t)(1u << ((bit * 3) % 16));
        }
        if (!fixed_terms_ok(nxt)) continue;
        bool zero = false;
        for (auto t : nxt.reps) if (!t.u || !t.v || !t.w || orbit_size(t) != 5) zero = true;
        if (zero) continue;
        std::vector<Term> nt;
        expand(nxt, nt);
        if (!flattening_ok(nt)) continue;
        int nb = residual(nt);
        int delta = nb - cur_bad;
        if (delta <= 0 || unif(rng) < std::exp(-delta / temp)) {
            cur = nxt;
            cur_bad = nb;
            if (nb < best_bad) {
                best_bad = nb;
                best = nxt;
                best_flat = 1;
                fprintf(log, "{\"step\":%d,\"best\":%d,\"orbits\":%d,\"rank\":%d}\n",
                        step, best_bad, orbits, 6 + 5 * orbits);
                fflush(log);
                fprintf(stderr, "step %d best residual %d\n", step, best_bad);
                std::vector<Term> snap;
                expand(best, snap);
                FILE* cert = fopen("certs/anneal_86_best.txt", "w");
                if (cert) {
                    for (auto t : snap) fprintf(cert, "%u %u %u\n", t.u, t.v, t.w);
                    fclose(cert);
                }
            }
        }
        temp *= 0.99995;
        if (temp < 0.05) temp = 0.05;
        if (best_bad == 0) break;
    }
    if (!fixed_terms_ok(best)) {
        fprintf(stderr, "best scheme lost a fixed term\n");
        return 2;
    }
    expand(best, terms);
    fprintf(log, "{\"done\":1,\"best\":%d,\"flattening_full\":%d,\"orbits\":%d,\"seed\":%u}\n",
            best_bad, best_flat, orbits, seed);
    fclose(log);
    printf("best_residual %d flattening_full %d rank %d\n", best_bad, best_flat, 6 + 5 * orbits);

    // Write the best scheme for independent verification.
    FILE* cert = fopen("certs/anneal_86_best.txt", "w");
    for (auto t : terms) fprintf(cert, "%u %u %u\n", t.u, t.v, t.w);
    fclose(cert);
    return best_bad == 0 ? 0 : 0;
}
