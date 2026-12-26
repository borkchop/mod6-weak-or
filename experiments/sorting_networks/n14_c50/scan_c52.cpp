#include "eval_fast.hpp"
#include <iostream>
#ifdef _OPENMP
#include <omp.h>
#endif

static Planes INIT;

static int fail_of(const std::vector<Gate>& g) {
    Planes p = INIT;
    for (auto x : g) apply_gate_avx(p, x);
    return popcnt_planes_fail(p);
}

int main() {
    planes_init_inputs(INIT);
    Gate pairs[N_PAIRS];
    all_pairs(pairs);
    auto g52 = known_n14_c52();
    int best = N_INPUTS;
    std::vector<Gate> bestg;
    #pragma omp parallel for schedule(dynamic)
    for (int a = 0; a < 52; ++a) {
        for (int b = a + 1; b < 52; ++b) {
            std::vector<Gate> seed = g52;
            seed.erase(seed.begin() + b);
            seed.erase(seed.begin() + a);
            int base = fail_of(seed);
            int local = base;
            std::vector<Gate> localg = seed;
            for (int pos = 0; pos < N_GATES; ++pos) {
                for (int c = 0; c < N_PAIRS; ++c) {
                    auto g = seed;
                    g[pos] = pairs[c];
                    int f = fail_of(g);
                    if (f < local) { local = f; localg = g; }
                }
            }
            #pragma omp critical
            {
                if (local < best) {
                    best = local;
                    bestg = localg;
                    std::printf("new best del=(%d,%d) base=%d after1=%d\n", a, b, base, local);
                    std::fflush(stdout);
                }
            }
        }
    }
    std::printf("c52_double_deletion_best %d\n", best);
    std::printf("gates %s\n", gates_to_inline(bestg).c_str());
    std::ofstream out("data/c52_scan_best.json");
    out << "{\n  \"failing_inputs\": " << best
        << ",\n  \"gates\": " << gates_to_inline(bestg) << "\n}\n";
    return 0;
}
