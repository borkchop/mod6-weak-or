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
    auto g51 = known_n14_c51();
    int global_best = N_INPUTS;
    std::vector<Gate> bestg;

    for (int del = 0; del < 51; ++del) {
        std::vector<Gate> seed = g51;
        seed.erase(seed.begin() + del);
        int base = fail_of(seed);
        int best = base;
        std::vector<Gate> local = seed;
        #pragma omp parallel
        {
            int thr = best;
            std::vector<Gate> thr_g = seed;
            #pragma omp for schedule(dynamic)
            for (int pos = 0; pos < N_GATES; ++pos) {
                for (int c = 0; c < N_PAIRS; ++c) {
                    auto g = seed;
                    g[pos] = pairs[c];
                    int f = fail_of(g);
                    if (f < thr) { thr = f; thr_g = g; }
                }
            }
            #pragma omp critical
            {
                if (thr < best) { best = thr; local = thr_g; }
            }
        }
        std::printf("del %d base_fail=%d after_1gate=%d\n", del, base, best);
        if (best < global_best) {
            global_best = best;
            bestg = local;
        }
    }
    std::printf("best_after_deletion_1gate %d\n", global_best);
    std::printf("gates %s\n", gates_to_inline(bestg).c_str());
    return 0;
}
