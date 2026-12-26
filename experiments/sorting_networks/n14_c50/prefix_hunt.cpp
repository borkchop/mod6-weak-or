// Soft-diversity prefix hunt: build 26-gate prefixes with 150-250 distinct
// outputs, greedy/beam complete to 50 gates, keep the best networks.
#include "eval_fast.hpp"
#include <iostream>
#ifdef _OPENMP
#include <omp.h>
#endif

static Planes INIT;
static Gate PAIRS[N_PAIRS];

struct RNG {
    uint64_t s;
    explicit RNG(uint64_t seed) : s(seed ? seed : 1) {}
    uint64_t next() { s ^= s << 7; s ^= s >> 9; s *= 0xbf58476d1ce4e5b9ULL; return s; }
    int operator()(int n) { return (int)(next() % (uint64_t)n); }
};

static int fail_of(const std::vector<Gate>& g) {
    Planes p = INIT;
    for (auto x : g) apply_gate_avx(p, x);
    return popcnt_planes_fail(p);
}

static int dist_after(const std::vector<Gate>& g, int plen) {
    Planes p = INIT;
    for (int i = 0; i < plen; ++i) apply_gate_avx(p, g[i]);
    return distinct_outputs_fast(p);
}

static void greedy_complete(std::vector<Gate>& g) {
    Planes p = INIT;
    for (int i = 0; i < GATE26; ++i) apply_gate_avx(p, g[i]);
    for (int t = GATE26; t < N_GATES; ++t) {
        int best_f = N_INPUTS + 1, best_d = N_INPUTS;
        Gate best = PAIRS[0];
        for (int c = 0; c < N_PAIRS; ++c) {
            Planes q = p;
            apply_gate_avx(q, PAIRS[c]);
            int f = popcnt_planes_fail(q);
            int d = (f <= best_f) ? distinct_outputs_fast(q) : best_d;
            if (f < best_f || (f == best_f && d < best_d)) {
                best_f = f; best_d = d; best = PAIRS[c];
            }
        }
        g[t] = best;
        apply_gate_avx(p, best);
    }
}

int main(int argc, char** argv) {
    int trials = 400;
    if (argc >= 2) trials = std::atoi(argv[1]);
    planes_init_inputs(INIT);
    all_pairs(PAIRS);
    int best_fail = N_INPUTS;
    std::vector<Gate> bestg;
    int kept = 0;
    #pragma omp parallel
    {
        RNG rng(0x12345677ULL + 17u *
#ifdef _OPENMP
            (unsigned)omp_get_thread_num()
#else
            1u
#endif
        );
        std::vector<Gate> g(N_GATES);
        int local_best = N_INPUTS;
        std::vector<Gate> local_g;
        int local_kept = 0;
        #pragma omp for schedule(dynamic)
        for (int t = 0; t < trials; ++t) {
            auto known = known_n14_c51();
            for (int i = 0; i < GATE26; ++i) g[i] = known[i];
            int muts = rng(5);
            for (int m = 0; m < muts; ++m) g[rng(GATE26)] = PAIRS[rng(N_PAIRS)];
            if (t % 3 == 0) {
                int wires[N_WIRES];
                for (int i = 0; i < N_WIRES; ++i) wires[i] = i;
                for (int i = N_WIRES - 1; i > 0; --i) std::swap(wires[i], wires[rng(i + 1)]);
                int k = 0;
                for (int i = 0; i < N_WIRES; i += 2) {
                    int a = wires[i], b = wires[i + 1];
                    if (a > b) std::swap(a, b);
                    g[k++] = Gate{(uint8_t)a, (uint8_t)b};
                }
                Planes p = INIT;
                for (int i = 0; i < k; ++i) apply_gate_avx(p, g[i]);
                for (; k < GATE26; ++k) {
                    int best_d = N_INPUTS;
                    Gate best = PAIRS[rng(N_PAIRS)];
                    for (int c = 0; c < N_PAIRS; ++c) {
                        Planes q = p;
                        apply_gate_avx(q, PAIRS[c]);
                        int dd = distinct_outputs_fast(q);
                        if (dd < best_d) { best_d = dd; best = PAIRS[c]; }
                    }
                    if ((rng.next() & 3) == 0) best = PAIRS[rng(N_PAIRS)];
                    g[k] = best;
                    apply_gate_avx(p, best);
                }
            }
            int d = dist_after(g, GATE26);
            if (d < 150 || d > 250) continue;
            local_kept++;
            greedy_complete(g);
            int f = fail_of(g);
            if (f < local_best) {
                local_best = f;
                local_g = g;
                #pragma omp critical
                {
                    std::printf("trial %d g26=%d fail=%d\n", t, d, f);
                    std::fflush(stdout);
                }
            }
        }
        #pragma omp critical
        {
            kept += local_kept;
            if (local_best < best_fail) {
                best_fail = local_best;
                bestg = local_g;
            }
        }
    }
    std::printf("kept_soft_prefixes %d/%d best_fail %d\n", kept, trials, best_fail);
    if (!bestg.empty()) {
        std::printf("best_g26 %d\n", dist_after(bestg, GATE26));
        std::printf("gates %s\n", gates_to_inline(bestg).c_str());
        std::ofstream out("data/prefix_hunt_best.json");
        out << "{\n  \"failing_inputs\": " << best_fail
            << ",\n  \"gate26_distinct_outputs\": " << dist_after(bestg, GATE26)
            << ",\n  \"gates\": " << gates_to_inline(bestg) << "\n}\n";
    }
    return 0;
}
