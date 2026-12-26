// Large-neighbourhood search around <=6-failure 50-gate networks.
// Destroys a window, rebuilds it greedily / randomly, then anneals.
#include "eval_fast.hpp"
#include <atomic>
#include <chrono>
#include <cmath>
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
    double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Node {
    std::vector<Gate> g;
    int fail = N_INPUTS;
    int distinct = N_INPUTS;
    int g26 = 0;
};

static void score(Node& n) {
    Planes p = INIT, p26 = INIT;
    for (int t = 0; t < N_GATES; ++t) {
        apply_gate_avx(p, n.g[t]);
        if (t + 1 == GATE26) p26 = p;
    }
    n.fail = popcnt_planes_fail(p);
    n.distinct = distinct_outputs_fast(p);
    n.g26 = distinct_outputs_fast(p26);
}

static void greedy_window(Node& n, int L, int R) {
    Planes p = INIT;
    for (int t = 0; t < L; ++t) apply_gate_avx(p, n.g[t]);
    for (int t = L; t <= R; ++t) {
        int best_f = N_INPUTS + 1, best_d = N_INPUTS;
        Gate best = n.g[t];
        for (int c = 0; c < N_PAIRS; ++c) {
            Planes q = p;
            apply_gate_avx(q, PAIRS[c]);
            // complete the untouched suffix greedily only by current remaining gates
            for (int u = t + 1; u < N_GATES; ++u) apply_gate_avx(q, n.g[u]);
            int f = popcnt_planes_fail(q);
            if (f < best_f) {
                best_f = f;
                best = PAIRS[c];
                best_d = distinct_outputs_fast(q);
            } else if (f == best_f) {
                int d = distinct_outputs_fast(q);
                if (d < best_d) { best_d = d; best = PAIRS[c]; }
            }
        }
        n.g[t] = best;
        apply_gate_avx(p, best);
    }
}

int main(int argc, char** argv) {
    double seconds = 300;
    std::string seed_path = "data/seed6.json";
    if (argc >= 2) seconds = std::atof(argv[1]);
    if (argc >= 3) seed_path = argv[2];
    planes_init_inputs(INIT);
    all_pairs(PAIRS);
    Node start;
    if (!load_gates_file(seed_path, start.g) || (int)start.g.size() != N_GATES) {
        std::fprintf(stderr, "bad seed\n");
        return 2;
    }
    score(start);
    std::printf("seed fail=%d distinct=%d g26=%d\n", start.fail, start.distinct, start.g26);

    Node global = start;
    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> stop{0};
    #pragma omp parallel
    {
        RNG rng(0xabcdef01ULL + 19u *
#ifdef _OPENMP
            (unsigned)omp_get_thread_num()
#else
            1u
#endif
        );
        Node cur = start;
        Node best_local = start;
        double temp = 3.0;
        int iter = 0;
        while (!stop.load()) {
            auto now = std::chrono::steady_clock::now();
            if (std::chrono::duration<double>(now - t0).count() >= seconds) {
                stop.store(1);
                break;
            }
            Node cand = cur;
            int mode = rng(5);
            if (mode == 0) {
                int p = rng(N_GATES);
                cand.g[p] = PAIRS[rng(N_PAIRS)];
            } else if (mode == 1) {
                int p1 = rng(N_GATES), p2 = rng(N_GATES), p3 = rng(N_GATES);
                cand.g[p1] = PAIRS[rng(N_PAIRS)];
                cand.g[p2] = PAIRS[rng(N_PAIRS)];
                cand.g[p3] = PAIRS[rng(N_PAIRS)];
            } else if (mode == 2) {
                int L = rng(36);
                int R = std::min(N_GATES - 1, L + 3 + rng(6));
                for (int t = L; t <= R; ++t) cand.g[t] = PAIRS[rng(N_PAIRS)];
                greedy_window(cand, L, R);
            } else if (mode == 3) {
                int a = rng(N_GATES), b = rng(N_GATES);
                if (a > b) std::swap(a, b);
                std::reverse(cand.g.begin() + a, cand.g.begin() + b + 1);
            } else {
                int from = rng(N_GATES), to = rng(N_GATES);
                Gate gg = cand.g[from];
                cand.g.erase(cand.g.begin() + from);
                if (to > from) to--;
                cand.g.insert(cand.g.begin() + to, gg);
            }
            score(cand);
            bool acc = false;
            if (cand.fail < cur.fail || (cand.fail == cur.fail && cand.distinct <= cur.distinct)) acc = true;
            else {
                double de = (cand.fail - cur.fail) * 8.0 + (cand.distinct - cur.distinct);
                acc = rng.uniform() < std::exp(-de / std::max(0.1, temp));
            }
            if (acc) cur = cand;
            if (cand.fail < best_local.fail || (cand.fail == best_local.fail && cand.distinct < best_local.distinct))
                best_local = cand;
            #pragma omp critical
            {
                if (cand.fail < global.fail || (cand.fail == global.fail && cand.distinct < global.distinct)) {
                    global = cand;
                    std::printf("NEW fail=%d distinct=%d g26=%d iter=%d\n",
                                global.fail, global.distinct, global.g26, iter);
                    std::fflush(stdout);
                    std::ofstream out("data/lns_best.json");
                    out << "{\n  \"failing_inputs\": " << global.fail
                        << ",\n  \"distinct_outputs\": " << global.distinct
                        << ",\n  \"gate26_distinct_outputs\": " << global.g26
                        << ",\n  \"gates\": " << gates_to_inline(global.g) << "\n}\n";
                }
            }
            temp *= 0.999;
            if (temp < 0.2) temp = 2.5;
            if ((++iter % 200) == 0) cur = best_local;
        }
    }
    std::printf("LNS done fail=%d distinct=%d g26=%d\n", global.fail, global.distinct, global.g26);
    std::printf("gates %s\n", gates_to_inline(global.g).c_str());
    return global.fail == 0 ? 0 : 1;
}
