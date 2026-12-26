#include "eval.hpp"
#include <chrono>
#include <iostream>

int main() {
    auto g51 = known_n14_c51();
    std::printf("n51 %zu\n", g51.size());
    int d = 0, b = 0;
    int fail = independent_failing_count(g51, &d, &b);
    std::printf("independent_51 failing=%d distinct=%d bad=%d\n", fail, d, b);

    Evaluator ev;
    EvalDetail det;
    ev.eval_full(g51, det, true);
    std::printf("avx_51 failing=%d distinct=%d bad=%d g26=%d inversions=%d\n",
                det.score.failing, det.score.distinct, det.score.bad_classes,
                det.score.gate26_distinct, det.score.inversions);

    if (fail != det.score.failing || d != det.score.distinct) {
        std::printf("MISMATCH 51\n");
        return 1;
    }
    if (fail != 0 || d != 15) {
        std::printf("KNOWN 51 NETWORK DID NOT SORT\n");
        return 1;
    }

    // Delete each comparator and record the 50-gate failure counts.
    int best_del = N_INPUTS, best_idx = -1;
    for (int i = 0; i < (int)g51.size(); ++i) {
        std::vector<Gate> g = g51;
        g.erase(g.begin() + i);
        int dd = 0, bb = 0;
        int f = independent_failing_count(g, &dd, &bb);
        EvalDetail d2;
        ev.eval_full(g, d2, false);
        if (f != d2.score.failing || dd != d2.score.distinct) {
            std::printf("MISMATCH delete %d indep=%d/%d avx=%d/%d\n",
                        i, f, dd, d2.score.failing, d2.score.distinct);
            return 1;
        }
        std::printf("delete %d fail=%d distinct=%d bad=%d g26=%d\n",
                    i, f, dd, bb, d2.score.gate26_distinct);
        if (f < best_del) { best_del = f; best_idx = i; }
    }
    std::printf("best_deletion idx=%d fail=%d\n", best_idx, best_del);

    auto g52 = known_n14_c52();
    fail = independent_failing_count(g52, &d, &b);
    std::printf("independent_52 failing=%d distinct=%d n=%zu\n", fail, d, g52.size());

    // Throughput: random 50-gate networks.
    std::vector<Gate> rnd(N_GATES);
    uint64_t rng = 88172645463325252ULL;
    auto next = [&]() {
        rng ^= rng << 7; rng ^= rng >> 9; return rng;
    };
    Gate pairs[N_PAIRS];
    all_pairs(pairs);
    auto t0 = std::chrono::steady_clock::now();
    const int REPS = 20000;
    int sink = 0;
    for (int r = 0; r < REPS; ++r) {
        for (int k = 0; k < N_GATES; ++k) rnd[k] = pairs[next() % N_PAIRS];
        ev.eval_full(rnd, det, false);
        sink += det.score.failing;
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("full_eval_reps %d sec %.4f evals_per_sec %.1f sink %d\n",
                REPS, sec, REPS / sec, sink);

    t0 = std::chrono::steady_clock::now();
    ev.eval_full(rnd, det, false);
    const int REPS2 = 50000;
    for (int r = 0; r < REPS2; ++r) {
        int pos = (int)(next() % N_GATES);
        rnd[pos] = pairs[next() % N_PAIRS];
        ev.eval_from(rnd, pos, det, false);
        sink += det.score.failing;
    }
    t1 = std::chrono::steady_clock::now();
    sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("incr_eval_reps %d sec %.4f evals_per_sec %.1f sink %d\n",
                REPS2, sec, REPS2 / sec, sink);
    return 0;
}
