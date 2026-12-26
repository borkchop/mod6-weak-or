#include "eval_fast.hpp"
#include <chrono>
#include <iostream>

int main() {
    Evaluator ev;
    Gate pairs[N_PAIRS];
    all_pairs(pairs);
    std::vector<Gate> rnd(N_GATES);
    uint64_t rng = 88172645463325252ULL;
    auto next = [&]() { rng ^= rng << 7; rng ^= rng >> 9; return rng; };
    for (int k = 0; k < N_GATES; ++k) rnd[k] = pairs[next() % N_PAIRS];

    Planes p;
    auto t0 = std::chrono::steady_clock::now();
    const int REPS = 200000;
    int sink = 0;
    for (int r = 0; r < REPS; ++r) {
        rnd[r % N_GATES] = pairs[next() % N_PAIRS];
        p = ev.init;
        for (auto g : rnd) apply_gate_avx(p, g);
        sink += popcnt_planes_fail(p);
    }
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("fail_only reps %d sec %.4f eps %.1f sink %d\n", REPS, sec, REPS / sec, sink);

    t0 = std::chrono::steady_clock::now();
    const int REPS2 = 20000;
    sink = 0;
    EvalDetail d;
    for (int r = 0; r < REPS2; ++r) {
        rnd[r % N_GATES] = pairs[next() % N_PAIRS];
        p = ev.init;
        for (auto g : rnd) apply_gate_avx(p, g);
        analyze_planes_fast(p, d, false);
        sink += d.score.failing + d.score.distinct;
    }
    t1 = std::chrono::steady_clock::now();
    sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("fail_distinct_fast reps %d sec %.4f eps %.1f sink %d\n", REPS2, sec, REPS2 / sec, sink);

    t0 = std::chrono::steady_clock::now();
    sink = 0;
    for (int r = 0; r < REPS2; ++r) {
        rnd[r % N_GATES] = pairs[next() % N_PAIRS];
        p = ev.init;
        for (auto g : rnd) apply_gate_avx(p, g);
        sink += distinct_outputs_fast(p);
    }
    t1 = std::chrono::steady_clock::now();
    sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("distinct_fast reps %d sec %.4f eps %.1f sink %d\n", REPS2, sec, REPS2 / sec, sink);

    // Correctness of fast census vs independent checker on the 6-failure deletion.
    auto g51 = known_n14_c51();
    g51.erase(g51.begin() + 33);
    int di = 0, bi = 0;
    int fi = independent_failing_count(g51, &di, &bi);
    ev.eval_full(g51, d, true);
    p = ev.init;
    for (auto g : g51) apply_gate_avx(p, g);
    analyze_planes_fast(p, d, true);
    std::printf("seed6 indep fail=%d dist=%d bad=%d fast fail=%d dist=%d bad=%d g26_oldpath=%d\n",
                fi, di, bi, d.score.failing, d.score.distinct, d.score.bad_classes,
                distinct_outputs_fast(ev.snap[GATE26]));
    ev.eval_full(g51, d, false);
    std::printf("eval_full g26=%d fail=%d dist=%d\n", d.score.gate26_distinct, d.score.failing, d.score.distinct);
    return (fi == d.score.failing && di == d.score.distinct) ? 0 : 1;
}
