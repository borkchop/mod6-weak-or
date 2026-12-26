// Exhaustive 1- and 2-gate repair, plus sampled 3-gate repair, from a seed network.
#include "eval_fast.hpp"
#include <atomic>
#include <chrono>
#include <iostream>
#ifdef _OPENMP
#include <omp.h>
#endif

struct Cand {
    std::vector<Gate> gates;
    Score score;
};

static Planes INIT;

static void full_score(const std::vector<Gate>& g, Score& s) {
    Planes p = INIT;
    Planes after26 = p;
    for (int t = 0; t < (int)g.size(); ++t) {
        apply_gate_avx(p, g[t]);
        if (t + 1 == GATE26) after26 = p;
    }
    EvalDetail d;
    analyze_planes_fast(p, d, false);
    s = d.score;
    s.gate26_distinct = distinct_outputs_fast(after26);
}

static int fail_of(const std::vector<Gate>& g) {
    Planes p = INIT;
    for (auto x : g) apply_gate_avx(p, x);
    return popcnt_planes_fail(p);
}

static int fail_from(const Planes* snap, const std::vector<Gate>& g, int from) {
    Planes p = snap[from];
    for (int t = from; t < (int)g.size(); ++t) apply_gate_avx(p, g[t]);
    return popcnt_planes_fail(p);
}

static void build_snaps(const std::vector<Gate>& g, Planes* snap) {
    snap[0] = INIT;
    for (int t = 0; t < (int)g.size(); ++t) {
        snap[t + 1] = snap[t];
        apply_gate_avx(snap[t + 1], g[t]);
    }
}

int main(int argc, char** argv) {
    std::vector<Gate> seed;
    if (argc >= 2) {
        if (!load_gates_file(argv[1], seed)) {
            std::fprintf(stderr, "cannot load %s\n", argv[1]);
            return 2;
        }
    } else {
        seed = known_n14_c51();
        seed.erase(seed.begin() + 33);
    }
    if ((int)seed.size() != N_GATES) {
        std::fprintf(stderr, "seed must have 50 gates, got %zu\n", seed.size());
        return 2;
    }
    planes_init_inputs(INIT);
    Gate pairs[N_PAIRS];
    all_pairs(pairs);

    Score best;
    full_score(seed, best);
    std::vector<Gate> bestg = seed;
    std::printf("seed fail=%d distinct=%d bad=%d g26=%d\n",
                best.failing, best.distinct, best.bad_classes, best.gate26_distinct);
    std::fflush(stdout);

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> improvements{0};

    // 1-gate exhaustive
    {
        int local_best_fail = best.failing;
        std::vector<Gate> local_best = bestg;
        #pragma omp parallel
        {
            std::vector<Gate> g = seed;
            int thr_best = local_best_fail;
            std::vector<Gate> thr_g = g;
            #pragma omp for schedule(dynamic)
            for (int pos = 0; pos < N_GATES; ++pos) {
                Gate orig = seed[pos];
                for (int c = 0; c < N_PAIRS; ++c) {
                    if (gate_eq(pairs[c], orig)) continue;
                    g = seed;
                    g[pos] = pairs[c];
                    int f = fail_of(g);
                    if (f < thr_best) {
                        thr_best = f;
                        thr_g = g;
                    }
                }
            }
            #pragma omp critical
            {
                if (thr_best < local_best_fail) {
                    local_best_fail = thr_best;
                    local_best = thr_g;
                }
            }
        }
        if (local_best_fail < best.failing) {
            bestg = local_best;
            full_score(bestg, best);
            improvements++;
            std::printf("1gate improved fail=%d distinct=%d bad=%d\n",
                        best.failing, best.distinct, best.bad_classes);
            std::fflush(stdout);
        } else {
            std::printf("1gate no improvement (best fail=%d)\n", best.failing);
        }
    }

    if (best.failing == 0) goto done;

    // 2-gate exhaustive from current best
    {
        std::vector<Gate> base = bestg;
        int base_fail = best.failing;
        std::atomic<int> global_best_fail{base_fail};
        std::vector<Gate> global_g = base;
        Planes base_snap[N_GATES + 1];
        build_snaps(base, base_snap);
        std::printf("starting 2gate exhaustive from fail=%d\n", base_fail);
        std::fflush(stdout);
        std::atomic<int> pairs_done{0};
        #pragma omp parallel
        {
            std::vector<Gate> g;
            int thr_best = base_fail;
            std::vector<Gate> thr_g = base;
            #pragma omp for schedule(dynamic, 1)
            for (int p1 = 0; p1 < N_GATES; ++p1) {
                for (int p2 = p1 + 1; p2 < N_GATES; ++p2) {
                    if (thr_best == 0) continue;
                    for (int c1 = 0; c1 < N_PAIRS; ++c1) {
                        for (int c2 = 0; c2 < N_PAIRS; ++c2) {
                            g = base;
                            g[p1] = pairs[c1];
                            g[p2] = pairs[c2];
                            int f = fail_from(base_snap, g, p1);
                            if (f < thr_best) {
                                thr_best = f;
                                thr_g = g;
                                int seen = global_best_fail.load();
                                if (f < seen) {
                                    #pragma omp critical
                                    {
                                        if (f < global_best_fail.load()) {
                                            global_best_fail.store(f);
                                            global_g = g;
                                            Score s; full_score(g, s);
                                            std::printf("2gate fail=%d distinct=%d bad=%d g26=%d pos=(%d,%d)\n",
                                                        s.failing, s.distinct, s.bad_classes,
                                                        s.gate26_distinct, p1, p2);
                                            std::fflush(stdout);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    int done = pairs_done.fetch_add(1) + 1;
                    if (done % 50 == 0) {
                        std::printf("2gate progress %d/1225 best_fail=%d\n", done, global_best_fail.load());
                        std::fflush(stdout);
                    }
                }
            }
            #pragma omp critical
            {
                if (thr_best < global_best_fail.load()) {
                    global_best_fail.store(thr_best);
                    global_g = thr_g;
                }
            }
        }
        if (global_best_fail.load() < best.failing) {
            bestg = global_g;
            full_score(bestg, best);
            improvements++;
        }
        std::printf("2gate done best fail=%d distinct=%d bad=%d\n",
                    best.failing, best.distinct, best.bad_classes);
        std::fflush(stdout);
    }

    if (best.failing == 0) goto done;

    // Sampled 3-gate substitutions
    {
        std::vector<Gate> base = bestg;
        int samples = 2000000;
        if (argc >= 3) samples = std::atoi(argv[2]);
        std::atomic<int> global_best_fail{best.failing};
        std::vector<Gate> global_g = base;
        Planes base_snap3[N_GATES + 1];
        build_snaps(base, base_snap3);
        std::printf("starting 3gate samples=%d from fail=%d\n", samples, best.failing);
        std::fflush(stdout);
        #pragma omp parallel
        {
            uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)(uintptr_t)&rng
#ifdef _OPENMP
                ^ (uint64_t)omp_get_thread_num() * 0xbf58476d1ce4e5b9ULL
#endif
                ;
            auto next = [&]() {
                rng ^= rng << 7; rng ^= rng >> 9; rng *= 0x9e3779b97f4a7c15ULL; return rng;
            };
            std::vector<Gate> g;
            int thr_best = best.failing;
            std::vector<Gate> thr_g = base;
            #pragma omp for schedule(static)
            for (int s = 0; s < samples; ++s) {
                int p1 = (int)(next() % N_GATES);
                int p2 = (int)(next() % N_GATES);
                int p3 = (int)(next() % N_GATES);
                if (p1 == p2 || p1 == p3 || p2 == p3) continue;
                g = base;
                g[p1] = pairs[next() % N_PAIRS];
                g[p2] = pairs[next() % N_PAIRS];
                g[p3] = pairs[next() % N_PAIRS];
                int from = p1;
                if (p2 < from) from = p2;
                if (p3 < from) from = p3;
                int f = fail_from(base_snap3, g, from);
                if (f < thr_best) {
                    thr_best = f;
                    thr_g = g;
                    #pragma omp critical
                    {
                        if (f < global_best_fail.load()) {
                            global_best_fail.store(f);
                            global_g = g;
                            Score sc; full_score(g, sc);
                            std::printf("3gate fail=%d distinct=%d bad=%d g26=%d\n",
                                        sc.failing, sc.distinct, sc.bad_classes, sc.gate26_distinct);
                            std::fflush(stdout);
                        }
                    }
                }
            }
            #pragma omp critical
            {
                if (thr_best < global_best_fail.load()) {
                    global_best_fail.store(thr_best);
                    global_g = thr_g;
                }
            }
        }
        if (global_best_fail.load() < best.failing) {
            bestg = global_g;
            full_score(bestg, best);
        }
        std::printf("3gate done best fail=%d distinct=%d bad=%d\n",
                    best.failing, best.distinct, best.bad_classes);
    }

done:
    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("repair_seconds %.3f\n", sec);
    std::printf("best_failing %d\n", best.failing);
    std::printf("best_distinct %d\n", best.distinct);
    std::printf("best_bad_classes %d\n", best.bad_classes);
    std::printf("best_gate26 %d\n", best.gate26_distinct);
    std::printf("best_gates %s\n", gates_to_inline(bestg).c_str());

    std::ofstream out("data/repair_best.json");
    out << "{\n  \"n\": 14,\n  \"comparators\": 50,\n  \"failing_inputs\": " << best.failing
        << ",\n  \"distinct_outputs\": " << best.distinct
        << ",\n  \"bad_output_classes\": " << best.bad_classes
        << ",\n  \"gate26_distinct_outputs\": " << best.gate26_distinct
        << ",\n  \"gates\": " << gates_to_inline(bestg) << "\n}\n";
    return best.failing == 0 ? 0 : 1;
}
