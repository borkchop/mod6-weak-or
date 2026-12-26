// Island-model simulated annealing + evolutionary crossover for a 50-comparator
// sorting network on 14 wires.
#include "eval_fast.hpp"
#include <atomic>
#include <chrono>
#include <cmath>
#include <mutex>
#include <random>
#include <iostream>
#include <sys/stat.h>
#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int N_ISLANDS = 16;

struct RNG {
    uint64_t s;
    explicit RNG(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    uint64_t next() {
        s ^= s << 7;
        s ^= s >> 9;
        s *= 0xbf58476d1ce4e5b9ULL;
        return s;
    }
    int operator()(int n) { return (int)(next() % (uint64_t)n); }
    double uniform() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Island {
    std::vector<Gate> gates;
    Score score;
    Planes snap[N_GATES + 1];
    double temp = 8.0;
    int stall = 0;
    uint64_t steps = 0;
};

static Gate PAIRS[N_PAIRS];
static Planes INIT;
static std::mutex g_mu;
static Score g_best_score;
static std::vector<Gate> g_best_gates;
static std::atomic<int> g_best_fail{N_INPUTS};
static std::atomic<uint64_t> g_evals{0};
static std::atomic<int> g_found_zero{0};
static std::string g_outdir = "witnesses";
static int g_saved_le6 = 0;
static std::vector<uint64_t> g_saved_hashes;

static void apply_seq(Planes* snap, const std::vector<Gate>& gates, int from) {
    if (from < 0) from = 0;
    for (int g = from; g < (int)gates.size(); ++g) {
        snap[g + 1] = snap[g];
        apply_gate_avx(snap[g + 1], gates[g]);
    }
}

static void score_from_snaps(Planes* snap, int m, Score& s, bool full) {
    s.failing = popcnt_planes_fail(snap[m]);
    if (!full) {
        s.distinct = 9999;
        s.bad_classes = 9999;
        s.inversions = 9999;
        s.gate26_distinct = 0;
        return;
    }
    EvalDetail d;
    analyze_planes_fast(snap[m], d, false);
    s = d.score;
    s.gate26_distinct = (m >= GATE26) ? distinct_outputs_fast(snap[GATE26]) : distinct_outputs_fast(snap[m]);
}

static void rebuild(Island& is, int from = 0) {
    if (from == 0) is.snap[0] = INIT;
    apply_seq(is.snap, is.gates, from);
    score_from_snaps(is.snap, (int)is.gates.size(), is.score, true);
}

static Gate rand_pair(RNG& rng) { return PAIRS[rng(N_PAIRS)]; }

static Gate rand_pair_except(RNG& rng, Gate avoid) {
    Gate g;
    do { g = rand_pair(rng); } while (gate_eq(g, avoid));
    return g;
}

static void random_network(std::vector<Gate>& g, RNG& rng, bool matching_prefix) {
    g.assign(N_GATES, Gate{0, 1});
    int t = 0;
    if (matching_prefix) {
        // Random perfect matching on 14 wires (7 comparators), then random fill.
        int wires[N_WIRES];
        for (int i = 0; i < N_WIRES; ++i) wires[i] = i;
        for (int i = N_WIRES - 1; i > 0; --i) std::swap(wires[i], wires[rng(i + 1)]);
        for (int k = 0; k < N_WIRES; k += 2) {
            int a = wires[k], b = wires[k + 1];
            if (a > b) std::swap(a, b);
            g[t++] = Gate{(uint8_t)a, (uint8_t)b};
        }
    }
    for (; t < N_GATES; ++t) {
        Gate cand;
        int guard = 0;
        do {
            cand = rand_pair(rng);
            guard++;
        } while (t > 0 && gate_eq(cand, g[t - 1]) && guard < 20);
        g[t] = cand;
    }
}

static int prefix_distinct(const std::vector<Gate>& g, int plen) {
    Planes p = INIT;
    for (int i = 0; i < plen; ++i) apply_gate_avx(p, g[i]);
    return distinct_outputs_fast(p);
}

static void greedy_suffix(std::vector<Gate>& g, RNG& rng) {
    Planes p = INIT;
    for (int i = 0; i < GATE26; ++i) apply_gate_avx(p, g[i]);
    for (int t = GATE26; t < N_GATES; ++t) {
        int best_f = N_INPUTS + 1;
        Gate best = PAIRS[0];
        int best_d = N_INPUTS;
        for (int c = 0; c < N_PAIRS; ++c) {
            Planes q = p;
            apply_gate_avx(q, PAIRS[c]);
            int f = popcnt_planes_fail(q);
            if (f < best_f) {
                best_f = f;
                best = PAIRS[c];
                best_d = distinct_outputs_fast(q);
            } else if (f == best_f) {
                int dd = distinct_outputs_fast(q);
                if (dd < best_d) { best_d = dd; best = PAIRS[c]; }
            }
        }
        if (rng.uniform() < 0.15) best = PAIRS[rng(N_PAIRS)];
        g[t] = best;
        apply_gate_avx(p, g[t]);
    }
}

static bool soft_prefix(std::vector<Gate>& g, RNG& rng) {
    // Random 26-gate prefixes usually still have 330+ distinct outputs.
    // Build a collapsing prefix, then mutate a known-width prefix into the
    // 150-250 band instead of falling into the 112-output trap.
    auto known = known_n14_c51();
    for (int attempt = 0; attempt < 80; ++attempt) {
        g.assign(N_GATES, Gate{0, 1});
        for (int i = 0; i < GATE26; ++i) g[i] = known[i];
        int muts = rng(5);  // 0..4 prefix mutations
        for (int m = 0; m < muts; ++m) g[rng(GATE26)] = rand_pair(rng);
        // Occasionally rebuild from a random matching and collapse greedily.
        if (attempt >= 40) {
            random_network(g, rng, true);
            Planes p = INIT;
            for (int t = 0; t < 7; ++t) apply_gate_avx(p, g[t]);
            for (int t = 7; t < GATE26; ++t) {
                int best_d = N_INPUTS;
                Gate best = PAIRS[rng(N_PAIRS)];
                for (int c = 0; c < N_PAIRS; ++c) {
                    Planes q = p;
                    apply_gate_avx(q, PAIRS[c]);
                    int d = distinct_outputs_fast(q);
                    if (d < best_d) { best_d = d; best = PAIRS[c]; }
                }
                if (rng.uniform() < 0.35) best = PAIRS[rng(N_PAIRS)];
                g[t] = best;
                apply_gate_avx(p, best);
            }
        }
        int d = prefix_distinct(g, GATE26);
        if (d >= 150 && d <= 250) {
            greedy_suffix(g, rng);
            return true;
        }
    }
    return false;
}

static std::vector<Gate> deletion_seed(int idx51) {
    auto g = known_n14_c51();
    g.erase(g.begin() + idx51);
    return g;
}

static std::vector<Gate> insert_n13_seed(RNG& rng) {
    // Place the 13-sorter on 13 of 14 wires, then insert the leftover wire with
    // a linear bubble of 13 comparators, then drop extras / pad to 50.
    auto n13 = known_n13_c45();
    int skip = rng(N_WIRES);
    auto mapw = [&](int w) { return w >= skip ? w + 1 : w; };
    std::vector<Gate> g;
    for (auto c : n13) {
        int a = mapw(c.i), b = mapw(c.j);
        if (a > b) std::swap(a, b);
        g.push_back(Gate{(uint8_t)a, (uint8_t)b});
    }
    // Bubble wire `skip` into position: compare with every other wire, biased
    // toward the sorted order of the remaining wires.
    for (int w = 0; w < N_WIRES && (int)g.size() < N_GATES; ++w) {
        if (w == skip) continue;
        int a = skip, b = w;
        if (a > b) std::swap(a, b);
        g.push_back(Gate{(uint8_t)a, (uint8_t)b});
    }
    while ((int)g.size() < N_GATES) g.push_back(rand_pair(rng));
    if ((int)g.size() > N_GATES) g.resize(N_GATES);
    return g;
}

static void save_witness_unlocked(const std::vector<Gate>& gates, const Score& s, const char* tag) {
    mkdir(g_outdir.c_str(), 0755);
    uint64_t h = network_hash(gates);
    char path[512];
    std::snprintf(path, sizeof(path), "%s/fail%02d_g26_%d_%s_%llx.json",
                  g_outdir.c_str(), s.failing, s.gate26_distinct, tag,
                  (unsigned long long)(h & 0xffffffffULL));
    uint64_t hsh = network_hash(gates);
    for (uint64_t old : g_saved_hashes) if (old == hsh) return;
    g_saved_hashes.push_back(hsh);
    EvalDetail d;
    Planes p = INIT;
    Planes p26 = INIT;
    for (int t = 0; t < (int)gates.size(); ++t) {
        apply_gate_avx(p, gates[t]);
        if (t + 1 == GATE26) p26 = p;
    }
    analyze_planes_fast(p, d, true);
    std::ofstream out(path);
    out << "{\n";
    out << "  \"n\": 14,\n";
    out << "  \"comparators\": " << gates.size() << ",\n";
    out << "  \"failing_inputs\": " << d.score.failing << ",\n";
    out << "  \"sorted_inputs\": " << (N_INPUTS - d.score.failing) << ",\n";
    out << "  \"distinct_outputs\": " << d.score.distinct << ",\n";
    out << "  \"n_bad_output_classes\": " << d.score.bad_classes << ",\n";
    out << "  \"gate26_distinct_outputs\": " << distinct_outputs_fast(p26) << ",\n";
    out << "  \"tag\": \"" << tag << "\",\n";
    out << "  \"gates\": " << gates_to_inline(gates) << ",\n";
    out << "  \"bad_output_class_masks\": [";
    for (int i = 0; i < d.n_bad; ++i) {
        if (i) out << ", ";
        out << d.bad[i];
    }
    out << "]\n}\n";
    if (d.score.failing <= 6) g_saved_le6++;
    std::printf("saved %s fail=%d distinct=%d bad=%d g26=%d\n",
                path, d.score.failing, d.score.distinct, d.score.bad_classes,
                distinct_outputs_fast(p26));
    std::fflush(stdout);
}

static void consider_global(const Island& is, const char* tag) {
    if (is.score.failing > 6 && !score_better(is.score, g_best_score)) return;
    std::lock_guard<std::mutex> lock(g_mu);
    bool better = score_better(is.score, g_best_score);
    if (better) {
        g_best_score = is.score;
        g_best_gates = is.gates;
        g_best_fail.store(is.score.failing);
        std::printf("NEW_BEST fail=%d distinct=%d bad=%d inv=%d g26=%d tag=%s evals=%llu\n",
                    is.score.failing, is.score.distinct, is.score.bad_classes,
                    is.score.inversions, is.score.gate26_distinct, tag,
                    (unsigned long long)g_evals.load());
        std::fflush(stdout);
        save_witness_unlocked(is.gates, is.score, tag);
        std::ofstream ck("data/best_checkpoint.json");
        ck << "{\n  \"failing_inputs\": " << is.score.failing
           << ",\n  \"distinct_outputs\": " << is.score.distinct
           << ",\n  \"n_bad_output_classes\": " << is.score.bad_classes
           << ",\n  \"gate26_distinct_outputs\": " << is.score.gate26_distinct
           << ",\n  \"gates\": " << gates_to_inline(is.gates) << "\n}\n";
    } else if (is.score.failing <= 6 && g_saved_le6 < 48) {
        save_witness_unlocked(is.gates, is.score, tag);
    }
    if (is.score.failing == 0) g_found_zero.store(1);
}

enum MoveKind {
    MV_ONE = 0, MV_TWO, MV_THREE, MV_REVERSE, MV_SHUFFLE, MV_RELOCATE,
    MV_SWAP, MV_CROSS, MV_PERM, MV_KIND_COUNT
};

static int first_diff(const std::vector<Gate>& a, const std::vector<Gate>& b) {
    int m = (int)std::min(a.size(), b.size());
    for (int i = 0; i < m; ++i) if (!gate_eq(a[i], b[i])) return i;
    return m;
}

static void apply_move(Island& is, RNG& rng, const std::vector<Island>& islands, MoveKind kind,
                       std::vector<Gate>& cand) {
    cand = is.gates;
    switch (kind) {
        case MV_ONE: {
            int p = rng(N_GATES);
            cand[p] = rand_pair_except(rng, cand[p]);
            break;
        }
        case MV_TWO: {
            int p1 = rng(N_GATES), p2 = rng(N_GATES);
            if (p2 == p1) p2 = (p1 + 1) % N_GATES;
            cand[p1] = rand_pair_except(rng, cand[p1]);
            cand[p2] = rand_pair_except(rng, cand[p2]);
            break;
        }
        case MV_THREE: {
            int p1 = rng(N_GATES), p2 = rng(N_GATES), p3 = rng(N_GATES);
            cand[p1] = rand_pair_except(rng, cand[p1]);
            cand[p2] = rand_pair_except(rng, cand[p2]);
            cand[p3] = rand_pair_except(rng, cand[p3]);
            break;
        }
        case MV_REVERSE: {
            int a = rng(N_GATES), b = rng(N_GATES);
            if (a > b) std::swap(a, b);
            if (b - a < 1) b = std::min(N_GATES - 1, a + 2);
            std::reverse(cand.begin() + a, cand.begin() + b + 1);
            break;
        }
        case MV_SHUFFLE: {
            int a = rng(N_GATES - 3);
            int len = 3 + rng(6);
            int b = std::min(N_GATES, a + len);
            for (int i = b - 1; i > a; --i) std::swap(cand[i], cand[a + rng(i - a + 1)]);
            break;
        }
        case MV_RELOCATE: {
            int from = rng(N_GATES);
            int to = rng(N_GATES);
            Gate g = cand[from];
            cand.erase(cand.begin() + from);
            if (to > from) to--;
            cand.insert(cand.begin() + to, g);
            break;
        }
        case MV_SWAP: {
            int p1 = rng(N_GATES), p2 = rng(N_GATES);
            std::swap(cand[p1], cand[p2]);
            break;
        }
        case MV_CROSS: {
            std::vector<Gate> donor;
            {
                std::lock_guard<std::mutex> lock(g_mu);
                donor = islands[rng(N_ISLANDS)].gates;
            }
            int cut = 20 + rng(11);  // gates 20..30
            if (rng.uniform() < 0.5) {
                for (int i = cut; i < N_GATES; ++i) cand[i] = donor[i];
            } else {
                for (int i = 0; i < cut; ++i) cand[i] = donor[i];
            }
            break;
        }
        case MV_PERM: {
            std::vector<Gate> donor;
            {
                std::lock_guard<std::mutex> lock(g_mu);
                donor = islands[rng(N_ISLANDS)].gates;
            }
            int perm[N_WIRES];
            for (int i = 0; i < N_WIRES; ++i) perm[i] = i;
            for (int i = N_WIRES - 1; i > 0; --i) std::swap(perm[i], perm[rng(i + 1)]);
            int cut = 20 + rng(11);
            for (int i = cut; i < N_GATES; ++i) {
                int a = perm[donor[i].i];
                int b = perm[donor[i].j];
                if (a > b) std::swap(a, b);
                cand[i] = Gate{(uint8_t)a, (uint8_t)b};
            }
            break;
        }
        default: break;
    }
}

static bool accept_sa(const Score& cur, const Score& nxt, double temp, RNG& rng) {
    if (score_better(nxt, cur)) return true;
    if (nxt.failing > cur.failing + 12) return false;
    double e0 = (double)cur.failing * 40.0 + (double)cur.distinct + 0.05 * cur.bad_classes;
    double e1 = (double)nxt.failing * 40.0 + (double)nxt.distinct + 0.05 * nxt.bad_classes;
    double de = e1 - e0;
    if (de <= 0) return true;
    return rng.uniform() < std::exp(-de / std::max(0.05, temp));
}

static void seed_island(Island& is, int id, RNG& rng) {
    is.gates.assign(N_GATES, Gate{0, 1});
    int family = id % 8;
    if (family == 0) {
        if (id == 0) {
            is.gates = deletion_seed(33);  // keep one 6-failure anchor
        } else if (!soft_prefix(is.gates, rng)) {
            random_network(is.gates, rng, true);
        }
    } else if (family == 1) {
        int dels[] = {13, 18, 20, 24, 33, 50, 0, 46};
        is.gates = deletion_seed(dels[rng(8)]);
        is.gates[rng(N_GATES)] = rand_pair(rng);
    } else if (family == 2) {
        auto g52 = known_n14_c52();
        int a = rng((int)g52.size());
        g52.erase(g52.begin() + a);
        int b = rng((int)g52.size());
        g52.erase(g52.begin() + b);
        is.gates = g52;
    } else if (family == 3) {
        if (!soft_prefix(is.gates, rng)) random_network(is.gates, rng, true);
    } else if (family == 4) {
        random_network(is.gates, rng, true);
    } else if (family == 5) {
        is.gates = insert_n13_seed(rng);
    } else if (family == 6) {
        // Perturb the 51-network prefix (g26=187) then greedy-complete.
        auto g51 = known_n14_c51();
        is.gates.assign(g51.begin(), g51.begin() + N_GATES);
        int muts = 1 + rng(4);
        for (int m = 0; m < muts; ++m) {
            int p = rng(GATE26);
            is.gates[p] = rand_pair(rng);
        }
        int d = prefix_distinct(is.gates, GATE26);
        if (d < 140 || d > 280) {
            // fall back to a deletion seed rather than a tight trap
            is.gates = deletion_seed(33);
        } else {
            Planes p = INIT;
            for (int i = 0; i < GATE26; ++i) apply_gate_avx(p, is.gates[i]);
            for (int t = GATE26; t < N_GATES; ++t) {
                int best_f = N_INPUTS + 1;
                Gate best = is.gates[t];
                for (int c = 0; c < N_PAIRS; ++c) {
                    Planes q = p;
                    apply_gate_avx(q, PAIRS[c]);
                    int f = popcnt_planes_fail(q);
                    if (f < best_f) { best_f = f; best = PAIRS[c]; }
                }
                is.gates[t] = best;
                apply_gate_avx(p, best);
            }
        }
    } else {
        random_network(is.gates, rng, false);
        // Force asymmetry: avoid a fully layered matching structure.
        for (int m = 0; m < 10; ++m) is.gates[rng(N_GATES)] = rand_pair(rng);
    }
    rebuild(is, 0);
    is.temp = 6.0 + (id % 5);
    is.stall = 0;
    is.steps = 0;
}

static std::atomic<int> g_sat_busy{0};

static void maybe_fire_sat(const std::vector<Gate>& gates, int fail) {
    if (fail > 3 || fail == 0) return;
    int expected = 0;
    if (!g_sat_busy.compare_exchange_strong(expected, 1)) return;
    {
        std::lock_guard<std::mutex> lock(g_mu);
        std::ofstream out("data/sat_candidate.json");
        out << "{\n  \"failing_inputs\": " << fail
            << ",\n  \"gates\": " << gates_to_inline(gates) << "\n}\n";
    }
    std::printf("FIRE_SAT fail=%d prefixes 32/36/40/44\n", fail);
    std::fflush(stdout);
    int prefixes[] = {40, 42, 44, 46};
    for (int p : prefixes) {
        std::string cmd = "./sat_finish --gates data/sat_candidate.json --prefix " + std::to_string(p)
            + " --timeout 20 > data/sat_finish_" + std::to_string(p) + ".log 2>&1";
        int rc = std::system(cmd.c_str());
        std::printf("sat_finish prefix=%d rc=%d\n", p, rc);
        std::fflush(stdout);
        if (rc == 0) {
            g_found_zero.store(1);
            break;
        }
    }
    g_sat_busy.store(0);
}

int main(int argc, char** argv) {
    double seconds = 180.0;
    uint64_t seed = 0xC0FFEE1234ULL;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
        else if (a == "--seed" && i + 1 < argc) seed = std::strtoull(argv[++i], nullptr, 10);
        else if (a == "--outdir" && i + 1 < argc) g_outdir = argv[++i];
    }
    mkdir("data", 0755);
    mkdir(g_outdir.c_str(), 0755);
    all_pairs(PAIRS);
    planes_init_inputs(INIT);

    // Sanity: known 51-sorter.
    {
        auto g51 = known_n14_c51();
        int d = 0, b = 0;
        int f = independent_failing_count(g51, &d, &b);
        if (f != 0 || d != 15) {
            std::fprintf(stderr, "known 51-network failed sanity check\n");
            return 2;
        }
        std::printf("sanity_51 ok g26=%d\n", prefix_distinct(g51, GATE26));
    }

    std::vector<Island> islands(N_ISLANDS);
    g_best_score.failing = N_INPUTS;
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < N_ISLANDS; ++i) {
        RNG rng(seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(i + 1));
        seed_island(islands[i], i, rng);
    }
    for (int i = 0; i < N_ISLANDS; ++i) {
        std::printf("island %d seed fail=%d distinct=%d bad=%d g26=%d\n",
                    i, islands[i].score.failing, islands[i].score.distinct,
                    islands[i].score.bad_classes, islands[i].score.gate26_distinct);
        consider_global(islands[i], "seed");
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> stop{0};

    #pragma omp parallel
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
        int nth = omp_get_num_threads();
#else
        int nth = 1;
#endif
        RNG rng(seed ^ (0x94d049bb133111ebULL * (uint64_t)(tid + 3)));
        std::vector<Gate> cand;
        std::vector<Gate> saved;
        std::vector<int> owned_ids;
        for (int i = tid; i < N_ISLANDS; i += nth) owned_ids.push_back(i);
        std::vector<Island> owned;
        owned.reserve(owned_ids.size());
        for (int id : owned_ids) owned.push_back(islands[id]);
        if (owned.empty()) {
            // No island for this thread.
        }
        while (!owned.empty() && !stop.load() && !g_found_zero.load()) {
            auto now = std::chrono::steady_clock::now();
            double elapsed = std::chrono::duration<double>(now - t0).count();
            if (elapsed >= seconds) { stop.store(1); break; }

            int pick = rng((int)owned.size());
            int id = owned_ids[pick];
            Island& local = owned[pick];

            MoveKind kind = (MoveKind)rng(MV_KIND_COUNT);
            if (local.score.failing <= 12 && rng.uniform() < 0.55)
                kind = (rng.uniform() < 0.5) ? MV_ONE : ((rng.uniform() < 0.5) ? MV_TWO : MV_THREE);

            apply_move(local, rng, islands, kind, cand);
            int from = first_diff(local.gates, cand);
            saved = local.gates;
            local.gates.swap(cand);
            apply_seq(local.snap, local.gates, from);
            Score ns;
            ns.failing = popcnt_planes_fail(local.snap[N_GATES]);
            ns.distinct = local.score.distinct;
            ns.bad_classes = local.score.bad_classes;
            ns.inversions = local.score.inversions;
            ns.gate26_distinct = local.score.gate26_distinct;
            g_evals.fetch_add(1, std::memory_order_relaxed);

            bool interesting = ns.failing <= local.score.failing + 2 || ns.failing <= 24;
            if (interesting) score_from_snaps(local.snap, N_GATES, ns, true);

            if (accept_sa(local.score, ns, local.temp, rng)) {
                local.score = ns;
                if (local.score.distinct == 9999)
                    score_from_snaps(local.snap, N_GATES, local.score, true);
                local.stall = 0;
                {
                    std::lock_guard<std::mutex> lock(g_mu);
                    islands[id].gates = local.gates;
                    islands[id].score = local.score;
                }
                consider_global(local, "sa");
                if (local.score.failing <= 3) maybe_fire_sat(local.gates, local.score.failing);
            } else {
                local.gates.swap(saved);
                apply_seq(local.snap, local.gates, from);
                local.stall++;
            }
            local.steps++;
            local.temp *= 0.9995;
            if (local.temp < 0.15) local.temp = 0.15;
            if (local.stall > 4000) {
                local.temp = 4.0 + rng.uniform() * 6.0;
                local.stall = 0;
                int p = rng(N_GATES);
                local.gates[p] = rand_pair(rng);
                rebuild(local, p);
                std::lock_guard<std::mutex> lock(g_mu);
                islands[id].gates = local.gates;
                islands[id].score = local.score;
            }

            if ((local.steps % 2000) == 0) {
                std::vector<Gate> best_copy;
                Score best_sc;
                {
                    std::lock_guard<std::mutex> lock(g_mu);
                    best_copy = g_best_gates;
                    best_sc = g_best_score;
                }
                if (!best_copy.empty() && local.score.failing > best_sc.failing + 8) {
                    local.gates = best_copy;
                    int p = rng(N_GATES);
                    local.gates[p] = rand_pair(rng);
                    rebuild(local, 0);
                    local.temp = 3.0;
                    std::lock_guard<std::mutex> lock(g_mu);
                    islands[id].gates = local.gates;
                    islands[id].score = local.score;
                }
            }

            if (tid == 0 && (g_evals.load() % 250000ULL) < 4) {
                auto now2 = std::chrono::steady_clock::now();
                double el = std::chrono::duration<double>(now2 - t0).count();
                std::printf("progress t=%.1fs evals=%llu best_fail=%d best_dist=%d best_g26=%d\n",
                            el, (unsigned long long)g_evals.load(), g_best_score.failing,
                            g_best_score.distinct, g_best_score.gate26_distinct);
                std::fflush(stdout);
            }
        }
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    std::printf("DONE seconds=%.2f evals=%llu best_fail=%d distinct=%d bad=%d g26=%d saved_le6=%d\n",
                sec, (unsigned long long)g_evals.load(), g_best_score.failing,
                g_best_score.distinct, g_best_score.bad_classes, g_best_score.gate26_distinct,
                g_saved_le6);
    std::printf("best_gates %s\n", gates_to_inline(g_best_gates).c_str());

    std::ofstream sum("data/search_summary.json");
    sum << "{\n  \"seconds\": " << sec
        << ",\n  \"evals\": " << g_evals.load()
        << ",\n  \"failing_inputs\": " << g_best_score.failing
        << ",\n  \"distinct_outputs\": " << g_best_score.distinct
        << ",\n  \"n_bad_output_classes\": " << g_best_score.bad_classes
        << ",\n  \"gate26_distinct_outputs\": " << g_best_score.gate26_distinct
        << ",\n  \"gates\": " << gates_to_inline(g_best_gates) << "\n}\n";

    if (g_best_score.failing == 0) {
        std::ofstream w("witness_n14_c50.json");
        w << "{\n  \"n\": 14,\n  \"comparators\": 50,\n  \"failing_inputs\": 0,\n"
          << "  \"distinct_outputs\": " << g_best_score.distinct << ",\n"
          << "  \"gate26_distinct_outputs\": " << g_best_score.gate26_distinct << ",\n"
          << "  \"gates\": " << gates_to_inline(g_best_gates) << "\n}\n";
    }
    return g_best_score.failing == 0 ? 0 : 1;
}
