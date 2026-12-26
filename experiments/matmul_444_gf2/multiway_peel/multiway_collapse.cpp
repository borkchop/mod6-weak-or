// Engine 1: higher-order multi-term collapse + non-flip rewrites over GF(2).
// Searches for rank drops via 3->2 / 4->3 / 5->4 / 6->5 subset collapses,
// equal-factor cluster rank reductions, flips, 2->3 expansions, and isotropy.

#include "gf2_common.hpp"

#include <atomic>
#include <chrono>
#include <dirent.h>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

struct Best {
    std::mutex mu;
    int rank = 999;
    Scheme S{};
    std::string source;
    long long steps = 0;
    long long collapses = 0;
    long long rewrites = 0;
    long long expansions = 0;
    long long flips = 0;
    long long isotropy = 0;
    int seeds_done = 0;
};

static std::atomic<bool> g_hit{false};
static std::string g_outdir;
static std::string g_ckdir;

static void write_hit(const Scheme& S, const std::string& why) {
    if (!scheme_equals_matmul(S)) return;
    if (S.r > 46) return;
    std::string sch = g_outdir + "/CANDIDATE_RANK_" + std::to_string(S.r) + ".sch";
    std::string js = g_outdir + "/CANDIDATE_RANK_" + std::to_string(S.r) + ".json";
    save_sch(sch, S, why);
    save_json_scheme(js, S, why);
    std::ofstream flag(g_outdir + "/HIT_RANK_LE_46");
    flag << S.r << " " << why << "\n";
    g_hit = true;
    std::cerr << "HIT rank " << S.r << " " << why << "\n";
}

static void consider_best(Best& B, const Scheme& S, const std::string& src) {
    if (!scheme_equals_matmul(S)) return;
    std::lock_guard<std::mutex> lk(B.mu);
    if (S.r < B.rank) {
        B.rank = S.r;
        B.S = S;
        B.source = src;
        save_sch(g_ckdir + "/best_multiway.sch", S, src);
        save_json_scheme(g_ckdir + "/best_multiway.json", S, src);
        std::cerr << "NEW BEST multiway rank " << S.r << " from " << src << "\n";
        if (S.r <= 46) write_hit(S, src);
    }
}

static bool applicable_flip(Scheme& S, Rng& rng) {
    if (S.r < 2) return false;
    // collect pairs that share a factor
    int best_i = -1, best_j = -1, best_mode = -1;
    int seen = 0;
    for (int tries = 0; tries < S.r * 2; tries++) {
        int i = rng(S.r), j = rng(S.r);
        if (i == j) continue;
        for (int mode = 0; mode < 3; mode++) {
            bool share = (mode == 0 && S.u[i] == S.u[j]) ||
                         (mode == 1 && S.v[i] == S.v[j]) ||
                         (mode == 2 && S.w[i] == S.w[j]);
            if (!share) continue;
            seen++;
            if (rng(seen) == 0) { best_i = i; best_j = j; best_mode = mode; }
        }
    }
    if (best_i < 0) return false;
    return try_flip(S, best_i, best_j, best_mode);
}

static void checkpoint(const Best& B, double elapsed, const char* phase);

static void walk_scheme(Scheme S, const std::string& name, Best& B, uint64_t seed,
                        double t_end, int node_limit, double t0) {
    static std::mutex ck_mu;
    static double next_ck = 0;
    Rng rng(seed);
    full_reduce(S);
    collapse_scan(S, rng, 5, 80, 40, node_limit);
    consider_best(B, S, name + "/init");

    Scheme cur = S;
    int stall = 0;
    while (now_sec() < t_end && !g_hit.load()) {
        B.steps++;
        int roll = rng(100);
        if (roll < 35) {
            if (applicable_flip(cur, rng)) B.flips++;
        } else if (roll < 50) {
            if (rewrite_subset_same_rank(cur, rng, 3 + rng(2))) B.rewrites++;
        } else if (roll < 62) {
            Scheme tmp = cur;
            if (expand_two_to_three(tmp, rng)) {
                B.expansions++;
                full_reduce(tmp);
                collapse_scan(tmp, rng, 4, 20, 0, node_limit / 2);
                if (scheme_equals_matmul(tmp) && tmp.r <= cur.r + 2) cur = tmp;
            }
        } else if (roll < 72) {
            Scheme tmp = cur;
            if (random_isotropy(tmp, rng)) {
                B.isotropy++;
                cur = tmp;
            }
        } else if (roll < 88) {
            int before = cur.r;
            int d = collapse_scan(cur, rng, 6, 40, 20, node_limit);
            if (d) B.collapses += d;
            if (cur.r < before) stall = 0;
        } else {
            // random factor perturbation of one term, then repair? skip: keep tensor
            // by a plus rewrite already covered. Do a short collapse instead.
            collapse_scan(cur, rng, 4, 0, 0, node_limit / 2);
        }
        full_reduce(cur);
        if (!scheme_equals_matmul(cur)) {
            cur = S; // restore last verified seed basin start if a bug appears
            stall++;
            continue;
        }
        consider_best(B, cur, name);
        if (cur.r < S.r) {
            S = cur;
            stall = 0;
        } else {
            stall++;
        }
        if (now_sec() >= next_ck) {
            std::lock_guard<std::mutex> lk(ck_mu);
            if (now_sec() >= next_ck) {
                checkpoint(B, now_sec() - t0, "walk");
                next_ck = now_sec() + 60.0;
            }
        }
        if (stall > 400) {
            // kick: isotropy + rewrite, allow temporary rank growth via expansion
            random_isotropy(cur, rng);
            rewrite_subset_same_rank(cur, rng, 3);
            expand_two_to_three(cur, rng);
            full_reduce(cur);
            if (!scheme_equals_matmul(cur)) cur = S;
            stall = 0;
        }
        // keep walk rank from exploding
        if (cur.r > 56) cur = S;
    }
    consider_best(B, cur, name + "/end");
    B.seeds_done++;
}

static std::vector<std::string> list_sch(const std::string& dir) {
    std::vector<std::string> out;
    DIR* d = opendir(dir.c_str());
    if (!d) return out;
    while (auto* e = readdir(d)) {
        std::string n = e->d_name;
        if (n.size() > 4 && n.substr(n.size() - 4) == ".sch") out.push_back(dir + "/" + n);
    }
    closedir(d);
    std::sort(out.begin(), out.end());
    return out;
}

static void checkpoint(const Best& B, double elapsed, const char* phase) {
    std::ofstream out(g_ckdir + "/multiway_checkpoint.json");
    out << "{\n"
        << "  \"phase\": \"" << phase << "\",\n"
        << "  \"elapsed_sec\": " << elapsed << ",\n"
        << "  \"best_rank\": " << B.rank << ",\n"
        << "  \"best_source\": \"" << B.source << "\",\n"
        << "  \"steps\": " << B.steps << ",\n"
        << "  \"collapses\": " << B.collapses << ",\n"
        << "  \"rewrites\": " << B.rewrites << ",\n"
        << "  \"expansions\": " << B.expansions << ",\n"
        << "  \"flips\": " << B.flips << ",\n"
        << "  \"isotropy\": " << B.isotropy << ",\n"
        << "  \"seeds_done\": " << B.seeds_done << "\n"
        << "}\n";
    std::cerr << "[multiway ckpt] t=" << elapsed << "s best=" << B.rank
              << " steps=" << B.steps << " collapses=" << B.collapses
              << " rewrites=" << B.rewrites << "\n";
}

int main(int argc, char** argv) {
    std::string seed_dir = "seeds";
    double seconds = 60;
    int threads = 0;
    g_outdir = ".";
    g_ckdir = "checkpoints";
    int node_limit = 25000;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seeds" && i + 1 < argc) seed_dir = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) g_outdir = argv[++i];
        else if (a == "--ckpt" && i + 1 < argc) g_ckdir = argv[++i];
        else if (a == "--nodes" && i + 1 < argc) node_limit = std::atoi(argv[++i]);
    }
    if (threads > 0) omp_set_num_threads(threads);

    auto seeds = list_sch(seed_dir);
    auto r48 = list_sch(seed_dir + "/r48");
    auto sym = list_sch(seed_dir + "/sym");
    std::cerr << "multiway seeds: base=" << seeds.size() << " r48=" << r48.size()
              << " sym=" << sym.size() << " seconds=" << seconds << "\n";
    if (seeds.empty()) {
        std::cerr << "no seeds\n";
        return 1;
    }

    // isotropy self-test on first valid seed
    {
        Scheme S;
        load_sch(seeds[0], S);
        Rng rng(1);
        if (!detect_isotropy_variant(S, rng))
            std::cerr << "warning: no isotropy variant verified\n";
        else
            std::cerr << "isotropy variant " << g_isotropy_variant << " verified\n";
        if (!scheme_equals_matmul(S)) {
            std::cerr << "seed failed Brent: " << seeds[0] << "\n";
            return 1;
        }
    }

    Best B;
    double t0 = now_sec();
    double t_end = t0 + seconds;
    double next_ck = t0 + 60.0;

    // Phase A: collapse scan of every base seed and a large rank-48 sample, in parallel.
    std::vector<std::string> scan = seeds;
    for (size_t i = 0; i < r48.size(); i++) scan.push_back(r48[i]);
    for (size_t i = 0; i < sym.size(); i++) scan.push_back(sym[i]);

    #pragma omp parallel
    {
        Rng rng(0xC0FFEEULL ^ (uint64_t)omp_get_thread_num() * 0x9e3779b97f4a7c15ULL);
        #pragma omp for schedule(dynamic)
        for (int i = 0; i < (int)scan.size(); i++) {
            if (g_hit.load() || now_sec() > t_end) continue;
            Scheme S;
            if (!load_sch(scan[i], S)) continue;
            if (!scheme_equals_matmul(S)) continue;
            int r0 = S.r;
            full_reduce(S);
            collapse_scan(S, rng, 6, 120, 60, node_limit);
            if (scheme_equals_matmul(S)) {
                consider_best(B, S, scan[i]);
                if (S.r < r0) {
                    #pragma omp critical
                    std::cerr << "scan drop " << r0 << " -> " << S.r << " " << scan[i] << "\n";
                }
            }
            #pragma omp atomic
            B.seeds_done++;
            if (now_sec() >= next_ck) {
                #pragma omp critical
                {
                    if (now_sec() >= next_ck) {
                        checkpoint(B, now_sec() - t0, "scan");
                        next_ck = now_sec() + 60.0;
                    }
                }
            }
        }
    }

    checkpoint(B, now_sec() - t0, "scan_done");

    // Phase B: sustained walks from the best base seeds, especially C5 / rank-47 / rank-48.
    std::vector<std::string> walk_seeds = seeds;
    // add a spread of rank-48 schemes
    for (size_t i = 0; i < r48.size(); i += std::max<size_t>(1, r48.size() / 80))
        walk_seeds.push_back(r48[i]);

    #pragma omp parallel
    {
        #pragma omp for schedule(dynamic)
        for (int i = 0; i < (int)walk_seeds.size(); i++) {
            if (g_hit.load() || now_sec() >= t_end) continue;
            Scheme S;
            if (!load_sch(walk_seeds[i], S)) continue;
            if (!scheme_equals_matmul(S)) continue;
            // each walker gets a slice of remaining time, but loops until global deadline
            walk_scheme(S, walk_seeds[i], B, 0xABCDEF ^ (uint64_t)i * 1315423911u, t_end, node_limit, t0);
            if (now_sec() >= next_ck) {
                #pragma omp critical
                {
                    if (now_sec() >= next_ck) {
                        checkpoint(B, now_sec() - t0, "walk");
                        next_ck = now_sec() + 60.0;
                    }
                }
            }
        }
    }

    // If time remains, keep walking the current best and C5.
    while (now_sec() < t_end && !g_hit.load()) {
        Scheme S = B.S.r < 999 ? B.S : Scheme{};
        if (S.r == 0) load_sch(seeds[0], S);
        walk_scheme(S, "best_restart", B, (uint64_t)(now_sec() * 1e6), std::min(t_end, now_sec() + 30.0), node_limit, t0);
        checkpoint(B, now_sec() - t0, "restart");
    }

    checkpoint(B, now_sec() - t0, "done");
    std::cout << "multiway best_rank " << B.rank << " source " << B.source << "\n";
    return B.rank <= 46 ? 0 : 0;
}
