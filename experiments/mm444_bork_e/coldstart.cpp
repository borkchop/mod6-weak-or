// Lane E: cold-start non-basin descent for <4,4,4> over GF(2).
// Seeds are schoolbook 64, Strassen^2 49, rank-52 splits, and <4,4,2>+<4,4,2>.
// AlphaTensor / Chen rank-47 schemes are never used as initializers.

#include "gf2.hpp"
#include "seeds.hpp"
#include "local_sat.hpp"

#include <atomic>
#include <chrono>
#include <iostream>
#include <mutex>
#include <omp.h>
#include <unordered_map>
#include <unordered_set>

static std::unordered_set<std::string> KNOWN5;
static std::mutex Gmu;
static std::atomic<bool> STOP{false};
static std::atomic<long long> TRAJ{0};
static std::atomic<int> BEST_RANK{99};
static std::atomic<int> HITS46{0};
static std::atomic<int> NEWCLASS{0};
static int RANK_HIST[80];
static std::unordered_map<std::string, int> CLASS_COUNT;
static std::unordered_map<std::string, int> SEED_TRAJ;
static std::unordered_map<std::string, int> SEED_HIT47;
static Scheme BEST{};
static std::string OUTDIR = ".";
static int SECONDS = 390;
static int THREADS = 4;

static bool load_known5(const std::string& path) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    while (std::getline(in, line)) if (!line.empty()) KNOWN5.insert(line);
    return KNOWN5.size() == 5;
}

static void save_jsonl_scheme(const std::string& path, const Scheme& S, const std::string& origin) {
    std::ofstream out(path, std::ios::app);
    out << "{\"rank\":" << S.r << ",\"origin\":\"" << origin << "\",\"terms\":[";
    for (int i = 0; i < S.r; i++) {
        if (i) out << ",";
        out << "[" << S.u[i] << "," << S.v[i] << "," << S.w[i] << "]";
    }
    out << "]}\n";
}

static bool verify_rank46(const Scheme& S, const std::string& tag) {
    if (S.r > 46 || !scheme_equals_matmul(S)) return false;
    std::string sch = OUTDIR + "/certs/VERIFIED_RANK_46.sch";
    save_sch(sch, S, tag);
    save_json_scheme(OUTDIR + "/certs/VERIFIED_RANK_46.json", S, tag);
    std::string cmd = "python3 " + OUTDIR + "/verify_gf2_444.py --products 10000 " + sch;
    return std::system(cmd.c_str()) == 0;
}

static void consider(Scheme S, const std::string& origin, Rng& rng) {
    full_reduce(S);
    if (!scheme_equals_matmul(S)) return;
    int r = S.r;
    {
        std::lock_guard<std::mutex> lk(Gmu);
        if (r >= 0 && r < 80) RANK_HIST[r]++;
        if (r < BEST_RANK.load()) {
            BEST_RANK = r;
            BEST = S;
            save_sch(OUTDIR + "/certs/best_coldstart.sch", S, origin);
        }
    }
    if (r <= 46) {
        if (verify_rank46(S, origin)) {
            HITS46++;
            std::cerr << "RANK46 HIT origin=" << origin << " rank=" << r << "\n";
        }
        return;
    }
    if (r != 47) return;
    std::string sig = neighbor_rank_sig(S);
    bool known = KNOWN5.count(sig) != 0;
    {
        std::lock_guard<std::mutex> lk(Gmu);
        CLASS_COUNT[sig]++;
        SEED_HIT47[origin]++;
        save_jsonl_scheme(OUTDIR + "/pool/coldstart_rank47.jsonl", S, origin);
        if (!known) {
            NEWCLASS++;
            save_sch(OUTDIR + "/certs/new_class_rank47.sch", S, origin);
            std::ofstream fp(OUTDIR + "/fingerprints/new_classes.txt", std::ios::app);
            fp << sig << "\n";
            std::cerr << "NEW RANK-47 CLASS origin=" << origin << "\n";
        }
    }
    if (!known) {
        Scheme T = S;
        for (int k = 0; k < 24; k++) {
            Scheme U = T;
            if (k % 4 == 0) plus_arai(U, rng);
            else if (k % 4 == 1) random_flip(U, rng);
            else if (k % 4 == 2) random_s3_gl_jump(U, rng);
            else rewrite_subset_same_rank(U, rng, 4);
            collapse_scan(U, rng, 5, 30, 12, 1200);
            full_reduce(U);
            if (scheme_equals_matmul(U) && U.r <= 46 && verify_rank46(U, origin + "/newclass-drop")) HITS46++;
            if (scheme_equals_matmul(U) && U.r == 47) T = U;
        }
    }
}

static int span_with(const uint16_t* f, const int* idx, int k, uint16_t extra) {
    uint16_t v[16];
    for (int i = 0; i < k; i++) v[i] = f[idx[i]];
    v[k] = extra;
    return rank_bits(v, k + 1);
}

static bool grow_collapse(Scheme& S, Rng& rng, int k, bool use_sat) {
    if (S.r < k) return false;
    int idx[12];
    idx[0] = rng(S.r);
    int n = 1;
    while (n < k) {
        int best = -1, best_score = 99;
        for (int t = 0; t < S.r; t++) {
            bool used = false;
            for (int q = 0; q < n; q++) if (idx[q] == t) used = true;
            if (used) continue;
            int du = span_with(S.u, idx, n, S.u[t]);
            int dv = span_with(S.v, idx, n, S.v[t]);
            int dw = span_with(S.w, idx, n, S.w[t]);
            if (du > 6 || dv > 6 || dw > 6) continue;
            int score = du + dv + dw + rng(2);
            if (score < best_score) { best_score = score; best = t; }
        }
        if (best < 0) return false;
        idx[n++] = best;
    }
    std::sort(idx, idx + k);
    return try_collapse_subset_sat(S, idx, k, rng, use_sat);
}

static void sampled_collapse34(Scheme& S, Rng& rng, int n3, int n4) {
    full_reduce(S);
    for (int s = 0; s < n3 && S.r >= 3; s++) {
        int idx[3];
        for (int t = 0; t < 3; t++) {
            int x; bool ok;
            do {
                x = rng(S.r); ok = true;
                for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
            } while (!ok);
            idx[t] = x;
        }
        std::sort(idx, idx + 3);
        try_collapse_subset_sat(S, idx, 3, rng, false);
    }
    for (int s = 0; s < n4 && S.r >= 4; s++) {
        int idx[4];
        for (int t = 0; t < 4; t++) {
            int x; bool ok;
            do {
                x = rng(S.r); ok = true;
                for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
            } while (!ok);
            idx[t] = x;
        }
        std::sort(idx, idx + 4);
        try_collapse_subset_sat(S, idx, 4, rng, false);
    }
    full_reduce(S);
}

static void valid_share_expand(Scheme& S, Rng& rng) {
    if (S.r < 2 || S.r + 1 > MAXR) return;
    int i = rng(S.r), j = rng(S.r);
    if (i == j) j = (i + 1) % S.r;
    uint16_t u1 = S.u[i], v1 = S.v[i], w1 = S.w[i];
    uint16_t u2 = S.u[j], v2 = S.v[j], w2 = S.w[j];
    int mode = rng(3);
    if (mode == 0) {
        uint16_t du = (uint16_t)(u1 ^ u2);
        if (!du) return;
        S.u[j] = u1; S.v[j] = v2; S.w[j] = w2;
        S.u[S.r] = du; S.v[S.r] = v2; S.w[S.r] = w2; S.r++;
    } else if (mode == 1) {
        uint16_t dv = (uint16_t)(v1 ^ v2);
        if (!dv) return;
        S.v[j] = v1;
        S.u[S.r] = u2; S.v[S.r] = dv; S.w[S.r] = w2; S.r++;
    } else {
        uint16_t dw = (uint16_t)(w1 ^ w2);
        if (!dw) return;
        S.w[j] = w1;
        S.u[S.r] = u2; S.v[S.r] = v2; S.w[S.r] = dw; S.r++;
    }
    full_reduce(S);
}

static Scheme make_seed(int kind, Rng& rng) {
    Scheme S;
    if (kind == 0) S = schoolbook_444();
    else if (kind == 1) S = strassen_squared();
    else if (kind == 2) S = mm442_plus_442();
    else if (kind == 3) S = naive_442_plus_442();
    else {
        S = strassen_squared();
        for (int t = 0; t < 3; t++) split_term(S, rng);
    }
    random_isotropy(S, rng);
    if (rng(2)) apply_transpose_swap(S);
    for (int k = 0, cyc = rng(3); k < cyc; k++) apply_cycle(S);
    return S;
}

static const char* seed_name(int kind) {
    switch (kind) {
        case 0: return "schoolbook64";
        case 1: return "strassen49";
        case 2: return "strassen442x2_56";
        case 3: return "naive442x2_64";
        default: return "strassen_split52";
    }
}

static void reduce_pass(Scheme& S, Rng& rng, int sat_tries) {
    full_reduce(S);
    for (int t = 0; t < sat_tries && S.r > 46 && !STOP.load(); t++) {
        int k = (S.r >= 8 && (t % 3 != 2)) ? 8 : (S.r >= 7 ? 7 : 4);
        if (!grow_collapse(S, rng, k, true)) {
            if (rng(2)) random_flip(S, rng);
            else valid_share_expand(S, rng);
            full_reduce(S);
        }
    }
    sampled_collapse34(S, rng, 16, 8);
}

static void trajectory(Rng& rng, int kind, int sched) {
    Scheme S = make_seed(kind, rng);
    if (!scheme_equals_matmul(S)) return;

    if (sched == 0 && (rng(3) == 0)) {
        // Fast walk: many cheap trajectories, SAT only if rank stalls high.
        for (int it = 0; it < 40 && !STOP.load(); it++) {
            random_flip(S, rng);
            full_reduce(S);
            if ((it % 8) == 7) sampled_collapse34(S, rng, 8, 4);
        }
        if (S.r > 52) reduce_pass(S, rng, 4);
    } else if (sched == 0) {
        reduce_pass(S, rng, 10);
        for (int it = 0; it < 6 && S.r > 46 && !STOP.load(); it++) {
            Scheme T = S;
            random_flip(T, rng);
            reduce_pass(T, rng, 4);
            if (scheme_equals_matmul(T) && T.r <= S.r) S = T;
        }
    } else if (sched == 1) {
        for (int it = 0; it < 8 && !STOP.load(); it++) {
            if (S.r < 50) { plus_arai(S, rng); split_term(S, rng); }
            random_flip(S, rng);
            if (S.r > 56) reduce_pass(S, rng, 3);
        }
        reduce_pass(S, rng, 8);
    } else {
        for (int phase = 0; phase < 3 && !STOP.load(); phase++) {
            random_isotropy(S, rng);
            reduce_pass(S, rng, 5);
            for (int it = 0; it < 4; it++) {
                random_flip(S, rng);
                full_reduce(S);
            }
        }
        reduce_pass(S, rng, 6);
    }
    if (S.r <= 52 && !STOP.load()) {
        collapse_scan(S, rng, 4, 0, 0, 800);
        for (int t = 0; t < 12 && S.r > 46; t++) {
            if (!grow_collapse(S, rng, 7, true)) grow_collapse(S, rng, 4, true);
        }
        full_reduce(S);
    }
    TRAJ++;
    {
        std::lock_guard<std::mutex> lk(Gmu);
        SEED_TRAJ[seed_name(kind)]++;
    }
    consider(S, seed_name(kind), rng);
}

static void write_summary(double elapsed) {
    std::lock_guard<std::mutex> lk(Gmu);
    std::ofstream out(OUTDIR + "/logs/coldstart_summary.json");
    int n46 = 0, n47 = 0, n48 = 0, n49 = 0;
    for (int r = 0; r < 80; r++) {
        if (r <= 46) n46 += RANK_HIST[r];
        else if (r == 47) n47 += RANK_HIST[r];
        else if (r == 48) n48 += RANK_HIST[r];
        else n49 += RANK_HIST[r];
    }
    int known_hits = 0, new_hits = 0, known_cls = 0, new_cls = 0;
    for (auto& kv : CLASS_COUNT) {
        if (KNOWN5.count(kv.first)) { known_hits += kv.second; known_cls++; }
        else { new_hits += kv.second; new_cls++; }
    }
    out << "{\n";
    out << "  \"seconds\": " << elapsed << ",\n";
    out << "  \"trajectories\": " << TRAJ.load() << ",\n";
    out << "  \"best_rank\": " << BEST_RANK.load() << ",\n";
    out << "  \"hits46\": " << HITS46.load() << ",\n";
    out << "  \"final_rank_le46\": " << n46 << ",\n";
    out << "  \"final_rank_47\": " << n47 << ",\n";
    out << "  \"final_rank_48\": " << n48 << ",\n";
    out << "  \"final_rank_ge49\": " << n49 << ",\n";
    out << "  \"known5_classes_hit\": " << known_cls << ",\n";
    out << "  \"new_rank47_classes\": " << new_cls << ",\n";
    out << "  \"rank47_in_known5\": " << known_hits << ",\n";
    out << "  \"rank47_in_new_classes\": " << new_hits << ",\n";
    out << "  \"rank_hist\": {";
    bool first = true;
    for (int r = 0; r < 80; r++) if (RANK_HIST[r]) {
        if (!first) out << ", ";
        first = false;
        out << "\"" << r << "\": " << RANK_HIST[r];
    }
    out << "},\n  \"seed_trajectories\": {";
    first = true;
    for (auto& kv : SEED_TRAJ) {
        if (!first) out << ", ";
        first = false;
        out << "\"" << kv.first << "\": " << kv.second;
    }
    out << "},\n  \"seed_rank47\": {";
    first = true;
    for (auto& kv : SEED_HIT47) {
        if (!first) out << ", ";
        first = false;
        out << "\"" << kv.first << "\": " << kv.second;
    }
    out << "}\n}\n";
}

int main(int argc, char** argv) {
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seconds" && i + 1 < argc) SECONDS = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) THREADS = std::atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) OUTDIR = argv[++i];
        else if (a == "--selftest") {
            Rng rng(1);
            Scheme sb = schoolbook_444();
            if (!detect_isotropy_variant(sb, rng)) return 2;
            bool ok = verify_or_die(sb, "schoolbook") &&
                      verify_or_die(strassen_squared(), "strassen2") &&
                      verify_or_die(mm442_plus_442(), "442") &&
                      verify_or_die(naive_442_plus_442(), "naive442");
            Scheme s52 = strassen_squared();
            for (int t = 0; t < 3; t++) split_term(s52, rng);
            ok &= verify_or_die(s52, "split52");
            Scheme T = schoolbook_444();
            random_isotropy(T, rng);
            int before = T.r;
            for (int k = 0; k < 12; k++) grow_collapse(T, rng, 8, true);
            std::fprintf(stderr, "selftest scrambled schoolbook %d -> %d brent=%d\n",
                         before, T.r, (int)scheme_equals_matmul(T));
            ok &= scheme_equals_matmul(T) && T.r < before;
            return ok ? 0 : 1;
        }
    }
    if (!load_known5(OUTDIR + "/fingerprints/known5.txt")) {
        std::cerr << "need 5 known fingerprints\n";
        return 1;
    }
    Rng rng0(1);
    Scheme sb = schoolbook_444();
    if (!detect_isotropy_variant(sb, rng0)) {
        std::cerr << "isotropy detect failed\n";
        return 1;
    }
    omp_set_num_threads(THREADS);
    std::memset(RANK_HIST, 0, sizeof(RANK_HIST));
    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> last_print{0};
#pragma omp parallel
    {
        Rng rng(0xC01DULL + 0x9e37u * (unsigned)omp_get_thread_num() + 17u);
        int local = 0;
        while (!STOP.load()) {
            int kind = local % 5;
            int sched = (local / 5) % 3;
            trajectory(rng, kind, sched);
            local++;
            double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (t >= SECONDS) STOP = true;
            if (omp_get_thread_num() == 0) {
                int slot = (int)t / 20;
                if (slot > last_print.load()) {
                    last_print = slot;
                    std::cerr << "cold t=" << t << " traj=" << TRAJ.load()
                              << " best=" << BEST_RANK.load()
                              << " newcls=" << NEWCLASS.load() << "\n";
                    write_summary(t);
                }
            }
        }
    }
    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    write_summary(elapsed);
    std::cerr << "cold done traj=" << TRAJ.load() << " best=" << BEST_RANK.load()
              << " hits46=" << HITS46.load() << " newclass=" << NEWCLASS.load() << "\n";
    return 0;
}
