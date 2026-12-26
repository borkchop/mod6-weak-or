// Lane A: rank-47 basin harvester and low-weight-deletion feeder for <4,4,4> over GF(2).
// Exact arithmetic only. A rank <= 46 hit is written only after 4096 Brent checks.

#include "gf2.hpp"

#include <atomic>
#include <chrono>
#include <dirent.h>
#include <iostream>
#include <omp.h>
#include <unordered_map>
#include <unordered_set>

struct Score {
    int min1 = 9999;
    int n1 = 0, n2 = 0, n3 = 0;
    int min2 = 9999;
    int n2le4 = 0;
    int span = 99;
};

struct Rec {
    Scheme S{};
    Score sc{};
    uint64_t hash = 0;
    std::string rank_sig;
    std::string pair_sig;
    std::string pop_sig;
    std::string del_sig;
    std::string neighbor_sig;
    std::string origin;
    bool seed = false;
};

struct Pool {
    std::mutex mu;
    std::unordered_map<uint64_t, Rec> by_hash;
    std::unordered_set<std::string> seed_rank_sigs;
    std::unordered_set<std::string> seed_pair_sigs;
    std::unordered_set<uint64_t> seed_hashes;
    std::unordered_set<std::string> seen_rank_sigs;
    std::unordered_set<std::string> seen_pair_sigs;
    std::unordered_set<std::string> seen_pop_sigs;
    std::unordered_set<std::string> seed_neighbor_sigs;
    std::unordered_set<std::string> seen_neighbor_sigs;
    std::unordered_map<std::string, int> class_count;
    std::vector<uint64_t> hashes;
    std::vector<Scheme> r48;
    int best_rank = 99;
    Scheme best{};
    int hits46 = 0;
    long long hops = 0, plus = 0, flips = 0, collapses = 0, gl = 0, repairs = 0;
    long long accepted = 0, rejected_dup = 0, brent_fail = 0;
    int new47 = 0;
    int w1 = 0, w2 = 0, w3 = 0;
};

static Pool G;
static std::atomic<bool> g_stop{false};
static std::string g_out;
static int g_seconds = 600;
static int g_threads = 4;

static Score score_scheme(const Scheme& S, Rng& rng, bool full) {
    Score sc;
    sc.min1 = min_single_deletion_weight(S);
    sc.n1 = count_single_deletion_le(S, 1);
    sc.n2 = count_single_deletion_le(S, 2) - sc.n1;
    sc.n3 = count_single_deletion_le(S, 3) - sc.n1 - sc.n2;
    if (full) {
        sc.min2 = min_two_deletion_weight(S);
        sc.n2le4 = count_two_deletion_le(S, 4);
        sc.span = min_subset_span_sum(S, rng, 48);
    }
    return sc;
}

static bool interesting(const Score& sc) {
    if (sc.min1 <= 3) return true;
    if (sc.min2 <= 4) return true;
    if (sc.span <= 18) return true;
    return false;
}

static void write_scheme_jsonl(std::ostream& out, const Rec& R) {
    out << "{\"rank\":" << R.S.r
        << ",\"hash\":" << R.hash
        << ",\"min1\":" << R.sc.min1
        << ",\"n_w1\":" << R.sc.n1
        << ",\"n_w2\":" << R.sc.n2
        << ",\"n_w3\":" << R.sc.n3
        << ",\"min2\":" << R.sc.min2
        << ",\"n2le4\":" << R.sc.n2le4
        << ",\"span\":" << R.sc.span
        << ",\"seed\":" << (R.seed ? "true" : "false")
        << ",\"origin\":\"" << R.origin << "\""
        << ",\"rank_sig\":\"" << R.rank_sig << "\""
        << ",\"pair_sig\":\"" << R.pair_sig << "\""
        << ",\"terms\":[";
    for (int i = 0; i < R.S.r; i++) {
        if (i) out << ',';
        out << '[' << R.S.u[i] << ',' << R.S.v[i] << ',' << R.S.w[i] << ']';
    }
    out << "]}\n";
}

static void save_hit(const Scheme& S, const std::string& why) {
    if (!scheme_equals_matmul(S) || S.r > 46) return;
    std::string sch = g_out + "/certs/VERIFIED_RANK_" + std::to_string(S.r) + ".sch";
    std::string js = g_out + "/certs/VERIFIED_RANK_" + std::to_string(S.r) + ".json";
    save_sch(sch, S, why);
    save_json_scheme(js, S, why);
    std::ofstream flag(g_out + "/certs/HIT_RANK_LE_46");
    flag << S.r << " " << why << "\n";
    std::cerr << "HIT rank " << S.r << " " << why << "\n";
}

static bool consider_rank47(Scheme S, const std::string& origin, Rng& rng, bool is_seed, bool resparsify = true, bool full_score = true) {
    drop_zeros(S);
    full_reduce(S);
    if (!scheme_equals_matmul(S)) {
        std::lock_guard<std::mutex> lk(G.mu);
        G.brent_fail++;
        return false;
    }
    if (S.r < G.best_rank) {
        std::lock_guard<std::mutex> lk(G.mu);
        G.best_rank = S.r;
        G.best = S;
    }
    if (S.r <= 46) {
        save_hit(S, origin);
        std::lock_guard<std::mutex> lk(G.mu);
        G.hits46++;
        G.best_rank = S.r;
        G.best = S;
        return true;
    }
    if (S.r != 47) return false;

    if (resparsify) sparsify_scheme(S, rng, 48);
    if (!scheme_equals_matmul(S)) return false;

    uint64_t h = scheme_hash(S);
    {
        std::lock_guard<std::mutex> lk(G.mu);
        if (G.by_hash.count(h)) {
            G.rejected_dup++;
            return false;
        }
    }

    Rec R;
    R.S = S;
    R.hash = h;
    R.origin = origin;
    R.seed = is_seed;
    R.rank_sig = rank_hist_sig(S);
    R.pair_sig = pair_rank_sig(S);
    R.pop_sig = pop_hist_sig(S);
    R.del_sig = deletion_weight_sig(S);
    R.neighbor_sig = neighbor_rank_sig(S);
    Score cheap = score_scheme(S, rng, false);
    bool want_full = full_score && (is_seed || cheap.min1 <= 8);
    R.sc = want_full ? score_scheme(S, rng, true) : cheap;
    if (!want_full) {
        R.sc.min2 = 9999;
        R.sc.span = 99;
    }

    bool novel_rank_sig = false;
    bool novel_pop = false;
    {
        std::lock_guard<std::mutex> lk(G.mu);
        if (G.by_hash.count(h)) {
            G.rejected_dup++;
            return false;
        }
        novel_rank_sig = !G.seen_rank_sigs.count(R.rank_sig);
        std::string canon = s3_canon_pair_sig(S);
        bool novel_pair = !G.seen_pair_sigs.count(canon);
        novel_pop = !G.seen_pop_sigs.count(R.pop_sig);
        bool novel_neighbor = !G.seen_neighbor_sigs.count(R.neighbor_sig);
        bool seed_like = G.seed_hashes.count(h) || G.seed_neighbor_sigs.count(R.neighbor_sig);
        bool keep = is_seed || interesting(R.sc) || novel_rank_sig || novel_pair || novel_pop || novel_neighbor || cheap.min1 <= 6;
        // Diversity quota: keep a representative even if fingerprints collide,
        // but cap the pool so dumps stay usable.
        if (!keep && (int)G.by_hash.size() < 25000 && (G.accepted % 7 == 0)) keep = true;
        if (!keep) return false;
        G.by_hash[h] = R;
        G.hashes.push_back(h);
        G.seen_rank_sigs.insert(R.rank_sig);
        G.seen_pair_sigs.insert(canon);
        G.seen_pop_sigs.insert(R.pop_sig);
        G.seen_neighbor_sigs.insert(R.neighbor_sig);
        G.class_count[R.neighbor_sig]++;
        G.accepted++;
        if (is_seed) {
            G.seed_hashes.insert(h);
            G.seed_rank_sigs.insert(R.rank_sig);
            G.seed_pair_sigs.insert(s3_canon_pair_sig(S));
            G.seed_neighbor_sigs.insert(R.neighbor_sig);
        }
        if (!is_seed && !seed_like) G.new47++;
        if (novel_neighbor && !is_seed) {
            std::cerr << "NEW CLASS origin=" << origin << " classes=" << G.seen_neighbor_sigs.size() << "\n";
        }
        if (R.sc.n1) G.w1++;
        else if (R.sc.n2) G.w2++;
        else if (R.sc.n3) G.w3++;
    }
    return true;
}

static void local_repair(Scheme S, Rng& rng) {
    // Around every weight-1/2 term, try 3-to-2 / 4-to-3 / 5-to-4 collapses.
    std::vector<int> hot;
    for (int i = 0; i < S.r; i++)
        if (term_weight(S.u[i], S.v[i], S.w[i]) <= 2) hot.push_back(i);
    if (hot.empty()) return;
    {
        std::lock_guard<std::mutex> lk(G.mu);
        G.repairs++;
    }
    for (int d : hot) {
        // Exhaustive 3-to-2 through the sparse term: C(46,2)=1035, cheap with flatten filter.
        for (int i = 0; i < S.r; i++) if (i != d)
            for (int j = i + 1; j < S.r; j++) if (j != d) {
                Scheme T = S;
                int idx[3] = {d, i, j};
                std::sort(idx, idx + 3);
                if (try_collapse_subset(T, idx, 3, rng, 2500, true)) {
                    consider_rank47(T, "repair3", rng, false);
                    if (T.r <= 46) return;
                }
            }
        for (int s = 0; s < 48; s++) {
            int idx[6];
            idx[0] = d;
            int k = 4 + (s & 1); // 4 or 5
            for (int t = 1; t < k; t++) {
                int x; bool ok;
                do {
                    x = rng(S.r); ok = (x != d);
                    for (int q = 1; q < t; q++) if (idx[q] == x) ok = false;
                } while (!ok);
                idx[t] = x;
            }
            for (int a = 0; a < k; a++)
                for (int b = a + 1; b < k; b++)
                    if (idx[b] < idx[a]) std::swap(idx[a], idx[b]);
            Scheme T = S;
            if (try_collapse_subset(T, idx, k, rng, 4000, true)) {
                consider_rank47(T, "repairK", rng, false);
                if (T.r <= 46) return;
            }
        }
    }
}

static int collapse_sample(Scheme& S, Rng& rng, int k, int samples, int node_limit) {
    int drops = 0;
    for (int s = 0; s < samples && S.r >= k; s++) {
        int idx[6];
        for (int t = 0; t < k; t++) {
            int x; bool ok;
            do {
                x = rng(S.r); ok = true;
                for (int q = 0; q < t; q++) if (idx[q] == x) ok = false;
            } while (!ok);
            idx[t] = x;
        }
        std::sort(idx, idx + k);
        if (try_collapse_subset(S, idx, k, rng, node_limit, true)) drops++;
    }
    return drops;
}

static void collapse_to_47(Scheme& S, Rng& rng, int effort) {
    full_reduce(S);
    // Exhaustive 3-to-2 is cheap; 4-to-3 is sampled unless effort is high and rank is stuck.
    if (S.r >= 3) {
        int r = S.r;
        for (int i = 0; i < r; i++)
            for (int j = i + 1; j < r; j++)
                for (int k = j + 1; k < r; k++) {
                    int idx[3] = {i, j, k};
                    if (try_collapse_subset(S, idx, 3, rng, 3000, true)) goto reduced3;
                }
        reduced3:;
    }
    full_reduce(S);
    if (S.r > 47) collapse_sample(S, rng, 4, effort >= 2 ? 180 : 60, 4000);
    if (S.r > 47 && effort >= 3) collapse_sample(S, rng, 5, 40, 5000);
    full_reduce(S);
    for (int t = 0; t < 16 && S.r > 47; t++) {
        random_flip(S, rng);
        full_reduce(S);
    }
    if (S.r > 47) {
        int r = S.r;
        for (int i = 0; i < r && S.r > 47; i++)
            for (int j = i + 1; j < r && S.r > 47; j++)
                for (int k = j + 1; k < r && S.r > 47; k++) {
                    int idx[3] = {i, j, k};
                    try_collapse_subset(S, idx, 3, rng, 3000, true);
                }
        collapse_sample(S, rng, 4, 80, 4000);
    }
    full_reduce(S);
}

static Scheme pick_parent(Rng& rng) {
    std::lock_guard<std::mutex> lk(G.mu);
    if (G.hashes.empty()) return Scheme{};
    // Prefer low deletion weight and rare rank signatures.
    uint64_t best_h = G.hashes[rng((int)G.hashes.size())];
    int best_sc = 1 << 30;
    for (int t = 0; t < 8; t++) {
        uint64_t h = G.hashes[rng((int)G.hashes.size())];
        const Rec& R = G.by_hash[h];
        int cnt = 1;
        auto it = G.class_count.find(R.neighbor_sig);
        if (it != G.class_count.end()) cnt = it->second;
        int sc = cnt + R.sc.min1 * 4 + R.sc.span;
        if (rng(4) == 0) sc -= 30;
        if (sc < best_sc) { best_sc = sc; best_h = h; }
    }
    return G.by_hash[best_h].S;
}

static void hop_once(Rng& rng) {
    Scheme S = pick_parent(rng);
    if (S.r == 0) return;
    {
        std::lock_guard<std::mutex> lk(G.mu);
        G.hops++;
    }
    int mode = rng(10);
    if (mode < 6) {
        int up = 2 + rng(5); // 47 -> 49 .. 53
        for (int k = 0; k < up; k++) {
            int mv = rng(4);
            bool ok = false;
            if (mv == 0) ok = plus_arai(S, rng);
            else if (mv == 1) ok = split_term(S, rng);
            else if (mv == 2) ok = expand_two_to_three(S, rng);
            else ok = canceling_pair_flip(S, rng);
            if (ok) {
                std::lock_guard<std::mutex> lk(G.mu);
                G.plus++;
            }
        }
        int nfl = 4 + rng(20);
        for (int k = 0; k < nfl; k++) if (random_flip(S, rng)) {
            std::lock_guard<std::mutex> lk(G.mu);
            G.flips++;
        }
        if (rng(2) && random_s3_gl_jump(S, rng)) {
            std::lock_guard<std::mutex> lk(G.mu);
            G.gl++;
        }
        if (rng(2)) rewrite_subset_same_rank(S, rng, 3 + rng(3));
        collapse_to_47(S, rng, 2);
        {
            std::lock_guard<std::mutex> lk(G.mu);
            G.collapses++;
        }
    } else if (mode < 8) {
        if (random_s3_gl_jump(S, rng)) {
            std::lock_guard<std::mutex> lk(G.mu);
            G.gl++;
        }
        int nfl = 8 + rng(24);
        for (int k = 0; k < nfl; k++) random_flip(S, rng);
        plus_arai(S, rng);
        collapse_to_47(S, rng, 2);
    } else {
        // start from a stored rank-48 if available
        Scheme R48{};
        {
            std::lock_guard<std::mutex> lk(G.mu);
            if (!G.r48.empty()) R48 = G.r48[rng((int)G.r48.size())];
        }
        if (R48.r) S = R48;
        if (rng(2)) random_s3_gl_jump(S, rng);
        plus_arai(S, rng);
        collapse_to_47(S, rng, 3);
    }
    if (!scheme_equals_matmul(S)) {
        std::lock_guard<std::mutex> lk(G.mu);
        G.brent_fail++;
        return;
    }
    if (S.r <= 47) {
        bool kept = consider_rank47(S, "hop", rng, false);
        if (kept && min_single_deletion_weight(S) <= 2) local_repair(S, rng);
        else if (S.r == 47 && min_single_deletion_weight(S) <= 2) local_repair(S, rng);
    }
}

static bool load_jsonl(const std::string& path, std::vector<Scheme>& out, int rank_lo, int rank_hi) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line;
    int n = 0, bad = 0;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        Scheme S;
        if (!load_jsonl_line_terms(line, S)) { bad++; continue; }
        full_reduce(S);
        if (!scheme_equals_matmul(S)) { bad++; continue; }
        if (S.r < rank_lo || S.r > rank_hi) continue;
        out.push_back(S);
        n++;
    }
    std::cerr << "loaded " << n << " from " << path << " bad=" << bad << "\n";
    return true;
}

static int selftest() {
    Rng rng(1);
    // Build naive 64
    Scheme N{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int l = 0; l < 4; l++) {
                N.u[N.r] = (uint16_t)(1u << (i * 4 + j));
                N.v[N.r] = (uint16_t)(1u << (j * 4 + l));
                N.w[N.r] = (uint16_t)(1u << (i * 4 + l));
                N.r++;
            }
    if (!scheme_equals_matmul(N)) { std::cerr << "naive Brent fail\n"; return 1; }
    Scheme S = N;
    if (!plus_arai(S, rng) || !scheme_equals_matmul(S)) { std::cerr << "plus fail\n"; return 1; }
    S = N;
    if (!split_term(S, rng) || !scheme_equals_matmul(S)) { std::cerr << "split fail\n"; return 1; }
    S = N;
    if (!expand_two_to_three(S, rng) || !scheme_equals_matmul(S)) { std::cerr << "expand fail\n"; return 1; }
    S = N;
    if (!canceling_pair_flip(S, rng) || !scheme_equals_matmul(S)) { std::cerr << "cancel fail\n"; return 1; }
    S = N;
    apply_transpose_swap(S);
    if (!scheme_equals_matmul(S)) { std::cerr << "transpose fail\n"; return 1; }
    S = N;
    apply_cycle(S);
    if (!scheme_equals_matmul(S)) { std::cerr << "cycle fail\n"; return 1; }
    if (!detect_isotropy_variant(N, rng)) { std::cerr << "isotropy detect fail\n"; return 1; }
    S = N;
    if (!random_isotropy(S, rng) || !scheme_equals_matmul(S)) { std::cerr << "isotropy fail\n"; return 1; }
    S = N;
    if (!random_s3_gl_jump(S, rng)) { std::cerr << "s3 jump fail\n"; return 1; }
    std::cerr << "selftest ok isotropy_variant=" << g_isotropy_variant << "\n";
    return 0;
}

static void dump_pool(const std::string& path, bool low_only) {
    std::ofstream out(path);
    std::lock_guard<std::mutex> lk(G.mu);
    for (uint64_t h : G.hashes) {
        const Rec& R = G.by_hash[h];
        if (low_only && R.sc.min1 > 3 && R.sc.min2 > 4 && R.sc.span > 18) continue;
        write_scheme_jsonl(out, R);
    }
}

static void write_checkpoint(double t) {
    std::lock_guard<std::mutex> lk(G.mu);
    std::ofstream ck(g_out + "/logs/checkpoint.json");
    ck << "{\n"
       << "  \"t\": " << t << ",\n"
       << "  \"best_rank\": " << G.best_rank << ",\n"
       << "  \"pool\": " << G.by_hash.size() << ",\n"
       << "  \"new47\": " << G.new47 << ",\n"
       << "  \"w1_schemes\": " << G.w1 << ",\n"
       << "  \"w2_schemes\": " << G.w2 << ",\n"
       << "  \"w3_schemes\": " << G.w3 << ",\n"
       << "  \"rank_sigs\": " << G.seen_rank_sigs.size() << ",\n"
       << "  \"pop_sigs\": " << G.seen_pop_sigs.size() << ",\n"
       << "  \"hops\": " << G.hops << ",\n"
       << "  \"plus\": " << G.plus << ",\n"
       << "  \"flips\": " << G.flips << ",\n"
       << "  \"gl\": " << G.gl << ",\n"
       << "  \"repairs\": " << G.repairs << ",\n"
       << "  \"brent_fail\": " << G.brent_fail << ",\n"
       << "  \"hits46\": " << G.hits46 << "\n"
       << "}\n";
    std::cerr << "ckpt t=" << t
              << " best=" << G.best_rank
              << " pool=" << G.by_hash.size()
              << " new47=" << G.new47
              << " w1/w2/w3=" << G.w1 << "/" << G.w2 << "/" << G.w3
              << " sigs=" << G.seen_rank_sigs.size()
              << " hops=" << G.hops
              << " brent_fail=" << G.brent_fail
              << "\n";
}

int main(int argc, char** argv) {
    std::string seed_dir = "seeds";
    std::string resume_pool;
    bool skip_collapse = false;
    bool class_hunt = false;
    g_out = ".";
    bool do_self = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seconds" && i + 1 < argc) g_seconds = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) g_threads = std::atoi(argv[++i]);
        else if (a == "--seeds" && i + 1 < argc) seed_dir = argv[++i];
        else if (a == "--out" && i + 1 < argc) g_out = argv[++i];
        else if (a == "--resume-pool" && i + 1 < argc) resume_pool = argv[++i];
        else if (a == "--skip-collapse") skip_collapse = true;
        else if (a == "--class-hunt") class_hunt = true;
        else if (a == "--selftest") do_self = true;
    }
    if (do_self) return selftest();

    omp_set_num_threads(g_threads);
    Rng rng0(0xC0FFEEULL);
    if (selftest() != 0) return 1;

    std::vector<Scheme> r47, r48, rhi;
    load_jsonl(seed_dir + "/rank47.jsonl", r47, 47, 47);
    load_jsonl(seed_dir + "/rank48.jsonl", r48, 48, 48);
    load_jsonl(seed_dir + "/rank_ge49.jsonl", rhi, 49, 64);
    if (r47.empty()) {
        std::cerr << "no rank-47 seeds\n";
        return 1;
    }
    detect_isotropy_variant(r47[0], rng0);

    for (auto& S : r47) consider_rank47(S, "seed47", rng0, true);
    if (!resume_pool.empty()) {
        std::vector<Scheme> prev;
        load_jsonl(resume_pool, prev, 47, 47);
        // Keep one representative per S3-canonical pair signature, preferring
        // schemes already in the seed set's complement.
        int added = 0;
        for (auto& S : prev) {
            if (consider_rank47(S, "resume", rng0, false, false, false)) added++;
        }
        std::cerr << "resumed " << added << " pool schemes\n";
    }
    G.r48 = r48;
    std::cerr << "seed pool " << G.by_hash.size() << " rank47, r48=" << r48.size() << "\n";

    // Collapse rank-48 / higher seeds, including GL images, to harvest new rank-47 basins.
    std::atomic<int> collapsed47{0};
    if (!skip_collapse) {
#pragma omp parallel
    {
        Rng rng(0xA11CEULL + 17u * (unsigned)omp_get_thread_num());
#pragma omp for schedule(dynamic)
        for (int i = 0; i < (int)r48.size(); i++) {
            Scheme S = r48[i];
            if ((i & 3) == 0) random_s3_gl_jump(S, rng);
            collapse_to_47(S, rng, 2);
            if (S.r > 47) collapse_to_47(S, rng, 3);
            if (scheme_equals_matmul(S) && S.r <= 47) {
                consider_rank47(S, "collapse48", rng, false);
                collapsed47++;
                if (S.r == 47 && min_single_deletion_weight(S) <= 2) local_repair(S, rng);
            }
        }
#pragma omp for schedule(dynamic)
        for (int i = 0; i < (int)rhi.size(); i++) {
            Scheme S = rhi[i];
            collapse_to_47(S, rng, 3);
            if (scheme_equals_matmul(S) && S.r <= 47) consider_rank47(S, "collapseHi", rng, false);
        }
    }
    }
    std::cerr << "after seed collapse pool=" << G.by_hash.size() << " collapsed_ok=" << collapsed47.load() << "\n";

    if (class_hunt) {
        std::atomic<int> hunt_ok{0};
        std::atomic<int> hunt_new{0};
#pragma omp parallel
        {
            Rng rng(0xC1A55ULL + 131u * (unsigned)omp_get_thread_num());
#pragma omp for schedule(dynamic)
            for (int i = 0; i < (int)r48.size(); i++) {
                for (int attempt = 0; attempt < 3; attempt++) {
                    Scheme S = r48[i];
                    if (attempt) random_s3_gl_jump(S, rng);
                    if (attempt >= 1) plus_arai(S, rng);
                    if (attempt >= 2) { plus_arai(S, rng); split_term(S, rng); }
                    collapse_to_47(S, rng, attempt == 2 ? 3 : 2);
                    if (scheme_equals_matmul(S) && S.r <= 47) {
                        hunt_ok++;
                        std::string before;
                        {
                            std::lock_guard<std::mutex> lk(G.mu);
                            before = std::to_string(G.seen_neighbor_sigs.size());
                        }
                        consider_rank47(S, "classhunt48", rng, false);
                        std::lock_guard<std::mutex> lk(G.mu);
                        if ((int)G.seen_neighbor_sigs.size() > std::atoi(before.c_str())) hunt_new++;
                    }
                }
            }
#pragma omp for schedule(dynamic)
            for (int i = 0; i < (int)rhi.size(); i++) {
                for (int attempt = 0; attempt < 2; attempt++) {
                    Scheme S = rhi[i];
                    if (attempt) random_s3_gl_jump(S, rng);
                    plus_arai(S, rng);
                    collapse_to_47(S, rng, 3);
                    if (scheme_equals_matmul(S) && S.r <= 47) {
                        hunt_ok++;
                        consider_rank47(S, "classhuntHi", rng, false);
                    }
                }
            }
        }
        std::cerr << "class hunt collapsed_ok=" << hunt_ok.load()
                  << " new_class_events=" << hunt_new.load()
                  << " classes=" << G.seen_neighbor_sigs.size()
                  << " pool=" << G.by_hash.size() << "\n";
    }

    auto t0 = std::chrono::steady_clock::now();
    std::atomic<int> next_ckpt{60};
#pragma omp parallel
    {
        Rng rng(0x51EDULL + 91u * (unsigned)omp_get_thread_num());
        while (!g_stop.load()) {
            hop_once(rng);
            double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (t >= g_seconds) g_stop = true;
            if (omp_get_thread_num() == 0 && t >= next_ckpt.load()) {
                write_checkpoint(t);
                dump_pool(g_out + "/pool/rank47_pool.jsonl", false);
                dump_pool(g_out + "/pool/rank47_lowweight.jsonl", true);
                next_ckpt += 60;
            }
        }
    }

    write_checkpoint(std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count());
    dump_pool(g_out + "/pool/rank47_pool.jsonl", false);
    dump_pool(g_out + "/pool/rank47_lowweight.jsonl", true);

    // Final rescoring of the retained pool with full 2-deletion and span scores.
    {
        std::vector<uint64_t> hs;
        {
            std::lock_guard<std::mutex> lk(G.mu);
            hs = G.hashes;
        }
#pragma omp parallel
        {
            Rng rng(0xBEEFULL + (unsigned)omp_get_thread_num());
#pragma omp for schedule(dynamic)
            for (int i = 0; i < (int)hs.size(); i++) {
                Rec R;
                {
                    std::lock_guard<std::mutex> lk(G.mu);
                    R = G.by_hash[hs[i]];
                }
                R.sc = score_scheme(R.S, rng, true);
                std::lock_guard<std::mutex> lk(G.mu);
                G.by_hash[hs[i]] = R;
            }
        }
    }
    dump_pool(g_out + "/pool/rank47_pool.jsonl", false);
    dump_pool(g_out + "/pool/rank47_lowweight.jsonl", true);

    int n_new = 0, n_w1 = 0, n_w2 = 0, n_w3 = 0, n_2 = 0, n_span = 0, n_seed = 0;
    int n_new_class_schemes = 0;
    int best_min1 = 9999, best_min2 = 9999, best_span = 99;
    std::unordered_set<std::string> new_rank_sigs, seed_rank_sigs, new_neighbor;
    {
        std::lock_guard<std::mutex> lk(G.mu);
        for (uint64_t h : G.hashes) {
            const Rec& R = G.by_hash[h];
            if (R.seed) { n_seed++; seed_rank_sigs.insert(R.rank_sig); }
            else if (!G.seed_hashes.count(h)) {
                n_new++;
                new_rank_sigs.insert(R.rank_sig);
            }
            if (!R.seed && !G.seed_neighbor_sigs.count(R.neighbor_sig)) {
                n_new_class_schemes++;
                new_neighbor.insert(R.neighbor_sig);
            }
            if (R.sc.n1) n_w1++;
            if (R.sc.n2) n_w2++;
            if (R.sc.n3) n_w3++;
            if (R.sc.min2 <= 4) n_2++;
            if (R.sc.span <= 18) n_span++;
            best_min1 = std::min(best_min1, R.sc.min1);
            best_min2 = std::min(best_min2, R.sc.min2);
            best_span = std::min(best_span, R.sc.span);
        }
        std::ofstream sum(g_out + "/summary.json");
        sum << "{\n"
            << "  \"best_rank\": " << G.best_rank << ",\n"
            << "  \"hits46\": " << G.hits46 << ",\n"
            << "  \"seed_rank47\": " << n_seed << ",\n"
            << "  \"new_rank47\": " << n_new << ",\n"
            << "  \"pool\": " << G.by_hash.size() << ",\n"
            << "  \"seed_neighbor_classes\": " << G.seed_neighbor_sigs.size() << ",\n"
            << "  \"pool_neighbor_classes\": " << G.seen_neighbor_sigs.size() << ",\n"
            << "  \"new_neighbor_classes\": " << new_neighbor.size() << ",\n"
            << "  \"schemes_in_new_neighbor_classes\": " << n_new_class_schemes << ",\n"
            << "  \"new_rank_sigs\": " << new_rank_sigs.size() << ",\n"
            << "  \"seed_rank_sigs\": " << seed_rank_sigs.size() << ",\n"
            << "  \"schemes_with_weight1_deletion\": " << n_w1 << ",\n"
            << "  \"schemes_with_weight2_deletion\": " << n_w2 << ",\n"
            << "  \"schemes_with_weight3_deletion\": " << n_w3 << ",\n"
            << "  \"schemes_with_2deletion_le4\": " << n_2 << ",\n"
            << "  \"schemes_with_span_le18\": " << n_span << ",\n"
            << "  \"best_min1\": " << best_min1 << ",\n"
            << "  \"best_min2\": " << best_min2 << ",\n"
            << "  \"best_span\": " << best_span << ",\n"
            << "  \"hops\": " << G.hops << ",\n"
            << "  \"plus\": " << G.plus << ",\n"
            << "  \"flips\": " << G.flips << ",\n"
            << "  \"gl\": " << G.gl << ",\n"
            << "  \"repairs\": " << G.repairs << ",\n"
            << "  \"brent_fail\": " << G.brent_fail << ",\n"
            << "  \"seconds\": " << g_seconds << "\n"
            << "}\n";
        if (G.best_rank <= 46) save_hit(G.best, "final");
        else if (G.best.r) {
            save_sch(g_out + "/certs/best_rank47.sch", G.best.r ? G.best : r47[0], "best");
        }
    }
    std::cerr << "done best=" << G.best_rank << " new47=" << n_new << " pool=" << G.by_hash.size() << "\n";
    return 0;
}
