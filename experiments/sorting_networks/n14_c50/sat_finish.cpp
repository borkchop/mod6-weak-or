// Prefix-fixed SAT / CEGAR suffix completer.
// Given a prefix of a 50-comparator candidate, search for a suffix that sorts
// every distinct 0-1 vector produced by the prefix.
//
// usage:
//   sat_finish --gates network.json --prefix 36 --timeout 30
//   sat_finish --prefix-file prefix.txt --k 14 --timeout 30

#include "eval_fast.hpp"
#include <iostream>
#include <map>
#include <set>
#include <unistd.h>
#include <sys/wait.h>

struct SolverResult {
    bool sat = false;
    bool unsat = false;
    bool unknown = true;
    std::vector<Gate> suffix;
};

static std::vector<uint16_t> prefix_outputs(const std::vector<Gate>& prefix) {
    Planes p;
    planes_init_inputs(p);
    for (auto g : prefix) apply_gate_avx(p, g);
    uint8_t seen[N_INPUTS];
    std::memset(seen, 0, sizeof(seen));
    std::vector<uint16_t> outs;
    for (int x = 0; x < N_INPUTS; ++x) {
        uint16_t o = output_of_input(p, x);
        if (!seen[o]) {
            seen[o] = 1;
            outs.push_back(o);
        }
    }
    return outs;
}

static bool suffix_sorts(const std::vector<uint16_t>& vecs, const std::vector<Gate>& suffix) {
    for (uint16_t v : vecs) {
        int w[N_WIRES];
        for (int i = 0; i < N_WIRES; ++i) w[i] = (v >> i) & 1;
        for (auto g : suffix) {
            if (w[g.i] > w[g.j]) std::swap(w[g.i], w[g.j]);
        }
        for (int i = 0; i < N_WIRES - 1; ++i) if (w[i] > w[i + 1]) return false;
    }
    return true;
}

static int pair_index(int a, int b, const Gate pairs[N_PAIRS]) {
    if (a > b) std::swap(a, b);
    for (int c = 0; c < N_PAIRS; ++c) if (pairs[c].i == a && pairs[c].j == b) return c;
    return -1;
}

// Compact encoding: one sequential comparator per step. Unchanged wires are
// constrained once per wire via a touch flag, not once per comparator.
static bool write_cnf(const std::string& path, const std::vector<uint16_t>& need, int K,
                      const Gate pairs[N_PAIRS]) {
    const int nV = (int)need.size();
    const int sel0 = 1;
    const int nSel = K * N_PAIRS;
    const int touch0 = sel0 + nSel;
    const int nTouch = K * N_WIRES;
    const int x0 = touch0 + nTouch;
    auto SEL = [&](int t, int c) { return sel0 + t * N_PAIRS + c; };
    auto TOUCH = [&](int t, int w) { return touch0 + t * N_WIRES + w; };
    auto X = [&](int v, int t, int w) { return x0 + ((v * (K + 1) + t) * N_WIRES + w); };
    int nVars = x0 + nV * (K + 1) * N_WIRES - 1;

    std::vector<std::vector<int>> cls;
    cls.reserve((size_t)nV * K * N_PAIRS * 6 + K * 5000);

    auto add1 = [&](int a) { cls.push_back({a}); };
    auto add2 = [&](int a, int b) { cls.push_back({a, b}); };
    auto add3 = [&](int a, int b, int c) { cls.push_back({a, b, c}); };
    auto add4 = [&](int a, int b, int c, int d) { cls.push_back({a, b, c, d}); };

    for (int t = 0; t < K; ++t) {
        std::vector<int> atLeast;
        atLeast.reserve(N_PAIRS);
        for (int c = 0; c < N_PAIRS; ++c) atLeast.push_back(SEL(t, c));
        cls.push_back(atLeast);
        for (int c1 = 0; c1 < N_PAIRS; ++c1)
            for (int c2 = c1 + 1; c2 < N_PAIRS; ++c2)
                add2(-SEL(t, c1), -SEL(t, c2));
        if (t > 0) {
            for (int c = 0; c < N_PAIRS; ++c)
                add2(-SEL(t - 1, c), -SEL(t, c));
        }
        for (int w = 0; w < N_WIRES; ++w) {
            std::vector<int> ors;
            ors.push_back(-TOUCH(t, w));
            for (int p = 0; p < N_WIRES; ++p) {
                if (p == w) continue;
                int c = pair_index(w, p, pairs);
                ors.push_back(SEL(t, c));
                add2(-SEL(t, c), TOUCH(t, w));
            }
            cls.push_back(ors);
        }
    }

    for (int v = 0; v < nV; ++v) {
        uint16_t bits = need[v];
        for (int w = 0; w < N_WIRES; ++w) {
            if ((bits >> w) & 1) add1(X(v, 0, w));
            else add1(-X(v, 0, w));
        }
        for (int t = 0; t < K; ++t) {
            for (int w = 0; w < N_WIRES; ++w) {
                int a = X(v, t, w), b = X(v, t + 1, w);
                // untouched wire keeps its value
                add3(TOUCH(t, w), -a, b);
                add3(TOUCH(t, w), a, -b);
            }
            for (int c = 0; c < N_PAIRS; ++c) {
                int i = pairs[c].i, j = pairs[c].j;
                int s = SEL(t, c);
                int xi = X(v, t, i), xj = X(v, t, j);
                int yi = X(v, t + 1, i), yj = X(v, t + 1, j);
                add3(-s, -yi, xi);
                add3(-s, -yi, xj);
                add4(-s, yi, -xi, -xj);
                add4(-s, -yj, xi, xj);
                add3(-s, -xi, yj);
                add3(-s, -xj, yj);
            }
        }
        for (int w = 0; w < N_WIRES - 1; ++w)
            add2(-X(v, K, w), X(v, K, w + 1));
    }

    std::ofstream out(path);
    if (!out) return false;
    out << "p cnf " << nVars << " " << cls.size() << "\n";
    for (auto& cl : cls) {
        for (int lit : cl) out << lit << " ";
        out << "0\n";
    }
    std::fprintf(stderr, "wrote_cnf vars=%d clauses=%zu vectors=%d K=%d\n",
                 nVars, cls.size(), nV, K);
    return true;
}

static uint16_t apply_vec(uint16_t v, Gate g) {
    int bi = (v >> g.i) & 1;
    int bj = (v >> g.j) & 1;
    if (bi > bj) {
        v ^= (uint16_t)(1u << g.i);
        v ^= (uint16_t)(1u << g.j);
    }
    return v;
}

static int unsorted_count_set(const std::vector<uint16_t>& s) {
    int u = 0;
    for (auto v : s) if (!is_sorted_bits(v)) u++;
    return u;
}

// Beam search over comparator suffixes. Fast exact finisher when K is modest.
static bool beam_complete(const std::vector<uint16_t>& all, int K, std::vector<Gate>& suffix_out,
                          int beam_width = 256) {
    Gate pairs[N_PAIRS];
    all_pairs(pairs);
    struct Node {
        std::vector<uint16_t> vecs;
        std::vector<Gate> path;
        int unsorted;
        int distinct;
    };
    auto uniq = [](std::vector<uint16_t> v) {
        std::sort(v.begin(), v.end());
        v.erase(std::unique(v.begin(), v.end()), v.end());
        return v;
    };
    Node start;
    start.vecs = uniq(all);
    start.unsorted = unsorted_count_set(start.vecs);
    start.distinct = (int)start.vecs.size();
    std::vector<Node> beam{start};
    for (int step = 0; step < K; ++step) {
        std::vector<Node> next;
        next.reserve(beam.size() * 8);
        for (const auto& node : beam) {
            for (int c = 0; c < N_PAIRS; ++c) {
                if (!node.path.empty() && gate_eq(node.path.back(), pairs[c])) continue;
                Node ch;
                ch.path = node.path;
                ch.path.push_back(pairs[c]);
                ch.vecs.reserve(node.vecs.size());
                for (auto v : node.vecs) ch.vecs.push_back(apply_vec(v, pairs[c]));
                ch.vecs = uniq(std::move(ch.vecs));
                ch.unsorted = unsorted_count_set(ch.vecs);
                ch.distinct = (int)ch.vecs.size();
                next.push_back(std::move(ch));
            }
        }
        std::sort(next.begin(), next.end(), [](const Node& a, const Node& b) {
            if (a.unsorted != b.unsorted) return a.unsorted < b.unsorted;
            return a.distinct < b.distinct;
        });
        if ((int)next.size() > beam_width) next.resize(beam_width);
        beam.swap(next);
        if (!beam.empty() && beam[0].unsorted == 0 && beam[0].distinct <= N_SORTED) {
            suffix_out = beam[0].path;
            while ((int)suffix_out.size() < K) suffix_out.push_back(Gate{0, 1});
            return true;
        }
    }
    if (!beam.empty() && beam[0].unsorted == 0) {
        suffix_out = beam[0].path;
        return true;
    }
    return false;
}

static SolverResult run_cadical(const std::string& cnf, int timeout, int K, const Gate pairs[N_PAIRS]) {
    SolverResult r;
    std::string cmd = "cadical -q -t " + std::to_string(timeout) + " " + cnf;
    FILE* fp = popen(cmd.c_str(), "r");
    if (!fp) return r;
    std::vector<int> model;
    char line[1 << 16];
    bool saw = false;
    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == 's') {
            saw = true;
            if (std::strstr(line, "UNSATISFIABLE")) { r.unsat = true; r.unknown = false; }
            else if (std::strstr(line, "SATISFIABLE") && !std::strstr(line, "UNSAT")) {
                r.sat = true; r.unknown = false;
            }
        } else if (line[0] == 'c' && std::strstr(line, "UNKNOWN")) {
            saw = true;
            r.unknown = true;
        } else if (line[0] == 'v') {
            std::istringstream in(line + 1);
            int lit;
            while (in >> lit) if (lit != 0) model.push_back(lit);
        }
    }
    pclose(fp);
    if (!saw) r.unknown = true;
    if (r.sat) {
        std::vector<char> truth(K * N_PAIRS + 2, 0);
        for (int lit : model) if (lit > 0 && lit <= K * N_PAIRS) truth[lit] = 1;
        r.suffix.resize(K);
        for (int t = 0; t < K; ++t) {
            int chosen = -1;
            for (int c = 0; c < N_PAIRS; ++c) if (truth[1 + t * N_PAIRS + c]) chosen = c;
            if (chosen < 0) { r.sat = false; r.unknown = true; r.suffix.clear(); return r; }
            r.suffix[t] = pairs[chosen];
        }
    }
    return r;
}

static int cegar_complete(const std::vector<uint16_t>& all, int K, int timeout,
                          std::vector<Gate>& suffix_out) {
    Gate pairs[N_PAIRS];
    all_pairs(pairs);
    // Start from unsorted vectors; they are the hard constraints.
    std::vector<uint16_t> need;
    for (auto v : all) if (!is_sorted_bits(v)) need.push_back(v);
    if (need.empty()) {
        // Prefix already sorts every output; fill suffix with harmless comparators.
        suffix_out.assign(K, Gate{0, 1});
        return 0;
    }
    // Start from unsorted prefix outputs only. CEGAR adds any sorted vector
    // that a candidate suffix later breaks.

    auto t0 = time(nullptr);
    int rounds = 0;
    while (true) {
        int elapsed = (int)(time(nullptr) - t0);
        int remain = timeout - elapsed;
        if (remain <= 0) return -1;
        std::string cnf = "/tmp/n14_c50_suffix.cnf";
        if (!write_cnf(cnf, need, K, pairs)) return -1;
        std::printf("cegar round=%d need=%zu/%zu K=%d remain=%d\n",
                    rounds, need.size(), all.size(), K, remain);
        std::fflush(stdout);
        auto res = run_cadical(cnf, remain, K, pairs);
        if (res.unsat) return 1;
        if (!res.sat) return -1;
        if (suffix_sorts(all, res.suffix)) {
            suffix_out = res.suffix;
            return 0;
        }
        // Add counterexample vectors.
        int added = 0;
        std::set<uint16_t> have(need.begin(), need.end());
        for (auto v : all) {
            if (have.count(v)) continue;
            int w[N_WIRES];
            for (int i = 0; i < N_WIRES; ++i) w[i] = (v >> i) & 1;
            for (auto g : res.suffix) if (w[g.i] > w[g.j]) std::swap(w[g.i], w[g.j]);
            bool sorted = true;
            for (int i = 0; i < N_WIRES - 1; ++i) if (w[i] > w[i + 1]) sorted = false;
            if (!sorted) {
                need.push_back(v);
                have.insert(v);
                added++;
            }
        }
        if (added == 0) {
            // Numerical mismatch; add every remaining vector.
            for (auto v : all) if (!have.count(v)) need.push_back(v);
        }
        rounds++;
        if (rounds > 200) return -1;
    }
}

int main(int argc, char** argv) {
    std::string gates_path, prefix_file;
    int prefix_len = 36;
    int K = -1;
    int timeout = 30;
    int target = N_GATES;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        auto next = [&]() { return std::string(argv[++i]); };
        if (a == "--gates") gates_path = next();
        else if (a == "--prefix-file") prefix_file = next();
        else if (a == "--prefix") prefix_len = std::stoi(next());
        else if (a == "--k") K = std::stoi(next());
        else if (a == "--timeout") timeout = std::stoi(next());
        else if (a == "--target") target = std::stoi(next());
        else {
            std::fprintf(stderr, "unknown arg %s\n", a.c_str());
            return 2;
        }
    }

    std::vector<Gate> gates, prefix;
    if (!prefix_file.empty()) {
        if (!load_gates_file(prefix_file, prefix)) return 2;
        if (K < 0) K = target - (int)prefix.size();
    } else if (!gates_path.empty()) {
        if (!load_gates_file(gates_path, gates)) return 2;
        if (prefix_len < 0 || prefix_len > (int)gates.size()) return 2;
        prefix.assign(gates.begin(), gates.begin() + prefix_len);
        if (K < 0) K = target - prefix_len;
    } else {
        std::fprintf(stderr, "need --gates or --prefix-file\n");
        return 2;
    }
    if (K <= 0 || (int)prefix.size() + K != target) {
        std::fprintf(stderr, "prefix %zu + K %d must equal target %d\n", prefix.size(), K, target);
        return 2;
    }

    auto outs = prefix_outputs(prefix);
    int unsorted = 0;
    for (auto v : outs) if (!is_sorted_bits(v)) unsorted++;
    std::printf("prefix_len %zu suffix_k %d distinct_prefix_outputs %zu unsorted_classes %d\n",
                prefix.size(), K, outs.size(), unsorted);
    std::fflush(stdout);

    std::vector<Gate> suffix;
    if (beam_complete(outs, K, suffix, 384)) {
        std::vector<Gate> full = prefix;
        full.insert(full.end(), suffix.begin(), suffix.end());
        int d = 0, b = 0;
        int f = independent_failing_count(full, &d, &b);
        std::printf("beam_found failing=%d distinct=%d bad=%d\n", f, d, b);
        if (f == 0 && (int)full.size() == target) {
            std::printf("gates %s\n", gates_to_inline(full).c_str());
            return 0;
        }
    } else {
        std::printf("beam_miss\n");
    }
    std::fflush(stdout);

    int rc = cegar_complete(outs, K, timeout, suffix);
    if (rc == 0) {
        std::vector<Gate> full = prefix;
        full.insert(full.end(), suffix.begin(), suffix.end());
        int d = 0, b = 0;
        int f = independent_failing_count(full, &d, &b);
        std::printf("sat_found failing=%d distinct=%d bad=%d\n", f, d, b);
        std::printf("gates %s\n", gates_to_inline(full).c_str());
        std::ofstream out("data/sat_finish_best.json");
        out << "{\n  \"failing_inputs\": " << f
            << ",\n  \"distinct_outputs\": " << d
            << ",\n  \"gates\": " << gates_to_inline(full) << "\n}\n";
        bool ok = (f == 0 && (int)full.size() == target);
        return ok ? 0 : 1;
    }
    if (rc == 1) {
        std::printf("sat_unsat prefix cannot be completed with %d comparators\n", K);
        return 3;
    }
    std::printf("sat_unknown timeout_or_error\n");
    return 4;
}
