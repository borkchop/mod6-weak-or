// Exact mod-6 interchangeable-core scanner, any degree D (port of Codex's
// experiments/break_gap/cegar_d3/profile_scan.cpp on codex/gated-cegar-d3).
//
// Model: N = c + s sites, the c core sites interchangeable in q and b
// (including in all mixed terms), the s special sites free. With y the
// special bits and w the core weight, every such pair has a unique form
//     F(y, w) = sum_{j<D} R_j(y) C(w, j) + k C(w, D)      (mod 6),
// with deg_y R_j <= D - j and R_0(0) = 0 (q = F mod 2, b = F mod 3, CRT).
// A pair is valid iff F(y, w) != 0 mod 6 for every (y, w) != (0, 0).
//
// Search: fix k (k and -k identified by negating F) and the root row
// R(0). Visit special masks m in integer order; at m all proper submasks
// are assigned, so the accumulated row is known, and the new monomial
// coefficients are (chosen legal row) - (accumulated row). Components j
// with D - j < |m| cannot change. Masks of size > D are pure lookups.
// Singleton rows are visited in nondecreasing table order (a permutation
// of the specials sorts them). No interaction tie-breaking and no unit
// obstruction are used, so the search is complete for the model.
//
// usage: core_scan D N c [cap_seconds=300] [threads=4] [tiebreak=0] [unit=1]
// exit 10 and print the full coefficient table if a pair is found.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <stdexcept>
#include <thread>
#include <vector>

using Clock = std::chrono::steady_clock;
static int D, N, C, S;
static long binom[64][8];

struct Row { std::array<int, 5> v{}; };   // components j = 0..D-1 (D <= 5)

static int enc(const Row& r, int lo) {    // encode components lo..D-1
    int e = 0;
    for (int j = D - 1; j >= lo; --j) e = e * 6 + r.v[j];
    return e;
}

struct Search {
    int k;
    Clock::time_point deadline;
    std::vector<Row> table;                     // all legal rows (w = 0..C)
    std::vector<char> legal;                    // by full code
    // options[t][key]: legal rows whose fixed components (j > D - t) match key
    std::vector<std::vector<std::vector<Row>>> options;   // [t][key]
    std::vector<Row> terms;
    std::vector<std::vector<int>> proper;
    uint64_t nodes = 0;
    std::atomic<bool>* stop;

    int val(const Row& r, int w) const {
        long x = (long)k * binom[w][D];
        for (int j = 0; j < D; ++j) x += (long)r.v[j] * binom[w][j];
        return int(x % 6);
    }
    bool passes(const Row& r, int first) const {
        for (int w = first; w <= C; ++w) if (val(r, w) == 0) return false;
        return true;
    }
    Search(int k_, Clock::time_point dl, std::atomic<bool>* st)
        : k(k_), deadline(dl), terms(1 << S), proper(1 << S), stop(st) {
        int total = 1; for (int j = 0; j < D; ++j) total *= 6;
        legal.assign(total, 0);
        options.assign(D + 1, std::vector<std::vector<Row>>(total));
        for (int code = 0; code < total; ++code) {
            Row r; int x = code;
            for (int j = 0; j < D; ++j) { r.v[j] = x % 6; x /= 6; }
            if (!passes(r, 0)) continue;
            table.push_back(r);
            legal[enc(r, 0)] = 1;
            for (int t = 1; t <= D; ++t) options[t][enc(r, D - t + 1)].push_back(r);
        }
        for (int m = 1; m < (1 << S); ++m) {
            for (int z = m; ; z = (z - 1) & m) {     // all submasks
                if (z != m && __builtin_popcount(z) <= D) proper[m].push_back(z);
                if (!z) break;
            }
        }
    }
    // Codex's unit obstruction, generalised to degree D. Mod 2, U = (1 + R_0) R_1 has
    // degree <= 2D-1 in y and U(0) = 1 when R_1(0) is odd. If no legal row has R_0 even
    // and R_1 odd, U is the origin indicator on the s specials: impossible for s > 2D-1.
    // If every such row has R_2 of parity opposite to R_2(0), multiply by
    // 1 + R_2 + R_2(0) (degree <= D-2): impossible for s > 3D-3. For D = 3 also Codex's
    // residue/rank test (CORE.md), copied verbatim, valid for s >= 12.
    bool unit_obstruction(const Row& root) const {
        if (D < 2 || s_le(2*D - 1) || !(root.v[1] & 1)) return false;
        int residues = 0; bool opposite = true, any = false;
        for (auto& p : table) if (!(p.v[0] & 1) && (p.v[1] & 1)) {
            any = true;
            if (D >= 3) {
                residues |= 1 << ((6 + p.v[2] - root.v[2]) % 3);
                if ((p.v[2] - root.v[2]) % 2 == 0) opposite = false;
            } else opposite = false;
        }
        if (!any) return true;
        if (D >= 3 && opposite && !s_le(3*D - 3)) return true;
        if (D != 3 || S < 12 || !(residues == 2 || residues == 4)) return false;
        for (int d = 0; d <= 5; ++d) for (int r = 1; r <= 2; ++r)
            for (int j = 0; j <= d; ++j) {
                int basis[6] = {}, rank = 0;
                for (int w = 0; w <= 2*d + 2 - 2*j; ++w) {
                    if (!w && !j) continue;
                    if ((w + j) % 3 == r) continue;
                    int v = 0;
                    for (int i = 0; i <= d - j; ++i) if ((w & i) == i) v |= 1 << i;
                    while (v) {
                        int t = __builtin_ctz(v);
                        if (basis[t]) v ^= basis[t]; else { basis[t] = v; ++rank; break; }
                    }
                }
                if (rank != d - j + 1) return false;
            }
        return true;
    }
    static bool s_le(int x) { return S <= x; }
    static bool less(const Row& a, const Row& b) {
        for (int j = 0; j < D; ++j) if (a.v[j] != b.v[j]) return a.v[j] < b.v[j];
        return false;
    }
    static bool equal(const Row& a, const Row& b) {
        for (int j = 0; j < D; ++j) if (a.v[j] != b.v[j]) return false;
        return true;
    }
    bool tiebreak = false;
    bool step(int m, int first, bool tied = false) {
        for (; m < (1 << S); ++m) {
            if ((++nodes & 65535) == 0) {
                if (stop->load()) throw std::runtime_error("STOP");
                if (Clock::now() >= deadline) throw std::runtime_error("TIMEOUT");
            }
            Row acc;
            for (int z : proper[m]) for (int j = 0; j < D; ++j) acc.v[j] += terms[z].v[j];
            for (int j = 0; j < D; ++j) acc.v[j] %= 6;
            int t = __builtin_popcount(m);
            if (t > D) { if (!legal[enc(acc, 0)]) return false; terms[m] = Row(); tied = false; continue; }
            const auto& opts = options[t][enc(acc, D - t + 1)];
            if (opts.empty()) return false;
            for (int j = (t == 1 ? first : 0); j < (int)opts.size(); ++j) {
                Row nr;
                for (int i = 0; i < D; ++i) nr.v[i] = (opts[j].v[i] + 6 - acc.v[i]) % 6;
                terms[m] = nr;
                bool next_tie = false;
                if (tiebreak) {   // Codex: order equal singletons by interactions with earlier sites
                    if (t == 1) next_tie = m > 1 && j == first;
                    else if (tied) {
                        int top = 1 << (31 - __builtin_clz(m));
                        if (!(m & (top >> 1))) {
                            int old = m - (top >> 1);
                            if (less(terms[m], terms[old])) continue;
                            next_tie = equal(terms[m], terms[old]);
                        }
                    }
                }
                if (step(m + 1, t == 1 ? j : first, next_tie)) return true;
            }
            terms[m] = Row();
            return false;
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "usage: core_scan D N c [cap] [threads]\n"); return 2; }
    D = atoi(argv[1]); N = atoi(argv[2]); C = atoi(argv[3]); S = N - C;
    double cap = argc > 4 ? atof(argv[4]) : 300; int nth = argc > 5 ? atoi(argv[5]) : 4;
    bool tb = argc > 6 && atoi(argv[6]); bool unit = argc > 7 ? atoi(argv[7]) : 1;
    if (D < 1 || D > 5 || S < 0 || S > 20 || C < 0) return 2;
    for (int n = 0; n < 64; ++n) for (int j = 0; j < 8; ++j)
        binom[n][j] = j == 0 ? 1 : (n == 0 ? 0 : binom[n-1][j-1] + binom[n-1][j]);
    auto start = Clock::now();
    auto deadline = start + std::chrono::milliseconds((long)(cap * 1000));
    // tasks: (k, root row with R_0 = 0)
    struct Task { int k; Row root; };
    std::vector<Task> tasks;
    for (int k = 0; k <= 3; ++k) {              // F -> -F identifies k with -k
        Search probe(k, deadline, nullptr);
        int total = 1; for (int j = 1; j < D; ++j) total *= 6;
        for (int code = 0; code < total; ++code) {
            Row r; int x = code;
            for (int j = 1; j < D; ++j) { r.v[j] = x % 6; x /= 6; }
            if (probe.passes(r, 1)) tasks.push_back({k, r});
        }
    }
    std::atomic<bool> stop(false);
    std::atomic<size_t> next(0);
    std::atomic<uint64_t> done_nodes(0), done_roots(0);
    std::mutex io;
    std::string result = "UNSAT";
    auto worker = [&]() {
        while (!stop.load()) {
            size_t i = next++;
            if (i >= tasks.size()) return;
            Search dfs(tasks[i].k, deadline, &stop);
            dfs.terms[0] = tasks[i].root; dfs.tiebreak = tb;
            if (unit && dfs.unit_obstruction(tasks[i].root)) {
                std::lock_guard<std::mutex> g(io); done_roots++;
                printf("root k=%d R=", tasks[i].k);
                for (int j = 1; j < D; ++j) printf("%d", tasks[i].root.v[j]);
                printf(" profiles=%zu nodes=0 unit\n", dfs.table.size()); fflush(stdout);
                continue;
            }
            try {
                bool found = dfs.step(1, 0);
                std::lock_guard<std::mutex> g(io);
                if (found && !stop.load()) {
                    stop = true; result = "CANDIDATE";
                    printf("candidate D=%d N=%d c=%d s=%d k=%d\n", D, N, C, S, tasks[i].k);
                    printf("# mask  R_0..R_{D-1} monomial coefficients (mod 6), masks with popcount <= D\n");
                    for (int m = 0; m < (1 << S); ++m) if (__builtin_popcount(m) <= D) {
                        printf("%d", m);
                        for (int j = 0; j < D; ++j) printf(" %d", dfs.terms[m].v[j]);
                        printf("\n");
                    }
                    fflush(stdout);
                    return;
                }
                done_nodes += dfs.nodes; done_roots++;
                printf("root k=%d R=", tasks[i].k);
                for (int j = 1; j < D; ++j) printf("%d", tasks[i].root.v[j]);
                printf(" profiles=%zu nodes=%llu UNSAT\n", dfs.table.size(), (unsigned long long)dfs.nodes);
                fflush(stdout);
            } catch (const std::runtime_error& e) {
                std::lock_guard<std::mutex> g(io);
                if (std::string(e.what()) == "TIMEOUT" && result == "UNSAT") result = "TIMEOUT";
                stop = true;
                return;
            }
        }
    };
    std::vector<std::thread> th;
    for (int t = 0; t < nth; ++t) th.emplace_back(worker);
    for (auto& t : th) t.join();
    double wall = std::chrono::duration<double>(Clock::now() - start).count();
    printf("scan D=%d N=%d %d+%d tiebreak=%d unit=%d %s roots=%zu finished_roots=%llu completed_nodes=%llu wall=%.4f\n",
           D, N, C, S, (int)tb, (int)unit, result.c_str(), tasks.size(), (unsigned long long)done_roots.load(),
           (unsigned long long)done_nodes.load(), wall);
    return result == "CANDIDATE" ? 10 : result == "UNSAT" ? 0 : 1;
}
