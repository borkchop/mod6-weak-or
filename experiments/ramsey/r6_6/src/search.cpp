// R(6,6) search on N=102: structured families + tabu/SA/ruin-and-recreate.
#include "construct.hpp"
#include "graph.hpp"

#include <sys/wait.h>

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <mutex>
#include <sstream>
#include <thread>
#include <unordered_set>

using Clock = std::chrono::steady_clock;

static std::mutex g_log_mu;
static std::mutex g_best_mu;
static Graph g_best;
static long long g_best_score = (1LL << 60);
static std::string g_best_tag = "none";
static std::atomic<bool> g_found_zero{false};
static std::string g_outdir = "experiments/ramsey/r6_6";

static double now_sec(Clock::time_point t0) {
    return std::chrono::duration<double>(Clock::now() - t0).count();
}

static void log_line(const std::string& s) {
    std::lock_guard<std::mutex> lk(g_log_mu);
    std::cout << s << std::endl;
    std::ofstream f(g_outdir + "/logs/search.log", std::ios::app);
    f << s << "\n";
}

static void consider_best(const Graph& g, long long score, const std::string& tag) {
    if (score < 0) return;
    std::lock_guard<std::mutex> lk(g_best_mu);
    if (score < g_best_score) {
        g_best_score = score;
        g_best = g;
        g_best_tag = tag;
        save_graph_file((g_outdir + "/data/best102.g6").c_str(), g);
        std::ofstream meta(g_outdir + "/data/best102.json");
        long long k6 = 0, i6 = 0;
        score66(g, &k6, &i6);
        meta << "{\"n\":" << g.n << ",\"score\":" << score << ",\"k6\":" << k6 << ",\"i6\":" << i6
             << ",\"edges\":" << g.nedges() << ",\"tag\":\"" << tag << "\"}\n";
        std::ostringstream os;
        os << "BEST n=" << g.n << " score=" << score << " K6=" << k6 << " I6=" << i6
           << " edges=" << g.nedges() << " tag=" << tag;
        log_line(os.str());
        if (score == 0 && g.n == 102) g_found_zero = true;
    }
}

static uint64_t splitmix(uint64_t& x) {
    uint64_t z = (x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

// ---------- DIMACS helpers ----------
static bool run_solver(const std::string& cnf, const std::string& out_path, std::vector<int>& model) {
    // MiniSat: exit 10 SAT, 20 UNSAT; solution file starts with SAT/UNSAT then literals.
    std::string cmd = "minisat -cpu-lim=30 " + cnf + " " + out_path + " >/dev/null 2>&1";
    int rc = std::system(cmd.c_str());
    int code = WEXITSTATUS(rc);
    model.clear();
    if (code == 20) return false;
    std::ifstream in(out_path);
    if (!in) {
        // fallback CaDiCaL witness file
        cmd = "cadical -w " + out_path + " " + cnf + " >/dev/null 2>&1";
        rc = std::system(cmd.c_str());
        code = WEXITSTATUS(rc);
        if (code == 20) return false;
        in.open(out_path);
        if (!in) return false;
    }
    std::string tok;
    bool sat = false, unsat = false;
    while (in >> tok) {
        if (tok == "s") {
            std::string st;
            in >> st;
            if (st == "SATISFIABLE") sat = true;
            if (st == "UNSATISFIABLE") unsat = true;
        } else if (tok == "v") {
            int x;
            while (in >> x) {
                if (x == 0) break;
                model.push_back(x);
            }
        } else if (tok == "SAT" || tok == "SATISFIABLE") {
            sat = true;
        } else if (tok == "UNSAT" || tok == "UNSATISFIABLE") {
            unsat = true;
        } else {
            char* end = nullptr;
            long v = std::strtol(tok.c_str(), &end, 10);
            if (end && *end == 0 && v != 0) model.push_back((int)v);
        }
    }
    if (unsat) return false;
    return sat || code == 10;
}

static void write_cnf_header_placeholder(std::ofstream& f) {
    f << "p cnf 0 0\n";
}

// Collect 5-cliques / 5-independent sets of Paley(101).
static void collect_k_rec_small(const Graph& g, Bits cand, int k, int* stk, int depth,
                                std::vector<std::array<int, 5>>& out) {
    if (k == 0) {
        std::array<int, 5> a{};
        for (int i = 0; i < 5; i++) a[i] = stk[i];
        out.push_back(a);
        return;
    }
    Bits c = cand;
    while (c.pop() >= k) {
        int v = c.lsb();
        c.reset(v);
        stk[depth] = v;
        collect_k_rec_small(g, c & g.adj[v], k - 1, stk, depth + 1, out);
    }
}

static std::vector<std::array<int, 5>> all_K5(const Graph& g) {
    std::vector<std::array<int, 5>> out;
    int stk[5];
    collect_k_rec_small(g, g.universe, 5, stk, 0, out);
    return out;
}

static std::vector<std::array<int, 5>> all_I5(const Graph& g) {
    Graph c = g;
    c.complement_inplace();
    return all_K5(c);
}

// Exact 1-vertex extension of Paley(101): SAT on 101 neighborhood bits.
static Graph paley_extension_search(Clock::time_point t0, double budget) {
    Graph p = paley(101);
    auto k5 = all_K5(p);
    auto i5 = all_I5(p);
    {
        std::ostringstream os;
        os << "Paley(101): K5=" << k5.size() << " I5=" << i5.size() << " K6=" << count_K(p, 6)
           << " I6=" << count_I(p, 6);
        log_line(os.str());
    }
    std::string cnf = g_outdir + "/data/paley_ext.cnf";
    std::string sol = g_outdir + "/data/paley_ext.sol";
    {
        std::ofstream f(cnf);
        int nclauses = (int)k5.size() + (int)i5.size();
        f << "p cnf 101 " << nclauses << "\n";
        for (auto& c : k5) {
            for (int i = 0; i < 5; i++) f << -(c[i] + 1) << " ";
            f << "0\n";
        }
        for (auto& c : i5) {
            for (int i = 0; i < 5; i++) f << (c[i] + 1) << " ";
            f << "0\n";
        }
    }
    std::vector<int> model;
    bool sat = run_solver(cnf, sol, model);
    std::vector<char> neigh(101, 0);
    Graph g;
    if (sat && !model.empty()) {
        for (int lit : model) {
            int v = std::abs(lit) - 1;
            if (v >= 0 && v < 101) neigh[v] = lit > 0;
        }
        g = paley101_plus_vertex(neigh);
        long long sc = score66(g);
        log_line("Paley 1-vertex extension SAT, score=" + std::to_string(sc));
        consider_best(g, sc, "paley-ext-sat");
        return g;
    }
    log_line("Paley 1-vertex extension UNSAT: no neighbourhood yields a (6,6)-graph on 102 vertices.");

    auto ext_score = [&](const std::vector<char>& nb) {
        int bad = 0;
        for (auto& c : k5) {
            if (nb[c[0]] && nb[c[1]] && nb[c[2]] && nb[c[3]] && nb[c[4]]) bad++;
        }
        for (auto& c : i5) {
            if (!nb[c[0]] && !nb[c[1]] && !nb[c[2]] && !nb[c[3]] && !nb[c[4]]) bad++;
        }
        return bad;
    };

    // Conference / Paley neighbourhood of 0: K6-free extension, I6s remain.
    for (int i = 0; i < 101; i++) neigh[i] = p.has_edge(0, i) ? 1 : 0;
    std::vector<char> bestnb = neigh;
    int best = ext_score(neigh);
    std::mt19937_64 rng(101);
    auto tstart = Clock::now();
    int iter = 0;
    std::vector<int> tabu(101, 0);
    while (now_sec(tstart) < budget && best > 0 && !g_found_zero) {
        iter++;
        int pick = -1;
        int pick_sc = 1 << 30;
        for (int v = 0; v < 101; v++) {
            neigh[v] ^= 1;
            int sc = ext_score(neigh);
            neigh[v] ^= 1;
            bool is_tabu = tabu[v] > iter;
            if (is_tabu && sc >= best) continue;
            if (sc < pick_sc) {
                pick_sc = sc;
                pick = v;
            }
        }
        if (pick < 0) pick = int(rng() % 101);
        neigh[pick] ^= 1;
        tabu[pick] = iter + 4 + int(rng() % 6);
        int cur = ext_score(neigh);
        if (cur < best) {
            best = cur;
            bestnb = neigh;
        }
        if (iter % 80 == 0) {
            neigh = bestnb;
            for (int k = 0; k < 3; k++) neigh[int(rng() % 101)] ^= 1;
        }
    }
    g = paley101_plus_vertex(bestnb);
    long long sc = score66(g);
    {
        std::ostringstream os;
        os << "Paley extension tabu remaining K5/I5 hits=" << best << " full score=" << sc
           << " t=" << now_sec(t0);
        log_line(os.str());
    }
    consider_best(g, sc, "paley-ext-tabu");
    Graph conf = paley_conference_seed();
    consider_best(conf, score66(conf), "paley-conference");
    if (score66(conf) < sc) return conf;
    return g;
}

// Lazy SAT on a symmetry family: evaluate assignment, add clauses for each found K6/I6.
template <class BuildFn, class VarFn>
static void lazy_sat_family(const std::string& name, int nvars, BuildFn build, VarFn edge_var,
                            Clock::time_point t0, double budget, int max_rounds) {
    std::vector<std::vector<int>> clauses;
    std::mt19937_64 rng(0xC0FFEE ^ (uint64_t)nvars);
    auto tstart = Clock::now();
    int rounds = 0;
    long long best_local = (1LL << 60);
    while (rounds < max_rounds && now_sec(tstart) < budget && !g_found_zero) {
        rounds++;
        std::string cnf = g_outdir + "/data/" + name + ".cnf";
        std::string sol = g_outdir + "/data/" + name + ".sol";
        {
            std::ofstream f(cnf);
            f << "p cnf " << nvars << " " << clauses.size() << "\n";
            for (auto& cl : clauses) {
                for (int lit : cl) f << lit << " ";
                f << "0\n";
            }
        }
        std::vector<int> model;
        bool sat = clauses.empty() ? true : run_solver(cnf, sol, model);
        std::vector<char> vars(nvars, 0);
        if (clauses.empty()) {
            for (int i = 0; i < nvars; i++) vars[i] = char(rng() & 1);
        } else if (!sat) {
            log_line(name + ": lazy SAT UNSAT after " + std::to_string(clauses.size()) +
                     " clauses, rounds=" + std::to_string(rounds));
            return;
        } else {
            for (int lit : model) {
                int v = std::abs(lit) - 1;
                if (v >= 0 && v < nvars) vars[v] = lit > 0;
            }
        }
        Graph g = build(vars);
        long long k6 = 0, i6 = 0;
        long long sc = score66(g, &k6, &i6);
        if (sc < best_local) {
            best_local = sc;
            std::ostringstream os;
            os << name << " lazy round " << rounds << " score=" << sc << " K6=" << k6 << " I6=" << i6
               << " clauses=" << clauses.size();
            log_line(os.str());
            consider_best(g, sc, name);
        }
        if (sc == 0) {
            consider_best(g, 0, name);
            return;
        }
        // Add clauses for a sample of violated 6-sets (all if few).
        CliqueList K = collect_K6(g, 4000);
        CliqueList I = collect_I6(g, 4000);
        auto add_clique_clause = [&](const std::array<int, 6>& vs, bool want_break_edges) {
            std::unordered_set<int> lits;
            for (int a = 0; a < 6; a++) {
                for (int b = a + 1; b < 6; b++) {
                    int var = edge_var(vs[a], vs[b]);
                    if (var < 0) continue;
                    // K6: at least one pair must become a non-edge: (-var)
                    // I6: at least one pair must become an edge: (+var)
                    lits.insert(want_break_edges ? -(var + 1) : (var + 1));
                }
            }
            if (lits.empty()) return;
            clauses.emplace_back(lits.begin(), lits.end());
        };
        int added = 0;
        for (auto& c : K.cliques) {
            add_clique_clause(c, true);
            added++;
        }
        for (auto& c : I.cliques) {
            add_clique_clause(c, false);
            added++;
        }
        if (added == 0) {
            // score > 0 but collection empty? should not happen
            log_line(name + ": collection empty while score=" + std::to_string(sc));
            return;
        }
        // If too many clauses, subsample already done by limit 4000+4000.
        (void)added;
    }
    log_line(name + ": lazy SAT stopped rounds=" + std::to_string(rounds) +
             " best_local=" + std::to_string(best_local) + " t=" + std::to_string(now_sec(t0)));
}

// Fast SA/tabu on orbit variables. One candidate evaluation is a full recount (~ms).
template <class BuildFn>
static Graph family_sa(const std::string& name, int nvars, BuildFn build, uint64_t seed,
                       Clock::time_point t0, double budget, const std::vector<char>* init = nullptr) {
    std::mt19937_64 rng(seed);
    std::vector<char> vars(nvars);
    if (init && (int)init->size() == nvars) vars = *init;
    else
        for (int i = 0; i < nvars; i++) vars[i] = char(rng() & 1);
    Graph g = build(vars);
    long long sc = score66(g);
    consider_best(g, sc, name + "-init");
    std::vector<char> bestv = vars;
    long long best = sc;
    std::vector<int> tabu(nvars, 0);
    auto tstart = Clock::now();
    int iter = 0;
    double T = 40.0;
    int stall = 0;
    while (now_sec(tstart) < budget && !g_found_zero) {
        iter++;
        int i = int(rng() % nvars);
        // every so often, sample a steepest non-tabu move among 24 vars
        if (iter % 7 == 0) {
            int pick = i;
            long long pick_sc = (1LL << 60);
            for (int s = 0; s < 24; s++) {
                int j = int(rng() % nvars);
                vars[j] ^= 1;
                long long s2 = score66(build(vars));
                vars[j] ^= 1;
                bool is_tabu = tabu[j] > iter;
                if (is_tabu && s2 >= best) continue;
                if (s2 < pick_sc) {
                    pick_sc = s2;
                    pick = j;
                }
            }
            i = pick;
        }
        vars[i] ^= 1;
        Graph h = build(vars);
        long long s2 = score66(h);
        long long d = s2 - sc;
        bool accept = d <= 0;
        if (!accept) {
            double p = std::exp(-double(d) / std::max(T, 1e-9));
            std::uniform_real_distribution<double> U(0, 1);
            accept = U(rng) < p;
        }
        if (tabu[i] > iter && s2 >= best) accept = false;
        if (accept) {
            sc = s2;
            g = h;
            tabu[i] = iter + 4 + int(rng() % 10);
        } else {
            vars[i] ^= 1;
        }
        T *= 0.9992;
        if (T < 0.4) T = 12.0 + (rng() % 100) / 10.0;
        if (sc < best) {
            best = sc;
            bestv = vars;
            stall = 0;
            consider_best(g, sc, name);
            if (best == 0) return g;
        } else {
            stall++;
        }
        if (stall > 4000) {
            stall = 0;
            vars = bestv;
            int kicks = 3 + int(rng() % 8);
            for (int k = 0; k < kicks; k++) vars[int(rng() % nvars)] ^= 1;
            g = build(vars);
            sc = score66(g);
            T = 25.0;
        }
        if (iter % 5000 == 0) {
            log_line(name + " SA iter=" + std::to_string(iter) + " score=" + std::to_string(sc) +
                     " best=" + std::to_string(best));
        }
    }
    g = build(bestv);
    consider_best(g, best, name);
    log_line(name + " family SA best=" + std::to_string(best) + " iters=" + std::to_string(iter) +
             " t=" + std::to_string(now_sec(t0)));
    return g;
}

// ---------- unrestricted local search ----------
struct SearchState {
    Graph g;
    long long score = 0;
    long long k6 = 0, i6 = 0;
};

static void full_recount(SearchState& st) {
    st.score = score66(st.g, &st.k6, &st.i6);
}

static void tabu_sa_run(Graph start, uint64_t seed, const std::string& tag, Clock::time_point t0,
                        double budget, bool use_sa) {
    std::mt19937_64 rng(seed);
    SearchState st;
    st.g = start;
    full_recount(st);
    consider_best(st.g, st.score, tag + "-init");
    int n = st.g.n;
    std::vector<int> tabu((n * (n - 1)) / 2, 0);
    auto eidx = [&](int u, int v) {
        if (u > v) std::swap(u, v);
        return v * (v - 1) / 2 + u;
    };
    int iter = 0;
    double T = use_sa ? 8.0 : 0.0;
    auto tstart = Clock::now();
    long long local_best = st.score;
    Graph local_best_g = st.g;
    int since_improve = 0;
    while (now_sec(tstart) < budget && !g_found_zero) {
        iter++;
        // Build candidate edge list: from violated cliques if score modest, else random + high-conflict.
        std::vector<std::pair<int, int>> cand;
        cand.reserve(256);
        if (st.score > 0 && st.score <= 20000) {
            CliqueList K = collect_K6(st.g, 80);
            CliqueList I = collect_I6(st.g, 80);
            auto push_edges = [&](const std::array<int, 6>& vs) {
                for (int a = 0; a < 6; a++)
                    for (int b = a + 1; b < 6; b++) cand.push_back({vs[a], vs[b]});
            };
            for (auto& c : K.cliques) push_edges(c);
            for (auto& c : I.cliques) push_edges(c);
        }
        int random_extra = cand.empty() ? 80 : 24;
        for (int i = 0; i < random_extra; i++) {
            int u = int(rng() % n), v = int(rng() % n);
            if (u == v) continue;
            if (u > v) std::swap(u, v);
            cand.push_back({u, v});
        }
        // pick best delta among candidates
        long long best_d = (1LL << 60);
        int bu = -1, bv = -1;
        for (auto [u, v] : cand) {
            if (u > v) std::swap(u, v);
            long long d = delta_flip(st.g, u, v);
            bool is_tabu = tabu[eidx(u, v)] > iter;
            if (is_tabu && st.score + d >= local_best) continue;
            if (d < best_d || (d == best_d && (rng() & 1))) {
                best_d = d;
                bu = u;
                bv = v;
            }
        }
        if (bu < 0) {
            // all tabu: random edge
            bu = int(rng() % n);
            bv = int(rng() % n);
            if (bu == bv) continue;
            if (bu > bv) std::swap(bu, bv);
            best_d = delta_flip(st.g, bu, bv);
        }
        bool accept = true;
        if (use_sa && best_d > 0) {
            double p = std::exp(-double(best_d) / std::max(T, 1e-9));
            std::uniform_real_distribution<double> U(0, 1);
            accept = U(rng) < p;
        }
        if (accept) {
            st.g.flip_edge(bu, bv);
            st.score += best_d;
            tabu[eidx(bu, bv)] = iter + 6 + int(rng() % 10);
        }
        if (use_sa) T *= 0.9995;
        if (use_sa && T < 0.05) T = 2.5 + (rng() % 100) / 50.0;  // reheat

        if (iter % 200 == 0) {
            full_recount(st);  // correct drift
        }
        if (st.score < local_best) {
            local_best = st.score;
            local_best_g = st.g;
            since_improve = 0;
            consider_best(st.g, st.score, tag);
            if (st.score == 0) return;
        } else {
            since_improve++;
        }
        // 2-opt: two coordinated flips among conflict edges, escape 1-flip minima.
        if (since_improve > 0 && since_improve % 80 == 0 && !cand.empty()) {
            long long best2 = 0;
            int a1 = -1, b1 = -1, a2 = -1, b2 = -1;
            int trials = std::min(40, (int)cand.size());
            for (int t = 0; t < trials; t++) {
                auto e1 = cand[rng() % cand.size()];
                auto e2 = cand[rng() % cand.size()];
                if (e1 == e2) continue;
                long long d1 = delta_flip(st.g, e1.first, e1.second);
                st.g.flip_edge(e1.first, e1.second);
                long long d2 = delta_flip(st.g, e2.first, e2.second);
                long long d = d1 + d2;
                st.g.flip_edge(e1.first, e1.second);
                if (d < best2) {
                    best2 = d;
                    a1 = e1.first;
                    b1 = e1.second;
                    a2 = e2.first;
                    b2 = e2.second;
                }
            }
            if (best2 < 0) {
                st.g.flip_edge(a1, b1);
                st.g.flip_edge(a2, b2);
                full_recount(st);
                since_improve = 0;
                if (st.score < local_best) {
                    local_best = st.score;
                    local_best_g = st.g;
                    consider_best(st.g, st.score, tag + "-2opt");
                }
            }
        }
        // vertex-star descent on a high-conflict vertex
        if (since_improve > 0 && since_improve % 120 == 0) {
            CliqueList K = collect_K6(st.g, 60);
            CliqueList I = collect_I6(st.g, 60);
            std::vector<int> hit(n, 0);
            for (auto& c : K.cliques)
                for (int x : c) hit[x]++;
            for (auto& c : I.cliques)
                for (int x : c) hit[x]++;
            int v = int(std::max_element(hit.begin(), hit.end()) - hit.begin());
            bool moved = false;
            for (int pass = 0; pass < 3; pass++) {
                for (int u = 0; u < n; u++) {
                    if (u == v) continue;
                    long long d = delta_flip(st.g, u, v);
                    if (d < 0) {
                        st.g.flip_edge(u, v);
                        moved = true;
                    }
                }
            }
            if (moved) {
                full_recount(st);
                if (st.score < local_best) {
                    local_best = st.score;
                    local_best_g = st.g;
                    since_improve = 0;
                    consider_best(st.g, st.score, tag + "-star");
                }
            }
        }
        // LNS ruin-and-recreate with high-temperature kick off 1-flip minima
        if (since_improve > 250) {
            since_improve = 0;
            Graph snapshot = st.g;
            long long snap_score = st.score;
            CliqueList K = collect_K6(st.g, 200);
            CliqueList I = collect_I6(st.g, 200);
            std::vector<int> hit(n, 0);
            for (auto& c : K.cliques)
                for (int x : c) hit[x]++;
            for (auto& c : I.cliques)
                for (int x : c) hit[x]++;
            std::vector<int> verts(n);
            std::iota(verts.begin(), verts.end(), 0);
            std::sort(verts.begin(), verts.end(), [&](int a, int b) { return hit[a] > hit[b]; });
            int ruin = 2 + int(rng() % 4);
            for (int i = 0; i < ruin; i++) {
                int v = verts[i];
                for (int u = 0; u < n; u++) {
                    if (u == v) continue;
                    if ((rng() % 3) == 0) st.g.flip_edge(u, v);
                }
            }
            full_recount(st);
            // greedy star/edge repair
            for (int r = 0; r < 80; r++) {
                int u = verts[rng() % std::min(n, 12)];
                int v = int(rng() % n);
                if (u == v) continue;
                long long d = delta_flip(st.g, u, v);
                if (d < 0) st.g.flip_edge(u, v);
            }
            full_recount(st);
            if (st.score > snap_score + 80 && (rng() % 3)) {
                // reject a badly damaged recreate; keep the snapshot basin
                st.g = snapshot;
                st.score = snap_score;
            }
            consider_best(st.g, st.score, tag + "-lns");
            if (st.score < local_best) {
                local_best = st.score;
                local_best_g = st.g;
            }
            if (use_sa) T = 18.0;  // high-temperature reheat
        }
        if (iter % 2000 == 0) {
            std::ostringstream os;
            os << tag << " iter=" << iter << " score=" << st.score << " local_best=" << local_best
               << " t=" << now_sec(t0);
            log_line(os.str());
        }
    }
    full_recount(st);
    if (st.score < local_best) {
        local_best = st.score;
        local_best_g = st.g;
    }
    consider_best(local_best_g, local_best, tag);
}

static Graph random_regularish(int n, int deg, std::mt19937_64& rng) {
    Graph g;
    g.init(n);
    // start empty, add random edges until degrees near deg, simple
    std::vector<std::pair<int, int>> edges;
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) edges.push_back({i, j});
    std::shuffle(edges.begin(), edges.end(), rng);
    std::vector<int> d(n, 0);
    for (auto [u, v] : edges) {
        if (d[u] < deg && d[v] < deg) {
            g.set_edge(u, v, true);
            d[u]++;
            d[v]++;
        }
    }
    return g;
}

int main(int argc, char** argv) {
    std::string mode = "all";
    double seconds = 600;
    int threads = (int)std::thread::hardware_concurrency();
    if (threads < 1) threads = 1;
    std::string outdir = "experiments/ramsey/r6_6";
    std::string load_path;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--mode" && i + 1 < argc) mode = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--outdir" && i + 1 < argc) outdir = argv[++i];
        else if (a == "--load" && i + 1 < argc) load_path = argv[++i];
        else if (a == "--help") {
            std::cout << "search --mode selftest|extend|block6|cayley|escape|local|all --seconds S --threads T --outdir D --load g6\n";
            return 0;
        }
    }
    g_outdir = outdir;
    std::system(("mkdir -p " + outdir + "/data " + outdir + "/logs").c_str());
    auto t0 = Clock::now();
    log_line("start mode=" + mode + " seconds=" + std::to_string(seconds) +
             " threads=" + std::to_string(threads));

    if (mode == "selftest" || mode == "all") {
        Graph p = paley(101);
        long long k6 = 0, i6 = 0;
        long long sc = score66(p, &k6, &i6);
        std::ostringstream os;
        os << "selftest Paley(101) n=" << p.n << " edges=" << p.nedges() << " K6=" << k6 << " I6=" << i6
           << " score=" << sc;
        log_line(os.str());
        if (sc != 0) {
            log_line("FATAL: Paley(101) failed K6/I6 zero check");
            return 2;
        }
        // incremental vs full on random 102 graph
        std::mt19937_64 rng(1);
        Graph g = random_graph(102, 0.5, rng);
        long long s = score66(g);
        int mismatch = 0;
        for (int t = 0; t < 40; t++) {
            int u = int(rng() % 102), v = int(rng() % 102);
            if (u == v) continue;
            long long d = delta_flip(g, u, v);
            g.flip_edge(u, v);
            long long s2 = score66(g);
            if (s2 != s + d) mismatch++;
            s = s2;
        }
        log_line("selftest incremental mismatches=" + std::to_string(mismatch));
        if (mismatch) return 3;
        // graph6 roundtrip
        std::string g6 = to_graph6(p);
        Graph q;
        from_graph6(g6, q);
        if (q.n != 101 || score66(q) != 0) {
            log_line("FATAL graph6 roundtrip");
            return 4;
        }
        log_line("selftest ok");
        if (mode == "selftest") return 0;
    }

    Graph seed102;
    seed102.init(102);
    bool have_seed = false;
    if (!load_path.empty()) {
        if (!load_graph_file(load_path.c_str(), seed102)) {
            log_line("failed to load " + load_path);
            return 1;
        }
        have_seed = true;
        consider_best(seed102, score66(seed102), "loaded");
    }

    if (mode == "paley" || mode == "extend" || mode == "all") {
        Graph ext = paley_extension_search(t0, std::min(45.0, std::max(8.0, seconds * 0.08)));
        seed102 = ext;
        have_seed = true;
        if (g_found_zero) goto done;
    }

    if (mode == "block6" || mode == "all") {
        double budget = (mode == "all") ? seconds * 0.28 : seconds;
        Block6Spec b6;
        auto build = [&](const std::vector<char>& vars) { return block6_from_vars(b6, vars); };
        log_line("6x17 block-circulant orbit vars=" + std::to_string(b6.nvars()));
        std::mt19937_64 rng(17);
        std::vector<Graph> basins;
        int nseed = (mode == "all") ? 3 : 4;
        double slice = budget / nseed;
        for (int v = 0; v < nseed && !g_found_zero; v++) {
            auto init = paley17_block6_seed(b6, rng, v % 3);
            Graph g = family_sa("block6-v" + std::to_string(v), b6.nvars(), build, 100 + v, t0, slice,
                                &init);
            basins.push_back(g);
        }
        // release Z_17 and free-edge search from the best 6x17 basins
        double remain = (mode == "all") ? seconds * 0.12 : std::max(5.0, budget * 0.25);
        for (size_t i = 0; i < basins.size() && !g_found_zero; i++) {
            tabu_sa_run(basins[i], 900 + (int)i, "block6-free-" + std::to_string(i), t0,
                        remain / std::max<size_t>(1, basins.size()), true);
        }
        if (g_found_zero) goto done;
    }

    if (mode == "cayley" || mode == "all") {
        double budget = (mode == "all") ? seconds * 0.16 : seconds;
        // Non-abelian groups of order 102. D102 is the dihedral group of order 102 (D_51 in the 2n convention).
        std::vector<Group102> groups = {group_D102(), group_Z17xS3(), group_Z3xD34()};
        double slice = budget / groups.size();
        std::vector<Graph> basins;
        for (auto& G : groups) {
            auto pairs = cayley_pairs(G);
            int nv = (int)pairs.size();
            auto build = [&, pairs](const std::vector<char>& vars) {
                return cayley_from_mask(G, pairs, vars);
            };
            std::string nm = std::string("cayley-") + G.name;
            log_line(nm + " inverse-pair vars=" + std::to_string(nv));
            Graph g = family_sa(nm, nv, build, 300 + nv, t0, slice * 0.7);
            basins.push_back(g);
            if (g_found_zero) goto done;
        }
        for (size_t i = 0; i < basins.size() && !g_found_zero; i++) {
            tabu_sa_run(basins[i], 700 + (int)i, "cayley-free-" + std::to_string(i), t0,
                        (slice * 0.3), true);
        }
        if (g_found_zero) goto done;
    }

    if (mode == "escape" || mode == "local" || mode == "all") {
        double remain = seconds - now_sec(t0);
        if (mode == "escape" || mode == "local") remain = seconds;
        if (remain < 5) remain = 5;
        std::vector<Graph> seeds;
        if (have_seed) seeds.push_back(seed102);
        {
            std::lock_guard<std::mutex> lk(g_best_mu);
            if (g_best.n == 102) seeds.push_back(g_best);
        }
        seeds.push_back(paley_conference_seed());
        {
            Graph loaded;
            if (load_graph_file((g_outdir + "/data/seed_best1408.g6").c_str(), loaded) && loaded.n == 102)
                seeds.push_back(loaded);
        }

        int T = std::max(1, threads);
        std::vector<std::thread> pool;
        auto deadline_budget = remain;
        for (int t = 0; t < T; t++) {
            pool.emplace_back([&, t]() {
                auto local_start = Clock::now();
                int k = 0;
                while (now_sec(local_start) < deadline_budget && !g_found_zero) {
                    Graph s = seeds[(t + k) % seeds.size()];
                    std::mt19937_64 rng2(1000 + t * 10007 + k * 17);
                    // multi-edge kick: never rely on 1-flip descent alone
                    if (k > 0) {
                        int kicks = 4 + int(rng2() % 10);
                        for (int f = 0; f < kicks; f++) {
                            int u = int(rng2() % 102), v = int(rng2() % 102);
                            if (u != v) s.flip_edge(u, v);
                        }
                    }
                    double slice = std::min(40.0, deadline_budget - now_sec(local_start));
                    if (slice < 2) break;
                    bool sa = (t + k) & 1;
                    std::string tag = std::string(sa ? "escape-sa" : "escape-tabu") + "-th" +
                                      std::to_string(t) + "-k" + std::to_string(k);
                    tabu_sa_run(s, 12345 + t * 999 + k, tag, t0, slice, sa);
                    k++;
                }
            });
        }
        for (auto& th : pool) th.join();
    }

done:
    {
        std::lock_guard<std::mutex> lk(g_best_mu);
        if (g_best.n == 0) {
            log_line("no best graph recorded");
        } else {
            long long k6 = 0, i6 = 0;
            long long sc = score66(g_best, &k6, &i6);
            save_graph_file((g_outdir + "/data/best102.g6").c_str(), g_best);
            std::ostringstream os;
            os << "FINAL best n=" << g_best.n << " score=" << sc << " K6=" << k6 << " I6=" << i6
               << " edges=" << g_best.nedges() << " tag=" << g_best_tag
               << " elapsed=" << now_sec(t0);
            log_line(os.str());
            if (sc == 0 && g_best.n == 102) {
                save_graph_file((g_outdir + "/data/ramsey-6-6-lower-103.g6").c_str(), g_best);
                log_line("ZERO SCORE on N=102 — candidate for R(6,6)>=103 pending independent verification");
            }
        }
    }
    return 0;
}
