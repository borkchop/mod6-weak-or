// Exact central-daemon token-ring model matching TokenRing.Model
// (Aquino-Michaels / Knuth 1985 Problem 4, Dijkstra 1974 central daemon).
//
// Site i has states {0,...,ms[i]-1}.  Rule f_i(left, self, right) is
// deterministic.  Site i is privileged at c when f_i changes c[i].
// A central daemon fires one privileged site.  A rule family is a valid
// system iff its configuration graph has no sink and exactly one directed
// cycle, and every site moves on that cycle.

#pragma once

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>

struct Ring {
    int n = 0;
    std::vector<int> ms;
    std::vector<int> mult;          // mixed radix, last site fastest
    int P = 0;
    // rules[i][ ((a * ms[i] + x) * ms[(i+1)%n] + b) ] = y
    std::vector<std::vector<int>> rules;

    void init_ms(const std::vector<int>& m) {
        ms = m;
        n = (int)ms.size();
        mult.assign(n, 1);
        for (int i = n - 2; i >= 0; --i) mult[i] = mult[i + 1] * ms[i + 1];
        P = 1;
        for (int x : ms) P *= x;
        rules.assign(n, {});
        for (int i = 0; i < n; ++i) {
            int ml = ms[(i - 1 + n) % n], mr = ms[(i + 1) % n];
            rules[i].assign(ml * ms[i] * mr, 0);
        }
    }

    int rule_index(int i, int a, int x, int b) const {
        return (a * ms[i] + x) * ms[(i + 1) % n] + b;
    }

    int get_rule(int i, int a, int x, int b) const {
        return rules[i][rule_index(i, a, x, b)];
    }

    void set_rule(int i, int a, int x, int b, int y) {
        rules[i][rule_index(i, a, x, b)] = y;
    }

    void decode(int ci, int* c) const {
        for (int i = n - 1; i >= 0; --i) {
            c[i] = ci % ms[i];
            ci /= ms[i];
        }
    }

    int encode(const int* c) const {
        int ci = 0;
        for (int i = 0; i < n; ++i) ci = ci * ms[i] + c[i];
        return ci;
    }

    int product() const { return P; }
};

struct VerifyResult {
    bool ok = false;
    std::string msg;
    int cycle_length = 0;
    int sinks = 0;
    int n_cycles = 0;          // simple cycles found while walking cores (approx)
    int unfair = 0;
    int extra_priv_on_cycle = 0;
    int bad_core = 0;          // configs remaining after peeling sources
    int recurrent = 0;         // configs that lie on some cycle
    std::vector<int> cycle;    // configuration indices
    std::vector<int> movers;
    // For CEGAR: a short bad cycle as (config, mover, new_value) steps.
    std::vector<std::tuple<int,int,int>> bad_cycle;
};

// Build successor lists: succ[c] = list of (mover, dest).
inline void build_graph(const Ring& R, std::vector<std::vector<std::pair<int,int>>>& succ,
                        int* n_sinks) {
    succ.assign(R.P, {});
    int c[16];
    int sinks = 0;
    for (int ci = 0; ci < R.P; ++ci) {
        R.decode(ci, c);
        for (int i = 0; i < R.n; ++i) {
            int a = c[(i - 1 + R.n) % R.n];
            int x = c[i];
            int b = c[(i + 1) % R.n];
            int y = R.get_rule(i, a, x, b);
            if (y != x) {
                int di = ci + (y - x) * R.mult[i];
                succ[ci].push_back({i, di});
            }
        }
        if (succ[ci].empty()) ++sinks;
    }
    if (n_sinks) *n_sinks = sinks;
}

// Independent exhaustive check of the six properties, via the equivalent
// graph criterion used by sat_valid_system.verify.
inline VerifyResult verify_rules(const Ring& R, bool want_cycle = true) {
    VerifyResult vr;
    if (R.n <= 0 || R.P <= 0) {
        vr.msg = "empty ring";
        return vr;
    }
    for (int i = 0; i < R.n; ++i) {
        if (R.ms[i] < 2) {
            vr.msg = "alphabet < 2";
            return vr;
        }
        int ml = R.ms[(i - 1 + R.n) % R.n], mr = R.ms[(i + 1) % R.n];
        for (int a = 0; a < ml; ++a)
            for (int x = 0; x < R.ms[i]; ++x)
                for (int b = 0; b < mr; ++b) {
                    int y = R.get_rule(i, a, x, b);
                    if (y < 0 || y >= R.ms[i]) {
                        vr.msg = "rule out of range";
                        return vr;
                    }
                }
    }

    std::vector<std::vector<std::pair<int,int>>> succ;
    int sinks = 0;
    build_graph(R, succ, &sinks);
    vr.sinks = sinks;
    if (sinks) {
        vr.msg = "liveness: sink";
        // Record one sink as a 0-cycle surrogate: no move.
        int c[16];
        for (int ci = 0; ci < R.P; ++ci) if (succ[ci].empty()) {
            vr.bad_cycle.push_back({ci, -1, -1});
            break;
        }
        (void)c;
        return vr;
    }

    // Peel configurations of indegree 0.  Remainder = union of cycles and
    // paths among them.
    std::vector<int> indeg(R.P, 0);
    for (int ci = 0; ci < R.P; ++ci)
        for (auto [m, d] : succ[ci]) indeg[d]++;
    std::vector<char> alive(R.P, 1);
    std::vector<int> stack;
    stack.reserve(R.P);
    for (int ci = 0; ci < R.P; ++ci) if (indeg[ci] == 0) stack.push_back(ci);
    while (!stack.empty()) {
        int u = stack.back(); stack.pop_back();
        alive[u] = 0;
        for (auto [m, d] : succ[u]) {
            if (--indeg[d] == 0) stack.push_back(d);
        }
    }
    std::vector<int> core;
    for (int ci = 0; ci < R.P; ++ci) if (alive[ci]) core.push_back(ci);
    vr.bad_core = (int)core.size();
    if (core.empty()) {
        vr.msg = "no cycle";
        return vr;
    }

    // Walk the core.  For a unique cycle every core node has outdegree 1
    // in the full graph?  Not necessarily in the full graph, but after
    // peeling, remaining successors stay in the core.  If any core node
    // has two remaining successors, there are two cycles or a cycle with
    // a chord that creates another cycle... actually a node with two
    // successors both in the core can create two cycles.  We walk one
    // successor and then check coverage.
    auto remaining_succs = [&](int u) {
        std::vector<std::pair<int,int>> out;
        for (auto e : succ[u]) if (alive[e.second]) out.push_back(e);
        return out;
    };

    int start = core[0];
    std::vector<char> seen(R.P, 0);
    std::vector<int> walk, movers;
    int c = start;
    while (!seen[c]) {
        seen[c] = 1;
        auto rs = remaining_succs(c);
        if (rs.size() != 1) {
            vr.extra_priv_on_cycle = (int)rs.size();
            vr.msg = "core config has " + std::to_string(rs.size()) + " core successors";
            // Extract a cycle through this branching if possible: take first succ.
            if (!rs.empty()) {
                // fall through to cycle extraction below after recording
            }
            // Still try to extract one cycle for CEGAR from start using any succ.
            break;
        }
        walk.push_back(c);
        movers.push_back(rs[0].first);
        c = rs[0].second;
    }

    bool unique_cycle = true;
    if ((int)walk.size() != (int)core.size() || c != start) unique_cycle = false;
    for (int u : core) {
        if (remaining_succs(u).size() != 1) unique_cycle = false;
        if (succ[u].size() != 1) {
            // A core node with an extra successor that was peeled is OK only
            // if that successor cannot return; after peeling sources, a
            // returning extra successor would keep the target alive.  If the
            // extra dest is dead, it was a DAG tail, which cannot happen from
            // a core node: dest of a core node is reachable from a cycle, so
            // dest has a path... wait dest of core node: if dest is not alive,
            // dest was peeled, meaning dest is not on any cycle and not on a
            // path between cycles.  But dest is reached from a core node, and
            // core nodes lie on cycles or paths between cycles.  If dest is
            // dead, dest cannot reach a cycle, contradicting no-sink.  So
            // every successor of a core node is alive.  Hence ME on the core
            // is succ[u].size()==1.
            unique_cycle = false;
            vr.extra_priv_on_cycle = (int)succ[u].size();
        }
    }

    if (!unique_cycle) {
        vr.n_cycles = 2;
        vr.msg = "core is not a single cycle (core=" + std::to_string(core.size()) +
                 ", walk=" + std::to_string(walk.size()) + ")";
        // Extract one directed cycle from the core for CEGAR.
        std::vector<int> color(R.P, 0), parent(R.P, -1), pmover(R.P, -1), pnew(R.P, -1);
        std::vector<int> st;
        int found_from = -1, found_to = -1;
        auto dfs = [&](auto&& self, int u) -> bool {
            color[u] = 1;
            st.push_back(u);
            for (auto [mv, d] : succ[u]) {
                if (!alive[d] && !alive[u]) continue;
                if (!alive[d]) continue;
                if (color[d] == 1) {
                    found_from = u; found_to = d;
                    parent[d] = u; pmover[d] = mv;
                    int cc[16]; R.decode(d, cc);
                    // new value of mover: decode dest
                    pnew[d] = cc[mv];
                    return true;
                }
                if (color[d] == 0) {
                    parent[d] = u; pmover[d] = mv;
                    int cc[16]; R.decode(d, cc);
                    pnew[d] = cc[mv];
                    if (self(self, d)) return true;
                }
            }
            color[u] = 2;
            st.pop_back();
            return false;
        };
        for (int u : core) {
            if (color[u] == 0 && dfs(dfs, u)) break;
        }
        if (found_to >= 0) {
            // Reconstruct cycle found_to -> ... -> found_from -> found_to
            std::vector<int> nodes;
            int x = found_from;
            nodes.push_back(found_to);
            while (x != found_to) {
                nodes.push_back(x);
                x = parent[x];
                if (x < 0) break;
            }
            std::reverse(nodes.begin(), nodes.end());
            // nodes[0] should be found_to, last is found_from
            for (size_t i = 0; i < nodes.size(); ++i) {
                int u = nodes[i];
                int v = nodes[(i + 1) % nodes.size()];
                int mv = -1, nv = -1;
                for (auto [m, d] : succ[u]) if (d == v) { mv = m; break; }
                int cc[16]; R.decode(v, cc);
                if (mv >= 0) nv = cc[mv];
                vr.bad_cycle.push_back({u, mv, nv});
            }
        }
        return vr;
    }

    // Unique cycle: walk already holds it.
    vr.cycle = walk;
    vr.movers = movers;
    vr.cycle_length = (int)walk.size();
    vr.n_cycles = 1;
    std::vector<char> moved(R.n, 0);
    for (int m : movers) moved[m] = 1;
    int missing = 0;
    for (int i = 0; i < R.n; ++i) if (!moved[i]) ++missing;
    vr.unfair = missing;
    if (missing) {
        vr.msg = "unfair";
        for (size_t t = 0; t < walk.size(); ++t) {
            int u = walk[t];
            int v = walk[(t + 1) % walk.size()];
            int mv = movers[t];
            int cc[16]; R.decode(v, cc);
            vr.bad_cycle.push_back({u, mv, cc[mv]});
        }
        return vr;
    }

    // Convergence / connectedness: unique cycle + no sinks in a finite
    // graph implies every walk hits the cycle, the cycle is closed, and
    // the good set is strongly connected.
    vr.ok = true;
    vr.msg = "valid";
    (void)want_cycle;
    return vr;
}

// Score used by local search.  0 means valid.
inline int score_rules(const Ring& R, VerifyResult* out = nullptr) {
    VerifyResult vr = verify_rules(R);
    if (out) *out = vr;
    if (vr.ok) return 0;
    int s = 0;
    s += 100000 * vr.sinks;
    if (vr.sinks) return s;
    s += 1000 * std::max(0, vr.bad_core - vr.cycle_length);
    s += 5000 * std::max(0, vr.n_cycles - 1);
    s += 2000 * vr.extra_priv_on_cycle;
    s += 3000 * vr.unfair;
    if (vr.bad_core == 0) s += 20000;
    return s;
}

// -------------------- JSON witness I/O (minimal, format-specific) ----------

inline std::string slurp(const std::string& path) {
    FILE* f = fopen(path.c_str(), "rb");
    if (!f) { perror(path.c_str()); exit(1); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    std::string s(n, '\0');
    if (fread(s.data(), 1, n, f) != (size_t)n) { fprintf(stderr, "read fail\n"); exit(1); }
    fclose(f);
    return s;
}

inline void skip_ws(const std::string& s, size_t& i) {
    while (i < s.size() && (s[i]==' '||s[i]=='\n'||s[i]=='\r'||s[i]=='\t')) ++i;
}

inline bool load_witness_json(const std::string& path, Ring& R) {
    std::string s = slurp(path);
    size_t i = s.find("\"ms\"");
    if (i == std::string::npos) return false;
    i = s.find('[', i);
    ++i;
    std::vector<int> ms;
    while (true) {
        skip_ws(s, i);
        if (s[i] == ']') { ++i; break; }
        int v = 0; bool neg=false;
        if (s[i]=='-') { neg=true; ++i; }
        while (i < s.size() && s[i]>='0' && s[i]<='9') { v = v*10 + (s[i]-'0'); ++i; }
        ms.push_back(neg ? -v : v);
        skip_ws(s, i);
        if (s[i]==',') ++i;
    }
    R.init_ms(ms);
    i = s.find("\"rules\"", i);
    if (i == std::string::npos) return false;
    i = s.find('[', i);
    ++i; // start of array of site tables
    for (int site = 0; site < R.n; ++site) {
        i = s.find('{', i);
        ++i;
        while (true) {
            skip_ws(s, i);
            if (s[i]=='}') { ++i; break; }
            if (s[i]==',') { ++i; continue; }
            if (s[i] != '"') return false;
            ++i;
            int a=0,x=0,b=0;
            auto read_int = [&](int& v) {
                v = 0;
                while (i < s.size() && s[i]>='0' && s[i]<='9') { v = v*10+(s[i]-'0'); ++i; }
            };
            read_int(a);
            if (s[i]==',') ++i;
            read_int(x);
            if (s[i]==',') ++i;
            read_int(b);
            if (s[i]=='"') ++i;
            skip_ws(s, i);
            if (s[i]==':') ++i;
            skip_ws(s, i);
            int y=0; read_int(y);
            R.set_rule(site, a, x, b, y);
        }
    }
    return true;
}

inline void write_witness_json(const std::string& path, const Ring& R,
                               const VerifyResult& vr, const std::string& provenance) {
    FILE* f = fopen(path.c_str(), "w");
    if (!f) { perror(path.c_str()); exit(1); }
    fprintf(f, "{\n\"ms\": [");
    for (int i = 0; i < R.n; ++i) fprintf(f, "%s%d", i?", ":"", R.ms[i]);
    fprintf(f, "],\n\"product\": %d,\n\"rules\": [\n", R.P);
    for (int i = 0; i < R.n; ++i) {
        fprintf(f, "{\n");
        int ml = R.ms[(i-1+R.n)%R.n], mr = R.ms[(i+1)%R.n];
        bool first = true;
        for (int a = 0; a < ml; ++a)
            for (int x = 0; x < R.ms[i]; ++x)
                for (int b = 0; b < mr; ++b) {
                    if (!first) fprintf(f, ",\n");
                    first = false;
                    fprintf(f, "\"%d,%d,%d\": %d", a, x, b, R.get_rule(i,a,x,b));
                }
        fprintf(f, "\n}%s\n", i+1<R.n ? "," : "");
    }
    fprintf(f, "],\n\"cycle_length\": %d,\n\"verified\": %s,\n\"verify_msg\": \"%s\",\n",
            vr.cycle_length, vr.ok ? "true" : "false", vr.msg.c_str());
    fprintf(f, "\"provenance\": \"%s\"\n}\n", provenance.c_str());
    fclose(f);
}
