// Incremental CEGAR for a valid token-ring system.
// Cycle-mode encoding: rule one-hot, liveness, marked good cycle with
// ME, closure, predecessor, fairness, and 0^n / root normalisation.
// Convergence is enforced by blocking bad cycles found by exhaustive
// graph search.  UNSAT is a complete negative for the state vector
// (the 0^n / root normalisation is without loss of generality).
//
// Usage: cegar MS [--root R] [--timeout SEC] [--out W.json] [--mode cycle|rules]

#include "ring.hpp"
#include "ccadical.h"

#include <chrono>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <unordered_set>

static std::vector<int> parse_ms(const std::string& s) {
    std::vector<int> ms; int v=0; bool in=false;
    for (char ch: s) {
        if (ch>='0'&&ch<='9') { v=v*10+(ch-'0'); in=true; }
        else if (in) { ms.push_back(v); v=0; in=false; }
    }
    if (in) ms.push_back(v);
    return ms;
}

struct Enc {
    Ring R;
    int root = 0;
    bool cycle_mode = true;
    int nv = 0;
    std::vector<std::vector<std::vector<int>>> Rvar; // [i][entry][y]
    std::vector<int> g;
    CCaDiCaL* sat = nullptr;

    int new_var() { return ++nv; }
    void add(const std::vector<int>& cl) {
        for (int lit : cl) ccadical_add(sat, lit);
        ccadical_add(sat, 0);
    }
    void add1(int a) { add({a}); }
    void add2(int a, int b) { add({a,b}); }
    void add3(int a, int b, int c) { add({a,b,c}); }

    int RV(int i, int a, int x, int b, int y) const {
        return Rvar[i][R.rule_index(i,a,x,b)][y];
    }

    void build() {
        int n = R.n, P = R.P;
        Rvar.assign(n, {});
        for (int i = 0; i < n; ++i) {
            int ml = R.ms[(i-1+n)%n], mr = R.ms[(i+1)%n];
            int nent = ml * R.ms[i] * mr;
            Rvar[i].assign(nent, std::vector<int>(R.ms[i]));
            for (int e = 0; e < nent; ++e) {
                std::vector<int> vs;
                for (int y = 0; y < R.ms[i]; ++y) {
                    Rvar[i][e][y] = new_var();
                    vs.push_back(Rvar[i][e][y]);
                }
                add(vs);
                for (int p = 0; p < (int)vs.size(); ++p)
                    for (int q = p+1; q < (int)vs.size(); ++q)
                        add2(-vs[p], -vs[q]);
            }
        }
        int c[16];
        // liveness
        for (int ci = 0; ci < P; ++ci) {
            R.decode(ci, c);
            std::vector<int> live;
            for (int i = 0; i < n; ++i) {
                int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
                live.push_back(-RV(i,a,x,b,x));
            }
            add(live);
        }
        if (!cycle_mode) return;

        g.assign(P, 0);
        for (int ci = 0; ci < P; ++ci) g[ci] = new_var();
        add1(g[0]); // 0^n marked

        // root normalisation at 0^n
        for (int i = 0; i < n; ++i) {
            if (i == root) add1(RV(i, 0, 0, 0, 1));
            else add1(RV(i, 0, 0, 0, 0));
        }

        std::vector<std::vector<int>> preds(P), fair(n);
        for (int ci = 0; ci < P; ++ci) {
            R.decode(ci, c);
            std::vector<int> stay(n);
            for (int i = 0; i < n; ++i) {
                int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
                stay[i] = RV(i,a,x,b,x);
            }
            for (int i = 0; i < n; ++i)
                for (int j = i+1; j < n; ++j)
                    add3(-g[ci], stay[i], stay[j]);
            for (int i = 0; i < n; ++i) {
                int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
                for (int y = 0; y < R.ms[i]; ++y) {
                    if (y == x) continue;
                    int e = RV(i,a,x,b,y);
                    int di = ci + (y - x) * R.mult[i];
                    add3(-g[ci], -e, g[di]);
                    int pe = new_var();
                    add2(-pe, g[ci]);
                    add2(-pe, e);
                    preds[di].push_back(pe);
                    fair[i].push_back(pe);
                }
            }
        }
        for (int ci = 0; ci < P; ++ci) {
            std::vector<int> cl; cl.push_back(-g[ci]);
            for (int p : preds[ci]) cl.push_back(p);
            add(cl);
        }
        for (int i = 0; i < n; ++i) add(fair[i]);
    }

    void decode_model() {
        int n = R.n;
        for (int i = 0; i < n; ++i) {
            int ml = R.ms[(i-1+n)%n], mr = R.ms[(i+1)%n];
            for (int a = 0; a < ml; ++a)
                for (int x = 0; x < R.ms[i]; ++x)
                    for (int b = 0; b < mr; ++b) {
                        int chosen = -1;
                        for (int y = 0; y < R.ms[i]; ++y)
                            if (ccadical_val(sat, RV(i,a,x,b,y)) > 0) chosen = y;
                        if (chosen < 0) chosen = 0;
                        R.set_rule(i, a, x, b, chosen);
                    }
        }
    }

    void block_moves(const std::vector<std::pair<int,int>>& steps) {
        // steps: (config index, mover); mover < 0 => sink, all sites stay
        int n = R.n;
        int c[16];
        std::unordered_set<long long> seen;
        std::vector<int> cl;
        auto key = [&](int i, int a, int x, int b, int y) {
            return (((((long long)i*64 + a)*64 + x)*64 + b)*64 + y);
        };
        for (auto [ci, mover] : steps) {
            R.decode(ci, c);
            if (mover < 0) {
                for (int i = 0; i < n; ++i) {
                    int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
                    int y = R.get_rule(i,a,x,b);
                    long long k = key(i,a,x,b,y);
                    if (seen.insert(k).second) cl.push_back(-RV(i,a,x,b,y));
                }
            } else {
                int i = mover;
                int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
                int y = R.get_rule(i,a,x,b);
                long long k = key(i,a,x,b,y);
                if (seen.insert(k).second) cl.push_back(-RV(i,a,x,b,y));
            }
        }
        if (!cl.empty()) add(cl);
    }
};

// Extract up to `limit` cycles as (config, mover) step lists.
static std::vector<std::vector<std::pair<int,int>>> extract_cycles(const Ring& R, int limit) {
    std::vector<std::vector<std::pair<int,int>>> out;
    std::vector<std::vector<std::pair<int,int>>> succ;
    int sinks = 0;
    build_graph(R, succ, &sinks);
    if (sinks) {
        for (int ci = 0; ci < R.P; ++ci) if (succ[ci].empty()) {
            out.push_back({{ci, -1}});
            if ((int)out.size() >= limit) return out;
        }
        return out;
    }
    // map dest -> mover
    std::vector<std::vector<int>> mover_to(R.P);
    // We'll recover mover by scanning succ pairs.
    std::vector<int> color(R.P, 0); // 0 white 1 gray 2 black
    for (int root = 0; root < R.P && (int)out.size() < limit; ++root) {
        if (color[root]) continue;
        std::vector<std::pair<int,int>> stack; // (node, next succ idx)
        std::vector<int> onstack_mover; // unused
        stack.push_back({root, 0});
        color[root] = 1;
        std::vector<int> stk_nodes; stk_nodes.push_back(root);
        while (!stack.empty() && (int)out.size() < limit) {
            int u = stack.back().first;
            int idx = stack.back().second;
            if (idx >= (int)succ[u].size()) {
                color[u] = 2;
                stack.pop_back();
                stk_nodes.pop_back();
                continue;
            }
            stack.back().second++;
            int mv = succ[u][idx].first;
            int v = succ[u][idx].second;
            if (color[v] == 1) {
                // cycle from v along stk_nodes to u, then back to v
                std::vector<std::pair<int,int>> steps;
                int start = 0;
                while (start < (int)stk_nodes.size() && stk_nodes[start] != v) ++start;
                for (int k = start; k < (int)stk_nodes.size(); ++k) {
                    int a = stk_nodes[k];
                    int b = (k+1 < (int)stk_nodes.size()) ? stk_nodes[k+1] : v;
                    int mover = -1;
                    for (auto [m,d] : succ[a]) if (d == b) { mover = m; break; }
                    steps.push_back({a, mover});
                }
                out.push_back(std::move(steps));
            } else if (color[v] == 0) {
                color[v] = 1;
                stack.push_back({v, 0});
                stk_nodes.push_back(v);
            }
            (void)mv;
        }
    }
    return out;
}

struct TermState { std::chrono::steady_clock::time_point deadline; bool on; };
static int terminate_cb(void* s) {
    auto* t = (TermState*)s;
    if (!t->on) return 0;
    return std::chrono::steady_clock::now() >= t->deadline ? 1 : 0;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: cegar MS [--root R] [--timeout SEC] [--out W.json] [--mode cycle|rules]\n");
        return 2;
    }
    auto ms = parse_ms(argv[1]);
    int root = 0;
    double timeout = 60;
    std::string outp, mode = "cycle";
    for (int i = 2; i < argc; ++i) {
        std::string a = argv[i];
        if (a=="--root" && i+1<argc) root = atoi(argv[++i]);
        else if (a=="--timeout" && i+1<argc) timeout = atof(argv[++i]);
        else if (a=="--out" && i+1<argc) outp = argv[++i];
        else if (a=="--mode" && i+1<argc) mode = argv[++i];
    }
    Enc E;
    E.R.init_ms(ms);
    E.root = root;
    E.cycle_mode = (mode != "rules");
    E.sat = ccadical_init();
    TermState ts;
    ts.on = timeout > 0;
    ts.deadline = std::chrono::steady_clock::now() + std::chrono::milliseconds((int)(timeout*1000));
    ccadical_set_terminate(E.sat, &ts, terminate_cb);

    auto t0 = std::chrono::steady_clock::now();
    E.build();
    int iters = 0, blocks = 0;
    std::string status = "UNKNOWN";
    VerifyResult vr;
    while (true) {
        if (ts.on && std::chrono::steady_clock::now() >= ts.deadline) { status = "UNKNOWN"; break; }
        int res = ccadical_solve(E.sat);
        if (res == 20) { status = "UNSATISFIABLE"; break; }
        if (res != 10) { status = "UNKNOWN"; break; }
        ++iters;
        E.decode_model();
        vr = verify_rules(E.R);
        if (vr.ok) { status = "SATISFIABLE"; break; }
        auto cycles = extract_cycles(E.R, 16);
        if (cycles.empty()) {
            // freeze current table
            std::vector<std::pair<int,int>> steps;
            for (int ci = 0; ci < E.R.P; ++ci) steps.push_back({ci, -1});
            E.block_moves(steps);
            ++blocks;
        } else {
            for (auto& st : cycles) { E.block_moves(st); ++blocks; }
        }
        if (iters % 200 == 0) {
            double sec = std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
            printf("  iter %d blocks %d last=%s t=%.1fs\n", iters, blocks, vr.msg.c_str(), sec);
            fflush(stdout);
        }
    }
    double sec = std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count();
    printf("{\"ms\":[");
    for (int i = 0; i < (int)ms.size(); ++i) printf("%s%d", i?",":"", ms[i]);
    printf("],\"mode\":\"%s\",\"root\":%d,\"status\":\"%s\",\"iters\":%d,\"blocks\":%d,\"time_s\":%.3f",
           mode.c_str(), root, status.c_str(), iters, blocks, sec);
    if (status == "SATISFIABLE") {
        printf(",\"verified\":true,\"cycle_length\":%d", vr.cycle_length);
        if (!outp.empty()) write_witness_json(outp, E.R, vr, "cegar.cpp cycle-mode CEGAR");
    }
    printf("}\n");
    ccadical_release(E.sat);
    return status == "SATISFIABLE" || status == "UNSATISFIABLE" ? 0 : 1;
}
