// Complete SAT encoding of "ms admits a valid system".
// Sound and complete when B >= ceil(log2(P)).  Matches the mathematical
// content of probes/satlab/sat_valid_system.py (unique fair cycle, ranks).
//
// Usage: cnf MS B ROOT OUT.cnf [FIXED.txt]
//   MS like 2,2,2,3,2,3,3
//   FIXED.txt optional lines: site left self right output
// Prints: vars clauses

#include "ring.hpp"
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>

struct Cnf {
    int nv = 0;
    std::vector<std::vector<int>> cls;
    int new_var() { return ++nv; }
    void add(std::initializer_list<int> l) { cls.emplace_back(l); }
    void addv(const std::vector<int>& l) { cls.push_back(l); }
};

static std::vector<int> parse_ms(const std::string& s) {
    std::vector<int> ms; int v=0; bool in=false;
    for (char ch: s) {
        if (ch>='0'&&ch<='9') { v=v*10+(ch-'0'); in=true; }
        else if (in) { ms.push_back(v); v=0; in=false; }
    }
    if (in) ms.push_back(v);
    return ms;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: cnf MS B ROOT OUT.cnf [FIXED.txt]\n");
        return 2;
    }
    auto ms = parse_ms(argv[1]);
    int B = atoi(argv[2]);
    int root = atoi(argv[3]);
    const char* outp = argv[4];
    Ring R; R.init_ms(ms);
    int n = R.n, P = R.P;
    if (B <= 0) B = std::max(1, 32 - __builtin_clz(P - 1));

    Cnf F;
    // Rvar[i][rule_index][y] 
    std::vector<std::vector<std::vector<int>>> Rvar(n);
    for (int i = 0; i < n; ++i) {
        int ml = ms[(i-1+n)%n], mr = ms[(i+1)%n];
        int nent = ml * ms[i] * mr;
        Rvar[i].assign(nent, std::vector<int>(ms[i], 0));
        for (int e = 0; e < nent; ++e) {
            std::vector<int> vs;
            for (int y = 0; y < ms[i]; ++y) {
                Rvar[i][e][y] = F.new_var();
                vs.push_back(Rvar[i][e][y]);
            }
            F.addv(vs);
            for (int p = 0; p < (int)vs.size(); ++p)
                for (int q = p+1; q < (int)vs.size(); ++q)
                    F.add({-vs[p], -vs[q]});
        }
    }
    auto RV = [&](int i, int a, int x, int b, int y) {
        return Rvar[i][R.rule_index(i,a,x,b)][y];
    };

    std::vector<int> g(P), rk(P * B);
    for (int c = 0; c < P; ++c) g[c] = F.new_var();
    for (int c = 0; c < P; ++c)
        for (int k = 0; k < B; ++k) rk[c*B+k] = F.new_var();

    int bidx = 0; // 0^n
    F.add({g[bidx]});

    if (argc >= 6) {
        FILE* ff = fopen(argv[5], "r");
        if (!ff) { perror(argv[5]); return 2; }
        int i,a,x,b,y;
        while (fscanf(ff, "%d %d %d %d %d", &i, &a, &x, &b, &y) == 5) {
            if (i < 0 || i >= n) continue;
            if (y < 0 || y >= ms[i]) continue;
            F.add({RV(i, a, x, b, y)});
        }
        fclose(ff);
    }

    // Base: at 0^n, root is privileged and moves to 1; others stay.
    int c0[16] = {0};
    for (int i = 0; i < n; ++i) {
        int a = 0, x = 0, b = 0;
        if (i == root) F.add({RV(i, a, x, b, 1)});
        else F.add({RV(i, a, x, b, x)});
    }
    (void)c0;

    std::vector<std::vector<int>> preds(P), fair(n);
    int c[16];
    for (int ci = 0; ci < P; ++ci) {
        R.decode(ci, c);
        std::vector<int> stay(n);
        for (int i = 0; i < n; ++i) {
            int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
            stay[i] = RV(i, a, x, b, x);
        }
        // liveness
        std::vector<int> live;
        for (int i = 0; i < n; ++i) live.push_back(-stay[i]);
        F.addv(live);
        // ME on good
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j)
                F.add({-g[ci], stay[i], stay[j]});
        for (int i = 0; i < n; ++i) {
            int a = c[(i-1+n)%n], x = c[i], b = c[(i+1)%n];
            for (int y = 0; y < ms[i]; ++y) {
                if (y == x) continue;
                int e = RV(i, a, x, b, y);
                int di = ci + (y - x) * R.mult[i];
                // closure
                F.add({-g[ci], -e, g[di]});
                int pe = F.new_var();
                F.add({-pe, g[ci]});
                F.add({-pe, e});
                preds[di].push_back(pe);
                fair[i].push_back(pe);
                if (di == bidx) continue;
                // rank decrease: rk[ci] > rk[di] if this move is taken
                int prev = e;
                for (int k = 0; k < B; ++k) {
                    int ak = rk[ci*B+k], bk = rk[di*B+k];
                    F.add({-prev, ak, -bk});
                    if (k == B-1) {
                        F.add({-prev, ak, bk});
                        F.add({-prev, -ak, -bk});
                    } else {
                        int eq = F.new_var();
                        F.add({-prev, ak, bk, eq});
                        F.add({-prev, -ak, -bk, eq});
                        prev = eq;
                    }
                }
            }
        }
    }
    for (int ci = 0; ci < P; ++ci) {
        std::vector<int> cl; cl.push_back(-g[ci]);
        for (int p : preds[ci]) cl.push_back(p);
        F.addv(cl);
    }
    for (int i = 0; i < n; ++i) F.addv(fair[i]);

    std::ofstream out(outp);
    out << "p cnf " << F.nv << " " << F.cls.size() << "\n";
    for (auto& cl : F.cls) {
        for (int lit : cl) out << lit << " ";
        out << "0\n";
    }
    // Emit a sidecar map of rule variables for decoding: first rule vars
    // occupy 1 .. n_rule_vars in site/entry/y order.
    printf("%d %d %d\n", F.nv, (int)F.cls.size(), B);
    return 0;
}
