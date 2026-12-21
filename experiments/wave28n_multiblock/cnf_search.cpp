// DIMACS encoding of k-block mod-6 weak-OR existence, solved by MiniSat.
// Build: g++ -O3 -std=c++17 -o cnf_search cnf_search.cpp

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>

static int C2[64][64];
static int C3[64][64];

static void init_choose() {
    for (int n = 0; n < 64; n++) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k <= n; k++) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
    }
}

struct Mono { std::vector<int> e; };

static void rec_monos(int k, int d, const std::vector<int>& sizes, int idx,
                      std::vector<int>& cur, int used, std::vector<Mono>& out) {
    if (idx == k) {
        if (used >= 1 && used <= d) out.push_back({cur});
        return;
    }
    int maxe = std::min(sizes[idx], d - used);
    for (int e = 0; e <= maxe; e++) {
        cur[idx] = e;
        rec_monos(k, d, sizes, idx + 1, cur, used + e, out);
    }
}

static void rec_types(int k, const std::vector<int>& sizes, int idx,
                      std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (idx == k) {
        int w = 0;
        for (int x : cur) w += x;
        if (w > 0) out.push_back(cur);
        return;
    }
    for (int v = 0; v <= sizes[idx]; v++) {
        cur[idx] = v;
        rec_types(k, sizes, idx + 1, cur, out);
    }
}

struct CNF {
    int nvars = 0;
    std::vector<std::vector<int>> cls;
    int new_var() { return ++nvars; }
    void add(std::initializer_list<int> lits) { cls.emplace_back(lits); }
    void addv(const std::vector<int>& lits) { cls.push_back(lits); }
};

static void add_xor2(CNF& cnf, int a, int b, int c) {
    // c <=> a xor b
    cnf.add({a, b, -c});
    cnf.add({a, -b, c});
    cnf.add({-a, b, c});
    cnf.add({-a, -b, -c});
}

static int xor_chain(CNF& cnf, const std::vector<int>& bits) {
    if (bits.empty()) {
        int z = cnf.new_var();
        cnf.add({-z});
        return z;
    }
    if (bits.size() == 1) return bits[0];
    int acc = bits[0];
    for (size_t i = 1; i < bits.size(); i++) {
        int nxt = cnf.new_var();
        add_xor2(cnf, acc, bits[i], nxt);
        acc = nxt;
    }
    return acc;
}

// One-hot F coeff vars: f0,f1,f2 for values 0,1,2.
static void add_term_mod3(CNF& cnf, int s0, int s1, int s2, int f0, int f1, int f2,
                          int contrib, int& n0, int& n1, int& n2) {
    n0 = cnf.new_var();
    n1 = cnf.new_var();
    n2 = cnf.new_var();
    // exactly one of n0,n1,n2
    cnf.add({n0, n1, n2});
    cnf.add({-n0, -n1});
    cnf.add({-n0, -n2});
    cnf.add({-n1, -n2});

    auto trans = [&](int sold, int add, int snew) {
        // if sold and added `add`, then snew
        // encoded later via exhaustive cases
        (void)sold; (void)add; (void)snew;
    };
    (void)trans;

    // For each old state and each f-value, force the unique next state.
    int add_for_f[3] = {0, contrib % 3, (2 * contrib) % 3};
    int sold[3] = {s0, s1, s2};
    int fvar[3] = {f0, f1, f2};
    int ns[3] = {n0, n1, n2};
    for (int os = 0; os < 3; os++) {
        for (int fv = 0; fv < 3; fv++) {
            int ns_val = (os + add_for_f[fv]) % 3;
            // sold[os] & fvar[fv] => ns[ns_val]
            cnf.add({-sold[os], -fvar[fv], ns[ns_val]});
        }
    }
}

int main(int argc, char** argv) {
    init_choose();
    if (argc < 4) {
        std::fprintf(stderr, "usage: %s d out.cnf sizes...\n", argv[0]);
        return 1;
    }
    int d = std::atoi(argv[1]);
    const char* outp = argv[2];
    std::vector<int> sizes;
    for (int i = 3; i < argc; i++) sizes.push_back(std::atoi(argv[i]));
    int k = (int)sizes.size();
    std::vector<Mono> monos;
    std::vector<int> cur(k, 0);
    rec_monos(k, d, sizes, 0, cur, 0, monos);
    std::vector<std::vector<int>> types;
    rec_types(k, sizes, 0, cur, types);
    int M = (int)monos.size();
    int T = (int)types.size();

    std::vector<std::vector<uint8_t>> qbit(T, std::vector<uint8_t>(M));
    std::vector<std::vector<uint8_t>> fval(T, std::vector<uint8_t>(M));
    for (int t = 0; t < T; t++) {
        for (int m = 0; m < M; m++) {
            int b2 = 1, b3 = 1;
            for (int i = 0; i < k; i++) {
                b2 &= C2[types[t][i]][monos[m].e[i]];
                b3 = (b3 * C3[types[t][i]][monos[m].e[i]]) % 3;
            }
            qbit[t][m] = (uint8_t)b2;
            fval[t][m] = (uint8_t)b3;
        }
    }

    CNF cnf;
    std::vector<int> qv(M), f0(M), f1(M), f2(M);
    for (int m = 0; m < M; m++) {
        qv[m] = cnf.new_var();
        f0[m] = cnf.new_var();
        f1[m] = cnf.new_var();
        f2[m] = cnf.new_var();
        cnf.add({f0[m], f1[m], f2[m]});
        cnf.add({-f0[m], -f1[m]});
        cnf.add({-f0[m], -f2[m]});
        cnf.add({-f1[m], -f2[m]});
    }

    for (int t = 0; t < T; t++) {
        std::vector<int> qbits;
        for (int m = 0; m < M; m++)
            if (qbit[t][m]) qbits.push_back(qv[m]);
        int qtrue = xor_chain(cnf, qbits);

        int s0 = cnf.new_var(), s1 = cnf.new_var(), s2 = cnf.new_var();
        cnf.add({s0});
        cnf.add({-s1});
        cnf.add({-s2});
        for (int m = 0; m < M; m++) {
            if (!fval[t][m]) continue;
            int n0, n1, n2;
            add_term_mod3(cnf, s0, s1, s2, f0[m], f1[m], f2[m], fval[t][m], n0, n1, n2);
            s0 = n0; s1 = n1; s2 = n2;
        }
        // qtrue OR not (F==0)  i.e. qtrue OR s1 OR s2
        cnf.add({qtrue, s1, s2});
    }

    FILE* f = std::fopen(outp, "w");
    std::fprintf(f, "p cnf %d %d\n", cnf.nvars, (int)cnf.cls.size());
    for (auto& cl : cnf.cls) {
        for (int lit : cl) std::fprintf(f, "%d ", lit);
        std::fprintf(f, "0\n");
    }
    std::fclose(f);

    // sidecar map for decoding
    std::string map = std::string(outp) + ".map";
    FILE* mf = std::fopen(map.c_str(), "w");
    std::fprintf(mf, "M %d\n", M);
    std::fprintf(mf, "Q");
    for (int m = 0; m < M; m++) std::fprintf(mf, " %d", qv[m]);
    std::fprintf(mf, "\nF0");
    for (int m = 0; m < M; m++) std::fprintf(mf, " %d", f0[m]);
    std::fprintf(mf, "\nF1");
    for (int m = 0; m < M; m++) std::fprintf(mf, " %d", f1[m]);
    std::fprintf(mf, "\nF2");
    for (int m = 0; m < M; m++) std::fprintf(mf, " %d", f2[m]);
    std::fprintf(mf, "\nMONOS");
    for (int m = 0; m < M; m++) {
        std::fprintf(mf, " ");
        for (int i = 0; i < k; i++)
            std::fprintf(mf, "%d%s", monos[m].e[i], i + 1 == k ? "" : ":");
    }
    std::fprintf(mf, "\n");
    std::fclose(mf);

    std::printf("CNF d=%d M=%d types=%d vars=%d clauses=%d file=%s\n",
                d, M, T, cnf.nvars, (int)cnf.cls.size(), outp);
    return 0;
}
