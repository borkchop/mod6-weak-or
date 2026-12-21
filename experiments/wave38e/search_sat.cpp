// Cadical-backed exact search for block-symmetric and small invariant families.
// Compile: g++ -O3 -std=c++17 -o /tmp/wave38e_sat experiments/wave38e/search_sat.cpp

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

static int C2[48][8], C3[48][8];
static void init_binom() {
    for (int n = 0; n < 48; ++n) {
        C2[n][0] = C3[n][0] = 1;
        for (int k = 1; k < 8; ++k) {
            if (k > n) C2[n][k] = C3[n][k] = 0;
            else {
                C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
                C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
            }
        }
    }
}

struct Mono {
    int take[4]{};
};
static vector<Mono> monomials_upto(int nblocks, int d) {
    vector<Mono> out;
    Mono cur{};
    auto rec = [&](auto &&self, int b, int left) -> void {
        if (b == nblocks) {
            int deg = 0;
            for (int i = 0; i < nblocks; ++i) deg += cur.take[i];
            if (deg >= 1 && deg <= d) out.push_back(cur);
            return;
        }
        for (int t = 0; t <= left; ++t) {
            cur.take[b] = t;
            self(self, b + 1, left - t);
        }
        cur.take[b] = 0;
    };
    rec(rec, 0, d);
    return out;
}
static int count_mod(const Mono &m, const int *w, int nblocks, int p) {
    int r = 1;
    for (int b = 0; b < nblocks; ++b) {
        if (!m.take[b]) continue;
        int c = (p == 2 ? C2[w[b]][m.take[b]] : C3[w[b]][m.take[b]]);
        r *= c;
        if (p == 2) r &= 1;
        else r %= 3;
        if (!r) return 0;
    }
    return r;
}

struct CNF {
    int nvars = 0;
    vector<vector<int>> cls;
    int new_var() { return ++nvars; }
    void add(initializer_list<int> l) { cls.emplace_back(l); }
    void addv(const vector<int> &c) { cls.push_back(c); }
    // z <=> XOR of lits. Returns z.
    int xor_all(const vector<int> &lits) {
        if (lits.empty()) {
            int z = new_var();
            add({-z});
            return z;
        }
        int acc = lits[0];
        for (size_t i = 1; i < lits.size(); ++i) {
            int z = new_var();
            int a = acc, b = lits[i];
            // z <=> a xor b
            add({-a, -b, -z});
            add({a, b, -z});
            add({a, -b, z});
            add({-a, b, z});
            acc = z;
        }
        return acc;
    }
};

static bool write_dimacs(const string &path, const CNF &cnf) {
    ofstream out(path);
    out << "p cnf " << cnf.nvars << " " << cnf.cls.size() << "\n";
    for (auto &c : cnf.cls) {
        for (int x : c) out << x << " ";
        out << "0\n";
    }
    return true;
}

static int run_cadical(const string &cnf, const string &out) {
    string cmd = "/tmp/cadical-bin -q " + cnf + " > " + out + " 2>/dev/null";
    int rc = system(cmd.c_str());
    return rc;
}

static string solve_status(const string &out, vector<int> &model) {
    ifstream in(out);
    string line, status = "UNKNOWN";
    model.clear();
    while (getline(in, line)) {
        if (line.rfind("s ", 0) == 0) {
            if (line.find("UNSATISFIABLE") != string::npos) status = "UNSAT";
            else if (line.find("SATISFIABLE") != string::npos) status = "SAT";
        } else if (!line.empty() && line[0] == 'v') {
            stringstream ss(line.substr(1));
            int x;
            while (ss >> x) if (x) model.push_back(x);
        }
    }
    return status;
}

// Encode one block shape. Returns SAT/UNSAT/UNKNOWN and fills coefficients.
static string solve_block_shape(const vector<int> &sz, int d, vector<uint8_t> &qc,
                                vector<uint8_t> &Fc, const string &tmpdir) {
    int nblocks = (int)sz.size();
    auto mons = monomials_upto(nblocks, d);
    int M = (int)mons.size();
    CNF cnf;
    vector<int> qv(M), f1(M), f2(M);
    for (int i = 0; i < M; ++i) qv[i] = cnf.new_var();
    for (int i = 0; i < M; ++i) {
        f1[i] = cnf.new_var();
        f2[i] = cnf.new_var();
        cnf.add({-f1[i], -f2[i]}); // value in {0,1,2}
    }

    vector<int> w(nblocks, 0);
    auto rec = [&](auto &&self, int b) -> void {
        if (b == nblocks) {
            bool origin = true;
            for (int i = 0; i < nblocks; ++i) origin = origin && w[i] == 0;
            if (origin) return;
            vector<int> odd;
            vector<int> cnt3(M);
            for (int c = 0; c < M; ++c) {
                if (count_mod(mons[c], w.data(), nblocks, 2)) odd.push_back(qv[c]);
                cnt3[c] = count_mod(mons[c], w.data(), nblocks, 3);
            }
            int qtrue;
            if (odd.empty()) {
                qtrue = cnf.new_var();
                cnf.add({-qtrue});
            } else {
                qtrue = cnf.xor_all(odd);
            }
            // Automaton for F mod 3. state_vars[s] means current sum == s.
            int st[3];
            for (int s = 0; s < 3; ++s) st[s] = cnf.new_var();
            cnf.add({st[0]});
            cnf.add({-st[1]});
            cnf.add({-st[2]});
            for (int c = 0; c < M; ++c) {
                if (!cnt3[c]) continue;
                int nt[3];
                for (int s = 0; s < 3; ++s) nt[s] = cnf.new_var();
                // Exactly one next state.
                cnf.add({nt[0], nt[1], nt[2]});
                cnf.add({-nt[0], -nt[1]});
                cnf.add({-nt[0], -nt[2]});
                cnf.add({-nt[1], -nt[2]});
                for (int s = 0; s < 3; ++s) {
                    // If st[s] and F=0, stay.
                    cnf.add({-st[s], f1[c], f2[c], nt[s]});
                    // F=1 adds cnt3
                    int s1 = (s + cnt3[c]) % 3;
                    cnf.add({-st[s], -f1[c], nt[s1]});
                    // F=2 adds 2*cnt3
                    int s2 = (s + 2 * cnt3[c]) % 3;
                    cnf.add({-st[s], -f2[c], nt[s2]});
                }
                for (int s = 0; s < 3; ++s) st[s] = nt[s];
            }
            int fnonzero = cnf.new_var();
            cnf.add({-fnonzero, -st[0]});
            cnf.add({fnonzero, st[0]});
            cnf.add({qtrue, fnonzero});
            return;
        }
        for (int t = 0; t <= sz[b]; ++t) {
            w[b] = t;
            self(self, b + 1);
        }
    };
    rec(rec, 0);

    string cnf_path = tmpdir + "/shape.cnf";
    string out_path = tmpdir + "/shape.out";
    write_dimacs(cnf_path, cnf);
    run_cadical(cnf_path, out_path);
    vector<int> model;
    string status = solve_status(out_path, model);
    qc.assign(M, 0);
    Fc.assign(M, 0);
    if (status == "SAT") {
        vector<char> val(cnf.nvars + 1, 0);
        for (int x : model)
            if (x > 0 && x <= cnf.nvars) val[x] = 1;
        for (int i = 0; i < M; ++i) {
            qc[i] = val[qv[i]];
            Fc[i] = val[f1[i]] ? 1 : (val[f2[i]] ? 2 : 0);
        }
        // Lattice check
        vector<int> ww(nblocks, 0);
        bool bad = false;
        auto chk = [&](auto &&self, int b) -> void {
            if (bad) return;
            if (b == nblocks) {
                bool origin = true;
                for (int i = 0; i < nblocks; ++i) origin = origin && ww[i] == 0;
                if (origin) return;
                int q = 0, F = 0;
                for (int c = 0; c < M; ++c) {
                    if (qc[c] && count_mod(mons[c], ww.data(), nblocks, 2)) q ^= 1;
                    F += Fc[c] * count_mod(mons[c], ww.data(), nblocks, 3);
                }
                if (q == 0 && (F % 3) == 0) bad = true;
                return;
            }
            for (int t = 0; t <= sz[b]; ++t) {
                ww[b] = t;
                self(self, b + 1);
            }
        };
        chk(chk, 0);
        if (bad) status = "UNKNOWN";
    }
    return status;
}

static vector<vector<int>> partitions_exact(int N, int k, int min_sz) {
    vector<vector<int>> out;
    vector<int> cur;
    auto rec = [&](auto &&self, int left, int minv) -> void {
        if ((int)cur.size() == k) {
            if (left == 0) out.push_back(cur);
            return;
        }
        int remain_slots = k - (int)cur.size();
        for (int v = minv; v * remain_slots <= left && v <= left; ++v) {
            cur.push_back(v);
            self(self, left - v, v);
            cur.pop_back();
        }
    };
    rec(rec, N, min_sz);
    return out;
}

int main(int argc, char **argv) {
    init_binom();
    string mode = argc >= 2 ? argv[1] : "one";
    string tmpdir = argc >= 3 ? argv[2] : "/tmp/wave38e_sat";
    string cmd = "mkdir -p " + tmpdir;
    system(cmd.c_str());

    auto run = [&](const string &tag, int d, int N, int k, int min_sz) {
        auto shapes = partitions_exact(N, k, min_sz);
        int sat = 0, unsat = 0, unk = 0;
        for (auto sz : shapes) {
            vector<uint8_t> qc, Fc;
            string st = solve_block_shape(sz, d, qc, Fc, tmpdir);
            string shape;
            for (int i = 0; i < (int)sz.size(); ++i) {
                if (i) shape += "+";
                shape += to_string(sz[i]);
            }
            cout << tag << " " << shape << " " << st << "\n";
            if (st == "SAT") ++sat;
            else if (st == "UNSAT") ++unsat;
            else ++unk;
            if (st == "SAT") {
                cout << "SAT_COEFFS q";
                for (auto x : qc) cout << int(x);
                cout << " F";
                for (auto x : Fc) cout << int(x);
                cout << "\n";
            }
        }
        cout << "SUMMARY " << tag << " SAT=" << sat << " UNSAT=" << unsat << " UNKNOWN=" << unk
             << "\n";
    };

    if (mode == "one") {
        vector<uint8_t> qc, Fc;
        string st = solve_block_shape({9, 9, 10}, 3, qc, Fc, tmpdir);
        cout << "one 9+9+10 " << st << "\n";
    } else if (mode == "d3n28_3") run("d3n28_3", 3, 28, 3, 1);
    else if (mode == "d3n28_4") run("d3n28_4", 3, 28, 4, 1);
    else if (mode == "d4n37_3") run("d4n37_3", 4, 37, 3, 1);
    else if (mode == "d4n37_2") run("d4n37_2", 4, 37, 2, 1);
    else if (mode == "calib") {
        vector<uint8_t> qc, Fc;
        string st = solve_block_shape({13, 14}, 3, qc, Fc, tmpdir);
        cout << "calib 13+14 N=27 " << st << "\n";
    }
    return 0;
}
