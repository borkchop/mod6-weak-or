// CEGAR SAT search for S_v-invariant weak-OR pairs on K_v edges.
// q coefficients in F2, F coefficients in F3, degree <= d.
// Compile: g++ -O3 -std=c++17 -o /tmp/sat_cegar sat_cegar.cpp
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

static int cnf_nvars_global = 0;

static int V, D, N, NT;
static int EU[64], EV[64], EID[16][16];

static void build_edges(int v) {
    V = v;
    N = v * (v - 1) / 2;
    int e = 0;
    memset(EID, -1, sizeof(EID));
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j) {
            EU[e] = i; EV[e] = j;
            EID[i][j] = EID[j][i] = e;
            ++e;
        }
}

static uint64_t canon_key(const int* es, int k) {
    int nv = 0, used[16];
    memset(used, -1, sizeof(used));
    for (int i = 0; i < k; ++i) {
        int a = EU[es[i]], b = EV[es[i]];
        if (used[a] < 0) used[a] = nv++;
        if (used[b] < 0) used[b] = nv++;
    }
    int perm[8];
    for (int i = 0; i < nv; ++i) perm[i] = i;
    uint64_t best = ~0ULL;
    do {
        int mapped[8];
        for (int i = 0; i < k; ++i) {
            int a = perm[used[EU[es[i]]]], b = perm[used[EV[es[i]]]];
            if (a > b) swap(a, b);
            mapped[i] = a * 16 + b;
        }
        sort(mapped, mapped + k);
        uint64_t key = (uint64_t)nv << 56 | (uint64_t)k << 48;
        for (int i = 0; i < k; ++i) key |= (uint64_t)mapped[i] << (8 * i);
        if (key < best) best = key;
    } while (next_permutation(perm, perm + nv));
    return best;
}

static unordered_map<uint64_t, int> KEY2ID;
static vector<uint64_t> KEYS;
static unordered_map<uint64_t, int> SMALL_TYPE; // edge-mask of size <=D -> type

static uint64_t comb_mask(const int* es, int k) {
    uint64_t m = 0;
    for (int i = 0; i < k; ++i) m |= 1ULL << es[i];
    return m;
}

static void enumerate_types(int d) {
    KEY2ID.clear(); KEYS.clear(); SMALL_TYPE.clear();
    vector<int> comb;
    function<void(int, int)> rec = [&](int start, int left) {
        if (left == 0) {
            int k = (int)comb.size();
            uint64_t key = canon_key(comb.data(), k);
            if (!KEY2ID.count(key)) {
                KEY2ID[key] = (int)KEYS.size();
                KEYS.push_back(key);
            }
            SMALL_TYPE[comb_mask(comb.data(), k)] = KEY2ID[key];
            return;
        }
        for (int i = start; i <= N - left; ++i) {
            comb.push_back(i);
            rec(i + 1, left - 1);
            comb.pop_back();
        }
    };
    for (int k = 1; k <= d; ++k) rec(0, k);
    NT = (int)KEYS.size();
}

static void count_types(uint64_t mask, int* cnt) {
    memset(cnt, 0, NT * sizeof(int));
    int edges[64], m = 0;
    for (int e = 0; e < N; ++e) if (mask & (1ULL << e)) edges[m++] = e;
    int sel[8];
    function<void(int, int, int)> rec = [&](int start, int left, int k) {
        if (left == 0) {
            cnt[SMALL_TYPE[comb_mask(sel, k)]]++;
            return;
        }
        for (int i = start; i <= m - left; ++i) {
            sel[k - left] = edges[i];
            rec(i + 1, left - 1, k);
        }
    };
    for (int k = 1; k <= D; ++k) if (m >= k) rec(0, k, k);
}

static int parse_graph6_n(const string& s, int& idx) {
    return (int)(unsigned char)s[idx++] - 63;
}
static uint64_t graph6_to_mask(const string& s) {
    int idx = 0;
    int n = parse_graph6_n(s, idx);
    if (n != V) { cerr << "n mismatch\n"; exit(1); }
    uint64_t mask = 0;
    int got = 0;
    while (got < N) {
        unsigned char c = (unsigned char)s[idx++] - 63;
        for (int k = 5; k >= 0 && got < N; --k) {
            int b = (c >> k) & 1;
            int t = got, j = 1;
            while (j * (j - 1) / 2 <= t) ++j;
            --j;
            int i = t - j * (j - 1) / 2;
            if (b) mask |= 1ULL << EID[i][j];
            ++got;
        }
    }
    return mask;
}

struct GraphRec { uint64_t mask; vector<int> cnt; };
static vector<GraphRec> GRAPHS;

static int eval_q(const vector<int>& q, const vector<int>& cnt) {
    int s = 0;
    for (int i = 0; i < NT; ++i) s ^= q[i] & (cnt[i] & 1);
    return s;
}
static int eval_F(const vector<int>& F, const vector<int>& cnt) {
    int s = 0;
    for (int i = 0; i < NT; ++i) s += F[i] * (cnt[i] % 3);
    return s % 3;
}

// CNF builder. Variable layout:
// q_i : 1..NT
// F_i one-hot: base = NT+1, F_i value t uses var base + 3*i + t
// Aux vars start after that.
struct CNF {
    int nvars = 0;
    vector<vector<int>> cls;
    int new_var() { return ++nvars; }
    void add(vector<int> c) { cls.push_back(move(c)); }
    void add1(int a) { add({a}); }
    void add2(int a, int b) { add({a, b}); }
    void add3(int a, int b, int c) { add({a, b, c}); }
};

static int QV(int i) { return 1 + i; }
static int FV(int i, int t) { return 1 + NT + 3 * i + t; }

static int emit_xor_chain(CNF& cnf, const vector<int>& lits) {
    // Returns a var equal to XOR of lits. Empty -> constant 0 encoded as a fresh false var.
    if (lits.empty()) {
        int z = cnf.new_var();
        cnf.add1(-z);
        return z;
    }
    int acc = lits[0];
    for (size_t k = 1; k < lits.size(); ++k) {
        int x = acc, y = lits[k];
        int z = cnf.new_var();
        // z <-> x xor y
        cnf.add3(-x, -y, -z);
        cnf.add3(x, y, -z);
        cnf.add3(x, -y, z);
        cnf.add3(-x, y, z);
        acc = z;
    }
    return acc;
}

// Encode s = (a + b) mod 3, a,b one-hot triples. Returns one-hot vars of s.
static array<int, 3> add_mod3(CNF& cnf, array<int, 3> a, array<int, 3> b) {
    array<int, 3> s{cnf.new_var(), cnf.new_var(), cnf.new_var()};
    // exactly one of s
    cnf.add3(s[0], s[1], s[2]);
    cnf.add2(-s[0], -s[1]);
    cnf.add2(-s[0], -s[2]);
    cnf.add2(-s[1], -s[2]);
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            int r = (i + j) % 3;
            // a_i & b_j -> s_r
            cnf.add3(-a[i], -b[j], s[r]);
        }
    return s;
}

static array<int, 3> const_mod3(CNF& cnf, int v) {
    array<int, 3> a{cnf.new_var(), cnf.new_var(), cnf.new_var()};
    for (int t = 0; t < 3; ++t) cnf.add1(t == v ? a[t] : -a[t]);
    return a;
}

static array<int, 3> scale_F(CNF& cnf, int i, int cmod) {
    // F_i * cmod mod 3, one-hot
    array<int, 3> F{FV(i, 0), FV(i, 1), FV(i, 2)};
    if (cmod == 0) return const_mod3(cnf, 0);
    if (cmod == 1) return F;
    // *2: 0->0, 1->2, 2->1
    array<int, 3> s{cnf.new_var(), cnf.new_var(), cnf.new_var()};
    cnf.add2(-F[0], s[0]); cnf.add2(F[0], -s[0]);
    cnf.add2(-F[1], s[2]); cnf.add2(F[1], -s[2]);
    cnf.add2(-F[2], s[1]); cnf.add2(F[2], -s[1]);
    return s;
}

static void add_graph_constraint(CNF& cnf, const GraphRec& g) {
    vector<int> qbits;
    for (int i = 0; i < NT; ++i) if (g.cnt[i] & 1) qbits.push_back(QV(i));
    int qv = emit_xor_chain(cnf, qbits);

    array<int, 3> acc = const_mod3(cnf, 0);
    for (int i = 0; i < NT; ++i) {
        int c = g.cnt[i] % 3;
        if (!c) continue;
        auto term = scale_F(cnf, i, c);
        acc = add_mod3(cnf, acc, term);
    }
    // qv OR not acc[0]  (F != 0)
    cnf.add2(qv, -acc[0]);
}

static void write_cnf(const CNF& cnf, const string& path) {
    ofstream out(path);
    out << "p cnf " << cnf.nvars << " " << cnf.cls.size() << "\n";
    for (auto& c : cnf.cls) {
        for (int x : c) out << x << " ";
        out << "0\n";
    }
}

static bool parse_sat_model(const string& path, vector<int>& q, vector<int>& F) {
    ifstream in(path);
    string tok;
    if (!(in >> tok)) return false;
    if (tok == "UNSAT" || tok == "s") {
        // minisat: "UNSAT" or "SAT"; cryptominisat: "s UNSATISFIABLE"
        string rest;
        getline(in, rest);
        string all = tok + rest;
        if (all.find("UNSAT") != string::npos) return false;
    }
    q.assign(NT, 0);
    F.assign(NT, 0);
    // re-read whole file
    in.clear();
    in.seekg(0);
    vector<int> lit;
    string line;
    bool sat = false;
    while (getline(in, line)) {
        if (line.empty()) continue;
        if (line[0] == 's') {
            if (line.find("UNSAT") != string::npos) return false;
            if (line.find("SAT") != string::npos) sat = true;
        } else if (line[0] == 'v' || isdigit(line[0]) || line[0] == '-') {
            if (line[0] == 'v') line = line.substr(1);
            stringstream ss(line);
            int x;
            while (ss >> x) if (x) lit.push_back(x);
        } else if (line == "SAT") sat = true;
        else if (line == "UNSAT") return false;
    }
    if (!sat && lit.empty()) return false;
    vector<int> val(cnf_nvars_global + 1, 0);
    for (int x : lit) {
        int v = abs(x);
        if (v < (int)val.size()) val[v] = x > 0;
    }
    for (int i = 0; i < NT; ++i) q[i] = val[QV(i)];
    for (int i = 0; i < NT; ++i) {
        if (val[FV(i, 1)]) F[i] = 1;
        else if (val[FV(i, 2)]) F[i] = 2;
        else F[i] = 0;
    }
    return true;
}

static int run_solver(const string& cnf, const string& out) {
    string cmd = "cryptominisat5 --verb 0 " + cnf + " > " + out + " 2>/dev/null";
    int rc = system(cmd.c_str());
    (void)rc;
    ifstream in(out);
    string line;
    while (getline(in, line)) {
        if (line.find("UNSAT") != string::npos) return 0;
        if (line.find("SAT") != string::npos && line.find("UNSAT") == string::npos) return 1;
    }
    return -1;
}

int main(int argc, char** argv) {
    if (argc < 3) {
        cerr << "usage: sat_cegar v d [max_rounds]\n";
        return 1;
    }
    int v = atoi(argv[1]);
    D = atoi(argv[2]);
    int max_rounds = argc >= 4 ? atoi(argv[3]) : 200;
    build_edges(v);
    enumerate_types(D);
    fprintf(stderr, "v=%d d=%d N=%d types=%d\n", v, D, N, NT);

    string line;
    while (getline(cin, line)) {
        if (line.empty() || line[0] == '>') continue;
        GraphRec g;
        g.mask = graph6_to_mask(line);
        g.cnt.assign(NT, 0);
        count_types(g.mask, g.cnt.data());
        GRAPHS.push_back(move(g));
    }
    sort(GRAPHS.begin(), GRAPHS.end(), [](const GraphRec& a, const GraphRec& b) {
        return __builtin_popcountll(a.mask) < __builtin_popcountll(b.mask);
    });
    fprintf(stderr, "graphs=%zu\n", GRAPHS.size());

    vector<char> active(GRAPHS.size(), 0);
    // Seed with all graphs of at most d+2 edges, plus empty skip.
    int seed_w = min(N, D + 3);
    int nseed = 0;
    for (size_t i = 0; i < GRAPHS.size(); ++i) {
        if (GRAPHS[i].mask == 0) continue;
        if (__builtin_popcountll(GRAPHS[i].mask) <= seed_w) {
            active[i] = 1;
            ++nseed;
        }
    }
    fprintf(stderr, "seed constraints=%d (weight<=%d)\n", nseed, seed_w);

    vector<int> q, F;
    for (int round = 1; round <= max_rounds; ++round) {
        CNF cnf;
        cnf.nvars = NT + 3 * NT;
        // one-hot F
        for (int i = 0; i < NT; ++i) {
            cnf.add3(FV(i, 0), FV(i, 1), FV(i, 2));
            cnf.add2(-FV(i, 0), -FV(i, 1));
            cnf.add2(-FV(i, 0), -FV(i, 2));
            cnf.add2(-FV(i, 1), -FV(i, 2));
        }
        int nact = 0;
        for (size_t i = 0; i < GRAPHS.size(); ++i) if (active[i]) {
            add_graph_constraint(cnf, GRAPHS[i]);
            ++nact;
        }
        cnf_nvars_global = cnf.nvars;
        string cnf_path = "/tmp/wave28g.cnf";
        string out_path = "/tmp/wave28g.satout";
        write_cnf(cnf, cnf_path);
        fprintf(stderr, "round %d active=%d vars=%d clauses=%zu\n",
                round, nact, cnf.nvars, cnf.cls.size());
        int st = run_solver(cnf_path, out_path);
        if (st == 0) {
            printf("UNSAT v=%d d=%d N=%d types=%d rounds=%d active=%d\n",
                   v, D, N, NT, round, nact);
            return 3;
        }
        if (st != 1) {
            cerr << "solver failed\n";
            return 1;
        }
        if (!parse_sat_model(out_path, q, F)) {
            cerr << "failed to parse model\n";
            return 1;
        }
        int viol = -1, nbad = 0;
        for (size_t i = 0; i < GRAPHS.size(); ++i) {
            if (GRAPHS[i].mask == 0) continue;
            if (eval_q(q, GRAPHS[i].cnt) == 0 && eval_F(F, GRAPHS[i].cnt) == 0) {
                ++nbad;
                if (viol < 0) viol = (int)i;
                active[i] = 1;
            }
        }
        fprintf(stderr, "  model bad_unlabeled=%d\n", nbad);
        if (nbad == 0) {
            unsigned qbits = 0;
            int fcode = 0, mul = 1;
            for (int i = 0; i < NT; ++i) {
                if (q[i]) qbits |= 1u << i;
                fcode += F[i] * mul;
                mul *= 3;
            }
            printf("WITNESS v=%d d=%d N=%d qbits=%u fcode=%d rounds=%d\n",
                   v, D, N, qbits, fcode, round);
            printf("Q");
            for (int x : q) printf(" %d", x);
            printf("\nF");
            for (int x : F) printf(" %d", x);
            printf("\n");
            return 0;
        }
        (void)viol;
    }
    printf("TIMEOUT_ROUNDS v=%d d=%d N=%d\n", v, D, N);
    return 4;
}
