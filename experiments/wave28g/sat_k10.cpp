// Fast-count CEGAR for S_v-invariant degree-4 pairs. Reads graph6 on stdin.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

static int cnf_nvars_global = 0;
static int V, D = 4, N, NT = 19;
static int EU[64], EV[64], EID[16][16];

static void build_edges(int v) {
    V = v; N = v * (v - 1) / 2;
    int e = 0; memset(EID, -1, sizeof(EID));
    for (int i = 0; i < v; ++i)
        for (int j = i + 1; j < v; ++j) {
            EU[e] = i; EV[e] = j; EID[i][j] = EID[j][i] = e; ++e;
        }
}

static int C2(int x) { return x < 2 ? 0 : x * (x - 1) / 2; }
static int C3(int x) { return x < 3 ? 0 : x * (x - 1) * (x - 2) / 6; }
static int C4(int x) { return x < 4 ? 0 : x * (x - 1) * (x - 2) * (x - 3) / 24; }

static void count_fast(uint64_t mask, int* cnt) {
    memset(cnt, 0, 19 * sizeof(int));
    int adj[16][16] = {};
    int deg[16] = {};
    int edges_u[64], edges_v[64], m = 0;
    for (int e = 0; e < N; ++e) if (mask >> e & 1) {
        int u = EU[e], v = EV[e];
        adj[u][v] = adj[v][u] = 1;
        deg[u]++; deg[v]++;
        edges_u[m] = u; edges_v[m] = v; ++m;
    }
    auto has = [&](int a, int b) { return a != b && adj[a][b]; };

    cnt[0] = m;
    for (int i = 0; i < V; ++i) {
        cnt[1] += C2(deg[i]);
        cnt[3] += C3(deg[i]);
        cnt[8] += C4(deg[i]);
    }
    cnt[2] = C2(m) - cnt[1];

    // triangles and paws
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b) if (adj[a][b])
            for (int c = b + 1; c < V; ++c) if (adj[a][c] && adj[b][c]) {
                cnt[4]++;
                for (int y = 0; y < V; ++y) if (y != a && y != b && y != c) {
                    if (adj[a][y]) cnt[9]++;
                    if (adj[b][y]) cnt[9]++;
                    if (adj[c][y]) cnt[9]++;
                }
            }

    // P4: 3-edge paths
    long long p4 = 0;
    for (int b = 0; b < V; ++b)
        for (int c = 0; c < V; ++c) if (adj[b][c])
            for (int a = 0; a < V; ++a) if (adj[b][a] && a != c)
                for (int d = 0; d < V; ++d) if (adj[c][d] && d != b && d != a && d != c && a != b)
                    p4++;
    cnt[5] = (int)(p4 / 2);

    // P3 + K2
    for (int v = 0; v < V; ++v)
        for (int u = 0; u < V; ++u) if (adj[v][u])
            for (int w = u + 1; w < V; ++w) if (adj[v][w]) {
                int touch = deg[u] + deg[v] + deg[w] - adj[u][v] - adj[u][w] - adj[v][w];
                cnt[6] += m - touch;
            }

    // 3K2 and 4K2 via remaining edges after removing endpoints
    auto matching_counts_after = [&](int banmask_verts, int& k2, int& k3, int& k4) {
        int eu[64], ev[64], mm = 0;
        for (int i = 0; i < m; ++i) {
            int u = edges_u[i], v = edges_v[i];
            if (((banmask_verts >> u) & 1) || ((banmask_verts >> v) & 1)) continue;
            eu[mm] = u; ev[mm] = v; ++mm;
        }
        k2 = mm;
        long long two = 0, three = 0, four = 0;
        for (int i = 0; i < mm; ++i)
            for (int j = i + 1; j < mm; ++j) {
                if (eu[i] == eu[j] || eu[i] == ev[j] || ev[i] == eu[j] || ev[i] == ev[j]) continue;
                two++;
                for (int k = j + 1; k < mm; ++k) {
                    if (eu[i] == eu[k] || eu[i] == ev[k] || ev[i] == eu[k] || ev[i] == ev[k]) continue;
                    if (eu[j] == eu[k] || eu[j] == ev[k] || ev[j] == eu[k] || ev[j] == ev[k]) continue;
                    three++;
                    for (int t = k + 1; t < mm; ++t) {
                        if (eu[i] == eu[t] || eu[i] == ev[t] || ev[i] == eu[t] || ev[i] == ev[t]) continue;
                        if (eu[j] == eu[t] || eu[j] == ev[t] || ev[j] == eu[t] || ev[j] == ev[t]) continue;
                        if (eu[k] == eu[t] || eu[k] == ev[t] || ev[k] == eu[t] || ev[k] == ev[t]) continue;
                        four++;
                    }
                }
            }
        k3 = (int)two; // actually 2-matchings
        (void)k3;
        // return via k2 unused; we'll compute globally instead
        (void)three; (void)four;
    };
    (void)matching_counts_after;

    long long m3 = 0, m4 = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j) {
            if (edges_u[i] == edges_u[j] || edges_u[i] == edges_v[j] ||
                edges_v[i] == edges_u[j] || edges_v[i] == edges_v[j]) continue;
            for (int k = j + 1; k < m; ++k) {
                if (edges_u[i] == edges_u[k] || edges_u[i] == edges_v[k] ||
                    edges_v[i] == edges_u[k] || edges_v[i] == edges_v[k]) continue;
                if (edges_u[j] == edges_u[k] || edges_u[j] == edges_v[k] ||
                    edges_v[j] == edges_u[k] || edges_v[j] == edges_v[k]) continue;
                m3++;
                for (int t = k + 1; t < m; ++t) {
                    if (edges_u[i] == edges_u[t] || edges_u[i] == edges_v[t] ||
                        edges_v[i] == edges_u[t] || edges_v[i] == edges_v[t]) continue;
                    if (edges_u[j] == edges_u[t] || edges_u[j] == edges_v[t] ||
                        edges_v[j] == edges_u[t] || edges_v[j] == edges_v[t]) continue;
                    if (edges_u[k] == edges_u[t] || edges_u[k] == edges_v[t] ||
                        edges_v[k] == edges_u[t] || edges_v[k] == edges_v[t]) continue;
                    m4++;
                }
            }
        }
    cnt[7] = (int)m3;
    cnt[18] = (int)m4;

    // K3 + K2
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b) if (adj[a][b])
            for (int c = b + 1; c < V; ++c) if (adj[a][c] && adj[b][c]) {
                int touch = deg[a] + deg[b] + deg[c] - 3; // 3 triangle edges, degrees count them
                // deg sum counts each internal edge twice, so internal edges = 3, touch_edges = deg[a]+deg[b]+deg[c] - 3
                cnt[12] += m - touch;
            }

    // C4: each C4 counted twice by opposite pairs? use vertex quadruples
    for (int a = 0; a < V; ++a)
        for (int b = a + 1; b < V; ++b)
            for (int c = b + 1; c < V; ++c)
                for (int d = c + 1; d < V; ++d) {
                    int ecount = adj[a][b] + adj[a][c] + adj[a][d] + adj[b][c] + adj[b][d] + adj[c][d];
                    // C4 subgraph: a 4-cycle using these 4 vertices, i.e. a 2-regular spanning subgraph
                    // number of C4s on 4 labeled verts: 3 possible pairings, each needs 4 edges
                    int verts[4] = {a, b, c, d};
                    // three perfect matchings of the complement? cycle types:
                    // cycle a-b-c-d-a, a-b-d-c-a, a-c-b-d-a
                    int cyc[3][4][2] = {
                        {{a, b}, {b, c}, {c, d}, {d, a}},
                        {{a, b}, {b, d}, {d, c}, {c, a}},
                        {{a, c}, {c, b}, {b, d}, {d, a}},
                    };
                    for (int t = 0; t < 3; ++t) {
                        int ok = 1;
                        for (int e = 0; e < 4; ++e) if (!adj[cyc[t][e][0]][cyc[t][e][1]]) ok = 0;
                        cnt[13] += ok;
                    }
                    (void)ecount; (void)verts;
                }

    // K1,3 + K2 (type 11)
    for (int v = 0; v < V; ++v)
        for (int x = 0; x < V; ++x) if (adj[v][x])
            for (int y = x + 1; y < V; ++y) if (adj[v][y])
                for (int z = y + 1; z < V; ++z) if (adj[v][z]) {
                    int touch = deg[v] + deg[x] + deg[y] + deg[z]
                        - adj[v][x] - adj[v][y] - adj[v][z] - adj[x][y] - adj[x][z] - adj[y][z];
                    cnt[11] += m - touch;
                }

    // P4 + K2 (type 15): each such subgraph has exactly one P4
    // Count P4s then add disjoint edges. Need unique P4 per subgraph: yes one component is P4.
    // Enumerate P4 as undirected.
    for (int b = 0; b < V; ++b)
        for (int c = b + 1; c < V; ++c) if (adj[b][c])
            for (int a = 0; a < V; ++a) if (a != b && a != c && adj[b][a])
                for (int d = 0; d < V; ++d) if (d != a && d != b && d != c && adj[c][d]) {
                    // undirected P4 a-b-c-d, count each once: require a < d? path can reverse.
                    // Count both directions then we will divide later? Easier count each undirected once:
                    // use ordered middle edge b<c already, and that's one direction b-c with ends a,d.
                    // The reverse path would have middle c-b, but we require b<c so only one orientation of middle.
                    // Ends a and d are distinguished by which middle endpoint. Good, each P4 once.
                    int touch = deg[a] + deg[b] + deg[c] + deg[d]
                        - adj[a][b] - adj[b][c] - adj[c][d]
                        - adj[a][c] - adj[a][d] - adj[b][d];
                    cnt[15] += m - touch;
                }

    // 2 P3 (type 16): two disjoint cherries
    // Enumerate unordered pairs of cherries with disjoint vertex sets.
    struct Cherry { int c, x, y; };
    Cherry ch[256];
    int nch = 0;
    for (int v = 0; v < V; ++v)
        for (int u = 0; u < V; ++u) if (adj[v][u])
            for (int w = u + 1; w < V; ++w) if (adj[v][w])
                ch[nch++] = {v, u, w};
    for (int i = 0; i < nch; ++i)
        for (int j = i + 1; j < nch; ++j) {
            int A[3] = {ch[i].c, ch[i].x, ch[i].y};
            int B[3] = {ch[j].c, ch[j].x, ch[j].y};
            int disj = 1;
            for (int p = 0; p < 3; ++p) for (int q = 0; q < 3; ++q) if (A[p] == B[q]) disj = 0;
            if (disj) cnt[16]++;
        }

    // P3 + 2 K2 (type 17): cherry plus two disjoint edges, all vertex-disjoint
    for (int hi = 0; hi < nch; ++hi) {
        auto& h = ch[hi];
        int ban = (1 << h.c) | (1 << h.x) | (1 << h.y);
        int eu[64], ev[64], mm = 0;
        for (int i = 0; i < m; ++i) {
            if ((ban >> edges_u[i]) & 1) continue;
            if ((ban >> edges_v[i]) & 1) continue;
            eu[mm] = edges_u[i]; ev[mm] = edges_v[i]; ++mm;
        }
        for (int i = 0; i < mm; ++i)
            for (int j = i + 1; j < mm; ++j) {
                if (eu[i] == eu[j] || eu[i] == ev[j] || ev[i] == eu[j] || ev[i] == ev[j]) continue;
                cnt[17]++;
            }
    }

    // P5 (type 14): paths with 4 edges, 5 distinct vertices. Count directed / 2
    long long p5 = 0;
    for (int a = 0; a < V; ++a)
        for (int b = 0; b < V; ++b) if (adj[a][b])
            for (int c = 0; c < V; ++c) if (adj[b][c] && c != a)
                for (int d = 0; d < V; ++d) if (adj[c][d] && d != a && d != b) {
                    int ext = 0;
                    for (int e = 0; e < V; ++e)
                        if (adj[d][e] && e != a && e != b && e != c) ++ext;
                    p5 += ext;
                }
    cnt[14] = (int)(p5 / 2);

    // fork type 10: deg 3,2,1,1,1 tree. Vertex of deg 3 adjacent to a deg 2, plus two leaves;
    // the deg 2 vertex has one further leaf.
    // Enumerate: center v of the star-like, neighbor u that continues, leaves x,y of v, leaf z of u.
    for (int v = 0; v < V; ++v)
        for (int u = 0; u < V; ++u) if (adj[v][u])
            for (int z = 0; z < V; ++z) if (z != v && adj[u][z])
                for (int x = 0; x < V; ++x) if (x != u && x != z && adj[v][x])
                    for (int y = x + 1; y < V; ++y) if (y != u && y != z && adj[v][y]) {
                        // vertices v,u,z,x,y distinct
                        if (x == v || y == v) continue;
                        cnt[10]++;
                    }
    // each fork counted: u is unique (the deg2), z unique, {x,y} unique. v unique. So once. Good.
}


static uint64_t graph6_to_mask(const string& s) {
    int idx = 0; int n = (int)(unsigned char)s[idx++] - 63;
    if (n != V) { cerr << "n mismatch\n"; exit(1); }
    uint64_t mask = 0; int got = 0;
    while (got < N) {
        unsigned char c = (unsigned char)s[idx++] - 63;
        for (int k = 5; k >= 0 && got < N; --k) {
            int b = (c >> k) & 1;
            int t = got, j = 1; while (j * (j - 1) / 2 <= t) ++j; --j;
            int i = t - j * (j - 1) / 2;
            if (b) mask |= 1ULL << EID[i][j];
            ++got;
        }
    }
    return mask;
}

struct GraphRec { uint64_t mask; vector<int> cnt; };

static int eval_q(const vector<int>& q, const int* cnt) {
    int s = 0; for (int i = 0; i < NT; ++i) s ^= q[i] & (cnt[i] & 1); return s;
}
static int eval_F(const vector<int>& F, const int* cnt) {
    int s = 0; for (int i = 0; i < NT; ++i) s += F[i] * (cnt[i] % 3); return s % 3;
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
    if (argc < 2) { cerr << "usage: sat_k10 v [seconds]\n"; return 1; }
    int v = atoi(argv[1]);
    int budget = argc >= 3 ? atoi(argv[2]) : 150;
    build_edges(v);
    if (v < 8) { cerr << "fast ids assume v>=8\n"; return 1; }
    NT = 19;
    time_t t0 = time(nullptr);

    vector<uint64_t> masks;
    string line;
    while (getline(cin, line)) {
        if (line.empty() || line[0] == '>') continue;
        masks.push_back(graph6_to_mask(line));
    }
    fprintf(stderr, "v=%d N=%d graphs=%zu load_s=%ld\n", v, N, masks.size(), (long)(time(nullptr)-t0));

    vector<GraphRec> active;
    auto ensure_count = [&](uint64_t mask) {
        GraphRec g; g.mask = mask; g.cnt.assign(NT, 0);
        count_fast(mask, g.cnt.data());
        return g;
    };

    // seed: every graph with at most 7 edges, computed on the fly
    for (uint64_t mask : masks) {
        if (!mask) continue;
        if (__builtin_popcountll(mask) <= 7) active.push_back(ensure_count(mask));
    }
    fprintf(stderr, "seed=%zu\n", active.size());

    vector<char> seen(masks.size(), 0);
    // map mask->index for marking; masks may not be unique? unlabeled unique.
    // We'll just rescan.

    vector<int> q, F;
    for (int round = 1; round <= 80; ++round) {
        if (time(nullptr) - t0 > budget) {
            printf("TIMEOUT v=%d N=%d round=%d active=%zu\n", v, N, round, active.size());
            return 4;
        }
        CNF cnf;
        cnf.nvars = NT + 3 * NT;
        for (int i = 0; i < NT; ++i) {
            cnf.add3(FV(i, 0), FV(i, 1), FV(i, 2));
            cnf.add2(-FV(i, 0), -FV(i, 1));
            cnf.add2(-FV(i, 0), -FV(i, 2));
            cnf.add2(-FV(i, 1), -FV(i, 2));
        }
        for (auto& g : active) add_graph_constraint(cnf, g);
        cnf_nvars_global = cnf.nvars;
        write_cnf(cnf, "/tmp/wave28g.cnf");
        fprintf(stderr, "round %d active=%zu vars=%d clauses=%zu t=%ld\n",
                round, active.size(), cnf.nvars, cnf.cls.size(), (long)(time(nullptr)-t0));
        int st = run_solver("/tmp/wave28g.cnf", "/tmp/wave28g.satout");
        if (st == 0) {
            printf("UNSAT v=%d d=4 N=%d rounds=%d active=%zu\n", v, N, round, active.size());
            return 3;
        }
        if (st != 1 || !parse_sat_model("/tmp/wave28g.satout", q, F)) {
            cerr << "solver/model failure\n"; return 1;
        }
        int added = 0, scanned = 0, bad = 0;
        int cnt[32];
        // First pass: collect up to 400 new violations, scanning all if needed.
        // Scan in a round-dependent stride so violations are not stuck at the end of geng order.
        size_t nmask = masks.size();
        size_t start = (size_t)round * 9973 % nmask;
        for (size_t step = 0; step < nmask; ++step) {
            uint64_t mask = masks[(start + step * 1009) % nmask];
            if (!mask) continue;
            ++scanned;
            count_fast(mask, cnt);
            if (eval_q(q, cnt) == 0 && eval_F(F, cnt) == 0) {
                ++bad;
                GraphRec g; g.mask = mask; g.cnt.assign(cnt, cnt + NT);
                active.push_back(g);
                ++added;
                if (added >= 400 && bad < 1000000) {
                    // keep scanning only if we want exact bad count; for CEGAR partial is fine
                    // but stop early to save time
                    break;
                }
            }
            if (time(nullptr) - t0 > budget) break;
        }
        fprintf(stderr, "  scanned=%d bad_seen=%d added=%d\n", scanned, bad, added);
        if (added == 0) {
            int nonempty = 0; for (auto m : masks) if (m) ++nonempty;
            if (scanned == nonempty) {
                unsigned qbits = 0; int fcode = 0, mul = 1;
                for (int i = 0; i < NT; ++i) { if (q[i]) qbits |= 1u << i; fcode += F[i]*mul; mul *= 3; }
                printf("WITNESS v=%d d=4 N=%d qbits=%u fcode=%d rounds=%d\n", v, N, qbits, fcode, round);
                printf("Q"); for (int x: q) printf(" %d", x); printf("\nF"); for (int x: F) printf(" %d", x); printf("\n");
                return 0;
            }
        }
        if (added == 0) {
            printf("TIMEOUT_PARTIAL_SCAN v=%d N=%d scanned=%d\n", v, N, scanned);
            return 4;
        }
    }
    printf("TIMEOUT_ROUNDS v=%d N=%d\n", v, N);
    return 4;
}

