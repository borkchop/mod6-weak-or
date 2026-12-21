// Group-invariant and structured non-symmetric searches at N=28 / N=37.
// Compile: g++ -O3 -std=c++17 -o /tmp/wave38e_groups experiments/wave38e/search_groups.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_map>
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

using Perm = vector<int>;

static uint64_t apply_perm(const Perm &p, uint64_t m) {
    uint64_t t = 0;
    while (m) {
        int b = __builtin_ctzll(m);
        t |= 1ULL << p[b];
        m &= m - 1;
    }
    return t;
}

static uint64_t canon_mask(const vector<Perm> &G, uint64_t m) {
    uint64_t best = m;
    for (const auto &g : G) best = min(best, apply_perm(g, m));
    return best;
}

struct OrbitSys {
    int N = 0, d = 0;
    vector<uint64_t> monoms;          // orbit representatives, degree 1..d
    unordered_map<uint64_t, int> oid; // canon monomial -> orbit id
    vector<uint64_t> pts;             // point-orbit representatives
};

static vector<uint64_t> all_monomials(int N, int d) {
    vector<uint64_t> out;
    uint64_t lim = 1ULL << N;
    for (uint64_t m = 1; m < lim; ++m) {
        int w = __builtin_popcountll(m);
        if (w <= d) out.push_back(m);
    }
    return out;
}

static OrbitSys build_orbits(int N, int d, const vector<Perm> &G, bool point_orbits) {
    OrbitSys S;
    S.N = N;
    S.d = d;
    auto mons = all_monomials(N, d);
    set<uint64_t> seen;
    for (uint64_t m : mons) {
        uint64_t c = canon_mask(G, m);
        if (seen.insert(c).second) {
            S.oid[c] = (int)S.monoms.size();
            S.monoms.push_back(c);
        }
    }
    // Map every monomial canon to orbit id. Recompute via canon.
    if (point_orbits && N <= 28) {
        // Enumerate point orbits by canonical minimum. 2^28 * |G| is too big
        // if |G| is large; use union-find on the cube only for small groups,
        // otherwise skip and let the caller scan differently.
        uint64_t lim = 1ULL << N;
        vector<uint64_t> parent(lim);
        iota(parent.begin(), parent.end(), 0);
        auto find = [&](auto &&self, uint64_t x) -> uint64_t {
            return parent[x] == x ? x : parent[x] = self(self, parent[x]);
        };
        // Only generators would be better; applying the whole group is OK for |G|<=64.
        if ((long long)G.size() * (long long)lim <= 200000000LL) {
            for (uint64_t x = 0; x < lim; ++x) {
                for (const auto &g : G) {
                    uint64_t y = apply_perm(g, x);
                    uint64_t a = find(find, x), b = find(find, y);
                    if (a != b) parent[b] = a;
                }
            }
            set<uint64_t> reps;
            for (uint64_t x = 1; x < lim; ++x) reps.insert(find(find, x));
            S.pts.assign(reps.begin(), reps.end());
        }
    }
    return S;
}

static int orbit_of_monomial(const OrbitSys &S, const vector<Perm> &G, uint64_t m) {
    uint64_t c = canon_mask(G, m);
    auto it = S.oid.find(c);
    return it == S.oid.end() ? -1 : it->second;
}

// Count, mod p, how many monomials of each orbit sit inside point x.
static void profile(const OrbitSys &S, const vector<Perm> &G, uint64_t x, vector<int> &c2,
                    vector<int> &c3) {
    int M = (int)S.monoms.size();
    c2.assign(M, 0);
    c3.assign(M, 0);
    // Enumerate submasks of x with popcount <= d.
    uint64_t sub = x;
    while (true) {
        int w = __builtin_popcountll(sub);
        if (sub && w <= S.d) {
            int id = orbit_of_monomial(S, G, sub);
            if (id >= 0) {
                c2[id] ^= 1;
                c3[id] = (c3[id] + 1) % 3;
            }
        }
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
}

struct CNF {
    int nvars = 0;
    vector<vector<int>> cls;
    int new_var() { return ++nvars; }
    void add(initializer_list<int> l) { cls.emplace_back(l); }
    int xor_all(const vector<int> &lits) {
        if (lits.empty()) {
            int z = new_var();
            cls.push_back({-z});
            return z;
        }
        int acc = lits[0];
        for (size_t i = 1; i < lits.size(); ++i) {
            int z = new_var();
            int a = acc, b = lits[i];
            cls.push_back({-a, -b, -z});
            cls.push_back({a, b, -z});
            cls.push_back({a, -b, z});
            cls.push_back({-a, b, z});
            acc = z;
        }
        return acc;
    }
};

static void add_profile_constraint(CNF &cnf, const vector<int> &qv, const vector<int> &f1,
                                   const vector<int> &f2, const vector<int> &c2,
                                   const vector<int> &c3) {
    int M = (int)qv.size();
    vector<int> odd;
    for (int i = 0; i < M; ++i)
        if (c2[i] & 1) odd.push_back(qv[i]);
    int qtrue = odd.empty() ? (cnf.new_var()) : cnf.xor_all(odd);
    if (odd.empty()) cnf.cls.push_back({-qtrue});
    int st[3];
    for (int s = 0; s < 3; ++s) st[s] = cnf.new_var();
    cnf.cls.push_back({st[0]});
    cnf.cls.push_back({-st[1]});
    cnf.cls.push_back({-st[2]});
    for (int c = 0; c < M; ++c) {
        if (!c3[c]) continue;
        int nt[3];
        for (int s = 0; s < 3; ++s) nt[s] = cnf.new_var();
        cnf.cls.push_back({nt[0], nt[1], nt[2]});
        cnf.cls.push_back({-nt[0], -nt[1]});
        cnf.cls.push_back({-nt[0], -nt[2]});
        cnf.cls.push_back({-nt[1], -nt[2]});
        for (int s = 0; s < 3; ++s) {
            cnf.cls.push_back({-st[s], f1[c], f2[c], nt[s]});
            int s1 = (s + c3[c]) % 3;
            cnf.cls.push_back({-st[s], -f1[c], nt[s1]});
            int s2 = (s + 2 * c3[c]) % 3;
            cnf.cls.push_back({-st[s], -f2[c], nt[s2]});
        }
        for (int s = 0; s < 3; ++s) st[s] = nt[s];
    }
    int fnz = cnf.new_var();
    cnf.cls.push_back({-fnz, -st[0]});
    cnf.cls.push_back({fnz, st[0]});
    cnf.cls.push_back({qtrue, fnz});
}

static string cadical_solve(const CNF &cnf, const string &tmpdir, vector<int> &model) {
    string cnf_path = tmpdir + "/g.cnf";
    string out_path = tmpdir + "/g.out";
    ofstream out(cnf_path);
    out << "p cnf " << cnf.nvars << " " << cnf.cls.size() << "\n";
    for (auto &c : cnf.cls) {
        for (int x : c) out << x << " ";
        out << "0\n";
    }
    out.close();
    string cmd = "/tmp/cadical-bin -q " + cnf_path + " > " + out_path + " 2>/dev/null";
    int rc = system(cmd.c_str());
    (void)rc;
    ifstream in(out_path);
    string line, status = "UNKNOWN";
    model.clear();
    while (getline(in, line)) {
        if (line.rfind("s ", 0) == 0) {
            if (line.find("UNSATISFIABLE") != string::npos) status = "UNSAT";
            else if (line.find("SATISFIABLE") != string::npos) status = "SAT";
        } else if (!line.empty() && line[0] == 'v') {
            stringstream ss(line.substr(1));
            int x;
            while (ss >> x)
                if (x) model.push_back(x);
        }
    }
    return status;
}

static int eval_inv_q(const OrbitSys &S, const vector<Perm> &G, const vector<uint8_t> &qc,
                      uint64_t x) {
    int s = 0;
    uint64_t sub = x;
    while (true) {
        int w = __builtin_popcountll(sub);
        if (sub && w <= S.d) {
            int id = orbit_of_monomial(S, G, sub);
            if (id >= 0 && qc[id]) s ^= 1;
        }
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
    return s;
}
static int eval_inv_F(const OrbitSys &S, const vector<Perm> &G, const vector<uint8_t> &Fc,
                      uint64_t x) {
    int s = 0;
    uint64_t sub = x;
    while (true) {
        int w = __builtin_popcountll(sub);
        if (sub && w <= S.d) {
            int id = orbit_of_monomial(S, G, sub);
            if (id >= 0) s += Fc[id];
        }
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
    return s % 3;
}

static bool full_cube_ok(int N, const OrbitSys &S, const vector<Perm> &G, const vector<uint8_t> &qc,
                         const vector<uint8_t> &Fc, uint64_t &bad) {
    uint64_t lim = 1ULL << N;
    for (uint64_t x = 1; x < lim; ++x) {
        if (eval_inv_q(S, G, qc, x) == 0 && eval_inv_F(S, G, Fc, x) == 0) {
            bad = x;
            return false;
        }
    }
    return true;
}

static string solve_invariant(const string &name, int N, int d, const vector<Perm> &G,
                              const string &tmpdir, bool exhaustive_points) {
    OrbitSys S = build_orbits(N, d, G, false);
    int M = (int)S.monoms.size();
    cout << name << " |G|=" << G.size() << " M=" << M << "\n";
    CNF cnf;
    vector<int> qv(M), f1(M), f2(M);
    for (int i = 0; i < M; ++i) qv[i] = cnf.new_var();
    for (int i = 0; i < M; ++i) {
        f1[i] = cnf.new_var();
        f2[i] = cnf.new_var();
        cnf.cls.push_back({-f1[i], -f2[i]});
    }

    vector<uint64_t> seeds;
    // Low-weight seeds plus a sample of higher masks.
    uint64_t lim = N <= 28 ? (1ULL << N) : 0;
    for (uint64_t x = 1; x < lim && seeds.size() < 4000; ++x) {
        if (__builtin_popcountll(x) <= 6) seeds.push_back(x);
    }
    // Always include the full set and singletons.
    if (N <= 28) seeds.push_back((1ULL << N) - 1);

    auto add_point = [&](uint64_t x) {
        vector<int> c2, c3;
        profile(S, G, x, c2, c3);
        add_profile_constraint(cnf, qv, f1, f2, c2, c3);
    };
    for (uint64_t x : seeds) add_point(x);

    if (exhaustive_points && !S.pts.empty()) {
        // rebuild with all point orbits if available
    }

    // CEGAR
    for (int iter = 0; iter < 40; ++iter) {
        vector<int> model;
        string st = cadical_solve(cnf, tmpdir, model);
        if (st == "UNSAT") {
            cout << name << " UNSAT iter=" << iter << " clauses=" << cnf.cls.size() << "\n";
            return "UNSAT";
        }
        if (st != "SAT") {
            cout << name << " UNKNOWN\n";
            return "UNKNOWN";
        }
        vector<char> val(cnf.nvars + 1, 0);
        for (int x : model)
            if (x > 0 && x <= cnf.nvars) val[x] = 1;
        vector<uint8_t> qc(M), Fc(M);
        for (int i = 0; i < M; ++i) {
            qc[i] = val[qv[i]];
            Fc[i] = val[f1[i]] ? 1 : (val[f2[i]] ? 2 : 0);
        }
        uint64_t bad = 0;
        bool ok = true;
        if (N <= 28) ok = full_cube_ok(N, S, G, qc, Fc, bad);
        else {
            // Sample plus structured checks; caller treats SAT without full cube as UNKNOWN
            // unless N is small.
            ok = false;
            bad = 1;
        }
        if (ok) {
            cout << name << " SAT_FULLCUBE\n";
            ofstream w("experiments/wave38e/witness.txt");
            w << "N " << N << "\nd " << d << "\n";
            // Expand invariant coefficients to concrete monomials.
            uint64_t lim2 = 1ULL << N;
            for (uint64_t m = 1; m < lim2; ++m) {
                int ww = __builtin_popcountll(m);
                if (ww < 1 || ww > d) continue;
                int id = orbit_of_monomial(S, G, m);
                if (id < 0) continue;
                if (qc[id]) w << "q " << m << " " << int(qc[id]) << "\n";
                if (Fc[id]) w << "F " << m << " " << int(Fc[id]) << "\n";
            }
            return "SAT";
        }
        add_point(bad);
        cout << name << " CEGAR iter=" << iter << " bad=" << bad << "\n";
    }
    cout << name << " UNKNOWN cegar_cap\n";
    return "UNKNOWN";
}

// ---------- groups ----------

static vector<Perm> cyclic_group(int N) {
    vector<Perm> G;
    for (int s = 0; s < N; ++s) {
        Perm p(N);
        for (int i = 0; i < N; ++i) p[i] = (i + s) % N;
        G.push_back(p);
    }
    return G;
}

static vector<Perm> multiplier_group_mod(int p, int Npts, bool squares_only) {
    // Act on 0..Npts-1 identified with 1..p-1 if Npts=p-1.
    vector<Perm> G;
    for (int a = 1; a < p; ++a) {
        if (squares_only) {
            bool sq = false;
            for (int t = 1; t < p; ++t)
                if ((t * t) % p == a) sq = true;
            if (!sq) continue;
        }
        Perm perm(Npts);
        bool ok = true;
        for (int i = 0; i < Npts; ++i) {
            int x = i + 1; // 1..p-1
            int y = (a * x) % p;
            if (y == 0) ok = false;
            perm[i] = y - 1;
        }
        if (ok) G.push_back(perm);
    }
    return G;
}

// F_27 arithmetic: t^3 = t+1 over F_3. Element a+bt+ct^2 encoded a+3b+9c.
static void f27_decode(int x, int &a, int &b, int &c) {
    a = x % 3;
    b = (x / 3) % 3;
    c = (x / 9) % 3;
}
static int f27_encode(int a, int b, int c) {
    a %= 3;
    b %= 3;
    c %= 3;
    if (a < 0) a += 3;
    if (b < 0) b += 3;
    if (c < 0) c += 3;
    return a + 3 * b + 9 * c;
}
static int f27_add(int x, int y) {
    int a, b, c, d, e, f;
    f27_decode(x, a, b, c);
    f27_decode(y, d, e, f);
    return f27_encode(a + d, b + e, c + f);
}
static int f27_neg(int x) {
    int a, b, c;
    f27_decode(x, a, b, c);
    return f27_encode(-a, -b, -c);
}
static int f27_mul(int x, int y) {
    int a, b, c, d, e, f;
    f27_decode(x, a, b, c);
    f27_decode(y, d, e, f);
    // (a+bt+ct^2)(d+et+ft^2)
    int r0 = a * d;
    int r1 = a * e + b * d;
    int r2 = a * f + b * e + c * d;
    int r3 = b * f + c * e;
    int r4 = c * f;
    // t^3 = t+1, t^4 = t^2 + t
    r0 += r3;     // r3 * t^3 = r3 + r3 t
    r1 += r3;
    r1 += r4;     // r4 * t^4 = r4 t + r4 t^2
    r2 += r4;
    return f27_encode(r0, r1, r2);
}
static int f27_inv(int x) {
    if (!x) return 0;
    for (int y = 1; y < 27; ++y)
        if (f27_mul(x, y) == 1) return y;
    return 0;
}

static vector<Perm> psl2_27() {
    // Points: 0..26 = field elements, 27 = infinity.
    const int INF = 27;
    set<array<int, 28>> uniq;
    for (int a = 0; a < 27; ++a)
        for (int b = 0; b < 27; ++b)
            for (int c = 0; c < 27; ++c)
                for (int d = 0; d < 27; ++d) {
                    int det = f27_add(f27_mul(a, d), f27_neg(f27_mul(b, c)));
                    if (det != 1) continue;
                    array<int, 28> p{};
                    for (int x = 0; x < 27; ++x) {
                        int num = f27_add(f27_mul(a, x), b);
                        int den = f27_add(f27_mul(c, x), d);
                        p[x] = den ? f27_mul(num, f27_inv(den)) : INF;
                    }
                    int num = a, den = c; // infinity
                    p[INF] = den ? f27_mul(num, f27_inv(den)) : INF;
                    // Identify ± matrices: store canonical by comparing to negated.
                    array<int, 28> negp = p;
                    // The matrix -M gives the same Möbius map, so uniqueness of maps is automatic.
                    uniq.insert(p);
                }
    vector<Perm> G;
    for (auto &a : uniq) G.emplace_back(a.begin(), a.end());
    return G;
}

static vector<Perm> agl_puncture_29() {
    // Stabilizer of 0 in AGL(1,29) acting on F_29^*, identified with 0..27.
    return multiplier_group_mod(29, 28, false);
}

static vector<Perm> paley_group_37() {
    // Affine maps x -> a x + b with a a nonzero square, on F_37.
    vector<Perm> G;
    vector<char> sq(37, 0);
    for (int t = 0; t < 37; ++t) sq[(t * t) % 37] = 1;
    for (int a = 1; a < 37; ++a)
        if (sq[a])
            for (int b = 0; b < 37; ++b) {
                Perm p(37);
                for (int x = 0; x < 37; ++x) p[x] = (a * x + b) % 37;
                G.push_back(p);
            }
    return G;
}

static vector<Perm> wreath_blocks(int nblocks, int bsz, bool full_block_sym) {
    int N = nblocks * bsz;
    vector<Perm> G;
    // Generate by: permute inside one block, and cycle/swap blocks.
    // For exhaustive invariant search we only need a generating set if we close the group.
    // Here we close a small generating set.
    auto add_gen_closure = [&](vector<Perm> gens) {
        set<vector<int>> seen;
        vector<Perm> cur;
        Perm id(N);
        iota(id.begin(), id.end(), 0);
        cur.push_back(id);
        seen.insert(id);
        for (size_t i = 0; i < cur.size(); ++i) {
            for (auto &g : gens) {
                Perm h(N);
                for (int x = 0; x < N; ++x) h[x] = g[cur[i][x]];
                if (seen.insert(h).second) cur.push_back(h);
            }
        }
        return cur;
    };
    vector<Perm> gens;
    if (full_block_sym) {
        // transposition inside block 0
        Perm t(N);
        iota(t.begin(), t.end(), 0);
        t[0] = 1;
        t[1] = 0;
        gens.push_back(t);
        // cycle inside block 0
        Perm c(N);
        iota(c.begin(), c.end(), 0);
        for (int i = 0; i < bsz; ++i) c[i] = (i + 1) % bsz;
        gens.push_back(c);
    }
    // cycle blocks
    Perm cb(N);
    for (int b = 0; b < nblocks; ++b)
        for (int i = 0; i < bsz; ++i) cb[b * bsz + i] = ((b + 1) % nblocks) * bsz + i;
    gens.push_back(cb);
    if (nblocks > 1) {
        Perm sb(N);
        iota(sb.begin(), sb.end(), 0);
        for (int i = 0; i < bsz; ++i) {
            sb[i] = bsz + i;
            sb[bsz + i] = i;
        }
        gens.push_back(sb);
    }
    return add_gen_closure(gens);
}

static int monomial_orbit_count(int N, int d, const vector<Perm> &G) {
    set<uint64_t> seen;
    for (uint64_t m : all_monomials(N, d)) seen.insert(canon_mask(G, m));
    return (int)seen.size();
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    init_binom();
    string mode = argc >= 2 ? argv[1] : "census";
    string tmpdir = argc >= 3 ? argv[2] : "/tmp/wave38e_groups";
    string mk = "mkdir -p " + tmpdir;
    if (system(mk.c_str()) != 0) return 1;

    if (mode == "census" || mode == "all") {
        auto report = [&](const string &name, int N, int d, const vector<Perm> &G) {
            cout << "CENSUS " << name << " N=" << N << " d=" << d << " |G|=" << G.size()
                 << " M=" << monomial_orbit_count(N, d, G) << "\n";
        };
        report("Z28", 28, 3, cyclic_group(28));
        report("F29star", 28, 3, agl_puncture_29());
        report("F29star_QR", 28, 3, multiplier_group_mod(29, 28, true));
        auto P = psl2_27();
        report("PSL27", 28, 3, P);
        report("Paley37", 37, 4, paley_group_37());
        report("Z37", 37, 4, cyclic_group(37));
        auto W = wreath_blocks(4, 7, true);
        report("S7wrS4", 28, 3, W);
        auto W2 = wreath_blocks(7, 4, true);
        report("S4wrS7", 28, 3, W2);
    }

    if (mode == "psl" || mode == "all") {
        auto P = psl2_27();
        cout << "PSL27 built |G|=" << P.size() << "\n";
        solve_invariant("PSL27", 28, 3, P, tmpdir, false);
    }
    if (mode == "cyclic" || mode == "all") {
        solve_invariant("Z28", 28, 3, cyclic_group(28), tmpdir, false);
        solve_invariant("F29star", 28, 3, agl_puncture_29(), tmpdir, false);
        solve_invariant("QR29", 28, 3, multiplier_group_mod(29, 28, true), tmpdir, false);
    }
    if (mode == "paley" || mode == "all") {
        auto G = paley_group_37();
        cout << "Paley37 |G|=" << G.size() << " M=" << monomial_orbit_count(37, 4, G) << "\n";
        solve_invariant("Paley37", 37, 4, G, tmpdir, false);
    }
    if (mode == "wreath" || mode == "all") {
        solve_invariant("S7wrS4", 28, 3, wreath_blocks(4, 7, true), tmpdir, false);
        solve_invariant("S4wrS7", 28, 3, wreath_blocks(7, 4, true), tmpdir, false);
    }
    return 0;
}
