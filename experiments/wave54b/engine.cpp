// Wave 54B engine: block-weight weak-OR search with optional support restriction.
//
// q over F_2 and F over F_3 are combinations of prod_i binom(a_i, e_i) with
// 1 <= sum e_i <= d. If --supports is given, every monomial support must be
// contained in one allowed support (an edge, a Fano line, a PG(2,3) line, ...).
// --complete allows every monomial of total degree <= d.
//
// For a fixed F the binary side is a linear system over F_2: every q-residue
// class that co-occurs with an F-zero at a nonzero box point must evaluate to 1.
// The annealer minimises the number of inconsistent rows.
//
// By Lucas, binom(a,e) mod 2 depends on a mod P2 (least power of 2 > d) and
// mod 3 on a mod P3 (least power of 3 > d).
//
// Usage:
//   engine --d D --blocks n1,n2,... --family complete|uni|support
//          [--supports "0,1;1,2"] [--sym] [--dq DQ] [--df DF]
//          [--iters I] [--restarts R] [--seed S] [--out FILE]
//   engine --check FILE
//
// --check loads a JSON witness and exhaustively tests every nonzero box point.
// Prints COVER or FAIL. Search prints FOUND or NOTFOUND.

#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

static int k, dq, dF, P2, P3;
static vector<int> n;
static vector<vector<int>> monQ, monF;
static vector<vector<int>> supports;
static int WQ;
static vector<vector<u64>> qrow;
static vector<vector<uint8_t>> fval;
static int NR, NC;
static vector<vector<int>> clsOf;
static int binom2[128][32], binom3[128][32];
static bool useSupports = false;
static bool symmetric = false;
static vector<vector<int>> orbitQ, orbitF; // orbit id per monomial when --sym

static int ipow(int b, int e) {
    int r = 1;
    while (e--) r *= b;
    return r;
}

static void fill_binoms() {
    memset(binom2, 0, sizeof binom2);
    memset(binom3, 0, sizeof binom3);
    for (int a = 0; a < 128; a++) {
        binom2[a][0] = binom3[a][0] = 1;
        for (int b = 1; b < 32; b++) {
            if (b > a) {
                binom2[a][b] = binom3[a][b] = 0;
            } else if (a == 0) {
                binom2[a][b] = binom3[a][b] = 0;
            } else {
                binom2[a][b] = (binom2[a - 1][b - 1] + binom2[a - 1][b]) % 2;
                binom3[a][b] = (binom3[a - 1][b - 1] + binom3[a - 1][b]) % 3;
            }
        }
    }
}

static bool support_ok(const vector<int>& e) {
    if (!useSupports) return true;
    for (const auto& S : supports) {
        bool ok = true;
        for (int i = 0; i < k; i++) {
            if (e[i] && find(S.begin(), S.end(), i) == S.end()) {
                ok = false;
                break;
            }
        }
        if (ok) return true;
    }
    return false;
}

static void gen_mons(int d, vector<vector<int>>& out) {
    out.clear();
    vector<int> e(k, 0);
    function<void(int, int)> rec = [&](int i, int left) {
        if (i == k) {
            int s = 0;
            for (int x : e) s += x;
            if (s >= 1 && support_ok(e)) out.push_back(e);
            return;
        }
        for (int v = 0; v <= left; v++) {
            e[i] = v;
            rec(i + 1, left - v);
        }
        e[i] = 0;
    };
    rec(0, d);
}

static vector<int> permute_mon(const vector<int>& e, const vector<int>& p) {
    vector<int> f(k);
    for (int i = 0; i < k; i++) f[p[i]] = e[i];
    return f;
}

static bool preserves_supports(const vector<int>& p) {
    if (!useSupports) return true;
    set<vector<int>> Sset;
    for (auto S : supports) {
        sort(S.begin(), S.end());
        Sset.insert(S);
    }
    for (auto S : supports) {
        vector<int> T;
        for (int x : S) T.push_back(p[x]);
        sort(T.begin(), T.end());
        if (!Sset.count(T)) return false;
    }
    return true;
}

static void build_orbits(const vector<vector<int>>& mons, vector<int>& orbitOf, int& nOrbit) {
    int M = (int)mons.size();
    map<vector<int>, int> idx;
    for (int i = 0; i < M; i++) idx[mons[i]] = i;
    vector<vector<int>> autos;
    vector<int> p(k);
    iota(p.begin(), p.end(), 0);
    if (k <= 9) {
        do {
            bool size_ok = true;
            for (int i = 0; i < k; i++)
                if (n[p[i]] != n[i]) size_ok = false;
            if (size_ok && preserves_supports(p)) autos.push_back(p);
        } while (next_permutation(p.begin(), p.end()));
    } else {
        autos.push_back(p);
    }
    orbitOf.assign(M, -1);
    nOrbit = 0;
    for (int i = 0; i < M; i++) {
        if (orbitOf[i] != -1) continue;
        orbitOf[i] = nOrbit;
        for (const auto& a : autos) {
            auto img = permute_mon(mons[i], a);
            auto it = idx.find(img);
            if (it != idx.end()) orbitOf[it->second] = nOrbit;
        }
        nOrbit++;
    }
}

struct Solver {
    vector<vector<u64>> basis;
    vector<int> have, rhs;
    int conflicts;
    void reset() {
        basis.assign(64 * WQ, vector<u64>(WQ, 0));
        have.assign(64 * WQ, 0);
        rhs.assign(64 * WQ, 0);
        conflicts = 0;
    }
    void add(const vector<u64>& r0, int b) {
        static vector<u64> r;
        r = r0;
        for (int w = WQ - 1; w >= 0; w--) {
            while (r[w]) {
                int h = 63 - __builtin_clzll(r[w]) + 64 * w;
                if (!have[h]) {
                    basis[h] = r;
                    rhs[h] = b;
                    have[h] = 1;
                    return;
                }
                for (int x = 0; x <= w; x++) r[x] ^= basis[h][x];
                b ^= rhs[h];
            }
        }
        if (b) conflicts++;
    }
    vector<int> solve(int M) {
        vector<int> q(M, 0);
        for (int h = 0; h < 64 * WQ; h++) {
            if (!have[h]) continue;
            int b = rhs[h];
            for (int j = 0; j < h; j++)
                if ((basis[h][j / 64] >> (j % 64)) & 1) b ^= q[j];
            q[h] = b;
        }
        return q;
    }
};

static int q_eval(const vector<int>& q, const vector<int>& a) {
    int v = 0;
    for (int m = 0; m < (int)monQ.size(); m++) {
        if (!q[m]) continue;
        int t = 1;
        for (int i = 0; i < k && t; i++) t &= binom2[a[i]][monQ[m][i]];
        v ^= t;
    }
    return v;
}

static int f_eval(const vector<int>& F, const vector<int>& a) {
    int v = 0;
    for (int m = 0; m < (int)monF.size(); m++) {
        if (!F[m]) continue;
        int t = F[m];
        for (int i = 0; i < k; i++) t = t * binom3[a[i]][monF[m][i]] % 3;
        v += t;
    }
    return v % 3;
}

static bool box_cover(const vector<int>& q, const vector<int>& F, vector<int>* witness) {
    vector<int> a(k, 0);
    while (true) {
        bool z = true;
        for (int x : a)
            if (x) z = false;
        if (!z) {
            if (q_eval(q, a) == 0 && f_eval(F, a) == 0) {
                if (witness) *witness = a;
                return false;
            }
        }
        int i = 0;
        while (i < k && a[i] == n[i]) {
            a[i] = 0;
            i++;
        }
        if (i == k) break;
        a[i]++;
    }
    return true;
}

static void write_json(const string& path, int d, const vector<int>& q, const vector<int>& F) {
    FILE* f = fopen(path.c_str(), "w");
    int N = 0;
    for (int x : n) N += x;
    fprintf(f, "{\n  \"degree\": %d,\n  \"dq\": %d,\n  \"dF\": %d,\n  \"blocks\": [", d, dq, dF);
    for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", n[i]);
    fprintf(f, "],\n  \"N\": %d,\n  \"q_monomials\": [", N);
    for (int m = 0; m < (int)monQ.size(); m++) {
        fprintf(f, "%s[", m ? ", " : "");
        for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", monQ[m][i]);
        fprintf(f, "]");
    }
    fprintf(f, "],\n  \"q\": [");
    for (int m = 0; m < (int)monQ.size(); m++) fprintf(f, "%s%d", m ? ", " : "", q[m]);
    fprintf(f, "],\n  \"F_monomials\": [");
    for (int m = 0; m < (int)monF.size(); m++) {
        fprintf(f, "%s[", m ? ", " : "");
        for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", monF[m][i]);
        fprintf(f, "]");
    }
    fprintf(f, "],\n  \"F\": [");
    for (int m = 0; m < (int)monF.size(); m++) fprintf(f, "%s%d", m ? ", " : "", F[m]);
    fprintf(f, "]\n}\n");
    fclose(f);
}

// Minimal JSON loader for the witness format written above / by sat.py.
static string slurp(const string& path) {
    ifstream in(path);
    stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

static vector<int> parse_int_list_after(const string& s, const string& key) {
    auto p = s.find("\"" + key + "\"");
    if (p == string::npos) throw runtime_error("missing " + key);
    p = s.find('[', p);
    auto q = s.find(']', p);
    string body = s.substr(p + 1, q - p - 1);
    vector<int> out;
    string cur;
    for (char c : body) {
        if (c == ',' || c == ' ' || c == '\n') {
            if (!cur.empty()) {
                out.push_back(stoi(cur));
                cur.clear();
            }
        } else
            cur.push_back(c);
    }
    if (!cur.empty()) out.push_back(stoi(cur));
    return out;
}

static vector<vector<int>> parse_monomials(const string& s, const string& key) {
    auto p = s.find("\"" + key + "\"");
    if (p == string::npos) throw runtime_error("missing " + key);
    p = s.find('[', p);
    int depth = 0;
    size_t i = p;
    for (; i < s.size(); i++) {
        if (s[i] == '[') depth++;
        else if (s[i] == ']') {
            depth--;
            if (depth == 0) break;
        }
    }
    string body = s.substr(p, i - p + 1);
    vector<vector<int>> mons;
    vector<int> cur;
    string num;
    int d = 0;
    for (char c : body) {
        if (c == '[') {
            d++;
            if (d == 2) cur.clear();
        } else if (c == ']') {
            if (d == 2) {
                if (!num.empty()) {
                    cur.push_back(stoi(num));
                    num.clear();
                }
                mons.push_back(cur);
            }
            d--;
        } else if (c == ',' || c == ' ') {
            if (!num.empty() && d == 2) {
                cur.push_back(stoi(num));
                num.clear();
            }
        } else if (isdigit(c) || c == '-')
            num.push_back(c);
    }
    return mons;
}

static int parse_int_key(const string& s, const string& key) {
    auto p = s.find("\"" + key + "\"");
    if (p == string::npos) throw runtime_error("missing " + key);
    p = s.find(':', p);
    return stoi(s.substr(p + 1));
}

static int check_file(const string& path) {
    string s = slurp(path);
    int d = parse_int_key(s, "degree");
    dq = parse_int_key(s, "dq");
    dF = parse_int_key(s, "dF");
    n = parse_int_list_after(s, "blocks");
    k = (int)n.size();
    monQ = parse_monomials(s, "q_monomials");
    monF = parse_monomials(s, "F_monomials");
    vector<int> q = parse_int_list_after(s, "q");
    vector<int> F = parse_int_list_after(s, "F");
    fill_binoms();
    if ((int)q.size() != (int)monQ.size() || (int)F.size() != (int)monF.size()) {
        printf("FAIL coefficient length\n");
        return 1;
    }
    for (auto& e : monQ) {
        int sm = 0;
        for (int x : e) sm += x;
        if (sm < 1 || sm > dq) {
            printf("FAIL q degree\n");
            return 1;
        }
    }
    for (auto& e : monF) {
        int sm = 0;
        for (int x : e) sm += x;
        if (sm < 1 || sm > dF) {
            printf("FAIL F degree\n");
            return 1;
        }
    }
    vector<int> zero(k, 0);
    if (q_eval(q, zero) != 0 || f_eval(F, zero) != 0) {
        printf("FAIL origin nonzero\n");
        return 1;
    }
    vector<int> wit;
    if (!box_cover(q, F, &wit)) {
        printf("FAIL common zero at");
        for (int x : wit) printf(" %d", x);
        printf("\n");
        return 1;
    }
    int N = 0;
    for (int x : n) N += x;
    printf("COVER d=%d N=%d blocks=", d, N);
    for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
    printf(" box_checked=1\n");
    return 0;
}

static vector<int> parse_blocks(const string& s) {
    vector<int> out;
    string cur;
    for (char c : s) {
        if (c == ',') {
            out.push_back(stoi(cur));
            cur.clear();
        } else
            cur.push_back(c);
    }
    if (!cur.empty()) out.push_back(stoi(cur));
    return out;
}

static vector<vector<int>> parse_supports(const string& s) {
    vector<vector<int>> out;
    string cur;
    vector<int> row;
    auto flush_num = [&]() {
        if (!cur.empty()) {
            row.push_back(stoi(cur));
            cur.clear();
        }
    };
    auto flush_row = [&]() {
        flush_num();
        if (!row.empty()) {
            out.push_back(row);
            row.clear();
        }
    };
    for (char c : s) {
        if (c == ',') flush_num();
        else if (c == ';') flush_row();
        else cur.push_back(c);
    }
    flush_row();
    return out;
}

int main(int argc, char** argv) {
    if (argc >= 3 && string(argv[1]) == "--check") return check_file(argv[2]);

    int d = -1;
    dq = dF = -1;
    u64 seed = 1;
    long iters = 20000;
    int restarts = 8;
    string outFile, family = "complete", blocksStr, supportsStr;
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--d") d = atoi(argv[++i]);
        else if (a == "--dq") dq = atoi(argv[++i]);
        else if (a == "--df") dF = atoi(argv[++i]);
        else if (a == "--blocks") blocksStr = argv[++i];
        else if (a == "--family") family = argv[++i];
        else if (a == "--supports") supportsStr = argv[++i];
        else if (a == "--sym") symmetric = true;
        else if (a == "--iters") iters = atol(argv[++i]);
        else if (a == "--restarts") restarts = atoi(argv[++i]);
        else if (a == "--seed") seed = strtoull(argv[++i], 0, 10);
        else if (a == "--out") outFile = argv[++i];
        else {
            fprintf(stderr, "unknown arg %s\n", a.c_str());
            return 2;
        }
    }
    if (d < 0 || blocksStr.empty()) {
        fprintf(stderr, "need --d and --blocks\n");
        return 2;
    }
    if (dq < 0) dq = d;
    if (dF < 0) dF = d;
    n = parse_blocks(blocksStr);
    k = (int)n.size();
    if (family == "complete") useSupports = false;
    else if (family == "uni") {
        useSupports = true;
        supports.clear();
        for (int i = 0; i < k; i++) supports.push_back({i});
    } else if (family == "support") {
        useSupports = true;
        supports = parse_supports(supportsStr);
        for (int i = 0; i < k; i++) supports.push_back({i});
    } else {
        fprintf(stderr, "bad family\n");
        return 2;
    }

    P2 = 1;
    while (P2 <= dq) P2 *= 2;
    P3 = 1;
    while (P3 <= dF) P3 *= 3;
    fill_binoms();
    gen_mons(dq, monQ);
    gen_mons(dF, monF);
    int MQ = (int)monQ.size(), MF = (int)monF.size();
    if (MQ == 0 || MF == 0) {
        fprintf(stderr, "no monomials\n");
        return 2;
    }
    WQ = (MQ + 63) / 64;
    NC = ipow(P2, k);
    NR = ipow(P3, k);
    if (NC > 2000000 || NR > 4000000) {
        fprintf(stderr, "residue space too large NC=%d NR=%d\n", NC, NR);
        return 2;
    }

    vector<int> orbQ, orbF;
    int nOQ = MQ, nOF = MF;
    if (symmetric) {
        build_orbits(monQ, orbQ, nOQ);
        build_orbits(monF, orbF, nOF);
    }

    qrow.assign(NC, vector<u64>(WQ, 0));
    for (int c = 0; c < NC; c++) {
        vector<int> res(k);
        int t = c;
        for (int i = 0; i < k; i++) {
            res[i] = t % P2;
            t /= P2;
        }
        for (int m = 0; m < MQ; m++) {
            int v = 1;
            for (int i = 0; i < k; i++) v &= binom2[res[i]][monQ[m][i]];
            if (v) qrow[c][m / 64] |= 1ULL << (m % 64);
        }
    }
    fval.assign(MF, vector<uint8_t>(NR, 0));
    for (int r = 0; r < NR; r++) {
        vector<int> res(k);
        int t = r;
        for (int i = 0; i < k; i++) {
            res[i] = t % P3;
            t /= P3;
        }
        for (int m = 0; m < MF; m++) {
            int v = 1;
            for (int i = 0; i < k; i++) v = v * binom3[res[i]][monF[m][i]] % 3;
            fval[m][r] = (uint8_t)v;
        }
    }

    vector<vector<char>> seen(NR, vector<char>(NC, 0));
    clsOf.assign(NR, {});
    vector<int> a(k, 0);
    while (true) {
        bool zero = true;
        for (int x : a)
            if (x) zero = false;
        if (!zero) {
            int r = 0, c = 0;
            for (int i = k - 1; i >= 0; i--) {
                r = r * P3 + a[i] % P3;
                c = c * P2 + a[i] % P2;
            }
            if (!seen[r][c]) {
                seen[r][c] = 1;
                clsOf[r].push_back(c);
            }
        }
        int i = 0;
        while (i < k && a[i] == n[i]) {
            a[i] = 0;
            i++;
        }
        if (i == k) break;
        a[i]++;
    }
    vector<int> activeR;
    for (int r = 0; r < NR; r++)
        if (!clsOf[r].empty()) activeR.push_back(r);

    mt19937_64 rng(seed);
    vector<int> order(NC);
    iota(order.begin(), order.end(), 0);

    Solver S;
    vector<int> F(MF), Ftab(NR);
    vector<char> req(NC);
    auto score = [&](bool full) -> int {
        fill(req.begin(), req.end(), 0);
        for (int r : activeR)
            if (Ftab[r] == 0)
                for (int c : clsOf[r]) req[c] = 1;
        S.reset();
        for (int c : order)
            if (req[c]) {
                S.add(qrow[c], 1);
                if (!full && S.conflicts > 1000000) break;
            }
        return S.conflicts;
    };

    auto apply_F_orbit = [&](int m, int delta) {
        if (!symmetric) {
            F[m] = (F[m] + delta) % 3;
            for (int r : activeR) Ftab[r] = (Ftab[r] + delta * fval[m][r]) % 3;
            return;
        }
        int o = orbF[m];
        for (int j = 0; j < MF; j++)
            if (orbF[j] == o) {
                F[j] = (F[j] + delta) % 3;
                for (int r : activeR) Ftab[r] = (Ftab[r] + delta * fval[j][r]) % 3;
            }
    };

    int N = 0;
    for (int x : n) N += x;
    int bestEver = INT_MAX;
    for (int rs = 0; rs < restarts; rs++) {
        shuffle(order.begin(), order.end(), rng);
        fill(F.begin(), F.end(), 0);
        if (symmetric) {
            vector<int> oval(nOF);
            for (int o = 0; o < nOF; o++) oval[o] = rng() % 3;
            for (int m = 0; m < MF; m++) F[m] = oval[orbF[m]];
        } else {
            for (int m = 0; m < MF; m++) F[m] = rng() % 3;
        }
        for (int r = 0; r < NR; r++) {
            int v = 0;
            for (int m = 0; m < MF; m++) v += F[m] * fval[m][r];
            Ftab[r] = v % 3;
        }
        int cur = score(true), best = cur;
        double T0 = 2.0, T1 = 0.05;
        for (long it = 0; it < iters && cur > 0; it++) {
            double T = T0 * pow(T1 / T0, (double)it / max(1L, iters));
            int m = rng() % MF;
            int delta = 1 + rng() % 2;
            apply_F_orbit(m, delta);
            int s = score(false);
            if (s <= cur || exp((cur - s) / T) > (double)(rng() % 1000000) / 1e6) {
                cur = s;
                if (cur < best) best = cur;
            } else {
                apply_F_orbit(m, (3 - delta) % 3);
            }
        }
        bestEver = min(bestEver, best);
        if (cur == 0) {
            score(true);
            vector<int> qfree = S.solve(MQ);
            vector<int> q = qfree;
            if (symmetric) {
                // Project onto invariant q by majority / first orbit representative,
                // then repair by resolving if needed. Safer: rebuild GE with orbit-tied columns.
                // Tie coefficients: set every orbit to the value of its first monomial,
                // then check. If that fails, keep the free solution only when it is
                // already invariant.
                vector<int> tied(MQ, 0);
                vector<int> seenO(nOQ, 0), valO(nOQ, 0);
                bool already = true;
                for (int m = 0; m < MQ; m++) {
                    int o = orbQ[m];
                    if (!seenO[o]) {
                        seenO[o] = 1;
                        valO[o] = qfree[m];
                    } else if (valO[o] != qfree[m])
                        already = false;
                    tied[m] = valO[o];
                }
                if (already || box_cover(tied, F, nullptr)) q = tied;
                else {
                    // fall back: search invariant q by GE on orbit variables
                    int W = (nOQ + 63) / 64;
                    vector<vector<u64>> rows;
                    vector<int> rhs;
                    fill(req.begin(), req.end(), 0);
                    for (int r : activeR)
                        if (Ftab[r] == 0)
                            for (int c : clsOf[r]) req[c] = 1;
                    for (int c = 0; c < NC; c++)
                        if (req[c]) {
                            vector<u64> row(W, 0);
                            for (int m = 0; m < MQ; m++)
                                if ((qrow[c][m / 64] >> (m % 64)) & 1)
                                    row[orbQ[m] / 64] ^= 1ULL << (orbQ[m] % 64);
                            rows.push_back(row);
                            rhs.push_back(1);
                        }
                    // Gaussian elimination
                    int R = (int)rows.size();
                    vector<int> where(nOQ, -1);
                    int rank = 0;
                    bool bad = false;
                    for (int col = 0; col < nOQ && rank < R; col++) {
                        int sel = -1;
                        for (int i = rank; i < R; i++)
                            if ((rows[i][col / 64] >> (col % 64)) & 1) {
                                sel = i;
                                break;
                            }
                        if (sel < 0) continue;
                        swap(rows[sel], rows[rank]);
                        swap(rhs[sel], rhs[rank]);
                        where[col] = rank;
                        for (int i = 0; i < R; i++)
                            if (i != rank && ((rows[i][col / 64] >> (col % 64)) & 1)) {
                                for (int w = 0; w < W; w++) rows[i][w] ^= rows[rank][w];
                                rhs[i] ^= rhs[rank];
                            }
                        rank++;
                    }
                    for (int i = 0; i < R; i++) {
                        bool z = true;
                        for (int w = 0; w < W; w++)
                            if (rows[i][w]) z = false;
                        if (z && rhs[i]) bad = true;
                    }
                    if (bad) {
                        cur = 1;
                        continue;
                    }
                    vector<int> oq(nOQ, 0);
                    for (int col = 0; col < nOQ; col++)
                        if (where[col] != -1) oq[col] = rhs[where[col]];
                    for (int m = 0; m < MQ; m++) q[m] = oq[orbQ[m]];
                }
            }
            bool ok = box_cover(q, F, nullptr);
            printf("FOUND d=%d dq=%d dF=%d k=%d N=%d MQ=%d MF=%d family=%s sym=%d restart=%d selfcheck=%s shape=",
                   d, dq, dF, k, N, MQ, MF, family.c_str(), (int)symmetric, rs, ok ? "ok" : "BAD");
            for (int x : n) printf("%d,", x);
            printf("\n");
            if (!outFile.empty() && ok) write_json(outFile, d, q, F);
            return ok ? 0 : 3;
        }
    }
    printf("NOTFOUND d=%d k=%d N=%d MQ=%d MF=%d family=%s sym=%d best_conflicts=%d shape=",
           d, k, N, MQ, MF, family.c_str(), (int)symmetric, bestEver);
    for (int x : n) printf("%d,", x);
    printf("\n");
    return 1;
}
