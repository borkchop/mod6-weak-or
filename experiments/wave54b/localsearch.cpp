// Direct escape-count local search for support-restricted block-weight pairs.
// Incremental updates: flipping one coefficient only touches points where that
// monomial is nonzero.
//
// Usage:
//   localsearch --d D --blocks n1,n2,... --family complete|uni|support
//               [--supports "..."] [--steps S] [--restarts R] [--seed Z]
//               [--out FILE] [--dq DQ] [--df DF]

#include <bits/stdc++.h>
using namespace std;

static int k, dq, dF;
static vector<int> n;
static vector<vector<int>> supports;
static bool useSupports = false;
static int binom2[128][32], binom3[128][32];

static void fill_binoms() {
    memset(binom2, 0, sizeof binom2);
    memset(binom3, 0, sizeof binom3);
    for (int a = 0; a < 128; a++) {
        binom2[a][0] = binom3[a][0] = 1;
        for (int b = 1; b < 32; b++) {
            if (b > a) continue;
            binom2[a][b] = (binom2[a - 1][b - 1] + binom2[a - 1][b]) & 1;
            binom3[a][b] = (binom3[a - 1][b - 1] + binom3[a - 1][b]) % 3;
        }
    }
}

static bool support_ok(const vector<int>& e) {
    if (!useSupports) return true;
    for (const auto& S : supports) {
        bool ok = true;
        for (int i = 0; i < k; i++)
            if (e[i] && find(S.begin(), S.end(), i) == S.end()) {
                ok = false;
                break;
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
        int mx = min(left, n[i]);
        for (int v = 0; v <= mx; v++) {
            e[i] = v;
            rec(i + 1, left - v);
        }
        e[i] = 0;
    };
    rec(0, d);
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

static void write_json(const string& path, int d, const vector<vector<int>>& MQ,
                       const vector<vector<int>>& MF, const vector<int>& q,
                       const vector<int>& F) {
    FILE* f = fopen(path.c_str(), "w");
    int N = 0;
    for (int x : n) N += x;
    fprintf(f, "{\n  \"degree\": %d,\n  \"dq\": %d,\n  \"dF\": %d,\n  \"blocks\": [", d, dq, dF);
    for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", n[i]);
    fprintf(f, "],\n  \"N\": %d,\n  \"q_monomials\": [", N);
    for (size_t m = 0; m < MQ.size(); m++) {
        fprintf(f, "%s[", m ? ", " : "");
        for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", MQ[m][i]);
        fprintf(f, "]");
    }
    fprintf(f, "],\n  \"q\": [");
    for (size_t m = 0; m < MQ.size(); m++) fprintf(f, "%s%d", m ? ", " : "", q[m]);
    fprintf(f, "],\n  \"F_monomials\": [");
    for (size_t m = 0; m < MF.size(); m++) {
        fprintf(f, "%s[", m ? ", " : "");
        for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", MF[m][i]);
        fprintf(f, "]");
    }
    fprintf(f, "],\n  \"F\": [");
    for (size_t m = 0; m < MF.size(); m++) fprintf(f, "%s%d", m ? ", " : "", F[m]);
    fprintf(f, "]\n}\n");
    fclose(f);
}

int main(int argc, char** argv) {
    int d = -1;
    dq = dF = -1;
    long steps = 200000;
    int restarts = 20;
    uint64_t seed = 1;
    string family = "complete", blocksStr, supportsStr, outFile;
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--d") d = atoi(argv[++i]);
        else if (a == "--dq") dq = atoi(argv[++i]);
        else if (a == "--df") dF = atoi(argv[++i]);
        else if (a == "--blocks") blocksStr = argv[++i];
        else if (a == "--family") family = argv[++i];
        else if (a == "--supports") supportsStr = argv[++i];
        else if (a == "--steps") steps = atol(argv[++i]);
        else if (a == "--restarts") restarts = atoi(argv[++i]);
        else if (a == "--seed") seed = strtoull(argv[++i], 0, 10);
        else if (a == "--out") outFile = argv[++i];
        else {
            fprintf(stderr, "unknown %s\n", a.c_str());
            return 2;
        }
    }
    if (d < 0 || blocksStr.empty()) return 2;
    if (dq < 0) dq = d;
    if (dF < 0) dF = d;
    n = parse_blocks(blocksStr);
    k = (int)n.size();
    if (family == "complete") useSupports = false;
    else if (family == "uni") {
        useSupports = true;
        for (int i = 0; i < k; i++) supports.push_back({i});
    } else if (family == "support") {
        useSupports = true;
        supports = parse_supports(supportsStr);
        for (int i = 0; i < k; i++) supports.push_back({i});
    }
    fill_binoms();
    vector<vector<int>> MQ, MF;
    gen_mons(dq, MQ);
    gen_mons(dF, MF);

    // enumerate nonzero box points
    vector<vector<uint8_t>> pts;
    vector<uint8_t> a(k, 0);
    while (true) {
        bool z = true;
        for (int x : a)
            if (x) z = false;
        if (!z) pts.push_back(a);
        int i = 0;
        while (i < k && a[i] == n[i]) {
            a[i] = 0;
            i++;
        }
        if (i == k) break;
        a[i]++;
    }
    int P = (int)pts.size();
    if (P > 80000000) {
        fprintf(stderr, "box too large P=%d\n", P);
        return 2;
    }

    // incidence lists
    vector<vector<int>> qhit(MQ.size()), fhit(MF.size());
    vector<vector<uint8_t>> fval(MF.size());
    for (size_t m = 0; m < MQ.size(); m++) {
        for (int p = 0; p < P; p++) {
            int v = 1;
            for (int i = 0; i < k && v; i++) v &= binom2[pts[p][i]][MQ[m][i]];
            if (v) qhit[m].push_back(p);
        }
    }
    for (size_t m = 0; m < MF.size(); m++) {
        for (int p = 0; p < P; p++) {
            int v = 1;
            for (int i = 0; i < k; i++) v = v * binom3[pts[p][i]][MF[m][i]] % 3;
            if (v) {
                fhit[m].push_back(p);
                fval[m].push_back((uint8_t)v);
            }
        }
    }

    mt19937_64 rng(seed);
    vector<uint8_t> qv(P), fv(P);
    vector<int> q(MQ.size()), F(MF.size());
    auto rebuild = [&]() {
        fill(qv.begin(), qv.end(), 0);
        fill(fv.begin(), fv.end(), 0);
        for (size_t m = 0; m < MQ.size(); m++)
            if (q[m])
                for (int p : qhit[m]) qv[p] ^= 1;
        for (size_t m = 0; m < MF.size(); m++)
            if (F[m])
                for (size_t t = 0; t < fhit[m].size(); t++)
                    fv[fhit[m][t]] = (fv[fhit[m][t]] + F[m] * fval[m][t]) % 3;
    };
    auto escapes = [&]() {
        int e = 0;
        for (int p = 0; p < P; p++)
            if (!qv[p] && !fv[p]) e++;
        return e;
    };
    auto flip_q = [&](int m) {
        q[m] ^= 1;
        for (int p : qhit[m]) qv[p] ^= 1;
    };
    auto add_F = [&](int m, int delta) {
        F[m] = (F[m] + delta) % 3;
        for (size_t t = 0; t < fhit[m].size(); t++) {
            int p = fhit[m][t];
            fv[p] = (fv[p] + delta * fval[m][t]) % 3;
        }
    };

    int bestEver = P + 1;
    vector<int> bestQ, bestF;
    int N = 0;
    for (int x : n) N += x;

    for (int rs = 0; rs < restarts; rs++) {
        for (size_t m = 0; m < MQ.size(); m++) q[m] = rng() & 1;
        for (size_t m = 0; m < MF.size(); m++) F[m] = rng() % 3;
        rebuild();
        int cur = escapes();
        int best = cur;
        double T0 = 3.0, T1 = 0.01;
        for (long it = 0; it < steps && cur > 0; it++) {
            double T = T0 * pow(T1 / T0, (double)it / max(1L, steps));
            // focused move: with 50% pick an escaped point and a monomial that hits it
            bool useF = rng() & 1;
            int m;
            if ((rng() % 100) < 50) {
                int tries = 0, p = -1;
                while (tries++ < 40) {
                    int cand = rng() % P;
                    if (!qv[cand] && !fv[cand]) {
                        p = cand;
                        break;
                    }
                }
                if (p < 0) {
                    useF = rng() & 1;
                    m = useF ? (int)(rng() % MF.size()) : (int)(rng() % MQ.size());
                } else if (useF) {
                    // choose a monomial hitting p
                    m = rng() % MF.size();
                    for (int t = 0; t < 12; t++) {
                        int cand = rng() % MF.size();
                        int v = 1;
                        for (int i = 0; i < k; i++) v = v * binom3[pts[p][i]][MF[cand][i]] % 3;
                        if (v) {
                            m = cand;
                            break;
                        }
                    }
                } else {
                    m = rng() % MQ.size();
                    for (int t = 0; t < 12; t++) {
                        int cand = rng() % MQ.size();
                        int v = 1;
                        for (int i = 0; i < k && v; i++) v &= binom2[pts[p][i]][MQ[cand][i]];
                        if (v) {
                            m = cand;
                            break;
                        }
                    }
                }
            } else {
                m = useF ? (int)(rng() % MF.size()) : (int)(rng() % MQ.size());
            }
            int delta = 1 + rng() % 2;
            if (useF) add_F(m, delta);
            else flip_q(m);
            int nxt = escapes();
            if (nxt <= cur || exp((cur - nxt) / T) > (double)(rng() % 1000000) / 1e6) {
                cur = nxt;
                if (cur < best) best = cur;
            } else {
                if (useF) add_F(m, (3 - delta) % 3);
                else flip_q(m);
            }
        }
        bestEver = min(bestEver, best);
        if (cur == 0) {
            printf("FOUND d=%d N=%d escapes=0 restart=%d MQ=%zu MF=%zu P=%d blocks=", d, N, rs,
                   MQ.size(), MF.size(), P);
            for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
            printf(" family=%s\n", family.c_str());
            if (!outFile.empty()) write_json(outFile, d, MQ, MF, q, F);
            return 0;
        }
        if (best < bestEver + 1) {
            bestQ = q;
            bestF = F;
        }
    }
    printf("NOTFOUND d=%d N=%d best_escapes=%d MQ=%zu MF=%zu P=%d blocks=", d, N, bestEver,
           MQ.size(), MF.size(), P);
    for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
    printf(" family=%s\n", family.c_str());
    return 1;
}
