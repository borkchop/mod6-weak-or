// Exact SAT decision for support-restricted block-weight weak-OR pairs.
// Writes DIMACS, runs cadical, reconstructs a witness, and self-checks the box.
//
// Usage:
//   sat_decide --d D --blocks n1,n2,... --family complete|uni|support
//              [--supports "0,1;1,2"] [--dq DQ] [--df DF]
//              [--timeout SEC] [--out FILE] [--cadical PATH] [--cnf FILE]
//
// Prints SAT / UNSAT / UNKNOWN.

#include <bits/stdc++.h>
using namespace std;

static int k, dq, dF, P2, P3;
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

static int bprod2(const vector<int>& a, const vector<int>& e) {
    int v = 1;
    for (int i = 0; i < k && v; i++) v &= binom2[a[i]][e[i]];
    return v;
}
static int bprod3(const vector<int>& a, const vector<int>& e) {
    int v = 1;
    for (int i = 0; i < k; i++) v = v * binom3[a[i]][e[i]] % 3;
    return v;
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

struct Cnf {
    FILE* f;
    int nv = 0;
    long ncls = 0;
    vector<string> buf;
    int newv() { return ++nv; }
    void add(const vector<int>& c) {
        string s;
        for (int x : c) {
            s += to_string(x);
            s += ' ';
        }
        s += "0\n";
        buf.push_back(s);
        ncls++;
        if (buf.size() >= 100000) flush();
    }
    void flush() {
        for (auto& s : buf) fputs(s.c_str(), f);
        buf.clear();
    }
};

int main(int argc, char** argv) {
    int d = -1;
    dq = dF = -1;
    int timeout = 0;
    string family = "complete", blocksStr, supportsStr, outFile, cnfFile;
    string cadical = "/tmp/kissat_bin";
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--d") d = atoi(argv[++i]);
        else if (a == "--dq") dq = atoi(argv[++i]);
        else if (a == "--df") dF = atoi(argv[++i]);
        else if (a == "--blocks") blocksStr = argv[++i];
        else if (a == "--family") family = argv[++i];
        else if (a == "--supports") supportsStr = argv[++i];
        else if (a == "--timeout") timeout = atoi(argv[++i]);
        else if (a == "--out") outFile = argv[++i];
        else if (a == "--cnf") cnfFile = argv[++i];
        else if (a == "--cadical") cadical = argv[++i];
        else {
            fprintf(stderr, "unknown %s\n", a.c_str());
            return 2;
        }
    }
    if (d < 0 || blocksStr.empty()) {
        fprintf(stderr, "need --d --blocks\n");
        return 2;
    }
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
    } else {
        fprintf(stderr, "bad family\n");
        return 2;
    }
    P2 = 1;
    while (P2 <= dq) P2 *= 2;
    P3 = 1;
    while (P3 <= dF) P3 *= 3;
    fill_binoms();
    vector<vector<int>> MQ, MF;
    gen_mons(dq, MQ);
    gen_mons(dF, MF);

    // occurring residue pairs
    set<pair<vector<int>, vector<int>>> pairs;
    vector<int> a(k, 0);
    while (true) {
        bool z = true;
        for (int x : a)
            if (x) z = false;
        if (!z) {
            vector<int> c(k), r(k);
            for (int i = 0; i < k; i++) {
                c[i] = a[i] % P2;
                r[i] = a[i] % P3;
            }
            pairs.insert({c, r});
        }
        int i = 0;
        while (i < k && a[i] == n[i]) {
            a[i] = 0;
            i++;
        }
        if (i == k) break;
        a[i]++;
    }
    set<vector<int>> qset, fset;
    for (auto& pr : pairs) {
        qset.insert(pr.first);
        fset.insert(pr.second);
    }
    vector<vector<int>> qcls(qset.begin(), qset.end());
    vector<vector<int>> fres(fset.begin(), fset.end());

    string tmpcnf = cnfFile.empty() ? string("/tmp/wave54b_") + to_string(getpid()) + ".cnf" : cnfFile;
    string tmpout = string("/tmp/wave54b_") + to_string(getpid()) + ".out";

    // We write a placeholder header, then clauses, then rewrite header.
    FILE* cf = fopen(tmpcnf.c_str(), "w");
    fprintf(cf, "p cnf %012d %012d\n", 0, 0);  // patched later
    Cnf cnf{cf};

    int TRUE = cnf.newv();
    cnf.add({TRUE});
    vector<int> xq(MQ.size());
    for (size_t m = 0; m < MQ.size(); m++) xq[m] = cnf.newv();
    vector<array<int, 3>> fv(MF.size());
    for (size_t m = 0; m < MF.size(); m++) {
        for (int u = 0; u < 3; u++) fv[m][u] = cnf.newv();
        cnf.add({fv[m][0], fv[m][1], fv[m][2]});
        cnf.add({-fv[m][0], -fv[m][1]});
        cnf.add({-fv[m][0], -fv[m][2]});
        cnf.add({-fv[m][1], -fv[m][2]});
    }

    map<vector<int>, int> Qv;
    for (auto& c : qcls) {
        int acc = -TRUE;
        for (size_t m = 0; m < MQ.size(); m++) {
            if (!bprod2(c, MQ[m])) continue;
            int y = cnf.newv();
            int A = acc, B = xq[m];
            cnf.add({-y, A, B});
            cnf.add({-y, -A, -B});
            cnf.add({y, -A, B});
            cnf.add({y, A, -B});
            acc = y;
        }
        Qv[c] = acc;
    }

    map<vector<int>, int> Zv;
    for (auto& r : fres) {
        int st[3] = {TRUE, -TRUE, -TRUE};
        for (size_t m = 0; m < MF.size(); m++) {
            int v = bprod3(r, MF[m]);
            if (!v) continue;
            int ns[3] = {cnf.newv(), cnf.newv(), cnf.newv()};
            for (int s = 0; s < 3; s++)
                for (int val = 0; val < 3; val++) {
                    int t = (s + v * val) % 3;
                    cnf.add({-st[s], -fv[m][val], ns[t]});
                }
            for (int t = 0; t < 3; t++) {
                vector<int> cl = {-ns[t]};
                for (int s = 0; s < 3; s++)
                    for (int val = 0; val < 3; val++)
                        if ((s + v * val) % 3 == t) {
                            int g = cnf.newv();
                            cnf.add({-g, st[s]});
                            cnf.add({-g, fv[m][val]});
                            cl.push_back(g);
                        }
                cnf.add(cl);
            }
            st[0] = ns[0];
            st[1] = ns[1];
            st[2] = ns[2];
        }
        Zv[r] = st[0];
    }
    for (auto& pr : pairs) cnf.add({Qv[pr.first], -Zv[pr.second]});
    cnf.flush();
    fclose(cf);

    // patch header
    {
        fstream io(tmpcnf, ios::in | ios::out);
        char hdr[64];
        snprintf(hdr, sizeof hdr, "p cnf %012d %012ld\n", cnf.nv, cnf.ncls);
        io.seekp(0);
        io.write(hdr, strlen(hdr));
    }

    string cmd = cadical;
    if (timeout > 0) {
        if (cadical.find("kissat") != string::npos) cmd += " --time=" + to_string(timeout);
        else cmd += " -t " + to_string(timeout);
    }
    cmd += " " + tmpcnf + " > " + tmpout + " 2>/dev/null";
    int rc = system(cmd.c_str());
    (void)rc;
    ifstream in(tmpout);
    string line, status = "UNKNOWN";
    vector<int> model;
    while (getline(in, line)) {
        if (line.rfind("s SATISFIABLE", 0) == 0) status = "SAT";
        else if (line.rfind("s UNSATISFIABLE", 0) == 0) status = "UNSAT";
        else if (line.rfind("s UNKNOWN", 0) == 0) status = "UNKNOWN";
        else if (!line.empty() && line[0] == 'v') {
            stringstream ss(line.substr(1));
            int lit;
            while (ss >> lit)
                if (lit) model.push_back(lit);
        }
    }
    int N = 0;
    for (int x : n) N += x;
    if (status != "SAT") {
        printf("%s d=%d N=%d MQ=%zu MF=%zu vars=%d clauses=%ld blocks=", status.c_str(), d, N,
               MQ.size(), MF.size(), cnf.nv, cnf.ncls);
        for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
        printf(" family=%s\n", family.c_str());
        if (cnfFile.empty()) remove(tmpcnf.c_str());
        remove(tmpout.c_str());
        return status == "UNSAT" ? 1 : 2;
    }
    unordered_set<int> pos(model.begin(), model.end());
    vector<int> q(MQ.size()), F(MF.size());
    for (size_t m = 0; m < MQ.size(); m++) q[m] = pos.count(xq[m]) ? 1 : 0;
    for (size_t m = 0; m < MF.size(); m++) {
        int val = -1;
        for (int u = 0; u < 3; u++)
            if (pos.count(fv[m][u])) val = u;
        if (val < 0) {
            fprintf(stderr, "model missing F value\n");
            return 3;
        }
        F[m] = val;
    }
    // self-check
    a.assign(k, 0);
    while (true) {
        bool z = true;
        for (int x : a)
            if (x) z = false;
        if (!z) {
            int qv = 0, fvsum = 0;
            for (size_t m = 0; m < MQ.size(); m++)
                if (q[m]) qv ^= bprod2(a, MQ[m]);
            for (size_t m = 0; m < MF.size(); m++)
                if (F[m]) fvsum += F[m] * bprod3(a, MF[m]);
            if (qv == 0 && fvsum % 3 == 0) {
                fprintf(stderr, "bad witness\n");
                return 3;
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
    printf("SAT d=%d N=%d MQ=%zu MF=%zu vars=%d clauses=%ld selfcheck=ok blocks=", d, N, MQ.size(),
           MF.size(), cnf.nv, cnf.ncls);
    for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
    printf(" family=%s\n", family.c_str());
    if (!outFile.empty()) {
        FILE* f = fopen(outFile.c_str(), "w");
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
    if (cnfFile.empty()) remove(tmpcnf.c_str());
    remove(tmpout.c_str());
    return 0;
}
