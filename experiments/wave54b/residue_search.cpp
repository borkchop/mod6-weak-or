// Residue-pair GE annealer for larger block counts.
// Enumerates the weight box once, stores unique occurring (q-residue, F-residue)
// pairs, then anneals F and solves q by Gaussian elimination over F_2.
//
// Usage similar to engine, but scales to b=7..9 when the box fits in memory.

#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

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

static uint64_t pack(const vector<int>& a, int P) {
    uint64_t x = 0;
    for (int i = k - 1; i >= 0; i--) x = x * P + (a[i] % P);
    return x;
}

int main(int argc, char** argv) {
    int d = -1;
    dq = dF = -1;
    long iters = 4000;
    int restarts = 6;
    uint64_t seed = 1;
    string family = "support", blocksStr, supportsStr, outFile;
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--d") d = atoi(argv[++i]);
        else if (a == "--dq") dq = atoi(argv[++i]);
        else if (a == "--df") dF = atoi(argv[++i]);
        else if (a == "--blocks") blocksStr = argv[++i];
        else if (a == "--family") family = argv[++i];
        else if (a == "--supports") supportsStr = argv[++i];
        else if (a == "--iters") iters = atol(argv[++i]);
        else if (a == "--restarts") restarts = atoi(argv[++i]);
        else if (a == "--seed") seed = strtoull(argv[++i], 0, 10);
        else if (a == "--out") outFile = argv[++i];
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
    } else {
        useSupports = true;
        supports = parse_supports(supportsStr);
        for (int i = 0; i < k; i++) supports.push_back({i});
    }
    P2 = 1;
    while (P2 <= dq) P2 *= 2;
    P3 = 1;
    while (P3 <= dF) P3 *= 3;
    fill_binoms();
    vector<vector<int>> MQ, MF;
    gen_mons(dq, MQ);
    gen_mons(dF, MF);
    int MQsz = MQ.size(), MFsz = MF.size();
    int WQ = (MQsz + 63) / 64;

    // unique pairs
    unordered_map<uint64_t, int> qid, fid;
    vector<vector<int>> qres, fres;
    vector<pair<int, int>> pairs;
    vector<int> a(k, 0);
    long box = 0;
    while (true) {
        bool z = true;
        for (int x : a)
            if (x) z = false;
        if (!z) {
            uint64_t cq = pack(a, P2), cf = pack(a, P3);
            if (!qid.count(cq)) {
                qid[cq] = qres.size();
                vector<int> r(k);
                for (int i = 0; i < k; i++) r[i] = a[i] % P2;
                qres.push_back(r);
            }
            if (!fid.count(cf)) {
                fid[cf] = fres.size();
                vector<int> r(k);
                for (int i = 0; i < k; i++) r[i] = a[i] % P3;
                fres.push_back(r);
            }
            pairs.push_back({qid[cq], fid[cf]});
            box++;
        }
        int i = 0;
        while (i < k && a[i] == n[i]) {
            a[i] = 0;
            i++;
        }
        if (i == k) break;
        a[i]++;
    }
    sort(pairs.begin(), pairs.end());
    pairs.erase(unique(pairs.begin(), pairs.end()), pairs.end());

    int NQ = qres.size(), NF = fres.size();
    vector<vector<u64>> qrow(NQ, vector<u64>(WQ, 0));
    for (int c = 0; c < NQ; c++)
        for (int m = 0; m < MQsz; m++) {
            int v = 1;
            for (int i = 0; i < k && v; i++) v &= binom2[qres[c][i]][MQ[m][i]];
            if (v) qrow[c][m / 64] |= 1ULL << (m % 64);
        }
    vector<vector<uint8_t>> fval(MFsz, vector<uint8_t>(NF));
    for (int m = 0; m < MFsz; m++)
        for (int r = 0; r < NF; r++) {
            int v = 1;
            for (int i = 0; i < k; i++) v = v * binom3[fres[r][i]][MF[m][i]] % 3;
            fval[m][r] = v;
        }
    vector<vector<int>> clsOf(NF);
    for (auto [c, r] : pairs) clsOf[r].push_back(c);

    mt19937_64 rng(seed);
    vector<int> F(MFsz), Ftab(NF);
    vector<char> req(NQ);
    vector<vector<u64>> basis(64 * WQ, vector<u64>(WQ));
    vector<int> have(64 * WQ), rhs(64 * WQ);

    auto conflicts = [&]() {
        fill(req.begin(), req.end(), 0);
        for (int r = 0; r < NF; r++)
            if (Ftab[r] == 0)
                for (int c : clsOf[r]) req[c] = 1;
        fill(have.begin(), have.end(), 0);
        int conf = 0;
        vector<u64> row(WQ);
        for (int c = 0; c < NQ; c++)
            if (req[c]) {
                row = qrow[c];
                int b = 1;
                bool placed = false;
                for (int w = WQ - 1; w >= 0 && !placed; w--) {
                    while (row[w]) {
                        int h = 63 - __builtin_clzll(row[w]) + 64 * w;
                        if (!have[h]) {
                            basis[h] = row;
                            rhs[h] = b;
                            have[h] = 1;
                            placed = true;
                            break;
                        }
                        for (int x = 0; x <= w; x++) row[x] ^= basis[h][x];
                        b ^= rhs[h];
                    }
                }
                if (!placed && b) conf++;
            }
        return conf;
    };
    auto rebuildF = [&]() {
        for (int r = 0; r < NF; r++) {
            int v = 0;
            for (int m = 0; m < MFsz; m++) v += F[m] * fval[m][r];
            Ftab[r] = v % 3;
        }
    };

    int N = 0;
    for (int x : n) N += x;
    int bestEver = INT_MAX;
    for (int rs = 0; rs < restarts; rs++) {
        for (int m = 0; m < MFsz; m++) F[m] = rng() % 3;
        rebuildF();
        int cur = conflicts(), best = cur;
        double T0 = 2.0, T1 = 0.05;
        for (long it = 0; it < iters && cur > 0; it++) {
            double T = T0 * pow(T1 / T0, (double)it / max(1L, iters));
            int m = rng() % MFsz;
            int delta = 1 + rng() % 2;
            F[m] = (F[m] + delta) % 3;
            for (int r = 0; r < NF; r++) Ftab[r] = (Ftab[r] + delta * fval[m][r]) % 3;
            int s = conflicts();
            if (s <= cur || exp((cur - s) / T) > (double)(rng() % 1000000) / 1e6) {
                cur = s;
                best = min(best, cur);
            } else {
                int back = (3 - delta) % 3;
                F[m] = (F[m] + back) % 3;
                for (int r = 0; r < NF; r++) Ftab[r] = (Ftab[r] + back * fval[m][r]) % 3;
            }
        }
        bestEver = min(bestEver, best);
        if (cur == 0) {
            // solve q
            conflicts();
            vector<int> q(MQsz, 0);
            for (int h = 0; h < 64 * WQ; h++)
                if (have[h]) {
                    int b = rhs[h];
                    for (int j = 0; j < h; j++)
                        if ((basis[h][j / 64] >> (j % 64)) & 1) b ^= q[j];
                    q[h] = b;
                }
            // self-check box
            bool ok = true;
            a.assign(k, 0);
            while (true) {
                bool z = true;
                for (int x : a)
                    if (x) z = false;
                if (!z) {
                    int qv = 0, fv = 0;
                    for (int m = 0; m < MQsz; m++)
                        if (q[m]) {
                            int t = 1;
                            for (int i = 0; i < k && t; i++) t &= binom2[a[i]][MQ[m][i]];
                            qv ^= t;
                        }
                    for (int m = 0; m < MFsz; m++)
                        if (F[m]) {
                            int t = F[m];
                            for (int i = 0; i < k; i++) t = t * binom3[a[i]][MF[m][i]] % 3;
                            fv += t;
                        }
                    if (qv == 0 && fv % 3 == 0) {
                        ok = false;
                        break;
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
            printf("FOUND d=%d N=%d MQ=%d MF=%d pairs=%zu NQ=%d NF=%d selfcheck=%s blocks=", d, N,
                   MQsz, MFsz, pairs.size(), NQ, NF, ok ? "ok" : "BAD");
            for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
            printf("\n");
            if (!outFile.empty() && ok) {
                FILE* f = fopen(outFile.c_str(), "w");
                fprintf(f, "{\n  \"degree\": %d,\n  \"dq\": %d,\n  \"dF\": %d,\n  \"blocks\": [", d, dq,
                        dF);
                for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", n[i]);
                fprintf(f, "],\n  \"N\": %d,\n  \"q_monomials\": [", N);
                for (int m = 0; m < MQsz; m++) {
                    fprintf(f, "%s[", m ? ", " : "");
                    for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", MQ[m][i]);
                    fprintf(f, "]");
                }
                fprintf(f, "],\n  \"q\": [");
                for (int m = 0; m < MQsz; m++) fprintf(f, "%s%d", m ? ", " : "", q[m]);
                fprintf(f, "],\n  \"F_monomials\": [");
                for (int m = 0; m < MFsz; m++) {
                    fprintf(f, "%s[", m ? ", " : "");
                    for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", MF[m][i]);
                    fprintf(f, "]");
                }
                fprintf(f, "],\n  \"F\": [");
                for (int m = 0; m < MFsz; m++) fprintf(f, "%s%d", m ? ", " : "", F[m]);
                fprintf(f, "]\n}\n");
                fclose(f);
            }
            return ok ? 0 : 3;
        }
    }
    printf("NOTFOUND d=%d N=%d best_conflicts=%d MQ=%d MF=%d pairs=%zu blocks=", d, N, bestEver, MQsz,
           MFsz, pairs.size());
    for (int i = 0; i < k; i++) printf("%s%d", i ? "," : "", n[i]);
    printf("\n");
    return 1;
}
