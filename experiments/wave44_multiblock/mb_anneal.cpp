// Block-symmetric weak-OR annealer.
//
// Points are split into k blocks of sizes n_1..n_k. q (over F_2) and F (over
// F_3) are block-symmetric: each is a combination of
//   prod_i binom(a_i, e_i),  1 <= sum e_i <= d,
// where a_i is the number of chosen points in block i. A weak-OR pair needs
// q(a) != 0 or F(a) != 0 for every a != 0 in the box prod [0, n_i].
//
// By Lucas, binom(a, e) mod 2 depends only on a mod P2 (least power of 2 > d)
// and mod 3 only on a mod P3 (least power of 3 > d). We anneal over F. For a
// fixed F, q must equal 1 on every q-residue class hit by a nonzero zero of F;
// that is a linear system over F_2, solved by elimination. The annealing
// score is the number of inconsistent rows met in a fixed order (0 iff q
// exists).
//
// Usage: mb_anneal d n_1 ... n_k [--seed S] [--iters I] [--restarts R]
//        [--dq DQ] [--df DF] [--out FILE]
// Output on success: a JSON witness with monomials, q, F.

#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;

static int k, dq, dF, P2, P3;
static vector<int> n;
static vector<vector<int>> monQ, monF;
static int WQ;                       // words per q-row
static vector<vector<u64>> qrow;     // per q-class
static vector<vector<uint8_t>> fval; // fval[m][r]
static int NR, NC;                   // #F residues, #q classes
static vector<vector<int>> clsOf;    // clsOf[r] = q-classes of nonzero box points with F-residue r
static int binom2[64][64], binom3[64][64];

static void gen_mons(int d, vector<vector<int>>& out) {
    vector<int> e(k, 0);
    function<void(int, int)> rec = [&](int i, int left) {
        if (i == k) {
            int s = 0;
            for (int x : e) s += x;
            if (s >= 1) out.push_back(e);
            return;
        }
        for (int v = 0; v <= left; v++) { e[i] = v; rec(i + 1, left - v); }
        e[i] = 0;
    };
    rec(0, d);
}

static int ipow(int b, int e) { int r = 1; while (e--) r *= b; return r; }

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
                if (!have[h]) { basis[h] = r; rhs[h] = b; have[h] = 1; return; }
                for (int x = 0; x <= w; x++) r[x] ^= basis[h][x];
                b ^= rhs[h];
            }
        }
        if (b) conflicts++;
    }
    vector<int> solve() {
        int M = monQ.size();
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

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage\n"); return 2; }
    int d = atoi(argv[1]);
    dq = dF = d;
    u64 seed = 1;
    long iters = 200000;
    int restarts = 20;
    string outFile;
    for (int i = 2; i < argc; i++) {
        string a = argv[i];
        if (a == "--seed") seed = strtoull(argv[++i], 0, 10);
        else if (a == "--iters") iters = atol(argv[++i]);
        else if (a == "--restarts") restarts = atoi(argv[++i]);
        else if (a == "--dq") dq = atoi(argv[++i]);
        else if (a == "--df") dF = atoi(argv[++i]);
        else if (a == "--out") outFile = argv[++i];
        else n.push_back(atoi(a.c_str()));
    }
    k = n.size();
    P2 = 1; while (P2 <= dq) P2 *= 2;
    P3 = 1; while (P3 <= dF) P3 *= 3;
    for (int a = 0; a < 64; a++)
        for (int b = 0; b < 64; b++) {
            if (b > a) { binom2[a][b] = binom3[a][b] = 0; continue; }
            if (b == 0 || b == a) { binom2[a][b] = binom3[a][b] = 1; continue; }
            binom2[a][b] = (binom2[a - 1][b - 1] + binom2[a - 1][b]) % 2;
            binom3[a][b] = (binom3[a - 1][b - 1] + binom3[a - 1][b]) % 3;
        }
    gen_mons(dq, monQ);
    gen_mons(dF, monF);
    int MQ = monQ.size(), MF = monF.size();
    WQ = (MQ + 63) / 64;
    NC = ipow(P2, k);
    NR = ipow(P3, k);
    qrow.assign(NC, vector<u64>(WQ, 0));
    for (int c = 0; c < NC; c++) {
        vector<int> res(k);
        int t = c;
        for (int i = 0; i < k; i++) { res[i] = t % P2; t /= P2; }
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
        for (int i = 0; i < k; i++) { res[i] = t % P3; t /= P3; }
        for (int m = 0; m < MF; m++) {
            int v = 1;
            for (int i = 0; i < k; i++) v = v * binom3[res[i]][monF[m][i]] % 3;
            fval[m][r] = v;
        }
    }
    // box enumeration
    vector<vector<char>> seen(NR, vector<char>(NC, 0));
    clsOf.assign(NR, {});
    vector<int> a(k, 0);
    long boxPts = 0;
    while (true) {
        bool zero = true;
        for (int x : a) if (x) zero = false;
        if (!zero) {
            int r = 0, c = 0;
            for (int i = k - 1; i >= 0; i--) { r = r * P3 + a[i] % P3; c = c * P2 + a[i] % P2; }
            if (!seen[r][c]) { seen[r][c] = 1; clsOf[r].push_back(c); }
            boxPts++;
        }
        int i = 0;
        while (i < k && a[i] == n[i]) { a[i] = 0; i++; }
        if (i == k) break;
        a[i]++;
    }
    vector<int> activeR;
    for (int r = 0; r < NR; r++) if (!clsOf[r].empty()) activeR.push_back(r);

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
        for (int c : order) if (req[c]) { S.add(qrow[c], 1); if (!full && S.conflicts > 1000000) break; }
        return S.conflicts;
    };
    int N = 0;
    for (int x : n) N += x;
    int bestEver = INT_MAX;
    for (int rs = 0; rs < restarts; rs++) {
        shuffle(order.begin(), order.end(), rng);
        for (int m = 0; m < MF; m++) F[m] = rng() % 3;
        for (int r = 0; r < NR; r++) {
            int v = 0;
            for (int m = 0; m < MF; m++) v += F[m] * fval[m][r];
            Ftab[r] = v % 3;
        }
        int cur = score(true), best = cur;
        double T0 = 2.0, T1 = 0.05;
        for (long it = 0; it < iters && cur > 0; it++) {
            double T = T0 * pow(T1 / T0, (double)it / iters);
            int m = rng() % MF;
            int delta = 1 + rng() % 2;
            for (int r : activeR) Ftab[r] = (Ftab[r] + delta * fval[m][r]) % 3;
            int s = score(false);
            if (s <= cur || exp((cur - s) / T) > (double)(rng() % 1000000) / 1e6) {
                cur = s;
                F[m] = (F[m] + delta) % 3;
                if (cur < best) best = cur;
            } else {
                for (int r : activeR) Ftab[r] = (Ftab[r] + 2 * delta * fval[m][r]) % 3;
            }
        }
        bestEver = min(bestEver, best);
        if (cur == 0) {
            score(true);
            vector<int> q = S.solve();
            // self-check on all box points
            vector<int> aa(k, 0);
            bool ok = true;
            while (true) {
                bool z = true;
                for (int x : aa) if (x) z = false;
                if (!z) {
                    int qv = 0, fv = 0;
                    for (int m = 0; m < MQ; m++) {
                        int v = q[m];
                        for (int i = 0; i < k && v; i++) v &= binom2[aa[i] % P2][monQ[m][i]];
                        qv ^= v;
                    }
                    for (int m = 0; m < MF; m++) {
                        int v = F[m];
                        for (int i = 0; i < k && v; i++) v = v * binom3[aa[i] % P3][monF[m][i]] % 3;
                        fv += v;
                    }
                    if (qv == 0 && fv % 3 == 0) { ok = false; break; }
                }
                int i = 0;
                while (i < k && aa[i] == n[i]) { aa[i] = 0; i++; }
                if (i == k) break;
                aa[i]++;
            }
            printf("FOUND d=%d dq=%d dF=%d k=%d N=%d shape=", d, dq, dF, k, N);
            for (int x : n) printf("%d,", x);
            printf(" restart=%d selfcheck=%s\n", rs, ok ? "ok" : "BAD");
            if (!outFile.empty()) {
                FILE* f = fopen(outFile.c_str(), "w");
                fprintf(f, "{\n  \"degree\": %d,\n  \"dq\": %d,\n  \"dF\": %d,\n  \"blocks\": [", d, dq, dF);
                for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", n[i]);
                fprintf(f, "],\n  \"N\": %d,\n  \"q_monomials\": [", N);
                for (int m = 0; m < MQ; m++) {
                    fprintf(f, "%s[", m ? ", " : "");
                    for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", monQ[m][i]);
                    fprintf(f, "]");
                }
                fprintf(f, "],\n  \"q\": [");
                for (int m = 0; m < MQ; m++) fprintf(f, "%s%d", m ? ", " : "", q[m]);
                fprintf(f, "],\n  \"F_monomials\": [");
                for (int m = 0; m < MF; m++) {
                    fprintf(f, "%s[", m ? ", " : "");
                    for (int i = 0; i < k; i++) fprintf(f, "%s%d", i ? ", " : "", monF[m][i]);
                    fprintf(f, "]");
                }
                fprintf(f, "],\n  \"F\": [");
                for (int m = 0; m < MF; m++) fprintf(f, "%s%d", m ? ", " : "", F[m]);
                fprintf(f, "]\n}\n");
                fclose(f);
            }
            return ok ? 0 : 3;
        }
    }
    printf("NOTFOUND d=%d k=%d N=%d shape=", d, k, N);
    for (int x : n) printf("%d,", x);
    printf(" best_conflicts=%d\n", bestEver);
    return 1;
}
