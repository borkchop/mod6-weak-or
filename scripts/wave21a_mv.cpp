// Wave 21A: quotient-ring weight-slice matching vectors over Z/6Z.
// Constant-weight slice |x| = w, deficit Gram G_xy = w - <x,y>,
// CRT rank compression m = max(rank_F2(G), rank_F3(G)).

#include <bits/stdc++.h>
using namespace std;

static long long binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}

static vector<uint64_t> slice_masks(int n, int w) {
    vector<uint64_t> out;
    if (w < 0 || w > n || n > 64) return out;
    vector<int> idx(w);
    iota(idx.begin(), idx.end(), 0);
    if (w == 0) {
        out.push_back(0);
        return out;
    }
    while (true) {
        uint64_t m = 0;
        for (int i = 0; i < w; i++) m |= 1ULL << idx[i];
        out.push_back(m);
        int i = w - 1;
        while (i >= 0 && idx[i] == n - w + i) i--;
        if (i < 0) break;
        idx[i]++;
        for (int j = i + 1; j < w; j++) idx[j] = idx[j - 1] + 1;
    }
    return out;
}

static int modp(int x, int p) {
    x %= p;
    if (x < 0) x += p;
    return x;
}

// Exact rank of the deficit Gram matrix on the weight-w slice.
static int gram_rank(int n, int w, int p) {
    auto masks = slice_masks(n, w);
    int M = (int)masks.size();
    if (M == 0) return 0;
    int d = n + 1;

    // Independent rows of the feature matrix U, U_i = (w, -x_i).
    vector<vector<int>> basis;
    vector<int> pivcol;
    vector<int> rowIndex;
    for (int i = 0; i < M; i++) {
        vector<int> row(d, 0);
        row[0] = modp(w, p);
        for (int k = 0; k < n; k++) if ((masks[i] >> k) & 1ULL) row[k + 1] = modp(-1, p);
        for (int b = 0; b < (int)basis.size(); b++) {
            int f = row[pivcol[b]];
            if (!f) continue;
            for (int k = 0; k < d; k++) row[k] = modp(row[k] - f * basis[b][k], p);
        }
        int pc = -1;
        for (int k = 0; k < d; k++) if (row[k]) { pc = k; break; }
        if (pc < 0) continue;
        int inv = 1, pv = row[pc];
        if (p == 3) inv = (pv == 1 ? 1 : 2);
        else if (p != 2) {
            for (int t = 1; t < p; t++) if ((pv * t) % p == 1) inv = t;
        }
        for (int k = 0; k < d; k++) row[k] = modp(row[k] * inv, p);
        basis.push_back(row);
        pivcol.push_back(pc);
        rowIndex.push_back(i);
        if ((int)basis.size() == d) break;
    }
    int ru = (int)rowIndex.size();
    if (ru == 0) return 0;

    // Column basis of those Gram rows. G_ij = w - overlap, reduced mod p.
    vector<vector<int>> cols;
    vector<int> cpiv;
    for (int j = 0; j < M; j++) {
        vector<int> col(ru);
        for (int a = 0; a < ru; a++) {
            int ov = __builtin_popcountll(masks[rowIndex[a]] & masks[j]);
            col[a] = modp(w - ov, p);
        }
        for (int b = 0; b < (int)cols.size(); b++) {
            int f = col[cpiv[b]];
            if (!f) continue;
            for (int k = 0; k < ru; k++) col[k] = modp(col[k] - f * cols[b][k], p);
        }
        int pc = -1;
        for (int k = 0; k < ru; k++) if (col[k]) { pc = k; break; }
        if (pc < 0) continue;
        int inv = 1, pv = col[pc];
        if (p == 3) inv = (pv == 1 ? 1 : 2);
        for (int k = 0; k < ru; k++) col[k] = modp(col[k] * inv, p);
        cols.push_back(col);
        cpiv.push_back(pc);
        if ((int)cols.size() == ru) break;
    }
    return (int)cols.size();
}

static int crt2(int a2, int a3) {
    for (int c = 0; c < 6; c++) if (c % 2 == a2 && c % 3 == a3) return c;
    throw runtime_error("crt");
}

struct Family {
    int n = 0, w = 0, M = 0, r2 = 0, r3 = 0, m = 0;
    vector<vector<int>> U, V;
};

// Build the uncompressed deficit lift, then CRT-compress the Gram factorization.
static Family build_family(int n, int w) {
    Family F;
    F.n = n; F.w = w;
    auto masks = slice_masks(n, w);
    F.M = (int)masks.size();
    // Explicit Gram, feasible for witness sizes.
    vector<int> G((size_t)F.M * F.M);
    for (int i = 0; i < F.M; i++) {
        for (int j = 0; j < F.M; j++) {
            int ov = __builtin_popcountll(masks[i] & masks[j]);
            G[(size_t)i * F.M + j] = w - ov;  // in 0..w, and w<=5 so already mod 6
        }
    }
    auto factor = [&](int p, vector<vector<int>>& Uf, vector<vector<int>>& Vf) {
        int M = F.M;
        vector<int> A = G;
        for (int& x : A) x = modp(x, p);
        // Find independent rows.
        vector<int> basis_rows;
        vector<vector<int>> B;
        vector<int> piv;
        for (int i = 0; i < M; i++) {
            vector<int> row(M);
            for (int j = 0; j < M; j++) row[j] = A[(size_t)i * M + j];
            for (int b = 0; b < (int)B.size(); b++) {
                int f = row[piv[b]];
                if (!f) continue;
                for (int j = 0; j < M; j++) row[j] = modp(row[j] - f * B[b][j], p);
            }
            int pc = -1;
            for (int j = 0; j < M; j++) if (row[j]) { pc = j; break; }
            if (pc < 0) continue;
            int inv = 1, pv = row[pc];
            if (p == 3) inv = (pv == 1 ? 1 : 2);
            for (int j = 0; j < M; j++) row[j] = modp(row[j] * inv, p);
            for (int b = 0; b < (int)B.size(); b++) {
                int f = B[b][pc];
                if (!f) continue;
                for (int j = 0; j < M; j++) B[b][j] = modp(B[b][j] - f * row[j], p);
            }
            B.push_back(row);
            piv.push_back(pc);
            basis_rows.push_back(i);
        }
        int r = (int)B.size();
        // Coefficients of each original row in the reduced basis: use pivot columns.
        Uf.assign(M, vector<int>(r, 0));
        Vf.assign(M, vector<int>(r, 0));
        for (int b = 0; b < r; b++) {
            for (int i = 0; i < M; i++) Vf[i][b] = B[b][i];
        }
        for (int i = 0; i < M; i++) {
            for (int b = 0; b < r; b++) Uf[i][b] = A[(size_t)i * M + piv[b]];
        }
        // Verify factorization.
        for (int i = 0; i < M; i++) {
            for (int j = 0; j < M; j++) {
                int s = 0;
                for (int b = 0; b < r; b++) s += Uf[i][b] * Vf[j][b];
                if (modp(s, p) != A[(size_t)i * M + j]) throw runtime_error("factorization mismatch");
            }
        }
        return r;
    };

    vector<vector<int>> U2, V2, U3, V3;
    F.r2 = factor(2, U2, V2);
    F.r3 = factor(3, U3, V3);
    F.m = max(F.r2, F.r3);
    F.U.assign(F.M, vector<int>(F.m, 0));
    F.V.assign(F.M, vector<int>(F.m, 0));
    for (int i = 0; i < F.M; i++) {
        for (int j = 0; j < F.m; j++) {
            int a2 = j < F.r2 ? U2[i][j] : 0;
            int a3 = j < F.r3 ? U3[i][j] : 0;
            int b2 = j < F.r2 ? V2[i][j] : 0;
            int b3 = j < F.r3 ? V3[i][j] : 0;
            F.U[i][j] = crt2(a2, a3);
            F.V[i][j] = crt2(b2, b3);
        }
    }
    // Full MV check.
    for (int i = 0; i < F.M; i++) {
        for (int j = 0; j < F.M; j++) {
            int s = 0;
            for (int k = 0; k < F.m; k++) s += F.U[i][k] * F.V[j][k];
            s %= 6;
            int expect = G[(size_t)i * F.M + j] % 6;
            if (s != expect) throw runtime_error("compressed Gram mismatch");
            if (i == j && s != 0) throw runtime_error("diagonal");
            if (i != j && s == 0) throw runtime_error("off-diagonal zero");
        }
    }
    return F;
}

static void write_family_json(ostream& out, const string& name, const Family& F) {
    out << "{\"name\":\"" << name << "\",\"n\":" << F.n << ",\"w\":" << F.w
        << ",\"m\":" << F.m << ",\"M\":" << F.M << ",\"rank2\":" << F.r2
        << ",\"rank3\":" << F.r3 << ",\"U\":[";
    for (int i = 0; i < F.M; i++) {
        if (i) out << ",";
        out << "[";
        for (int k = 0; k < F.m; k++) {
            if (k) out << ",";
            out << F.U[i][k];
        }
        out << "]";
    }
    out << "],\"V\":[";
    for (int i = 0; i < F.M; i++) {
        if (i) out << ",";
        out << "[";
        for (int k = 0; k < F.m; k++) {
            if (k) out << ",";
            out << F.V[i][k];
        }
        out << "]";
    }
    out << "]}";
}

int main(int argc, char** argv) {
    string mode = argc > 1 ? argv[1] : "ranks";
    if (mode == "rank") {
        int n = atoi(argv[2]), w = atoi(argv[3]);
        int r2 = gram_rank(n, w, 2), r3 = gram_rank(n, w, 3);
        cout << "n=" << n << " w=" << w << " M=" << binom(n, w)
             << " r2=" << r2 << " r3=" << r3 << " m=" << max(r2, r3) << "\n";
        return 0;
    }
    if (mode == "ranks") {
        int n0 = argc > 2 ? atoi(argv[2]) : 5;
        int n1 = argc > 3 ? atoi(argv[3]) : 65;
        int w = argc > 4 ? atoi(argv[4]) : 5;
        for (int n = n0; n <= n1; n++) {
            if (w > n) continue;
            int r2 = gram_rank(n, w, 2), r3 = gram_rank(n, w, 3);
            cout << "w=" << w << " n=" << n << " M=" << binom(n, w)
                 << " r2=" << r2 << " r3=" << r3 << " m=" << max(r2, r3) << "\n";
            cout.flush();
        }
        return 0;
    }
    if (mode == "witness") {
        int n = atoi(argv[2]), w = atoi(argv[3]);
        string path = argv[4];
        Family F = build_family(n, w);
        ofstream out(path);
        write_family_json(out, "slice-n" + to_string(n) + "-w" + to_string(w), F);
        out << "\n";
        cerr << "WROTE " << path << " M=" << F.M << " m=" << F.m
             << " r2=" << F.r2 << " r3=" << F.r3 << "\n";
        return 0;
    }
    if (mode == "check") {
        int n = atoi(argv[2]), w = atoi(argv[3]);
        Family F = build_family(n, w);
        cout << "CHECKED n=" << n << " w=" << w << " M=" << F.M << " m=" << F.m << "\n";
        return 0;
    }
    cerr << "usage: ranks|rank|witness|check\n";
    return 1;
}
