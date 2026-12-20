// Exact active-shift reduction: G_a(x) = P(x) P(x+a) (1-x_i) works only when
// q(a)=1 and P(a)≠0. Also records Reed-Muller support, polar ranks, and the
// tightness witnesses e1+e2+e3, 2e2+e3 (binary), parity, and random cubics.
//
// Compile: g++ -O3 -std=c++17 experiments/active_reduction.cpp -o /tmp/active_reduction
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static int N, M;
static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int sub3(int a, int b) {
    int s = a - b;
    return s < 0 ? s + 3 : s;
}
static int mul3(int a, int b) { return (a * b) % 3; }
static int inv3(int a) { return a; }

struct Span {
    int z;
    vector<vector<int>> piv;
    vector<char> has;
    explicit Span(int z_) : z(z_), piv(z_), has(z_, 0) {}
    void add(vector<int> row) {
        for (int c = 0; c < z; ++c)
            if (row[c] && has[c]) {
                int f = row[c];
                for (int j = c; j < z; ++j) row[j] = sub3(row[j], mul3(f, piv[c][j]));
            }
        int lead = -1;
        for (int c = 0; c < z; ++c)
            if (row[c]) {
                lead = c;
                break;
            }
        if (lead < 0) return;
        int inv = inv3(row[lead]);
        if (inv != 1)
            for (int j = lead; j < z; ++j) row[j] = mul3(row[j], inv);
        for (int c = 0; c < z; ++c)
            if (has[c] && piv[c][lead]) {
                int f = piv[c][lead];
                for (int j = lead; j < z; ++j) piv[c][j] = sub3(piv[c][j], mul3(f, row[j]));
            }
        piv[lead] = move(row);
        has[lead] = 1;
    }
    bool contains(vector<int> row) const {
        for (int c = 0; c < z; ++c)
            if (row[c] && has[c]) {
                int f = row[c];
                for (int j = c; j < z; ++j) row[j] = sub3(row[j], mul3(f, piv[c][j]));
            }
        for (int c = 0; c < z; ++c)
            if (row[c]) return false;
        return true;
    }
};

static vector<int> zeros_of(const vector<int> &q) {
    vector<int> Z{0};
    for (int x = 1; x < M; ++x)
        if (!q[x]) Z.push_back(x);
    return Z;
}

static int origin_degree(const vector<int> &q) {
    if (q[0]) return -1;
    auto Z = zeros_of(q);
    int z = (int)Z.size();
    vector<int> delta(z, 0);
    delta[0] = 1;
    Span sp(z);
    vector<int> order(M);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt(a), wb = wt(b);
        return wa < wb || (wa == wb && a < b);
    });
    int k = 0;
    for (int t : order) {
        while (k < wt(t)) {
            if (sp.contains(delta)) return k;
            ++k;
        }
        vector<int> row(z);
        for (int i = 0; i < z; ++i) row[i] = ((Z[i] & t) == t) ? 1 : 0;
        sp.add(move(row));
    }
    while (k <= N) {
        if (sp.contains(delta)) return k;
        ++k;
    }
    return N;
}

// Solve for a degree-k separator: monomial evaluations on Z, right-hand side delta.
// Returns values of P on the whole cube, or empty if impossible.
static vector<int> separator_values(const vector<int> &q, int k) {
    auto Z = zeros_of(q);
    int z = (int)Z.size();
    vector<int> mons;
    for (int t = 0; t < M; ++t)
        if (wt(t) <= k) mons.push_back(t);
    int cols = (int)mons.size();
    // Augmented matrix: rows = zero points, cols = monomials + rhs
    vector<vector<int>> A(z, vector<int>(cols + 1, 0));
    for (int i = 0; i < z; ++i) {
        for (int j = 0; j < cols; ++j)
            A[i][j] = ((Z[i] & mons[j]) == mons[j]) ? 1 : 0;
        A[i][cols] = (i == 0) ? 1 : 0;
    }
    vector<int> where(cols, -1);
    int r = 0;
    for (int c = 0; c < cols && r < z; ++c) {
        int piv = -1;
        for (int i = r; i < z; ++i)
            if (A[i][c]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(A[r], A[piv]);
        int inv = inv3(A[r][c]);
        if (inv != 1)
            for (int j = c; j <= cols; ++j) A[r][j] = mul3(A[r][j], inv);
        for (int i = 0; i < z; ++i)
            if (i != r && A[i][c]) {
                int f = A[i][c];
                for (int j = c; j <= cols; ++j) A[i][j] = sub3(A[i][j], mul3(f, A[r][j]));
            }
        where[c] = r;
        ++r;
    }
    for (int i = r; i < z; ++i)
        if (A[i][cols]) return {};
    vector<int> coeff(cols, 0);
    for (int c = 0; c < cols; ++c)
        if (where[c] >= 0) coeff[c] = A[where[c]][cols];
    vector<int> P(M, 0);
    for (int x = 0; x < M; ++x) {
        int v = 0;
        for (int j = 0; j < cols; ++j)
            if ((x & mons[j]) == mons[j]) v = (v + coeff[j]) % 3;
        P[x] = v;
    }
    return P;
}

static vector<int> deriv_values(const vector<int> &q, int a) {
    vector<int> Qa(M);
    for (int x = 0; x < M; ++x) Qa[x] = q[x ^ a] ^ q[x] ^ q[a] ^ q[0];
    return Qa;
}

static int polar_rank(const vector<int> &Qa) {
    vector<int> basis;
    for (int i = 0; i < N; ++i) {
        int row = 0;
        for (int j = 0; j < N; ++j) {
            int ei = 1 << i, ej = 1 << j;
            int b = Qa[ei ^ ej] ^ Qa[ei] ^ Qa[ej] ^ Qa[0];
            if (b) row |= 1 << j;
        }
        for (int p : basis) {
            int hb = 31 - __builtin_clz((unsigned)p);
            if (row & (1 << hb)) row ^= p;
        }
        if (row) {
            int hb = 31 - __builtin_clz((unsigned)row);
            for (int &p : basis)
                if (p & (1 << hb)) p ^= row;
            basis.push_back(row);
        }
    }
    return (int)basis.size();
}

static int first_bit(int a) { return __builtin_ctz((unsigned)a); }

static bool check_G(const vector<int> &q, const vector<int> &P, int a, int &g0) {
    int i = first_bit(a);
    auto Qa = deriv_values(q, a);
    g0 = mul3(P[0], P[a]);
    if (g0 == 0) return false;
    for (int x = 0; x < M; ++x) {
        int gx = mul3(mul3(P[x], P[x ^ a]), (x & (1 << i)) ? 0 : 1);
        if (x == 0) {
            if (gx != g0) return false;
            continue;
        }
        if (Qa[x] == 0 && gx != 0) return false;
    }
    return true;
}

static vector<int> e123() {
    vector<int> q(M);
    for (int x = 0; x < M; ++x) {
        int w = wt(x);
        int e1 = w & 1;
        int e2 = (w * (w - 1) / 2) & 1;
        int e3 = (w * (w - 1) * (w - 2) / 6) & 1;
        q[x] = e1 ^ e2 ^ e3;
    }
    q[0] = 0;
    return q;
}

static vector<int> two_e2_plus_e3() {
    // Binary e2+e3: C(w,2)+C(w,3) mod 2. (The ternary partner uses 2e2+e3.)
    vector<int> q(M);
    for (int x = 0; x < M; ++x) {
        int w = wt(x);
        int e2 = (w * (w - 1) / 2) & 1;
        int e3 = (w * (w - 1) * (w - 2) / 6) & 1;
        q[x] = e2 ^ e3;
    }
    q[0] = 0;
    return q;
}

static vector<int> parity() {
    vector<int> q(M);
    for (int x = 0; x < M; ++x) q[x] = wt(x) & 1;
    q[0] = 0;
    return q;
}

static vector<int> punctured() {
    vector<int> q = e123();
    for (int x = 0; x < M; ++x)
        if ((x & 7) == 7) q[x] ^= 1;
    q[0] = 0;
    return q;
}

static vector<int> random_cubic(uint64_t seed) {
    mt19937_64 rng(seed);
    vector<int> coeff(M, 0), q(M, 0);
    for (int t = 1; t < M; ++t)
        if (wt(t) <= 3) coeff[t] = rng() & 1;
    for (int x = 0; x < M; ++x) {
        int v = 0;
        for (int t = 1; t < M; ++t)
            if (coeff[t] && (x & t) == t) v ^= 1;
        q[x] = v;
    }
    return q;
}

static void analyze(const string &name, const vector<int> &q, bool verbose) {
    int K = origin_degree(q);
    auto P = separator_values(q, K);
    if (P.empty()) {
        cout << name << " N=" << N << " FAILED to build separator of degree " << K << "\n";
        return;
    }
    int supp = 0, active_nz = 0, active_z = 0;
    int viol_when_Pa = 0, ok_when_Pa = 0;
    int viol_when_zero = 0, ok_when_zero = 0;
    int G_fail_when_Pa = 0, G_ok = 0;
    int min_oQa_Pa = 1000, max_oQa_Pa = -1;
    int min_oQa_z = 1000, max_oQa_z = -1;
    int min_rank_Pa = 100, max_rank_Pa = -1;
    int high_Pa = 0, high_all = 0, pos = 0;
    int max_gap_all = -1000, max_gap_Pa = -1000;
    if (P[0] != 1) {
        cout << name << " separator P(0)=" << P[0] << " != 1\n";
        return;
    }
    for (int x = 1; x < M; ++x) {
        if (P[x]) {
            ++supp;
            if (!q[x]) {
                cout << name << " separator nonzero on a zero of q at " << x << "\n";
                return;
            }
        }
        if (!q[x]) continue;
        // origin is a zero, already skipped
    }
    supp += 1; // origin
    int rm = 1 << max(0, N - K);
    for (int a = 1; a < M; ++a) {
        if (!q[a]) continue;
        ++pos;
        auto Qa = deriv_values(q, a);
        int oQa = origin_degree(Qa);
        int rk = polar_rank(Qa);
        if (rk >= 6) ++high_all;
        int gap = oQa - (2 * K + 1);
        max_gap_all = max(max_gap_all, gap);
        if (P[a]) {
            ++active_nz;
            if (rk >= 6) ++high_Pa;
            min_oQa_Pa = min(min_oQa_Pa, oQa);
            max_oQa_Pa = max(max_oQa_Pa, oQa);
            min_rank_Pa = min(min_rank_Pa, rk);
            max_rank_Pa = max(max_rank_Pa, rk);
            max_gap_Pa = max(max_gap_Pa, gap);
            if (oQa > 2 * K + 1) ++viol_when_Pa;
            else ++ok_when_Pa;
            int g0 = 0;
            if (check_G(q, P, a, g0)) ++G_ok;
            else ++G_fail_when_Pa;
            if (verbose)
                cout << "  Pa!=0 a=" << a << " P(a)=" << P[a] << " rank=" << rk
                     << " o(Qa)=" << oQa << " 2K+1=" << (2 * K + 1) << "\n";
        } else {
            ++active_z;
            min_oQa_z = min(min_oQa_z, oQa);
            max_oQa_z = max(max_oQa_z, oQa);
            if (oQa > 2 * K + 1) ++viol_when_zero;
            else ++ok_when_zero;
            if (verbose)
                cout << "  Pa==0 a=" << a << " rank=" << rk << " o(Qa)=" << oQa
                     << " 2K+1=" << (2 * K + 1) << "\n";
        }
    }
    cout << name << " N=" << N << " o(q)=" << K << " |supp(P)|=" << supp
         << " RM=" << rm << (supp >= rm ? " rm_ok" : " RM_FAIL")
         << " pos=" << pos << " P(a)!=0:" << active_nz << " P(a)==0:" << active_z
         << "\n";
    cout << "  reduce on P(a)!=0: ok=" << ok_when_Pa << " viol=" << viol_when_Pa
         << " G_ok=" << G_ok << " G_fail=" << G_fail_when_Pa
         << " o(Qa) in [" << min_oQa_Pa << "," << max_oQa_Pa << "]"
         << " rank in [" << min_rank_Pa << "," << max_rank_Pa << "]"
         << " highrank=" << high_Pa << " max_gap=" << max_gap_Pa << "\n";
    cout << "  on P(a)==0: ok=" << ok_when_zero << " viol=" << viol_when_zero
         << " o(Qa) in [" << (active_z ? min_oQa_z : -1) << ","
         << (active_z ? max_oQa_z : -1) << "]"
         << " highrank_all_pos=" << high_all << " max_gap_all=" << max_gap_all << "\n";
}

static void scan_e123_family() {
    cout << "N o(e1e2e3) floor(N/4) min_o(Qa) max_o(Qa) N/2 min_rank max_rank"
            " viol_all viol_Pa |supp| RM\n";
    for (int n = 4; n <= 12; ++n) {
        N = n;
        M = 1 << n;
        auto q = e123();
        int K = origin_degree(q);
        auto P = separator_values(q, K);
        int mino = 1000, maxo = -1, minr = 100, maxr = -1;
        int viol_all = 0, viol_Pa = 0, supp = 1;
        for (int x = 1; x < M; ++x)
            if (P[x]) ++supp;
        for (int a = 1; a < M; ++a) {
            if (!q[a]) continue;
            auto Qa = deriv_values(q, a);
            int oQa = origin_degree(Qa);
            int rk = polar_rank(Qa);
            mino = min(mino, oQa);
            maxo = max(maxo, oQa);
            minr = min(minr, rk);
            maxr = max(maxr, rk);
            if (oQa > 2 * K + 1) {
                ++viol_all;
                if (P[a]) ++viol_Pa;
            }
        }
        cout << n << " " << K << " " << (n / 4) << " " << mino << " " << maxo << " "
             << (n / 2) << " " << minr << " " << maxr << " " << viol_all << " " << viol_Pa
             << " " << supp << " " << (1 << max(0, n - K)) << "\n";
    }
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "gates";
    if (mode == "e123") {
        scan_e123_family();
        return 0;
    }
    if (mode == "gates") {
        for (int n : {6, 7, 8, 9, 10}) {
            N = n;
            M = 1 << n;
            analyze("e1e2e3", e123(), false);
            analyze("e2e3", two_e2_plus_e3(), false);
            analyze("parity", parity(), false);
            if (n >= 3) analyze("punctured", punctured(), false);
            analyze("random", random_cubic(1000 + n), false);
        }
        return 0;
    }
    if (mode == "verbose") {
        N = atoi(argv[2]);
        M = 1 << N;
        analyze("e1e2e3", e123(), true);
        return 0;
    }
    if (mode == "n4cex") {
        N = 4;
        M = 16;
        // Reconstruct mask 247 from the earlier exhaustive encoding.
        uint64_t mask = 247;
        vector<int> coeff(M, 0), q(M, 0);
        int bit = 0;
        for (int t = 1; t < M; ++t)
            if (wt(t) <= 3) {
                coeff[t] = (mask >> bit) & 1;
                ++bit;
            }
        for (int x = 0; x < M; ++x) {
            int v = 0;
            for (int t = 1; t < M; ++t)
                if (coeff[t] && (x & t) == t) v ^= 1;
            q[x] = v;
        }
        analyze("n4mask247", q, true);
        return 0;
    }
    cerr << "unknown mode\n";
    return 1;
}
