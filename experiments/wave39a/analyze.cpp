// Wave 39A follow-up: unit multiples, indicator degree, affine projections,
// and finite-field / product-ring seeds.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>
#include <vector>

using std::vector;

static long long binom(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return r;
}
static int mod(long long x, int m) {
    long long r = x % m;
    if (r < 0) r += m;
    return (int)r;
}
static long long Gq(int s, int q) {
    long long acc = 0;
    int sign = 1;
    for (int j = 1; j < q; j++) {
        acc += sign * binom(s, j);
        sign = -sign;
    }
    return acc;
}
static int bbr30(int s, int e2, int e3, int e5) {
    int q2 = 1 << e2, q3 = 1, q5 = 1;
    for (int i = 0; i < e3; i++) q3 *= 3;
    for (int i = 0; i < e5; i++) q5 *= 5;
    int g2 = mod(Gq(s, q2), 2);
    int g3 = mod(Gq(s, q3), 3);
    int g5 = mod(Gq(s, q5), 5);
    return mod(15 * g2 + 10 * g3 + 6 * g5, 30);
}
static int bbr6(int s, int e2, int e3) {
    int q2 = 1 << e2, q3 = 1;
    for (int i = 0; i < e3; i++) q3 *= 3;
    long long g2 = Gq(s, q2), g3 = Gq(s, q3);
    return mod(3 * g2 + 4 * g3, 6);
}

// Binomial-basis degree of a weight function over a prime field.
static int weight_degree(const vector<int>& f, int p) {
    vector<int> row = f;
    int deg = -1;
    for (int k = 0; k < (int)f.size(); k++) {
        if (mod(row[0], p)) deg = k;
        vector<int> nxt(row.size() - 1);
        for (size_t i = 0; i + 1 < row.size(); i++) nxt[i] = mod(row[i + 1] - row[i], p);
        row.swap(nxt);
        if (row.empty()) break;
    }
    return deg;
}

static int cover_W(const vector<int>& val, int modulus) {
    if (mod(val[0], modulus) != 0) return 0;
    for (int s = 1; s < (int)val.size(); s++)
        if (mod(val[s], modulus) == 0) return s - 1;
    return (int)val.size() - 1;
}

// F4 / F9 arithmetic, same conventions as the search.
static int f4_mul(int a, int b) {
    static int T[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    return T[a][b];
}
static int f4_add(int a, int b) { return a ^ b; }
static int f9_add(int x, int y) {
    return ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3);
}
static int f9_mul(int x, int y) {
    int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
    int re = (a * c + 2 * b * d) % 3;
    int im = (a * d + b * c) % 3;
    return re + 3 * im;
}
static int crt6(int a2, int a3) {
    for (int r = 0; r < 6; r++) if (r % 2 == a2 && r % 3 == a3) return r;
    return 0;
}

struct MV {
    int m, M;
    vector<vector<int>> U, V;
};
static bool check6(const MV& f) {
    for (int i = 0; i < f.M; i++) {
        long long ip = 0;
        for (int k = 0; k < f.m; k++) ip += 1LL * f.U[i][k] * f.V[i][k];
        if (mod((int)ip, 6)) return false;
        for (int j = 0; j < f.M; j++) if (i != j) {
            long long s = 0;
            for (int k = 0; k < f.m; k++) s += 1LL * f.U[i][k] * f.V[j][k];
            if (mod((int)s, 6) == 0) return false;
        }
    }
    return true;
}

static void write_mv(const std::string& path, const MV& f) {
    std::ofstream out(path);
    out << f.m << " " << f.M << "\n";
    for (int i = 0; i < f.M; i++) {
        for (int k = 0; k < f.m; k++) { if (k) out << " "; out << f.U[i][k]; }
        out << " | ";
        for (int k = 0; k < f.m; k++) { if (k) out << " "; out << f.V[i][k]; }
        out << "\n";
    }
}

int main() {
    std::system("mkdir -p out");
    std::ofstream js("out/analyze.json");
    js << "{\n";

    // Unit multiples of Z/30 coverings, reduced mod 6.
    js << "  \"unit_multiples\": [\n";
    int units[8] = {1,7,11,13,17,19,23,29};
    int exps[][3] = {{1,1,1},{2,1,1},{2,2,1},{3,2,1},{2,2,2},{3,2,2}};
    bool first = true;
    for (auto& e : exps) {
        int period = (1 << e[0]);
        for (int i = 0; i < e[1]; i++) period *= 3;
        for (int i = 0; i < e[2]; i++) period *= 5;
        int first_zero_u1 = -1;
        bool all_same = true;
        for (int ui = 0; ui < 8; ui++) {
            int u = units[ui];
            int fz = -1;
            for (int s = 1; s < period; s++) {
                int v = mod(u * bbr30(s, e[0], e[1], e[2]), 30);
                if (v % 6 == 0) { fz = s; break; }
            }
            if (ui == 0) first_zero_u1 = fz;
            else if (fz != first_zero_u1) all_same = false;
            if (!first) js << ",\n";
            first = false;
            js << "    {\"e2\":" << e[0] << ",\"e3\":" << e[1] << ",\"e5\":" << e[2]
               << ",\"unit\":" << u << ",\"period\":" << period
               << ",\"first_reduced_zero\":" << fz << "}";
            std::printf("UNIT e=(%d,%d,%d) u=%d first_zero=%d\n", e[0], e[1], e[2], u, fz);
        }
        std::printf("UNIT_STABLE e=(%d,%d,%d) stable=%d first=%d\n",
                    e[0], e[1], e[2], all_same ? 1 : 0, first_zero_u1);
    }
    js << "\n  ],\n";

    // Compare reduced Z/30 covering range against native Z/6 range at the same 2- and 3-exponents.
    js << "  \"reduction_vs_native\": [\n";
    first = true;
    int beats_native = 0;
    for (int e2 = 1; e2 <= 4; e2++) for (int e3 = 1; e3 <= 3; e3++) for (int e5 = 1; e5 <= 2; e5++) {
        int period30 = (1 << e2);
        int q3 = 1, q5 = 1;
        for (int i = 0; i < e3; i++) { period30 *= 3; q3 *= 3; }
        for (int i = 0; i < e5; i++) { period30 *= 5; q5 *= 5; }
        int limit = period30 - 1;
        vector<int> red(limit + 1), nat(limit + 1), raw(limit + 1);
        for (int s = 0; s <= limit; s++) {
            raw[s] = bbr30(s, e2, e3, e5);
            red[s] = raw[s] % 6;
            nat[s] = bbr6(s, e2, e3);
        }
        int W30 = cover_W(raw, 30);
        int Wred = cover_W(red, 6);
        int W6 = cover_W(nat, 6);
        if (Wred > W6) beats_native++;
        if (!first) js << ",\n";
        first = false;
        js << "    {\"e2\":" << e2 << ",\"e3\":" << e3 << ",\"e5\":" << e5
           << ",\"W30\":" << W30 << ",\"Wred\":" << Wred << ",\"W6\":" << W6
           << ",\"reduced_beats_native\":" << (Wred > W6 ? "true" : "false") << "}";
        std::printf("REDUCE e=(%d,%d,%d) W30=%d Wred=%d W6=%d\n", e2, e3, e5, W30, Wred, W6);
    }
    js << "\n  ],\n";
    js << "  \"reduced_beats_native_count\": " << beats_native << ",\n";

    // Degree of the indicator "P30 != 0" over F2 and F3, on one period minus one.
    js << "  \"indicator_degree\": [\n";
    first = true;
    for (auto& e : exps) {
        int period = (1 << e[0]);
        for (int i = 0; i < e[1]; i++) period *= 3;
        for (int i = 0; i < e[2]; i++) period *= 5;
        int N = period - 1;
        if (N > 360) N = 360; // keep the difference table inside the time cap
        vector<int> ind(N + 1), red(N + 1);
        for (int s = 0; s <= N; s++) {
            int v = bbr30(s, e[0], e[1], e[2]);
            ind[s] = (v % 30 == 0) ? 0 : 1;
            red[s] = v % 6;
        }
        int d2i = weight_degree(ind, 2), d3i = weight_degree(ind, 3);
        int d2r = weight_degree(red, 2), d3r = weight_degree(red, 3);
        if (!first) js << ",\n";
        first = false;
        js << "    {\"e2\":" << e[0] << ",\"e3\":" << e[1] << ",\"e5\":" << e[2]
           << ",\"N\":" << N
           << ",\"indicator_deg_f2\":" << d2i << ",\"indicator_deg_f3\":" << d3i
           << ",\"reduced_deg_f2\":" << d2r << ",\"reduced_deg_f3\":" << d3r << "}";
        std::printf("DEG e=(%d,%d,%d) N=%d ind=(%d,%d) red=(%d,%d)\n",
                    e[0], e[1], e[2], N, d2i, d3i, d2r, d3r);
    }
    js << "\n  ],\n";

    // Affine coordinate maps on the leaked h=6, modulus-30 family are rebuilt
    // from the covering values rather than reloaded. Here we only record the
    // weight leak that forces the failure: P30(6)=6.
    int p6 = bbr30(6, 1, 1, 1);
    js << "  \"leak_weight6\": {\"P30\": " << p6 << ", \"mod6\": " << (p6 % 6) << "},\n";

    // Finite-field seeds.
    // Greedy matching family over F4^3 and F9^2, skipping the zero left vector
    // and requiring a nonzero field inner-product pattern.
    auto ip4 = [&](const vector<int>& u, const vector<int>& v) {
        int s = 0;
        for (size_t i = 0; i < u.size(); i++) s = f4_add(s, f4_mul(u[i], v[i]));
        return s;
    };
    auto ip9 = [&](const vector<int>& u, const vector<int>& v) {
        int s = 0;
        for (size_t i = 0; i < u.size(); i++) s = f9_add(s, f9_mul(u[i], v[i]));
        return s;
    };
    vector<vector<int>> U4, V4;
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) {
        if (a == 0 && b == 0 && c == 0) continue;
        vector<int> u = {a, b, c};
        bool placed = false;
        for (int d = 0; d < 4 && !placed; d++) for (int e = 0; e < 4 && !placed; e++) for (int f = 0; f < 4 && !placed; f++) {
            if (d == 0 && e == 0 && f == 0) continue;
            vector<int> v = {d, e, f};
            if (ip4(u, v) != 0) continue;
            bool good = true;
            for (size_t i = 0; i < U4.size(); i++) {
                if (ip4(U4[i], v) == 0 || ip4(u, V4[i]) == 0) { good = false; break; }
            }
            if (!good) continue;
            U4.push_back(u); V4.push_back(v); placed = true;
        }
        if (U4.size() >= 16) break;
    }
    vector<vector<int>> U9, V9;
    for (int a = 0; a < 9; a++) for (int b = 0; b < 9; b++) {
        if (a == 0 && b == 0) continue;
        vector<int> u = {a, b};
        bool placed = false;
        for (int d = 0; d < 9 && !placed; d++) for (int e = 0; e < 9 && !placed; e++) {
            if (d == 0 && e == 0) continue;
            vector<int> v = {d, e};
            if (ip9(u, v) != 0) continue;
            bool good = true;
            for (size_t i = 0; i < U9.size(); i++) {
                if (ip9(U9[i], v) == 0 || ip9(u, V9[i]) == 0) { good = false; break; }
            }
            if (!good) continue;
            U9.push_back(u); V9.push_back(v); placed = true;
        }
        if (U9.size() >= 16) break;
    }
    std::printf("FIELD seeds F4=%zu F9=%zu\n", U4.size(), U9.size());

    auto build = [&](bool trace) {
        int sz = (int)std::min(U4.size(), U9.size());
        MV f; f.M = sz; f.m = 6;
        f.U.assign(sz, vector<int>(6));
        f.V.assign(sz, vector<int>(6));
        for (int i = 0; i < sz; i++) {
            int bU[6] = {}, bV[6] = {}, tU[6] = {}, tV[6] = {};
            for (int k = 0; k < 3; k++) {
                if (trace) {
                    int xu = U4[i][k], xv = V4[i][k];
                    bU[k] = f4_add(xu, f4_mul(xu, xu)) & 1;
                    bV[k] = f4_add(xv, f4_mul(xv, xv)) & 1;
                } else {
                    bU[2*k] = U4[i][k] & 1; bU[2*k+1] = (U4[i][k] >> 1) & 1;
                    bV[2*k] = V4[i][k] & 1; bV[2*k+1] = (V4[i][k] >> 1) & 1;
                }
            }
            for (int k = 0; k < 2; k++) {
                if (trace) {
                    tU[k] = mod(2 * (U9[i][k] % 3), 3);
                    tV[k] = mod(2 * (V9[i][k] % 3), 3);
                } else {
                    tU[2*k] = U9[i][k] % 3; tU[2*k+1] = U9[i][k] / 3;
                    tV[2*k] = V9[i][k] % 3; tV[2*k+1] = V9[i][k] / 3;
                }
            }
            for (int k = 0; k < 6; k++) {
                f.U[i][k] = crt6(bU[k] & 1, tU[k] % 3);
                f.V[i][k] = crt6(bV[k] & 1, tV[k] % 3);
            }
        }
        return f;
    };
    MV basis = build(false);
    MV trace = build(true);
    bool basis_ok = basis.M > 0 && check6(basis);
    bool trace_ok = trace.M > 0 && check6(trace);
    if (basis_ok) write_mv("out/f4xf9_basis.txt", basis);
    if (trace_ok) write_mv("out/f4xf9_trace.txt", trace);
    std::printf("FIELD basis size=%d dim=6 valid=%d\n", basis.M, basis_ok ? 1 : 0);
    std::printf("FIELD trace size=%d dim=6 valid=%d\n", trace.M, trace_ok ? 1 : 0);

    // Norm diagnostic on the product of the two field families.
    int norm_fail = 0, pairs = 0;
    int sz = (int)std::min(U4.size(), U9.size());
    for (int i = 0; i < sz; i++) for (int j = 0; j < sz; j++) if (i != j) {
        pairs++;
        int n4 = ip4(U4[i], V4[j]) == 0 ? 0 : 1;
        int ip = ip9(U9[i], V9[j]);
        int a = ip % 3, b = ip / 3;
        int n9 = mod(a * a - 2 * b * b, 3) == 0 ? 0 : 1;
        // Norm vanishes iff the field element vanishes.
        if (n4 == 0 && n9 == 0) norm_fail++;
    }

    js << "  \"fields\": {\n";
    js << "    \"f4_seed\": " << U4.size() << ",\n";
    js << "    \"f9_seed\": " << U9.size() << ",\n";
    js << "    \"basis_size\": " << basis.M << ",\n";
    js << "    \"basis_valid_mv6\": " << (basis_ok ? "true" : "false") << ",\n";
    js << "    \"trace_size\": " << trace.M << ",\n";
    js << "    \"trace_valid_mv6\": " << (trace_ok ? "true" : "false") << ",\n";
    js << "    \"norm_off_zero\": " << norm_fail << ",\n";
    js << "    \"norm_off_pairs\": " << pairs << "\n";
    js << "  }\n";
    js << "}\n";
    return 0;
}
