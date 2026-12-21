// Wave 39A: higher-modulus and extension projections down to Z/6Z
// matching-vector families and covering pairs.
//
// Compile: g++ -O2 -std=c++17 -o search search.cpp
// The program writes recipes under out/. Inner-product claims are
// rechecked by scripts/verify_wave39a.py.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <numeric>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

using std::vector;

static const int STANDING_M[] = {6, 17, 18, 20, 23, 24, 26};
static const int STANDING_SZ[] = {124, 8228, 9844, 19114, -1, 45357, -1};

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

// Alternating binomial sum G_q(s) = sum_{j=1}^{q-1} (-1)^{j+1} C(s,j).
// For 0 <= s < q this equals 0 at s=0 and 1 otherwise.
static long long Gq(int s, int q) {
    long long acc = 0;
    int sign = 1;
    for (int j = 1; j < q; j++) {
        acc += sign * binom(s, j);
        sign = -sign;
    }
    return acc;
}

static int crt2(int a2, int a3, int modpow2, int modpow3) {
    // Combine residues modulo 2^e and 3^f into Z/(2^e 3^f), for the pairs used here.
    int M = modpow2 * modpow3;
    for (int x = 0; x < M; x++) {
        if (mod(x, modpow2) == mod(a2, modpow2) && mod(x, modpow3) == mod(a3, modpow3))
            return x;
    }
    return 0;
}

struct Cover {
    int modulus;
    int d2, d3, d5;
    int degree;
    int W;          // largest weight with nonzero value on 1..W, and 0 at 0
    int first_zero; // first positive weight where the polynomial vanishes, or -1
    vector<int> values; // values on 0..limit
};

static int first_fail(const vector<int>& val, int modulus) {
    if (mod(val[0], modulus) != 0) return 0;
    for (int s = 1; s < (int)val.size(); s++) {
        if (mod(val[s], modulus) == 0) return s;
    }
    return -1;
}

static Cover bbr_cover(int modulus, int e2, int e3, int e5, int limit) {
    int q2 = 1;
    for (int i = 0; i < e2; i++) q2 *= 2;
    int q3 = 1;
    for (int i = 0; i < e3; i++) q3 *= 3;
    int q5 = 1;
    for (int i = 0; i < e5; i++) q5 *= 5;
    Cover c;
    c.modulus = modulus;
    c.d2 = q2 - 1;
    c.d3 = q3 - 1;
    c.d5 = (e5 > 0 ? q5 - 1 : 0);
    c.degree = std::max(c.d2, std::max(c.d3, c.d5));
    c.values.assign(limit + 1, 0);
    for (int s = 0; s <= limit; s++) {
        long long g2 = Gq(s, q2);
        long long g3 = Gq(s, q3);
        long long g5 = e5 > 0 ? Gq(s, q5) : 0;
        int v = 0;
        if (modulus == 6) {
            // 3 == 1 mod 2 and 0 mod 3; 4 == 0 mod 2 and 1 mod 3.
            v = mod(3 * g2 + 4 * g3, 6);
        } else if (modulus == 12) {
            // Z/12 = Z/4 x Z/3. Lift G modulo 4 and modulo 3.
            int a4 = mod(g2, 4);
            int a3 = mod(g3, 3);
            v = crt2(a4, a3, 4, 3);
        } else if (modulus == 18) {
            int a2 = mod(g2, 2);
            int a9 = mod(g3, 9);
            // 9 == 1 mod 2 and 0 mod 9; 10 == 0 mod 2 and 1 mod 9.
            v = mod(9 * a2 + 10 * a9, 18);
        } else if (modulus == 30) {
            int a2 = mod(g2, 2);
            int a3 = mod(g3, 3);
            int a5 = mod(g5, 5);
            v = mod(15 * a2 + 10 * a3 + 6 * a5, 30);
        }
        c.values[s] = v;
    }
    c.first_zero = first_fail(c.values, modulus);
    if (c.first_zero < 0) c.W = limit;
    else if (c.first_zero == 0) c.W = 0;
    else c.W = c.first_zero - 1;
    return c;
}

static vector<int> reduce_values(const vector<int>& v, int modto) {
    vector<int> o(v.size());
    for (size_t i = 0; i < v.size(); i++) o[i] = mod(v[i], modto);
    return o;
}

// Multiplicative maps and small tables from Z/M to Z/6.
static int apply_map(int x, int M, int kind) {
    x = mod(x, M);
    switch (kind) {
        case 0: return mod(x, 6);                 // reduction
        case 1: return mod(x / (M / 6 > 0 ? M / 6 : 1), 6); // coarse fold
        case 2: return mod(x * x, 6);
        case 3: return mod(x * 5, 6);             // unit multiple after reduction
        case 4: return x == 0 ? 0 : 1;            // nonzero indicator, not a ring map
        case 5: return mod(x, 2) + 2 * mod(x, 3); // rebuild CRT pair into 0..5? not standard
        default: return mod(x, 6);
    }
}

struct Family {
    int m;
    int Msz;
    vector<vector<int>> U, V;
};

static bool check_mv6(const Family& f, int* bad_i, int* bad_j, int* bad_ip) {
    int M = f.Msz, m = f.m;
    for (int i = 0; i < M; i++) {
        long long ip = 0;
        for (int k = 0; k < m; k++) ip += 1LL * f.U[i][k] * f.V[i][k];
        if (mod((int)ip, 6) != 0) {
            if (bad_i) { *bad_i = i; *bad_j = i; *bad_ip = mod((int)ip, 6); }
            return false;
        }
    }
    for (int i = 0; i < M; i++) {
        for (int j = 0; j < M; j++) {
            if (i == j) continue;
            long long ip = 0;
            for (int k = 0; k < m; k++) ip += 1LL * f.U[i][k] * f.V[j][k];
            if (mod((int)ip, 6) == 0) {
                if (bad_i) { *bad_i = i; *bad_j = j; *bad_ip = 0; }
                return false;
            }
        }
    }
    return true;
}

// Enumerate multilinear monomials of degree <= d on h Boolean variables,
// as bitmasks.
static vector<int> monomials(int h, int d) {
    vector<int> out;
    int N = 1 << h;
    for (int mask = 0; mask < N; mask++) {
        if (__builtin_popcount(mask) <= d) out.push_back(mask);
    }
    return out;
}

static int eval_sym_from_weight_poly(const vector<int>& /*unused*/) { return 0; }

// Build the Grolmusz linearization of a symmetric modulus-M OR polynomial.
// Left vectors are Veronese evaluations; right vectors are coefficient vectors
// of g_b(x) = P(wt(b xor x)), using multilinear monomials.
static Family grolmusz_family(int h, const vector<int>& Pweight, int modulus, int degree) {
    vector<int> mons = monomials(h, degree);
    int dim = (int)mons.size();
    int N = 1 << h;
    Family f;
    f.m = dim;
    f.Msz = N;
    f.U.assign(N, vector<int>(dim));
    f.V.assign(N, vector<int>(dim));

    // Precompute, for every weight, the value P(weight).
    auto P = [&](int w) { return mod(Pweight[w], modulus); };

    // Coefficient of monomial `mask` in g_b: interpolate on the Boolean cube
    // by inclusion, since g_b is a function of the bits.
    // g_b(x) = P(popcount(b xor x)).
    // Multilinear coefficient extraction:
    // c_mask = sum_{x subset mask} g(x) * (-1)^{|mask|-|x|}
    // but only if we work over the integers and then reduce. Over Z/M this
    // is valid because the Boolean Moebius transform is integral.
    for (int b = 0; b < N; b++) {
        for (int ti = 0; ti < dim; ti++) {
            int mask = mons[ti];
            long long coef = 0;
            int sub = mask;
            while (true) {
                int w = __builtin_popcount(b ^ sub);
                int sign = ((__builtin_popcount(mask) - __builtin_popcount(sub)) & 1) ? -1 : 1;
                coef += sign * P(w);
                if (sub == 0) break;
                sub = (sub - 1) & mask;
            }
            f.V[b][ti] = mod((int)coef, modulus);
        }
        for (int ti = 0; ti < dim; ti++) {
            int mask = mons[ti];
            f.U[b][ti] = ((b & mask) == mask) ? 1 : 0;
        }
    }
    return f;
}

static Family project_family(const Family& src, int M, int kind) {
    Family f = src;
    for (int i = 0; i < f.Msz; i++) {
        for (int k = 0; k < f.m; k++) {
            f.U[i][k] = apply_map(src.U[i][k], M, kind);
            f.V[i][k] = apply_map(src.V[i][k], M, kind);
        }
    }
    return f;
}

// Expand each modulus-M coordinate r into two Z/6 coordinates (r mod 6, r / 6).
static Family expand_pair(const Family& src, int M) {
    Family f;
    f.Msz = src.Msz;
    f.m = src.m * 2;
    f.U.assign(f.Msz, vector<int>(f.m));
    f.V.assign(f.Msz, vector<int>(f.m));
    for (int i = 0; i < f.Msz; i++) {
        for (int k = 0; k < src.m; k++) {
            int ru = mod(src.U[i][k], M);
            int rv = mod(src.V[i][k], M);
            f.U[i][2 * k] = ru % 6;
            f.U[i][2 * k + 1] = (ru / 6) % 6;
            f.V[i][2 * k] = rv % 6;
            f.V[i][2 * k + 1] = (rv / 6) % 6;
        }
    }
    return f;
}

// Recombine expanded coordinates by (a,b): a*lo + b*hi mod 6.
static Family recombine(const Family& expanded, int a, int b) {
    Family f;
    f.Msz = expanded.Msz;
    f.m = expanded.m / 2;
    f.U.assign(f.Msz, vector<int>(f.m));
    f.V.assign(f.Msz, vector<int>(f.m));
    for (int i = 0; i < f.Msz; i++) {
        for (int k = 0; k < f.m; k++) {
            f.U[i][k] = mod(a * expanded.U[i][2 * k] + b * expanded.U[i][2 * k + 1], 6);
            f.V[i][k] = mod(a * expanded.V[i][2 * k] + b * expanded.V[i][2 * k + 1], 6);
        }
    }
    return f;
}

// Count off-diagonal inner products of a modulus-M family that vanish mod 6.
static void projection_leak(const Family& src, int modulus, int* off_zero_modM,
                            int* off_zero_mod6, int* diag_nonzero_mod6) {
    *off_zero_modM = 0;
    *off_zero_mod6 = 0;
    *diag_nonzero_mod6 = 0;
    for (int i = 0; i < src.Msz; i++) {
        long long ip = 0;
        for (int k = 0; k < src.m; k++) ip += 1LL * src.U[i][k] * src.V[i][k];
        if (mod((int)ip, modulus) != 0) {
            // family is supposed to be matching mod `modulus`; record anyway
        }
        if (mod((int)ip, 6) != 0) (*diag_nonzero_mod6)++;
        for (int j = 0; j < src.Msz; j++) {
            if (i == j) continue;
            long long ip2 = 0;
            for (int k = 0; k < src.m; k++) ip2 += 1LL * src.U[i][k] * src.V[j][k];
            int r = mod((int)ip2, modulus);
            if (r == 0) (*off_zero_modM)++;
            if (mod((int)ip2, 6) == 0) (*off_zero_mod6)++;
        }
    }
}

// ---------- finite fields ----------
// F4 elements 0,1,w,w+1 with w^2 = w+1.
static int f4_mul(int a, int b) {
    static int T[4][4] = {
        {0, 0, 0, 0},
        {0, 1, 2, 3},
        {0, 2, 3, 1},
        {0, 3, 1, 2},
    };
    return T[a][b];
}
static int f4_add(int a, int b) { return a ^ b; }
static int f4_trace(int a) {
    // Tr(x) = x + x^2
    return f4_add(a, f4_mul(a, a));
}
static int f4_norm(int a) { return a == 0 ? 0 : 1; }

// F9 elements a+3*b representing a + b*alpha, alpha^2 = 2 (since -1=2 mod 3,
// and x^2+1 is irreducible). Use alpha^2 = -1 = 2.
static int f9_add(int x, int y) {
    int a = (x % 3 + y % 3) % 3;
    int b = (x / 3 + y / 3) % 3;
    return a + 3 * b;
}
static int f9_mul(int x, int y) {
    int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
    // (a+b a)(c+d a) = ac + (ad+bc)a + bd a^2, a^2=2
    int re = (a * c + 2 * b * d) % 3;
    int im = (a * d + b * c) % 3;
    return re + 3 * im;
}
static int f9_trace(int x) {
    // Tr(a+b alpha) = 2a if alpha^2=2? Minimal polynomial t^2 - 2, roots alpha, -alpha=2 alpha?
    // alpha^2=2, conjugate of alpha is -alpha = 2*alpha, since 2*alpha = -alpha mod 3.
    // (a+b alpha) + (a+b*2 alpha) = 2a + (b+2b) alpha = 2a.
    return (2 * (x % 3)) % 3;
}
static int f9_norm(int x) {
    int a = x % 3, b = x / 3;
    // N = (a+b alpha)(a - b alpha) = a^2 - b^2 alpha^2 = a^2 - 2 b^2
    int n = mod(a * a - 2 * b * b, 3);
    return n;
}

static int crt6(int a2, int a3) {
    // unique r mod 6 with r=a2 mod 2, r=a3 mod 3
    for (int r = 0; r < 6; r++) if (r % 2 == a2 && r % 3 == a3) return r;
    return 0;
}

// Build a tiny matching family over a field by the scaled-simplex pattern:
// u_i = e_i, v_i = e_i, size = dimension. Then also the quadratic shell of
// size dim+1 if it works. We mainly need a seed to push through projections.
static void field_projection_trials(std::ofstream& js, bool& first) {
    // Family over F4: identity pairs, inner product 1 on diagonal? 
    // Matching wants diagonal 0. Use u_i = e_i, v_i = 0 for a degenerate test,
    // and a genuine size-2 family when dimension >= 2:
    // u0 = (1,1), v0 = (1,1) has ip 1+1=0 in F2 but in F4 1+1=0. Good.
    // Better systematic construction: for i in F4, vectors of length 2? Keep small.

    struct Trial { const char* name; int size; int dim; int ok; };
    vector<Trial> trials;

    // F_4 family of size 3 in dimension 2:
    // Search all pairs of vectors in F4^2 with diagonal field-ip 0.
    // Then expand each F4 coordinate to 2 bits and CRT with a parallel F9 family.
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

    // Enumerate a greedy matching family over F4^3.
    vector<vector<int>> U4, V4;
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) {
        vector<int> u = {a, b, c};
        // choose v with <u,v>=0 and v not making collisions with previous
        for (int d = 0; d < 4; d++) for (int e = 0; e < 4; e++) for (int f = 0; f < 4; f++) {
            vector<int> v = {d, e, f};
            if (ip4(u, v) != 0) continue;
            bool good = true;
            for (size_t i = 0; i < U4.size(); i++) {
                if (ip4(U4[i], v) == 0 || ip4(u, V4[i]) == 0) { good = false; break; }
            }
            if (!good) continue;
            U4.push_back(u); V4.push_back(v);
            goto next4;
        }
        next4:;
        if (U4.size() >= 12) break;
    }

    vector<vector<int>> U9, V9;
    for (int a = 0; a < 9; a++) for (int b = 0; b < 9; b++) {
        vector<int> u = {a, b};
        for (int d = 0; d < 9; d++) for (int e = 0; e < 9; e++) {
            vector<int> v = {d, e};
            if (ip9(u, v) != 0) continue;
            bool good = true;
            for (size_t i = 0; i < U9.size(); i++) {
                if (ip9(U9[i], v) == 0 || ip9(u, V9[i]) == 0) { good = false; break; }
            }
            if (!good) continue;
            U9.push_back(u); V9.push_back(v);
            goto next9;
        }
        next9:;
        if (U9.size() >= 12) break;
    }

    auto emit = [&](const char* name, int size, int dim, int ok) {
        if (!first) js << ",\n";
        first = false;
        js << "    {\"name\":\"" << name << "\",\"size\":" << size
           << ",\"dim\":" << dim << ",\"mv6\":" << (ok ? "true" : "false") << "}";
    };

    // Trace projection: each F4 coordinate -> F2 trace, each F9 -> F3 trace, CRT.
    // Dimension: take min sizes, pair indexwise, dimension 3+2=5 if we concatenate
    // traces... Traces of coordinates give F2^3 and F3^2, dimensions differ.
    // Use product family of size min, dimension 3 on the F4 side expanded? 
    // Direct trace of the field inner product is not a Z/6 inner product.
    // Build explicit Z/6 vectors by expanding F4 into (bit0, bit1) in F2 and
    // F9 into (digit0, digit1) in F3, then CRT coordinatewise after padding.
    auto expand_product = [&](bool use_trace_not_basis) {
        int sz = std::min(U4.size(), U9.size());
        // F4^3 -> 6 binary coords; F9^2 -> 4 ternary coords. Pad to 6.
        int dim = 6;
        Family f;
        f.m = dim; f.Msz = sz;
        f.U.assign(sz, vector<int>(dim));
        f.V.assign(sz, vector<int>(dim));
        for (int i = 0; i < sz; i++) {
            int bU[6] = {0}, bV[6] = {0}, tU[6] = {0}, tV[6] = {0};
            for (int k = 0; k < 3; k++) {
                int xu = U4[i][k], xv = V4[i][k];
                if (use_trace_not_basis) {
                    bU[k] = f4_trace(xu) & 1;
                    bV[k] = f4_trace(xv) & 1;
                } else {
                    bU[2 * k] = xu & 1;
                    bU[2 * k + 1] = (xu >> 1) & 1;
                    bV[2 * k] = xv & 1;
                    bV[2 * k + 1] = (xv >> 1) & 1;
                }
            }
            for (int k = 0; k < 2; k++) {
                int xu = U9[i][k], xv = V9[i][k];
                if (use_trace_not_basis) {
                    tU[k] = f9_trace(xu);
                    tV[k] = f9_trace(xv);
                } else {
                    tU[2 * k] = xu % 3;
                    tU[2 * k + 1] = xu / 3;
                    tV[2 * k] = xv % 3;
                    tV[2 * k + 1] = xv / 3;
                }
            }
            for (int k = 0; k < dim; k++) {
                f.U[i][k] = crt6(bU[k] & 1, tU[k] % 3);
                f.V[i][k] = crt6(bV[k] & 1, tV[k] % 3);
            }
        }
        int bi, bj, bip;
        int ok = check_mv6(f, &bi, &bj, &bip) ? 1 : 0;
        return std::tuple<Family, int>(f, ok);
    };

    {
        auto [f, ok] = expand_product(false);
        emit("f4xf9_basis_expand", f.Msz, f.m, ok);
    }
    {
        auto [f, ok] = expand_product(true);
        emit("f4xf9_trace_expand", f.Msz, f.m, ok);
    }

    // Norm predicate is nonlinear, so it is recorded only as a diagnostic:
    // count pairs whose field inner products are nonzero but both norms...
    // Norm of a nonzero field ip can still be used only after producing vectors.
    int norm_diag_ok = 1, norm_off_fail = 0, checked = 0;
    int sz = std::min(U4.size(), U9.size());
    for (int i = 0; i < sz; i++) {
        int n4 = f4_norm(ip4(U4[i], V4[i]));
        int n9 = f9_norm(ip9(U9[i], V9[i]));
        if (!(n4 == 0 && n9 == 0)) norm_diag_ok = 0;
        for (int j = 0; j < sz; j++) {
            if (i == j) continue;
            checked++;
            int a4 = f4_norm(ip4(U4[i], V4[j]));
            int a9 = f9_norm(ip9(U9[i], V9[j]));
            // Combined Z/6 value is zero iff both norms vanish, iff both field ips vanish.
            if (a4 == 0 && a9 == 0) norm_off_fail++;
        }
    }
    if (!first) js << ",\n";
    first = false;
    js << "    {\"name\":\"f4xf9_norm_predicate\",\"size\":" << sz
       << ",\"diag_ok\":" << norm_diag_ok
       << ",\"off_zero_pairs\":" << norm_off_fail
       << ",\"off_pairs\":" << checked
       << ",\"note\":\"norm detects field zero, but is not a Z/6 inner product\"}";

    (void)trials;
}

static void write_family(const std::string& path, const Family& f) {
    std::ofstream out(path);
    out << f.m << " " << f.Msz << "\n";
    for (int i = 0; i < f.Msz; i++) {
        for (int k = 0; k < f.m; k++) {
            if (k) out << " ";
            out << f.U[i][k];
        }
        out << " | ";
        for (int k = 0; k < f.m; k++) {
            if (k) out << " ";
            out << f.V[i][k];
        }
        out << "\n";
    }
}

int main() {
    std::system("mkdir -p out");
    std::ofstream js("out/results.json");
    js << "{\n";

    // ----- residue obstruction -----
    js << "  \"residue_obstruction\": {\n";
    int mods[3] = {12, 18, 30};
    for (int mi = 0; mi < 3; mi++) {
        int M = mods[mi];
        js << "    \"" << M << "\": [";
        bool first = true;
        for (int r = 1; r < M; r++) {
            if (r % 6 == 0) {
                if (!first) js << ", ";
                first = false;
                js << r;
            }
        }
        js << "]" << (mi < 2 ? "," : "") << "\n";
    }
    js << "  },\n";

    // ----- covering projections -----
    js << "  \"coverings\": [\n";
    bool firstc = true;
    double best_lambda = 0;
    int best_lambda_W = 0, best_lambda_d2 = 0, best_lambda_d3 = 0;
    std::string best_lambda_src;

    auto record_cover = [&](const char* name, int modulus, int degree, int W,
                            int d2, int d3, int projected_mod, int proj_W, int proj_first) {
        double lambda = 0;
        if (d2 >= 0 && d3 >= 0) lambda = (proj_W + 1.0) / ((d2 + 1.0) * (d3 + 1.0));
        bool indicator = std::string(name).find("indicator") != std::string::npos;
        if (!indicator && projected_mod == 6 && lambda > best_lambda) {
            best_lambda = lambda;
            best_lambda_W = proj_W;
            best_lambda_d2 = d2;
            best_lambda_d3 = d3;
            best_lambda_src = name;
        }
        if (!firstc) js << ",\n";
        firstc = false;
        js << "    {\"name\":\"" << name << "\",\"modulus\":" << modulus
           << ",\"degree\":" << degree << ",\"W\":" << W
           << ",\"d2\":" << d2 << ",\"d3\":" << d3
           << ",\"projected_modulus\":" << projected_mod
           << ",\"projected_W\":" << proj_W
           << ",\"projected_first_zero\":" << proj_first
           << ",\"lambda\":" << lambda << "}";
        std::printf("COVER %s mod=%d deg=%d W=%d projW=%d lambda=%.4f\n",
                    name, modulus, degree, W, proj_W, lambda);
    };

    // Native Z/6 BBR coverings and higher-modulus coverings, then reduction mod 6.
    for (int e2 = 1; e2 <= 4; e2++) {
        for (int e3 = 1; e3 <= 3; e3++) {
            int limit = 400;
            Cover c6 = bbr_cover(6, e2, e3, 0, limit);
            char name[80];
            std::snprintf(name, sizeof name, "bbr6_e2_%d_e3_%d", e2, e3);
            record_cover(name, 6, c6.degree, c6.W, c6.d2, c6.d3, 6, c6.W, c6.first_zero);

            Cover c12 = bbr_cover(12, e2 + 1, e3, 0, limit); // 4 * 3^{e3}
            std::snprintf(name, sizeof name, "bbr12_e2_%d_e3_%d", e2 + 1, e3);
            vector<int> red = reduce_values(c12.values, 6);
            int fz = first_fail(red, 6);
            int pW = fz < 0 ? limit : (fz == 0 ? 0 : fz - 1);
            // After reduction the binary degree is at most the Z/4 degree, but the
            // Z/6 binary component only sees mod 2. Record the native degrees.
            record_cover(name, 12, c12.degree, c12.W, c12.d2, c12.d3, 6, pW, fz);

            Cover c18 = bbr_cover(18, e2, e3 + 1, 0, limit);
            std::snprintf(name, sizeof name, "bbr18_e2_%d_e3_%d", e2, e3 + 1);
            red = reduce_values(c18.values, 6);
            fz = first_fail(red, 6);
            pW = fz < 0 ? limit : (fz == 0 ? 0 : fz - 1);
            record_cover(name, 18, c18.degree, c18.W, c18.d2, c18.d3, 6, pW, fz);

            for (int e5 = 1; e5 <= 2; e5++) {
                Cover c30 = bbr_cover(30, e2, e3, e5, limit);
                std::snprintf(name, sizeof name, "bbr30_e2_%d_e3_%d_e5_%d", e2, e3, e5);
                red = reduce_values(c30.values, 6);
                fz = first_fail(red, 6);
                pW = fz < 0 ? limit : (fz == 0 ? 0 : fz - 1);
                record_cover(name, 30, c30.degree, c30.W, c30.d2, c30.d3, 6, pW, fz);

                // Also test the indicator projection: 0 stays 0, every nonzero
                // residue mod 30 becomes 1 mod 6. This preserves the OR zero set
                // of the Z/30 polynomial, but it is not coefficient reduction.
                vector<int> ind(c30.values.size());
                for (size_t s = 0; s < ind.size(); s++) ind[s] = (mod(c30.values[s], 30) == 0 ? 0 : 1);
                int fz2 = first_fail(ind, 6);
                int pW2 = fz2 < 0 ? limit : (fz2 == 0 ? 0 : fz2 - 1);
                std::snprintf(name, sizeof name, "bbr30_indicator_e2_%d_e3_%d_e5_%d", e2, e3, e5);
                // The indicator is not claimed to be a degree-d polynomial over Z/6.
                // Record projected_W, and set lambda using the Z/30 degree only as a diagnostic.
                record_cover(name, 30, c30.degree, c30.W, c30.d2, c30.d3, 6, pW2, fz2);
            }
        }
    }
    js << "\n  ],\n";

    // ----- Grolmusz families and projections -----
    js << "  \"projections\": [\n";
    bool firstp = true;
    int best_valid_size = 0, best_valid_dim = 0;
    std::string best_valid_name;
    int captures = 0;

    auto emit_proj = [&](const std::string& name, int modulus, int h, int degree,
                         int dim, int size, int mapkind, int valid,
                         int leak6, int diagbad) {
        if (!firstp) js << ",\n";
        firstp = false;
        js << "    {\"name\":\"" << name << "\",\"modulus\":" << modulus
           << ",\"h\":" << h << ",\"degree\":" << degree
           << ",\"dim\":" << dim << ",\"size\":" << size
           << ",\"map\":" << mapkind
           << ",\"valid_mv6\":" << (valid ? "true" : "false")
           << ",\"offdiag_zero_mod6\":" << leak6
           << ",\"diag_nonzero_mod6\":" << diagbad << "}";
        std::printf("PROJ %s dim=%d size=%d valid=%d leak6=%d diagbad=%d\n",
                    name.c_str(), dim, size, valid, leak6, diagbad);
        if (valid && size > best_valid_size) {
            best_valid_size = size;
            best_valid_dim = dim;
            best_valid_name = name;
        }
    };

    // Small Boolean lengths. Degree is the BBR degree for that modulus and h.
    for (int h = 4; h <= 8; h++) {
        // Choose exponents so the covering period exceeds h.
        struct Spec { int modulus; int e2, e3, e5; };
        vector<Spec> specs = {
            {6, 2, 1, 0},   // period 4*3=12
            {12, 2, 1, 0},  // period 4*3=12
            {18, 1, 2, 0},  // period 2*9=18
            {30, 1, 1, 1},  // period 2*3*5=30
        };
        if (h > 6) {
            specs = {
                {6, 2, 2, 0},
                {12, 3, 1, 0},
                {18, 2, 2, 0},
                {30, 2, 1, 1},
            };
        }
        for (auto sp : specs) {
            Cover cov = bbr_cover(sp.modulus, sp.e2, sp.e3, sp.e5, h);
            if (cov.W < h) {
                std::printf("SKIP modulus %d h=%d W=%d\n", sp.modulus, h, cov.W);
                continue;
            }
            Family fam = grolmusz_family(h, cov.values, sp.modulus, cov.degree);
            int offM, off6, diagbad;
            projection_leak(fam, sp.modulus, &offM, &off6, &diagbad);
            // Native matching check mod `modulus` is not the target; still record leak.
            int map_count = (sp.modulus == 6 ? 1 : 5);
            for (int kind = 0; kind < map_count; kind++) {
                Family pf = (sp.modulus == 6) ? fam : project_family(fam, sp.modulus, kind);
                // Reduce stored residues into 0..5 for the Z/6 check.
                for (int i = 0; i < pf.Msz; i++)
                    for (int k = 0; k < pf.m; k++) {
                        pf.U[i][k] = mod(pf.U[i][k], 6);
                        pf.V[i][k] = mod(pf.V[i][k], 6);
                    }
                int bi, bj, bip;
                bool ok = check_mv6(pf, &bi, &bj, &bip);
                char name[120];
                std::snprintf(name, sizeof name, "grol_m%d_h%d_map%d", sp.modulus, h, kind);
                emit_proj(name, sp.modulus, h, cov.degree, pf.m, pf.Msz, kind, ok ? 1 : 0, off6, diagbad);
                if (ok) {
                    write_family(std::string("out/") + name + ".txt", pf);
                    for (int si = 0; si < 7; si++) {
                        if (STANDING_M[si] == pf.m && STANDING_SZ[si] > 0 && pf.Msz > STANDING_SZ[si])
                            captures++;
                    }
                }
            }
            if (sp.modulus != 6) {
                Family ex = expand_pair(fam, sp.modulus);
                int bi, bj, bip;
                bool ok = check_mv6(ex, &bi, &bj, &bip);
                char name[120];
                std::snprintf(name, sizeof name, "grol_m%d_h%d_expand", sp.modulus, h);
                emit_proj(name, sp.modulus, h, cov.degree, ex.m, ex.Msz, 100, ok ? 1 : 0, off6, diagbad);
                if (ok) write_family(std::string("out/") + name + ".txt", ex);

                for (int a = 0; a < 6; a++) {
                    for (int b = 0; b < 6; b++) {
                        if (a == 0 && b == 0) continue;
                        Family rc = recombine(ex, a, b);
                        bool ok2 = check_mv6(rc, &bi, &bj, &bip);
                        if (ok2) {
                            std::snprintf(name, sizeof name, "grol_m%d_h%d_rec_%d_%d", sp.modulus, h, a, b);
                            emit_proj(name, sp.modulus, h, cov.degree, rc.m, rc.Msz, 200 + 6 * a + b, 1, off6, diagbad);
                            write_family(std::string("out/") + name + ".txt", rc);
                        }
                    }
                }
            }
        }
    }
    js << "\n  ],\n";

    // ----- field / product-ring projections -----
    js << "  \"field_trials\": [\n";
    bool firstf = true;
    field_projection_trials(js, firstf);
    js << "\n  ],\n";

    js << "  \"best_lambda\": " << best_lambda << ",\n";
    js << "  \"best_lambda_source\": \"" << best_lambda_src << "\",\n";
    js << "  \"best_lambda_d2\": " << best_lambda_d2 << ",\n";
    js << "  \"best_lambda_d3\": " << best_lambda_d3 << ",\n";
    js << "  \"best_lambda_W\": " << best_lambda_W << ",\n";
    js << "  \"best_valid_projected_size\": " << best_valid_size << ",\n";
    js << "  \"best_valid_projected_dim\": " << best_valid_dim << ",\n";
    js << "  \"best_valid_projected_name\": \"" << best_valid_name << "\",\n";
    js << "  \"record_smashes\": " << captures << "\n";
    js << "}\n";

    std::printf("BEST_LAMBDA %.6f from %s W=%d\n", best_lambda, best_lambda_src.c_str(), best_lambda_W);
    std::printf("BEST_VALID_PROJECTED size=%d dim=%d name=%s\n",
                best_valid_size, best_valid_dim, best_valid_name.c_str());
    std::printf("RECORD_SMASHES %d\n", captures);
    return 0;
}
