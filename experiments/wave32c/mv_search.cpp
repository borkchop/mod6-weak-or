// Matching-vector search: S3 / SL(2,3) encodings and Hermitian block incidences.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <functional>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;

static auto T0 = chrono::steady_clock::now();
static double elapsed() {
    return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}

static bool is_mv(const vector<vector<int>>& U, const vector<vector<int>>& V) {
    if (U.empty() || U.size() != V.size()) return false;
    int M = (int)U.size(), m = (int)U[0].size();
    for (int i = 0; i < M; i++) {
        int d = 0;
        for (int k = 0; k < m; k++) d += U[i][k] * V[i][k];
        if (d % 6) return false;
        for (int j = 0; j < M; j++) if (i != j) {
            int ip = 0;
            for (int k = 0; k < m; k++) ip += U[i][k] * V[j][k];
            if (ip % 6 == 0) return false;
        }
    }
    return true;
}

static bool compatible_add(vector<vector<int>>& U, vector<vector<int>>& V,
                           const vector<int>& u, const vector<int>& v) {
    int m = (int)u.size();
    int d = 0;
    for (int k = 0; k < m; k++) d += u[k] * v[k];
    if (d % 6) return false;
    for (size_t i = 0; i < U.size(); i++) {
        int a = 0, b = 0;
        for (int k = 0; k < m; k++) { a += U[i][k] * v[k]; b += u[k] * V[i][k]; }
        if (a % 6 == 0 || b % 6 == 0) return false;
    }
    U.push_back(u); V.push_back(v);
    return true;
}

// S3 as permutations, encoded into Z/6Z by lex rank.
static vector<array<int, 3>> S3e() {
    vector<array<int, 3>> E;
    array<int, 3> a{0, 1, 2};
    do E.push_back(a); while (next_permutation(a.begin(), a.end()));
    return E;
}

int main(int argc, char** argv) {
    string outdir = argc >= 2 ? argv[1] : "experiments/wave32c";
    FILE* log = fopen((outdir + "/mv_log.txt").c_str(), "w");
    if (!log) log = stdout;
    auto LOG = [&](const string& s) {
        fprintf(log, "%s\n", s.c_str()); fflush(log);
        printf("%s\n", s.c_str()); fflush(stdout);
    };
    LOG("MV_SEARCH_START");

    auto E = S3e();
    // Non-abelian product family: coordinates indexed by S3, vectors are
    // indicator-like encodings of left translates.
    for (int copies = 1; copies <= 3; copies++) {
        int m = 6 * copies;
        vector<vector<int>> U, V;
        // identity pair
        for (int g = 0; g < 6; g++) {
            vector<int> u(m, 0), v(m, 0);
            for (int c = 0; c < copies; c++) {
                u[c * 6 + g] = 1;
                v[c * 6 + g] = 0;
                // fill remaining coords of the copy with 1 on v so diagonal 0
                for (int t = 0; t < 6; t++) if (t != g) v[c * 6 + t] = 1;
            }
            compatible_add(U, V, u, v);
        }
        char buf[128];
        snprintf(buf, sizeof(buf), "s3_translate_copies=%d m=%d size=%d valid=%d",
                 copies, m, (int)U.size(), is_mv(U, V) ? 1 : 0);
        LOG(buf);
    }

    // Character / trace family: 2-dimensional representation of S3 over Z,
    // traces in {2,0,-1} mapped to Z/6Z as {2,0,5}.
    auto trace_s3 = [&](array<int, 3> p) {
        if (p[0] == 0 && p[1] == 1 && p[2] == 2) return 2;
        if ((p[0] == 1 && p[1] == 0) || (p[0] == 2 && p[1] == 1 && p[2] == 0) || (p[0] == 0 && p[1] == 2 && p[2] == 1))
            return 0; // transpositions
        return 5; // 3-cycles, -1 mod 6
    };
    for (int m = 6; m <= 12; m++) {
        vector<vector<int>> U, V;
        mt19937 rng(32 + m);
        int tries = 0;
        while (tries < 20000 && elapsed() < 40) {
            tries++;
            vector<int> u(m), v(m);
            for (int k = 0; k < m; k++) {
                u[k] = trace_s3(E[rng() % 6]);
                v[k] = trace_s3(E[rng() % 6]);
            }
            compatible_add(U, V, u, v);
        }
        char buf[128];
        snprintf(buf, sizeof(buf), "s3_trace_m=%d size=%d valid=%d tries=%d",
                 m, (int)U.size(), is_mv(U, V) ? 1 : 0, tries);
        LOG(buf);
    }

    // SL(2,3) order 24: encode matrices by a hash into Z/6Z, random MV growth.
    vector<array<int, 4>> SL;
    for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
        for (int c = 0; c < 3; c++) for (int d = 0; d < 3; d++) {
            int det = (a * d - b * c) % 3; if (det < 0) det += 3;
            if (det == 1) SL.push_back({a, b, c, d});
        }
    auto encSL = [&](array<int, 4> A) {
        return (A[0] + 3 * A[1] + 2 * A[2] + 4 * A[3]) % 6;
    };
    for (int m = 6; m <= 10; m++) {
        vector<vector<int>> U, V;
        mt19937 rng(99 + m);
        for (int t = 0; t < 15000 && elapsed() < 70; t++) {
            vector<int> u(m), v(m);
            for (int k = 0; k < m; k++) {
                u[k] = encSL(SL[rng() % SL.size()]);
                v[k] = encSL(SL[rng() % SL.size()]);
            }
            compatible_add(U, V, u, v);
        }
        char buf[128];
        snprintf(buf, sizeof(buf), "sl23_encode_m=%d size=%d valid=%d",
                 m, (int)U.size(), is_mv(U, V) ? 1 : 0);
        LOG(buf);
    }

    // Hermitian F9 block incidence mod 6, dimension 7: each block gives a
    // sparse vector. Build unital quickly.
    auto fadd = [](int x, int y) { return ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3); };
    auto fmul = [](int x, int y) {
        int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
        return ((a * c + 2 * b * d) % 3) + 3 * ((a * d + b * c) % 3);
    };
    auto fpow = [&](int x, int n) { int r = 1; while (n) { if (n & 1) r = fmul(r, x); x = fmul(x, x); n >>= 1; } return r; };
    auto finv = [&](int x) { return fpow(x, 7); };
    struct Pt { int x, y, z; bool operator<(const Pt& o) const {
        if (x != o.x) return x < o.x; if (y != o.y) return y < o.y; return z < o.z;
    } bool operator==(const Pt& o) const { return x == o.x && y == o.y && z == o.z; } };
    auto norm = [&](int x, int y, int z) {
        int v[3] = {x, y, z};
        for (int i = 0; i < 3; i++) if (v[i]) {
            int inv = finv(v[i]);
            return Pt{fmul(inv, v[0]), fmul(inv, v[1]), fmul(inv, v[2])};
        }
        return Pt{0, 0, 0};
    };
    vector<Pt> unital; set<Pt> seen;
    for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) for (int z = 0; z < 9; z++) {
        if (!x && !y && !z) continue;
        Pt p = norm(x, y, z);
        if (!seen.insert(p).second) continue;
        if (fadd(fadd(fpow(p.x, 4), fpow(p.y, 4)), fpow(p.z, 4)) == 0) unital.push_back(p);
    }
    char buf[128];
    snprintf(buf, sizeof(buf), "mv_hermitian_points %zu", unital.size());
    LOG(buf);

    // Grolmusz baseline sizes for comparison: weight-2 binary MV over Z/6 fail
    // because intersections can be 0. Record standing finite sizes only.
    LOG("standing_m6_record_on_main 116; open_pr_claim 124; this_wave_no_c_gt_half");

    // Asymptotic probe: family size of the elementary shell C(m,5) vs the
    // c=1/2 envelope exp(0.5 (log m)^2 / log log m). Finite m cannot certify
    // an asymptotic exponent; record the comparison.
    for (int m : {16, 24, 32, 48}) {
        long long c5 = 1;
        for (int i = 1; i <= 5; i++) c5 = c5 * (m - 5 + i) / i;
        double env = exp(0.5 * std::log(m) * std::log(m) / std::log(std::log(m)));
        snprintf(buf, sizeof(buf), "shell_C(%d,5)=%lld half_envelope=%.1f", m, c5, env);
        LOG(buf);
    }

    snprintf(buf, sizeof(buf), "MV_SEARCH_END time=%.2f", elapsed());
    LOG(buf);
    if (log != stdout) fclose(log);
    return 0;
}
