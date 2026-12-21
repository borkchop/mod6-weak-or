// Follow-up: Hermitian point-stabilizer samples, norm-trace degrees, d=4 N=37 samples.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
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

static inline int fadd(int x, int y) { return ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3); }
static inline int fmul(int x, int y) {
    int a = x % 3, b = x / 3, c = y % 3, d = y / 3;
    return ((a * c + 2 * b * d) % 3) + 3 * ((a * d + b * c) % 3);
}
static inline int fpow(int x, int n) {
    int r = 1; while (n) { if (n & 1) r = fmul(r, x); x = fmul(x, x); n >>= 1; } return r;
}
static inline int finv(int x) { return fpow(x, 7); }
static inline int frob(int x) { return fpow(x, 3); }
struct Pt {
    int x, y, z;
    bool operator<(const Pt& o) const {
        if (x != o.x) return x < o.x; if (y != o.y) return y < o.y; return z < o.z;
    }
    bool operator==(const Pt& o) const { return x == o.x && y == o.y && z == o.z; }
};
static Pt norm_pt(int x, int y, int z) {
    int v[3] = {x, y, z};
    for (int i = 0; i < 3; i++) if (v[i]) {
        int inv = finv(v[i]);
        return {fmul(inv, v[0]), fmul(inv, v[1]), fmul(inv, v[2])};
    }
    return {0, 0, 0};
}
static bool unitary(const int A[3][3]) {
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) {
        int s = 0;
        for (int k = 0; k < 3; k++) s = fadd(s, fmul(frob(A[k][i]), A[k][j]));
        if (s != ((i == j) ? 1 : 0)) return false;
    }
    return true;
}

static int anf_degree_small(int N, const vector<uint8_t>& val) {
    uint32_t LIM = 1u << N;
    vector<uint8_t> a = val;
    for (int i = 0; i < N; i++)
        for (uint32_t m = 0; m < LIM; m++) if (m & (1u << i)) a[m] ^= a[m ^ (1u << i)];
    int deg = 0;
    for (uint32_t m = 0; m < LIM; m++) if (a[m]) deg = max(deg, __builtin_popcount(m));
    return deg;
}

int main(int argc, char** argv) {
    string outdir = argc >= 2 ? argv[1] : "experiments/wave32c";
    FILE* log = fopen((outdir + "/followup_log.txt").c_str(), "w");
    if (!log) log = stdout;
    auto LOG = [&](const string& s) {
        fprintf(log, "%s\n", s.c_str()); fflush(log);
        printf("%s\n", s.c_str()); fflush(stdout);
    };
    LOG("FOLLOWUP_START");

    // Hermitian group and point stabilizer.
    vector<Pt> unital; set<Pt> seen;
    for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) for (int z = 0; z < 9; z++) {
        if (!x && !y && !z) continue;
        Pt p = norm_pt(x, y, z);
        if (!seen.insert(p).second) continue;
        if (fadd(fadd(fpow(p.x, 4), fpow(p.y, 4)), fpow(p.z, 4)) == 0) unital.push_back(p);
    }
    map<Pt, int> idx; for (int i = 0; i < 28; i++) idx[unital[i]] = i;
    set<array<int, 28>> perms; int A[3][3];
    for (int code = 0; code < 387420489; code++) {
        int t = code;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { A[i][j] = t % 9; t /= 9; }
        if (!unitary(A)) continue;
        for (int twist = 0; twist < 2; twist++) {
            array<int, 28> pi{}; bool ok = true;
            for (int i = 0; i < 28; i++) {
                int c[3] = {unital[i].x, unital[i].y, unital[i].z};
                if (twist) for (int k = 0; k < 3; k++) c[k] = frob(c[k]);
                int r[3] = {0, 0, 0};
                for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
                    r[a] = fadd(r[a], fmul(A[a][b], c[b]));
                auto it = idx.find(norm_pt(r[0], r[1], r[2]));
                if (it == idx.end()) { ok = false; break; }
                pi[i] = it->second;
            }
            if (ok) perms.insert(pi);
        }
    }
    vector<array<int, 28>> stab;
    for (auto& g : perms) if (g[0] == 0) stab.push_back(g);
    char buf[256];
    snprintf(buf, sizeof(buf), "hermitian_stab %zu group %zu time=%.2f", stab.size(), perms.size(), elapsed());
    LOG(buf);

    // monomial orbits under stabilizer, d=3
    vector<uint32_t> mons;
    for (int i = 0; i < 28; i++) mons.push_back(1u << i);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) mons.push_back((1u << i) | (1u << j));
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++)
        mons.push_back((1u << i) | (1u << j) | (1u << k));
    map<uint32_t, int> id; for (int i = 0; i < (int)mons.size(); i++) id[mons[i]] = i;
    auto apply = [&](const array<int, 28>& g, uint32_t m) {
        uint32_t r = 0; for (int i = 0; i < 28; i++) if (m & (1u << i)) r |= 1u << g[i]; return r;
    };
    vector<int> orb(mons.size(), -1); int M = 0;
    for (int i = 0; i < (int)mons.size(); i++) if (orb[i] < 0) {
        vector<int> st = {i}; orb[i] = M;
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            for (auto& g : stab) {
                int v = id[apply(g, mons[u])];
                if (orb[v] < 0) { orb[v] = M; st.push_back(v); }
            }
        }
        M++;
    }
    snprintf(buf, sizeof(buf), "hermitian_stab_M_d3 %d", M);
    LOG(buf);

    auto orbit_eval = [&](const vector<int>& qc, const vector<int>& fc, uint32_t mask, int& qv, int& fv) {
        vector<int> cnt(M, 0);
        for (int i = 0; i < (int)mons.size(); i++)
            if ((mons[i] & mask) == mons[i]) cnt[orb[i]]++;
        qv = 0; fv = 0;
        for (int i = 0; i < M; i++) { qv ^= (qc[i] & (cnt[i] & 1)); fv += fc[i] * cnt[i]; }
        fv %= 3;
    };

    mt19937 rng(2803);
    vector<uint32_t> low;
    for (uint32_t m = 1; m < (1u << 28); m++) if (__builtin_popcount(m) <= 3) low.push_back(m);
    int samples = 0, hits = 0;
    vector<int> qc(M), fc(M);
    while (samples < 6000 && elapsed() < 110) {
        for (int i = 0; i < M; i++) { qc[i] = rng() & 1; fc[i] = rng() % 3; }
        samples++;
        bool bad = false;
        for (uint32_t m : low) {
            int qv, fv; orbit_eval(qc, fc, m, qv, fv);
            if (qv == 0 && fv == 0) { bad = true; break; }
        }
        if (!bad) {
            for (int t = 0; t < 3000 && !bad; t++) {
                uint32_t m = rng(); if (!m) continue;
                int qv, fv; orbit_eval(qc, fc, m, qv, fv);
                if (qv == 0 && fv == 0) bad = true;
            }
        }
        if (!bad) {
            // full cube
            long long b = 0;
            for (uint32_t x = 1; x < (1u << 28); x++) {
                int qv = 0, fv = 0;
                for (int i = 0; i < (int)mons.size(); i++) if ((mons[i] & x) == mons[i]) {
                    qv ^= qc[orb[i]]; fv += fc[orb[i]];
                }
                fv %= 3;
                if ((qv & 1) == 0 && fv == 0) { b++; break; }
                if (x == (1u << 28) - 1) break;
            }
            if (b == 0) { hits++; LOG("HERMITIAN_STAB_WITNESS"); }
        }
    }
    snprintf(buf, sizeof(buf), "hermitian_stab_samples=%d hits=%d time=%.2f", samples, hits, elapsed());
    LOG(buf);
    if (!hits) LOG(elapsed() >= 110 ? "HERMITIAN_STAB UNKNOWN" : "HERMITIAN_STAB NO_HIT_SAMPLE");

    // Norm-trace over F8: x^7 = Tr(y). Use 16 of the affine points and measure degree
    // of "sum of selected x-coordinates is zero".
    auto f8mul = [](int x, int y) {
        int r = 0; for (int i = 0; i < 3; i++) if ((y >> i) & 1) r ^= x << i;
        for (int k = 5; k >= 3; k--) if ((r >> k) & 1) {
            r ^= 1 << k;
            if (k == 3) r ^= 0b011;
            if (k == 4) r ^= 0b110;
            if (k == 5) r ^= 0b111;
        }
        return r & 7;
    };
    auto f8pow = [&](int x, int n) { int r = 1; while (n) { if (n & 1) r = f8mul(r, x); x = f8mul(x, x); n >>= 1; } return r; };
    vector<pair<int, int>> nt;
    for (int x = 0; x < 8; x++) for (int y = 0; y < 8; y++) {
        int tr = y ^ f8pow(y, 2) ^ f8pow(y, 4);
        if (f8pow(x, 7) == tr) nt.push_back({x, y});
    }
    snprintf(buf, sizeof(buf), "norm_trace_points %zu", nt.size());
    LOG(buf);
    if (nt.size() >= 16) {
        int N = 16; uint32_t LIM = 1u << N;
        vector<uint8_t> qv(LIM);
        for (uint32_t mask = 0; mask < LIM; mask++) {
            int sx = 0;
            for (int i = 0; i < N; i++) if (mask & (1u << i)) sx ^= nt[i].first;
            qv[mask] = sx ? 1 : 0;
            if (mask == LIM - 1) break;
        }
        snprintf(buf, sizeof(buf), "norm_trace_first16_sumx_deg %d", anf_degree_small(N, qv));
        LOG(buf);
    }

    // d=4, N=37 random sample with weight<=2 filter. Incomplete search.
    {
        int N = 37, d = 4;
        // Too many monomials to store densely; evaluate random sparse pairs.
        mt19937 rng2(37);
        int samples2 = 0, surv = 0;
        vector<uint64_t> lows;
        for (int i = 0; i < N; i++) lows.push_back(1ULL << i);
        for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) lows.push_back((1ULL << i) | (1ULL << j));
        while (samples2 < 200 && elapsed() < 165) {
            samples2++;
            // random dense coefficients would need all monomials; skip dense.
            // Use a random cubic/quartic with 40 random monomials of degree <=4.
            vector<pair<uint64_t, int>> qm, fm;
            for (int t = 0; t < 40; t++) {
                int k = 1 + (rng2() % 4);
                uint64_t mask = 0;
                while (__builtin_popcountll(mask) < k) mask |= 1ULL << (rng2() % N);
                qm.push_back({mask, (int)(rng2() & 1)});
                fm.push_back({mask, (int)(rng2() % 3)});
            }
            bool bad = false;
            for (uint64_t x : lows) {
                int qv = 0, fv = 0;
                for (auto [m, c] : qm) if ((m & x) == m) qv ^= c;
                for (auto [m, c] : fm) if ((m & x) == m) fv += c;
                fv %= 3;
                if (qv == 0 && fv == 0) { bad = true; break; }
            }
            if (!bad) surv++;
        }
        snprintf(buf, sizeof(buf), "d4_n37_sparse_samples=%d lowweight_survivors=%d", samples2, surv);
        LOG(buf);
        LOG("D4_N37_SPARSE UNKNOWN");
        (void)d;
    }

    snprintf(buf, sizeof(buf), "FOLLOWUP_END time=%.2f", elapsed());
    LOG(buf);
    if (log != stdout) fclose(log);
    return 0;
}
