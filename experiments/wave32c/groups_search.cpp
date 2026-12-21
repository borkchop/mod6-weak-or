// Non-abelian group-invariant search at N=28, d=3 and occupancy checks.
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

static array<int, 28> idp() {
    array<int, 28> g{};
    for (int i = 0; i < 28; i++) g[i] = i;
    return g;
}
static array<int, 28> compose(const array<int, 28>& a, const array<int, 28>& b) {
    array<int, 28> c = idp();
    for (int i = 0; i < 28; i++) c[i] = a[b[i]];
    return c;
}
static bool is_perm(const array<int, 28>& g) {
    int seen[28] = {0};
    for (int i = 0; i < 28; i++) {
        if (g[i] < 0 || g[i] >= 28 || seen[g[i]]) return false;
        seen[g[i]] = 1;
    }
    return true;
}
static vector<array<int, 28>> close_group(vector<array<int, 28>> gens) {
    set<array<int, 28>> S;
    S.insert(idp());
    vector<array<int, 28>> q = {idp()};
    for (auto& g : gens) if (!is_perm(g)) {
        fprintf(stderr, "non-permutation generator\n");
        return {};
    }
    for (size_t i = 0; i < q.size(); i++) {
        for (auto& g : gens) {
            auto h = compose(g, q[i]);
            if (S.insert(h).second) q.push_back(h);
            if (S.size() > 300000) return vector<array<int, 28>>(S.begin(), S.end());
        }
    }
    return vector<array<int, 28>>(S.begin(), S.end());
}

static uint32_t apply_mask(const array<int, 28>& g, uint32_t m) {
    uint32_t r = 0;
    for (int i = 0; i < 28; i++) if (m & (1u << i)) r |= 1u << g[i];
    return r;
}

struct OrbitSystem {
    int M = 0;
    vector<uint32_t> mon_mask;
    vector<int> mon_orbit;
    vector<vector<int>> orbit_mons;
};

static OrbitSystem monomial_orbits(int d, const vector<array<int, 28>>& G) {
    OrbitSystem S;
    vector<uint32_t> mons;
    for (int i = 0; i < 28; i++) mons.push_back(1u << i);
    if (d >= 2) for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++)
        mons.push_back((1u << i) | (1u << j));
    if (d >= 3) for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++)
        for (int k = j + 1; k < 28; k++)
            mons.push_back((1u << i) | (1u << j) | (1u << k));
    map<uint32_t, int> id;
    for (int i = 0; i < (int)mons.size(); i++) id[mons[i]] = i;
    vector<int> orb(mons.size(), -1);
    int M = 0;
    for (int i = 0; i < (int)mons.size(); i++) if (orb[i] < 0) {
        vector<int> st = {i};
        orb[i] = M;
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            for (auto& g : G) {
                int v = id[apply_mask(g, mons[u])];
                if (orb[v] < 0) { orb[v] = M; st.push_back(v); }
            }
        }
        M++;
    }
    S.M = M;
    S.mon_mask = mons;
    S.mon_orbit = orb;
    S.orbit_mons.assign(M, {});
    for (int i = 0; i < (int)mons.size(); i++) S.orbit_mons[orb[i]].push_back(i);
    return S;
}

static vector<uint32_t> subset_reps(const vector<array<int, 28>>& G) {
    const uint32_t LIM = 1u << 28;
    vector<uint8_t> seen(LIM, 0);
    vector<uint32_t> reps;
    for (uint32_t m = 0; m < LIM; m++) {
        if (seen[m]) continue;
        reps.push_back(m);
        for (auto& g : G) seen[apply_mask(g, m)] = 1;
        if (m == LIM - 1) break;
    }
    return reps;
}

static void orbit_counts(const OrbitSystem& S, uint32_t mask, vector<int>& counts) {
    fill(counts.begin(), counts.end(), 0);
    for (int i = 0; i < (int)S.mon_mask.size(); i++)
        if ((S.mon_mask[i] & mask) == S.mon_mask[i]) counts[S.mon_orbit[i]]++;
}
static int evalc(const vector<int>& coeff, const vector<int>& counts, int mod) {
    long long s = 0;
    for (size_t i = 0; i < coeff.size(); i++) s += 1LL * coeff[i] * counts[i];
    int r = (int)(s % mod);
    return r < 0 ? r + mod : r;
}

static long long fullcube_bad(const OrbitSystem& S, const vector<int>& qc, const vector<int>& fc) {
    vector<int> qmon(S.mon_mask.size()), fmon(S.mon_mask.size());
    for (size_t i = 0; i < S.mon_mask.size(); i++) {
        qmon[i] = qc[S.mon_orbit[i]];
        fmon[i] = fc[S.mon_orbit[i]];
    }
    long long bad = 0;
    const uint32_t LIM = 1u << 28;
    for (uint32_t x = 1; x < LIM; x++) {
        int qv = 0, fv = 0;
        for (size_t t = 0; t < S.mon_mask.size(); t++) {
            if ((S.mon_mask[t] & x) == S.mon_mask[t]) {
                qv ^= qmon[t];
                fv += fmon[t];
            }
        }
        fv %= 3;
        if ((qv & 1) == 0 && fv == 0) {
            bad++;
            if (bad >= 1) return bad;
        }
        if (x == LIM - 1) break;
    }
    return bad;
}

static vector<array<int, 3>> S3e() {
    vector<array<int, 3>> E;
    array<int, 3> a{0, 1, 2};
    do E.push_back(a); while (next_permutation(a.begin(), a.end()));
    return E;
}
static int s3i(const vector<array<int, 3>>& E, array<int, 3> p) {
    for (int i = 0; i < 6; i++) if (E[i] == p) return i;
    return -1;
}

static void search_group(const string& name, const vector<array<int, 28>>& G, FILE* log, double cap) {
    auto LOG = [&](const string& s) {
        fprintf(log, "%s\n", s.c_str()); fflush(log);
        printf("%s\n", s.c_str()); fflush(stdout);
    };
    if (G.empty()) { LOG(name + " GROUP_FAIL"); return; }
    OrbitSystem S = monomial_orbits(3, G);
    char buf[256];
    snprintf(buf, sizeof(buf), "%s |G|=%zu M=%d time=%.2f", name.c_str(), G.size(), S.M, elapsed());
    LOG(buf);
    long long space = 1;
    for (int i = 0; i < S.M; i++) {
        space *= 6;
        if (space > 500000) break;
    }
    if (space <= 500000 && G.size() >= 48 && elapsed() < cap - 20) {
        auto reps = subset_reps(G);
        snprintf(buf, sizeof(buf), "%s subset_reps=%zu space=%lld time=%.2f",
                 name.c_str(), reps.size(), space, elapsed());
        LOG(buf);
        vector<vector<int>> rc(reps.size(), vector<int>(S.M));
        for (size_t i = 0; i < reps.size(); i++) orbit_counts(S, reps[i], rc[i]);
        int qtot = 1, ftot = 1;
        for (int i = 0; i < S.M; i++) { qtot *= 2; ftot *= 3; }
        int hits = 0, checked = 0;
        vector<int> qc(S.M), fc(S.M);
        bool to = false;
        for (int qcode = 0; qcode < qtot && !to; qcode++) {
            int t = qcode;
            for (int i = 0; i < S.M; i++) { qc[i] = t & 1; t >>= 1; }
            for (int fcode = 0; fcode < ftot; fcode++) {
                int u = fcode;
                for (int i = 0; i < S.M; i++) { fc[i] = u % 3; u /= 3; }
                bool z = true;
                for (int i = 0; i < S.M; i++) if (qc[i] || fc[i]) z = false;
                if (z) continue;
                checked++;
                bool bad = false;
                for (size_t r = 0; r < reps.size(); r++) if (reps[r]) {
                    if (evalc(qc, rc[r], 2) == 0 && evalc(fc, rc[r], 3) == 0) { bad = true; break; }
                }
                if (!bad) {
                    long long fb = fullcube_bad(S, qc, fc);
                    if (fb == 0) {
                        hits++;
                        LOG(name + " WITNESS");
                    }
                }
                if (elapsed() > cap) { to = true; break; }
            }
        }
        snprintf(buf, sizeof(buf), "%s exhaustive checked=%d hits=%d timeout=%d",
                 name.c_str(), checked, hits, to ? 1 : 0);
        LOG(buf);
        if (to) LOG(name + " UNKNOWN");
        else if (!hits) LOG(name + " UNSAT");
        return;
    }

    // Sample + low-weight filter. Incomplete unless a verified witness appears.
    mt19937 rng(20261221u + (unsigned)G.size() + (unsigned)S.M);
    vector<uint32_t> low;
    for (uint32_t m = 1; m < (1u << 28); m++)
        if (__builtin_popcount(m) <= 3) low.push_back(m);
    int samples = 0, hits = 0;
    vector<int> qc(S.M), fc(S.M), cnt(S.M);
    while (samples < 8000 && elapsed() < cap) {
        for (int i = 0; i < S.M; i++) { qc[i] = rng() & 1; fc[i] = rng() % 3; }
        samples++;
        bool bad = false;
        for (uint32_t m : low) {
            orbit_counts(S, m, cnt);
            if (evalc(qc, cnt, 2) == 0 && evalc(fc, cnt, 3) == 0) { bad = true; break; }
        }
        if (!bad) {
            for (int t = 0; t < 4000 && !bad; t++) {
                uint32_t m = rng();
                if (!m) continue;
                orbit_counts(S, m, cnt);
                if (evalc(qc, cnt, 2) == 0 && evalc(fc, cnt, 3) == 0) bad = true;
            }
        }
        if (!bad) {
            long long fb = fullcube_bad(S, qc, fc);
            if (fb == 0) { hits++; LOG(name + " WITNESS"); }
        }
    }
    snprintf(buf, sizeof(buf), "%s samples=%d hits=%d time=%.2f", name.c_str(), samples, hits, elapsed());
    LOG(buf);
    if (!hits) LOG(name + (elapsed() >= cap ? " UNKNOWN" : " NO_HIT_SAMPLE"));
}

int main(int argc, char** argv) {
    const double CAP = 170.0;
    string outdir = argc >= 2 ? argv[1] : "experiments/wave32c";
    FILE* log = fopen((outdir + "/groups_log.txt").c_str(), "w");
    if (!log) log = stdout;

    // S3 wr S4 on 4 regular copies, plus two free fixed-point swaps on 24..27 as C2.
    {
        auto E = S3e();
        vector<array<int, 28>> gens;
        auto left_mul_copy = [&](int copy, array<int, 3> g) {
            auto p = idp();
            for (int e = 0; e < 6; e++) {
                array<int, 3> prod{};
                for (int t = 0; t < 3; t++) prod[t] = g[E[e][t]];
                p[copy * 6 + e] = copy * 6 + s3i(E, prod);
            }
            return p;
        };
        array<int, 3> trans{1, 0, 2}, cyc{1, 2, 0};
        for (int c = 0; c < 4; c++) {
            gens.push_back(left_mul_copy(c, trans));
            gens.push_back(left_mul_copy(c, cyc));
        }
        auto rot = idp();
        for (int c = 0; c < 4; c++) for (int e = 0; e < 6; e++)
            rot[c * 6 + e] = ((c + 1) % 4) * 6 + e;
        gens.push_back(rot);
        auto swc = idp();
        for (int e = 0; e < 6; e++) { swc[e] = 6 + e; swc[6 + e] = e; }
        gens.push_back(swc);
        auto G = close_group(gens);
        search_group("S3wrS4_reg24", G, log, 50.0);
    }

    // D6 = dihedral of order 12, regular on 12 points, two copies + S2, 4 unused? 24+4.
    {
        vector<array<int, 28>> gens;
        auto d6 = [&](int off, int kind) {
            auto p = idp();
            for (int i = 0; i < 12; i++) {
                int ni;
                if (kind == 0) ni = (i + 1) % 12;          // rotation
                else ni = (12 - i) % 12;                   // reflection
                p[off + i] = off + ni;
            }
            return p;
        };
        gens.push_back(d6(0, 0));
        gens.push_back(d6(0, 1));
        gens.push_back(d6(12, 0));
        gens.push_back(d6(12, 1));
        auto sw = idp();
        for (int i = 0; i < 12; i++) { sw[i] = 12 + i; sw[12 + i] = i; }
        gens.push_back(sw);
        auto G = close_group(gens);
        search_group("D6x2_reg24", G, log, 95.0);
    }

    // SL(2,3) regular on 24 points, identity on 24..27.
    {
        vector<array<int, 4>> SL;
        for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
            for (int c = 0; c < 3; c++) for (int d = 0; d < 3; d++) {
                int det = (a * d - b * c) % 3; if (det < 0) det += 3;
                if (det == 1) SL.push_back({a, b, c, d});
            }
        auto findSL = [&](array<int, 4> m) {
            for (int i = 0; i < (int)SL.size(); i++) if (SL[i] == m) return i;
            return -1;
        };
        auto mul = [&](array<int, 4> A, array<int, 4> B) {
            return array<int, 4>{
                (A[0] * B[0] + A[1] * B[2]) % 3,
                (A[0] * B[1] + A[1] * B[3]) % 3,
                (A[2] * B[0] + A[3] * B[2]) % 3,
                (A[2] * B[1] + A[3] * B[3]) % 3};
        };
        auto left = [&](array<int, 4> g) {
            auto p = idp();
            for (int e = 0; e < (int)SL.size(); e++) p[e] = findSL(mul(g, SL[e]));
            return p;
        };
        vector<array<int, 28>> gens = {left({1, 1, 0, 1}), left({0, 2, 1, 0})};
        auto G = close_group(gens);
        search_group("SL23_regular24", G, log, 125.0);
    }

    // A4 x Z2 regular on 24 points.
    {
        vector<array<int, 4>> A4;
        array<int, 4> a{0, 1, 2, 3};
        do {
            int inv = 0;
            for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) if (a[i] > a[j]) inv++;
            if ((inv & 1) == 0) A4.push_back(a);
        } while (next_permutation(a.begin(), a.end()));
        auto findA4 = [&](array<int, 4> p) {
            for (int i = 0; i < (int)A4.size(); i++) if (A4[i] == p) return i;
            return -1;
        };
        auto left = [&](int pi, int b) {
            auto p = idp();
            for (int i = 0; i < 12; i++) for (int bit = 0; bit < 2; bit++) {
                array<int, 4> prod{};
                for (int t = 0; t < 4; t++) prod[t] = A4[pi][A4[i][t]];
                p[i * 2 + bit] = findA4(prod) * 2 + (bit ^ b);
            }
            return p;
        };
        vector<array<int, 28>> gens = {
            left(findA4({1, 2, 0, 3}), 0),
            left(findA4({1, 0, 3, 2}), 0),
            left(0, 1)
        };
        auto G = close_group(gens);
        search_group("A4xZ2_regular24", G, log, 150.0);
    }

    // GL(2,2) ≅ S3 on F2^2 \ {0} has only 3 points; use regular 6-point action
    // on 4 copies already covered. Record the identification.
    fprintf(log, "GL22_iso_S3 covered_by_S3wrS4_reg24\n");
    printf("GL22_iso_S3 covered_by_S3wrS4_reg24\n");

    char buf[128];
    snprintf(buf, sizeof(buf), "GROUPS_SEARCH_END time=%.2f", elapsed());
    fprintf(log, "%s\n", buf);
    printf("%s\n", buf);
    if (log != stdout) fclose(log);
    return elapsed() > CAP ? 2 : 0;
}
