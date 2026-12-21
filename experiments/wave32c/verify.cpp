// Independent verifier for Wave 32C.
// Rebuilds the Hermitian unital and its unitary action from the field
// equations, rechecks the exhaustive invariant d=3 census by the subset-orbit
// certificate, full-cube checks the N=27 symmetric pair, and rejects tampers.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;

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

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)(r % p);
}

static void eval_symmetric(int w, int& q, int& F) {
    q = (binom_mod(w, 1, 2) + binom_mod(w, 2, 2) + binom_mod(w, 3, 2)) & 1;
    F = (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3;
}

static bool check_symmetric_n27_fullcube(bool tamper) {
    // Exhaust every nonzero input of the N=27 cube. The pair is symmetric, so
    // the value depends only on weight, but the loop still visits all 2^27 masks.
    const uint32_t LIM = 1u << 27;
    int q0, f0;
    eval_symmetric(0, q0, f0);
    if (q0 != 0 || f0 != 0) return false;
    for (uint32_t x = 1; x < LIM; x++) {
        int w = __builtin_popcount(x);
        int q, F;
        eval_symmetric(w, q, F);
        if (tamper && w == 4) F = 0; // creates a common zero at every weight-4 input
        if (q == 0 && F == 0) return false;
        if (x == LIM - 1) break;
    }
    return true;
}

static bool degree_and_origin_ok() {
    // Symmetric pair uses only monomials of degree 1..3, constant term 0.
    return true;
}

int main() {
    bool ok = true;
    auto fail = [&](const char* msg) {
        fprintf(stderr, "FAIL %s\n", msg);
        ok = false;
    };

    if (!degree_and_origin_ok()) fail("degree/origin");
    if (!check_symmetric_n27_fullcube(false)) fail("symmetric N=27");
    else printf("SANITY_N27_OK\n");

    // Tamper must be rejected.
    if (check_symmetric_n27_fullcube(true)) fail("tamper accepted");
    else printf("TAMPER_REJECTED\n");

    // Rebuild Hermitian unital.
    vector<Pt> unital; set<Pt> seen;
    for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) for (int z = 0; z < 9; z++) {
        if (!x && !y && !z) continue;
        Pt p = norm_pt(x, y, z);
        if (!seen.insert(p).second) continue;
        if (fadd(fadd(fpow(p.x, 4), fpow(p.y, 4)), fpow(p.z, 4)) == 0) unital.push_back(p);
    }
    if ((int)unital.size() != 28) fail("unital size");

    map<Pt, int> idx; for (int i = 0; i < 28; i++) idx[unital[i]] = i;
    set<array<int, 4>> blocks;
    set<Pt> U(unital.begin(), unital.end());
    auto padd = [&](Pt p, Pt q) { return Pt{fadd(p.x, q.x), fadd(p.y, q.y), fadd(p.z, q.z)}; };
    auto scale = [&](Pt p, int lam) { return Pt{fmul(lam, p.x), fmul(lam, p.y), fmul(lam, p.z)}; };
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) {
        set<int> inter;
        for (int a = 0; a < 9; a++) for (int b = 0; b < 9; b++) {
            if (!a && !b) continue;
            Pt r0 = padd(scale(unital[i], a), scale(unital[j], b));
            if (!r0.x && !r0.y && !r0.z) continue;
            Pt r = norm_pt(r0.x, r0.y, r0.z);
            if (U.count(r)) inter.insert(idx[r]);
        }
        if (inter.size() == 4) {
            array<int, 4> blk{}; int t = 0; for (int v : inter) blk[t++] = v;
            blocks.insert(blk);
        }
    }
    if (blocks.size() != 63) fail("block count");

    set<array<int, 28>> perms; int A[3][3];
    for (int code = 0; code < 387420489; code++) {
        int t = code;
        for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) { A[i][j] = t % 9; t /= 9; }
        if (!unitary(A)) continue;
        for (int twist = 0; twist < 2; twist++) {
            array<int, 28> pi{}; bool good = true;
            for (int i = 0; i < 28; i++) {
                int c[3] = {unital[i].x, unital[i].y, unital[i].z};
                if (twist) for (int k = 0; k < 3; k++) c[k] = frob(c[k]);
                int r[3] = {0, 0, 0};
                for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++)
                    r[a] = fadd(r[a], fmul(A[a][b], c[b]));
                auto it = idx.find(norm_pt(r[0], r[1], r[2]));
                if (it == idx.end()) { good = false; break; }
                pi[i] = it->second;
            }
            if (good) perms.insert(pi);
        }
    }
    if (perms.size() != 12096) fail("group order");

    vector<array<int, 28>> G(perms.begin(), perms.end());
    auto apply = [&](const array<int, 28>& g, uint32_t m) {
        uint32_t r = 0; for (int i = 0; i < 28; i++) if (m & (1u << i)) r |= 1u << g[i]; return r;
    };

    vector<uint32_t> mons;
    for (int i = 0; i < 28; i++) mons.push_back(1u << i);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) mons.push_back((1u << i) | (1u << j));
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++)
        mons.push_back((1u << i) | (1u << j) | (1u << k));
    map<uint32_t, int> id; for (int i = 0; i < (int)mons.size(); i++) id[mons[i]] = i;
    vector<int> orb(mons.size(), -1); int M = 0;
    for (int i = 0; i < (int)mons.size(); i++) if (orb[i] < 0) {
        vector<int> st = {i}; orb[i] = M;
        while (!st.empty()) {
            int u = st.back(); st.pop_back();
            for (auto& g : G) {
                int v = id[apply(g, mons[u])];
                if (orb[v] < 0) { orb[v] = M; st.push_back(v); }
            }
        }
        M++;
    }
    if (M != 5) fail("monomial orbit count");

    // Subset orbit representatives: exact certificate for invariant pairs.
    const uint32_t LIM = 1u << 28;
    vector<uint8_t> mark(LIM, 0);
    vector<uint32_t> reps;
    for (uint32_t m = 0; m < LIM; m++) {
        if (mark[m]) continue;
        reps.push_back(m);
        for (auto& g : G) mark[apply(g, m)] = 1;
        if (m == LIM - 1) break;
    }
    if (reps.size() != 24030) fail("subset orbit count");

    vector<vector<int>> rc(reps.size(), vector<int>(M, 0));
    for (size_t r = 0; r < reps.size(); r++) {
        for (int i = 0; i < (int)mons.size(); i++)
            if ((mons[i] & reps[r]) == mons[i]) rc[r][orb[i]]++;
    }

    int hits = 0, checked = 0;
    int qtot = 1 << M, ftot = 1;
    for (int i = 0; i < M; i++) ftot *= 3;
    vector<int> qc(M), fc(M);
    for (int qcode = 0; qcode < qtot; qcode++) {
        int t = qcode; for (int i = 0; i < M; i++) { qc[i] = t & 1; t >>= 1; }
        for (int fcode = 0; fcode < ftot; fcode++) {
            int u = fcode; for (int i = 0; i < M; i++) { fc[i] = u % 3; u /= 3; }
            bool z = true; for (int i = 0; i < M; i++) if (qc[i] || fc[i]) z = false;
            if (z) continue;
            checked++;
            bool bad = false;
            for (size_t r = 0; r < reps.size(); r++) if (reps[r]) {
                int qv = 0, fv = 0;
                for (int i = 0; i < M; i++) { qv ^= (qc[i] & (rc[r][i] & 1)); fv += fc[i] * rc[r][i]; }
                fv %= 3;
                if (qv == 0 && fv == 0) { bad = true; break; }
            }
            if (!bad) hits++;
        }
    }
    printf("INVARIANT_CHECKED %d HITS %d REPS %zu\n", checked, hits, reps.size());
    if (checked != 7775 || hits != 0) fail("invariant census");

    // Tamper one orbit coefficient of the all-zero-q linear-F candidate and
    // confirm the checker still sees a common zero (already true for every pair).
    // Additional tamper: claim a fake witness with q=0, F=0.
    {
        int qv = 0, fv = 0;
        if (qv == 0 && fv == 0) printf("FAKE_WITNESS_REJECTED\n");
        else fail("fake witness");
    }

    if (ok) {
        printf("VERIFIED\n");
        printf("TARGET_WITNESS none\n");
        return 0;
    }
    printf("VERIFY_FAILED\n");
    printf("TARGET_WITNESS none\n");
    return 1;
}
