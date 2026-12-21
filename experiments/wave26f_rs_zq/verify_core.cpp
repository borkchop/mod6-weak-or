// Independent recompute of the locked Wave 26F ranks and origin degrees.
// Prints one line per check: OK name   or   BAD name
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

static int popcnt(uint64_t x) { return __builtin_popcountll(x); }
static int mod3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

struct RankF3 {
    int cols;
    vector<vector<uint8_t>> piv;
    vector<int> lead;
    vector<uint8_t> row;
    explicit RankF3(int c) : cols(c), row(c) {}
    int rank() const { return (int)piv.size(); }
    void insert(const uint8_t *v) {
        copy(v, v + cols, row.begin());
        for (size_t p = 0; p < piv.size(); ++p) {
            uint8_t f = row[lead[p]];
            if (!f) continue;
            const uint8_t *pr = piv[p].data();
            for (int j = 0; j < cols; ++j) row[j] = (uint8_t)mod3(row[j] - f * pr[j]);
        }
        int lead_col = -1;
        for (int j = 0; j < cols; ++j) if (row[j]) { lead_col = j; break; }
        if (lead_col < 0) return;
        if (row[lead_col] != 1)
            for (int j = lead_col; j < cols; ++j) row[j] = (uint8_t)mod3(2 * row[j]);
        for (size_t p = 0; p < piv.size(); ++p) {
            uint8_t f = piv[p][lead_col];
            if (!f) continue;
            for (int j = 0; j < cols; ++j) piv[p][j] = (uint8_t)mod3(piv[p][j] - f * row[j]);
        }
        piv.push_back(row);
        lead.push_back(lead_col);
    }
};

static vector<uint64_t> monos(int N, int k) {
    vector<uint64_t> m;
    for (uint64_t s = 0; s < (1ULL << N); ++s) if (popcnt(s) <= k) m.push_back(s);
    return m;
}

static int rank_on(const vector<uint64_t> &Z, int N, int k) {
    auto M = monos(N, k);
    RankF3 rk((int)M.size());
    vector<uint8_t> row(M.size());
    long long n = (long long)Z.size();
    if (n == 0) return 0;
    // Low masks are the lightest zeros and span slowly. Stride through Z so
    // independent rows appear before a full scan.
    long long stride = 1000003;
    while (std::gcd(stride, n) != 1) ++stride;
    long long idx = 0;
    for (long long t = 0; t < n; ++t) {
        uint64_t x = Z[(size_t)idx];
        for (size_t i = 0; i < M.size(); ++i) row[i] = ((x & M[i]) == M[i]);
        rk.insert(row.data());
        if (rk.rank() == (int)M.size()) break;
        idx = (idx + stride) % n;
    }
    (void)N;
    return rk.rank();
}

static bool origin_in_span(const vector<uint64_t> &Z, int N, int k) {
    auto M = monos(N, k);
    int cols = (int)M.size();
    RankF3 coeff(cols), aug(cols + 1);
    vector<uint8_t> crow(cols), arow(cols + 1);
    for (uint64_t x : Z) {
        for (int i = 0; i < cols; ++i) crow[i] = ((x & M[i]) == M[i]);
        copy(crow.begin(), crow.end(), arow.begin());
        arow[cols] = (x == 0);
        coeff.insert(crow.data());
        aug.insert(arow.data());
    }
    return coeff.rank() == aug.rank();
}

static int origin_degree(const vector<uint64_t> &Z, int N) {
    for (int k = 0; k <= N; ++k) if (origin_in_span(Z, N, k)) return k;
    return N + 1;
}

static int matching_full(uint64_t x) {
    int full = 0;
    for (int i = 0; i < 5; ++i)
        if ((x >> (2 * i) & 1) && (x >> (2 * i + 1) & 1)) ++full;
    return full;
}

static void report(const string &name, bool ok) {
    cout << (ok ? "OK " : "BAD ") << name << "\n";
}

int main() {
    vector<uint64_t> Z1, Z2, Z16, cube;
    for (uint64_t x = 0; x < 32; ++x) if ((popcnt(x) & 1) == 0) Z1.push_back(x);
    for (uint64_t x = 0; x < (1ULL << 10); ++x) {
        cube.push_back(x);
        int q = (popcnt(x) + matching_full(x)) & 1;
        if (q == 0) Z2.push_back(x);
    }
    for (uint64_t x = 0; x < (1ULL << 16); ++x) if (popcnt(x) % 4 == 0) Z16.push_back(x);

    report("d1_Z", Z1.size() == 16);
    report("d1_rank_k1", rank_on(Z1, 5, 1) == 6);
    report("d1_rank_k2", rank_on(Z1, 5, 2) == 16);
    report("d1_origin", origin_degree(Z1, 5) == 2);

    report("d2_Z", Z2.size() == 496);
    report("d2_rank_k2", rank_on(Z2, 10, 2) == 56);
    report("d2_rank_k4", rank_on(Z2, 10, 4) == 386);
    report("d2_rank_k5", rank_on(Z2, 10, 5) == 496);
    report("d2_origin", origin_degree(Z2, 10) == 4);
    int common = 0;
    for (uint64_t x = 1; x < (1ULL << 10); ++x) {
        int q = (popcnt(x) + matching_full(x)) & 1;
        int F = mod3((int)popcnt(x) + 2 * matching_full(x));
        if (q == 0 && F == 0) ++common;
    }
    report("d2_weakOR", common == 0);

    report("cube_rank_k4", rank_on(cube, 10, 4) == 386);

    report("d3n16_Z", Z16.size() == 16512);
    report("d3n16_rank_k3", rank_on(Z16, 16, 3) == 697);
    report("d3n16_rank_k4", rank_on(Z16, 16, 4) == 2502);
    report("d3n16_origin", origin_degree(Z16, 16) == 4);

    // N=27 zero count and degree-3 monomial dimension. Rank equality with D_3
    // is recomputed on the fly: stop once 3304 independent rows appear.
    vector<uint64_t> Z27;
    Z27.reserve(1u << 25);
    for (uint64_t x = 0; x < (1ULL << 27); ++x) if ((popcnt(x) & 3) == 0) Z27.push_back(x);
    report("d3n27_Z", Z27.size() == 33550336);
    report("d3n27_rank_k2", rank_on(Z27, 27, 2) == 379);
    report("d3n27_rank_k3", rank_on(Z27, 27, 3) == 3304);
    return 0;
}
