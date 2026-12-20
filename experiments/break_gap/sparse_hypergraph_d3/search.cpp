// Sparse high-rank hypergraph search for mod-6 weak-OR pairs.
// For a fixed ternary polynomial b of degree <= d, degree-<=d binary q
// feasibility is an exact F2 linear system on Z(b) \ {0}.
//
// Build: g++ -O3 -march=native -std=c++17 -fopenmp -o search search.cpp

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u32 = uint32_t;
using u64 = uint64_t;
using Clock = std::chrono::steady_clock;

static double now_sec() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

static int binom(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k == 0 || k == n) return 1;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

struct Rng {
    std::mt19937_64 g;
    explicit Rng(u64 seed) : g(seed) {}
    u64 next() { return g(); }
    int operator()(int n) { return (int)(g() % (u64)n); }
    double uniform() { return (g() >> 11) * (1.0 / 9007199254740992.0); }
    int coin() { return (int)(g() & 1); }
};

// -------------------- monomial indexing --------------------

struct Index {
    int N = 0, d = 0, M = 0;
    int n1 = 0, n2 = 0, n3 = 0;
    std::vector<int> pair_id;          // N*N, -1 if i>=j
    std::vector<int> triple_id;        // N*N*N
    std::vector<std::array<int, 3>> mon;  // monomial -> vertices

    void init(int n, int deg) {
        N = n;
        d = deg;
        n1 = N;
        n2 = d >= 2 ? binom(N, 2) : 0;
        n3 = d >= 3 ? binom(N, 3) : 0;
        M = n1 + n2 + n3;
        pair_id.assign(N * N, -1);
        triple_id.assign(N * N * N, -1);
        mon.assign(M, {-1, -1, -1});
        int idx = 0;
        for (int i = 0; i < N; i++) mon[idx++] = {i, -1, -1};
        if (d >= 2) {
            for (int i = 0; i < N; i++)
                for (int j = i + 1; j < N; j++) {
                    pair_id[i * N + j] = pair_id[j * N + i] = idx;
                    mon[idx++] = {i, j, -1};
                }
        }
        if (d >= 3) {
            for (int i = 0; i < N; i++)
                for (int j = i + 1; j < N; j++)
                    for (int k = j + 1; k < N; k++) {
                        int id = idx++;
                        mon[id] = {i, j, k};
                        int vs[3] = {i, j, k};
                        int p[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2},
                                       {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
                        for (auto& t : p) {
                            int a = vs[t[0]], b = vs[t[1]], c = vs[t[2]];
                            triple_id[(a * N + b) * N + c] = id;
                        }
                    }
        }
    }

    int pair(int i, int j) const { return pair_id[i * N + j]; }
    int triple(int i, int j, int k) const { return triple_id[(i * N + j) * N + k]; }
};

// -------------------- polynomials --------------------

struct Poly {
    Index* ix = nullptr;
    std::vector<uint8_t> c;  // F2: 0/1    F3: 0/1/2
    void init(Index* x) {
        ix = x;
        c.assign(x->M, 0);
    }
};

static void scatter_anf(const Poly& p, std::vector<uint8_t>& a) {
    int N = p.ix->N;
    u32 U = 1u << N;
    a.assign(U, 0);
    for (int m = 0; m < p.ix->M; m++) {
        auto t = p.ix->mon[m];
        u32 mask = 1u << t[0];
        if (t[1] >= 0) mask |= 1u << t[1];
        if (t[2] >= 0) mask |= 1u << t[2];
        a[mask] = p.c[m];
    }
}

static void zeta_f2(std::vector<uint8_t>& a, int N) {
    u32 U = 1u << N;
    for (int i = 0; i < N; i++) {
        u32 bit = 1u << i;
#pragma omp parallel for schedule(static)
        for (u32 m = 0; m < U; m++) {
            if (m & bit) a[m] ^= a[m ^ bit];
        }
    }
}

static void zeta_f3(std::vector<uint8_t>& a, int N) {
    u32 U = 1u << N;
    for (int i = 0; i < N; i++) {
        u32 bit = 1u << i;
#pragma omp parallel for schedule(static)
        for (u32 m = 0; m < U; m++) {
            if (m & bit) {
                unsigned s = (unsigned)a[m] + (unsigned)a[m ^ bit];
                a[m] = (uint8_t)(s >= 3 ? s - 3 : s);
            }
        }
    }
}

static void eval_all_f2(const Poly& q, std::vector<uint8_t>& val) {
    scatter_anf(q, val);
    zeta_f2(val, q.ix->N);
}

static void eval_all_f3(const Poly& b, std::vector<uint8_t>& val) {
    scatter_anf(b, val);
    zeta_f3(val, b.ix->N);
}

static int eval_f3_point(const Poly& b, u32 mask) {
    int N = b.ix->N, d = b.ix->d;
    int bits[32], w = 0;
    for (int i = 0; i < N; i++)
        if (mask & (1u << i)) bits[w++] = i;
    int s = 0;
    for (int a = 0; a < w; a++) {
        s += b.c[bits[a]];
        if (d >= 2) {
            for (int c = a + 1; c < w; c++) {
                s += b.c[b.ix->pair(bits[a], bits[c])];
                if (d >= 3) {
                    for (int e = c + 1; e < w; e++)
                        s += b.c[b.ix->triple(bits[a], bits[c], bits[e])];
                }
            }
        }
    }
    return s % 3;
}

static int eval_f2_point(const Poly& q, u32 mask) {
    int N = q.ix->N, d = q.ix->d;
    int bits[32], w = 0;
    for (int i = 0; i < N; i++)
        if (mask & (1u << i)) bits[w++] = i;
    int s = 0;
    for (int a = 0; a < w; a++) {
        s ^= q.c[bits[a]];
        if (d >= 2) {
            for (int c = a + 1; c < w; c++) {
                s ^= q.c[q.ix->pair(bits[a], bits[c])];
                if (d >= 3) {
                    for (int e = c + 1; e < w; e++)
                        s ^= q.c[q.ix->triple(bits[a], bits[c], bits[e])];
                }
            }
        }
    }
    return s & 1;
}

// -------------------- bit-packed F2 RREF --------------------

struct DualCert {
    std::vector<u32> points;
    int weight = 0;
};

struct F2System {
    int M = 0, words = 0;
    int rank = 0;
    int n_incons = 0;
    int min_dual = 1 << 30;
    std::vector<int> piv;
    std::vector<u64> basis;     // rank * words
    std::vector<uint8_t> rhs;
    std::vector<u64> prov;      // rank * pwords
    int pwords = 0;
    int max_pts = 0;
    std::vector<u32> active_pts;
    DualCert best_dual;

    void init(int m, int max_points) {
        M = m;
        words = (M + 63) / 64;
        max_pts = std::max(64, max_points);
        pwords = (max_pts + 63) / 64;
        rank = 0;
        n_incons = 0;
        min_dual = 1 << 30;
        piv.assign(M, -1);
        basis.assign((size_t)M * words, 0);
        rhs.assign(M, 0);
        prov.assign((size_t)M * pwords, 0);
        active_pts.clear();
        best_dual = {};
    }

    void ensure_prov(int need_pts) {
        if (need_pts <= max_pts) return;
        int new_max = std::max(need_pts, max_pts * 2);
        int new_pw = (new_max + 63) / 64;
        std::vector<u64> np((size_t)M * new_pw, 0);
        for (int r = 0; r < rank; r++)
            for (int w = 0; w < pwords; w++)
                np[(size_t)r * new_pw + w] = prov[(size_t)r * pwords + w];
        prov.swap(np);
        pwords = new_pw;
        max_pts = new_max;
    }

    static int first_bit(const u64* r, int words) {
        for (int w = 0; w < words; w++)
            if (r[w]) return w * 64 + __builtin_ctzll(r[w]);
        return -1;
    }
    static bool test_bit(const u64* r, int i) { return (r[i >> 6] >> (i & 63)) & 1ULL; }
    static void xor_row(u64* a, const u64* b, int words) {
        for (int w = 0; w < words; w++) a[w] ^= b[w];
    }
    bool row_zero(const u64* r) const {
        for (int w = 0; w < words; w++)
            if (r[w]) return false;
        return true;
    }

    void fill_eval_row(const Index& ix, u32 mask, u64* row) const {
        std::memset(row, 0, (size_t)words * 8);
        int bits[32], w = 0;
        int N = ix.N, d = ix.d;
        for (int i = 0; i < N; i++)
            if (mask & (1u << i)) bits[w++] = i;
        auto setb = [&](int col) { row[col >> 6] |= 1ULL << (col & 63); };
        for (int a = 0; a < w; a++) {
            setb(bits[a]);
            if (d >= 2) {
                for (int c = a + 1; c < w; c++) {
                    setb(ix.pair(bits[a], bits[c]));
                    if (d >= 3) {
                        for (int e = c + 1; e < w; e++)
                            setb(ix.triple(bits[a], bits[c], bits[e]));
                    }
                }
            }
        }
    }

    // Add constraint: q evaluates to 1 at `pt`. Returns false on new inconsistency.
    bool add_point(const Index& ix, u32 pt) {
        int pid = (int)active_pts.size();
        ensure_prov(pid + 1);
        active_pts.push_back(pt);

        std::vector<u64> row(words), tprov(pwords, 0);
        fill_eval_row(ix, pt, row.data());
        uint8_t r = 1;
        tprov[pid >> 6] |= 1ULL << (pid & 63);

        for (int i = 0; i < rank; i++) {
            int pc = piv[i];
            if (test_bit(row.data(), pc)) {
                xor_row(row.data(), &basis[(size_t)i * words], words);
                r ^= rhs[i];
                for (int w = 0; w < pwords; w++)
                    tprov[w] ^= prov[(size_t)i * pwords + w];
            }
        }
        if (row_zero(row.data())) {
            if (r) {
                n_incons++;
                DualCert dc;
                for (int j = 0; j < pid + 1; j++)
                    if ((tprov[j >> 6] >> (j & 63)) & 1ULL) dc.points.push_back(active_pts[j]);
                dc.weight = (int)dc.points.size();
                if (dc.weight < min_dual) {
                    min_dual = dc.weight;
                    best_dual = std::move(dc);
                }
                return false;
            }
            return true;
        }
        int pc = first_bit(row.data(), words);
        // Gauss-Jordan: eliminate new pivot from existing rows.
        for (int i = 0; i < rank; i++) {
            if (test_bit(&basis[(size_t)i * words], pc)) {
                xor_row(&basis[(size_t)i * words], row.data(), words);
                rhs[i] ^= r;
                for (int w = 0; w < pwords; w++)
                    prov[(size_t)i * pwords + w] ^= tprov[w];
            }
        }
        std::memcpy(&basis[(size_t)rank * words], row.data(), (size_t)words * 8);
        rhs[rank] = r;
        for (int w = 0; w < pwords; w++) prov[(size_t)rank * pwords + w] = tprov[w];
        piv[rank] = pc;
        rank++;
        return true;
    }

    void extract_q(std::vector<uint8_t>& q) const {
        q.assign(M, 0);
        for (int i = 0; i < rank; i++) {
            uint8_t v = rhs[i];
            const u64* row = &basis[(size_t)i * words];
            for (int col = 0; col < M; col++) {
                if (col == piv[i]) continue;
                if (test_bit(row, col)) v ^= q[col];
            }
            q[piv[i]] = v;
        }
    }
};

// -------------------- stats --------------------

struct BStats {
    int n_cub = 0, n_quad = 0, n_lin = 0;
    int min_deg = 0, max_deg = 0;
    double avg_deg = 0;
    int essential = 0;
    int flatten_rank = 0;
    int max_core = 0;
    long long zeros = 0;
    bool symmetric = false;
};

static int f3_rank(std::vector<uint8_t> A, int rows, int cols) {
    int rank = 0;
    std::vector<int> used(rows, 0);
    for (int c = 0; c < cols && rank < rows; c++) {
        int piv = -1;
        for (int r = rank; r < rows; r++)
            if (A[r * cols + c] % 3) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = 0; j < cols; j++) std::swap(A[piv * cols + j], A[rank * cols + j]);
        }
        int inv = A[rank * cols + c] % 3;  // 1 or 2, both self-inverse
        if (inv == 2) {
            for (int j = c; j < cols; j++) A[rank * cols + j] = (uint8_t)((2 * A[rank * cols + j]) % 3);
        }
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            int f = A[r * cols + c] % 3;
            if (!f) continue;
            for (int j = c; j < cols; j++) {
                int v = (int)A[r * cols + j] - f * (int)A[rank * cols + j];
                v %= 3;
                if (v < 0) v += 3;
                A[r * cols + j] = (uint8_t)v;
            }
        }
        rank++;
    }
    (void)used;
    return rank;
}

static BStats analyze_b(const Poly& b, const std::vector<uint8_t>* bval) {
    BStats s;
    const Index& ix = *b.ix;
    int N = ix.N;
    std::vector<int> deg(N, 0);
    std::vector<int> used(N, 0);
    for (int i = 0; i < N; i++) {
        if (b.c[i]) {
            s.n_lin++;
            used[i] = 1;
        }
    }
    if (ix.d >= 2) {
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                if (b.c[ix.pair(i, j)]) {
                    s.n_quad++;
                    used[i] = used[j] = 1;
                }
    }
    if (ix.d >= 3) {
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++)
                for (int k = j + 1; k < N; k++)
                    if (b.c[ix.triple(i, j, k)]) {
                        s.n_cub++;
                        deg[i]++;
                        deg[j]++;
                        deg[k]++;
                        used[i] = used[j] = used[k] = 1;
                    }
        s.min_deg = N ? deg[0] : 0;
        s.max_deg = 0;
        int sum = 0;
        for (int i = 0; i < N; i++) {
            s.min_deg = std::min(s.min_deg, deg[i]);
            s.max_deg = std::max(s.max_deg, deg[i]);
            sum += deg[i];
        }
        s.avg_deg = N ? (double)sum / N : 0;
        // Flattening rank: rows = vertices, cols = pairs, entry = c_{i jk} if i notin {j,k}.
        int cols = binom(N, 2);
        std::vector<uint8_t> A((size_t)N * cols, 0);
        for (int i = 0; i < N; i++) {
            int col = 0;
            for (int j = 0; j < N; j++)
                for (int k = j + 1; k < N; k++) {
                    if (i != j && i != k) A[(size_t)i * cols + col] = b.c[ix.triple(i, j, k)];
                    col++;
                }
        }
        s.flatten_rank = f3_rank(std::move(A), N, cols);
    } else {
        s.flatten_rank = 0;
        s.avg_deg = 0;
    }
    s.essential = std::accumulate(used.begin(), used.end(), 0);

    // Interchangeable core: largest twin class under swapping two vertices in b.
    std::vector<int> parent(N);
    std::iota(parent.begin(), parent.end(), 0);
    std::function<int(int)> find = [&](int x) { return parent[x] == x ? x : parent[x] = find(parent[x]); };
    auto unite = [&](int a, int b) {
        a = find(a);
        b = find(b);
        if (a != b) parent[b] = a;
    };
    auto twin = [&](int x, int y) -> bool {
        if (b.c[x] != b.c[y]) return false;
        if (ix.d >= 2) {
            for (int z = 0; z < N; z++) {
                if (z == x || z == y) continue;
                if (b.c[ix.pair(x, z)] != b.c[ix.pair(y, z)]) return false;
            }
        }
        if (ix.d >= 3) {
            for (int z = 0; z < N; z++) {
                if (z == x || z == y) continue;
                // Triples containing both x and y are swap-invariant.
                for (int w = z + 1; w < N; w++) {
                    if (w == x || w == y) continue;
                    if (b.c[ix.triple(x, z, w)] != b.c[ix.triple(y, z, w)]) return false;
                }
            }
        }
        return true;
    };
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++)
            if (twin(i, j)) unite(i, j);
    std::vector<int> sz(N, 0);
    for (int i = 0; i < N; i++) sz[find(i)]++;
    s.max_core = *std::max_element(sz.begin(), sz.end());

    // Symmetric if every same-degree monomial has the same coefficient.
    s.symmetric = true;
    if (N) {
        uint8_t lin = b.c[0];
        for (int i = 1; i < N; i++)
            if (b.c[i] != lin) s.symmetric = false;
        if (ix.d >= 2 && ix.n2) {
            uint8_t qv = b.c[N];
            for (int m = N; m < N + ix.n2; m++)
                if (b.c[m] != qv) s.symmetric = false;
        }
        if (ix.d >= 3 && ix.n3) {
            uint8_t tv = b.c[N + ix.n2];
            for (int m = N + ix.n2; m < ix.M; m++)
                if (b.c[m] != tv) s.symmetric = false;
        }
    }

    if (bval) {
        long long z = 0;
        u32 U = 1u << N;
        for (u32 m = 1; m < U; m++)
            if ((*bval)[m] == 0) z++;
        s.zeros = z;
    }
    return s;
}

// -------------------- decide q given b --------------------

struct DecideResult {
    bool feasible = false;
    bool sampled_only = false;
    int rank = 0;
    int n_incons = 0;
    int min_dual = 0;
    int cegar_iters = 0;
    int active = 0;
    long long zeros = 0;
    long long violations = 0;
    DualCert dual;
    std::vector<uint8_t> q;
    double seconds = 0;
};

static long long count_zeros(const std::vector<uint8_t>& bval, int N) {
    u32 U = 1u << N;
    long long z = 0;
#pragma omp parallel for reduction(+ : z) schedule(static)
    for (u32 m = 1; m < U; m++)
        if (bval[m] == 0) z++;
    return z;
}

static void seed_active_zeros(const std::vector<uint8_t>& bval, int N, int M, Rng& rng,
                              std::vector<u32>& active) {
    u32 U = 1u << N;
    active.clear();
    std::unordered_set<u32> seen;
    auto consider = [&](u32 m) {
        if (m && m < U && bval[m] == 0 && seen.insert(m).second) active.push_back(m);
    };
    // All zeros of weight <= 3 (cheap, highly constraining).
    int max_w = std::min(N, 3);
    std::function<void(int, int, u32)> rec = [&](int start, int left, u32 mask) {
        if (left == 0) {
            consider(mask);
            return;
        }
        for (int i = start; i <= N - left; i++) rec(i + 1, left - 1, mask | (1u << i));
    };
    for (int w = 1; w <= max_w; w++) rec(0, w, 0);
    // Spread of additional zeros across the cube.
    int want = std::max(M + 64, 512);
    int guard = 0;
    while ((int)active.size() < want && guard < want * 30) {
        consider((u32)(rng.next() & (U - 1)));
        guard++;
    }
    // A few high masks.
    for (u32 m = U - 1; m > 0 && (int)active.size() < want + 64; m--) consider(m);
}

static void sample_zeros(const Poly& b, const std::vector<uint8_t>* bval, Rng& rng,
                         int want, int low_weight, std::vector<u32>& out) {
    int N = b.ix->N;
    out.clear();
    std::unordered_set<u32> seen;
    auto consider = [&](u32 m) {
        if (!m || seen.count(m)) return;
        int v = bval ? (*bval)[m] : eval_f3_point(b, m);
        if (v == 0) {
            seen.insert(m);
            out.push_back(m);
        }
    };
    // All low-weight points.
    if (low_weight > 0) {
        std::vector<int> idx(N);
        std::iota(idx.begin(), idx.end(), 0);
        std::function<void(int, int, u32)> rec = [&](int start, int left, u32 mask) {
            if ((int)out.size() >= want) return;
            if (left == 0) {
                consider(mask);
                return;
            }
            for (int i = start; i <= N - left; i++) {
                if ((int)out.size() >= want) return;
                rec(i + 1, left - 1, mask | (1u << i));
            }
        };
        for (int w = 1; w <= std::min(low_weight, N); w++) rec(0, w, 0);
    }
    u32 U = 1u << N;
    int guard = 0;
    while ((int)out.size() < want && guard < want * 40) {
        u32 m = (u32)(rng.next() & (U - 1));
        consider(m);
        guard++;
    }
}

static DecideResult decide_q(const Poly& b, Rng& rng, bool full, int sample_want) {
    double t0 = now_sec();
    DecideResult R;
    const Index& ix = *b.ix;
    int N = ix.N;
    std::vector<uint8_t> bval;
    bool have_full = full || N <= 20;
    if (have_full) eval_all_f3(b, bval);

    F2System sys;
    sys.init(ix.M, sample_want + 64);

    if (!have_full) {
        std::vector<u32> zeros;
        sample_zeros(b, nullptr, rng, sample_want, std::min(N, 5), zeros);
        R.zeros = (long long)zeros.size();
        R.sampled_only = true;
        for (u32 p : zeros) sys.add_point(ix, p);
        R.rank = sys.rank;
        R.n_incons = sys.n_incons;
        R.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
        R.dual = sys.best_dual;
        R.active = (int)sys.active_pts.size();
        if (sys.n_incons == 0) {
            sys.extract_q(R.q);
            R.feasible = true;  // only on the sample
        }
        R.seconds = now_sec() - t0;
        return R;
    }

    R.zeros = count_zeros(bval, N);
    if (R.zeros <= 50000) {
        std::vector<u32> zeros;
        zeros.reserve((size_t)R.zeros);
        u32 Uall = 1u << N;
        for (u32 m = 1; m < Uall; m++)
            if (bval[m] == 0) zeros.push_back(m);
        sys.init(ix.M, (int)zeros.size() + 8);
        for (u32 p : zeros) sys.add_point(ix, p);
        R.rank = sys.rank;
        R.n_incons = sys.n_incons;
        R.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
        R.dual = sys.best_dual;
        R.active = (int)sys.active_pts.size();
        R.cegar_iters = 1;
        if (sys.n_incons == 0) {
            Poly q;
            q.init(b.ix);
            sys.extract_q(q.c);
            std::vector<uint8_t> qval;
            eval_all_f2(q, qval);
            long long vcount = 0;
            for (u32 m = 1; m < Uall; m++)
                if (bval[m] == 0 && qval[m] == 0) vcount++;
            R.violations = vcount;
            if (vcount == 0) {
                R.feasible = true;
                R.q = q.c;
            }
        }
        R.seconds = now_sec() - t0;
        return R;
    }
    std::vector<u32> active;
    seed_active_zeros(bval, N, ix.M, rng, active);
    sys.init(ix.M, (int)active.size() + 4096);
    for (u32 p : active) sys.add_point(ix, p);

    Poly q;
    q.init(b.ix);
    std::vector<uint8_t> qval;
    std::unordered_set<u32> have(active.begin(), active.end());
    const int MAX_CEGAR = N >= 24 ? 60 : 120;
    for (int it = 0; it < MAX_CEGAR; it++) {
        R.cegar_iters = it + 1;
        if (sys.n_incons) {
            R.feasible = false;
            R.rank = sys.rank;
            R.n_incons = sys.n_incons;
            R.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
            R.dual = sys.best_dual;
            R.active = (int)sys.active_pts.size();
            R.seconds = now_sec() - t0;
            return R;
        }
        sys.extract_q(q.c);
        eval_all_f2(q, qval);
        std::vector<u32> viol;
        viol.reserve(1024);
        long long vcount = 0;
        u32 U = 1u << N;
        for (u32 m = 1; m < U; m++) {
            if (bval[m] == 0 && qval[m] == 0) {
                vcount++;
                if ((int)viol.size() < 1024) viol.push_back(m);
            }
        }
        R.violations = vcount;
        if (vcount == 0) {
            R.feasible = true;
            R.q = q.c;
            R.rank = sys.rank;
            R.active = (int)sys.active_pts.size();
            R.n_incons = 0;
            R.seconds = now_sec() - t0;
            return R;
        }
        std::sort(viol.begin(), viol.end(), [](u32 a, u32 c) {
            int pa = __builtin_popcount(a), pb = __builtin_popcount(c);
            return pa != pb ? pa < pb : a < c;
        });
        int added = 0;
        sys.ensure_prov((int)sys.active_pts.size() + (int)viol.size() + 8);
        for (u32 p : viol) {
            if (have.insert(p).second) {
                sys.add_point(ix, p);
                added++;
            }
        }
        if (!added) break;
        if (sys.n_incons) {
            R.feasible = false;
            R.rank = sys.rank;
            R.n_incons = sys.n_incons;
            R.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
            R.dual = sys.best_dual;
            R.active = (int)sys.active_pts.size();
            R.seconds = now_sec() - t0;
            return R;
        }
    }
    // If CEGAR stalled on a moderate zero set, finish with exact GE on every zero.
    if (R.zeros > 0 && R.zeros <= 20000) {
        std::vector<u32> zeros;
        u32 Uall = 1u << N;
        zeros.reserve((size_t)R.zeros);
        for (u32 m = 1; m < Uall; m++)
            if (bval[m] == 0) zeros.push_back(m);
        sys.init(ix.M, (int)zeros.size() + 8);
        for (u32 p : zeros) sys.add_point(ix, p);
        R.rank = sys.rank;
        R.n_incons = sys.n_incons;
        R.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
        R.dual = sys.best_dual;
        R.active = (int)sys.active_pts.size();
        if (sys.n_incons == 0) {
            sys.extract_q(q.c);
            eval_all_f2(q, qval);
            long long vcount = 0;
            for (u32 m = 1; m < Uall; m++)
                if (bval[m] == 0 && qval[m] == 0) vcount++;
            R.violations = vcount;
            if (vcount == 0) {
                R.feasible = true;
                R.q = q.c;
                R.seconds = now_sec() - t0;
                return R;
            }
        }
        R.feasible = false;
        R.seconds = now_sec() - t0;
        return R;
    }
    // CEGAR did not close: report the last active-set status. A remaining
    // violation means this particular q is not a partner; without a dual
    // certificate we still treat the instance as undecided/infeasible for search.
    R.feasible = false;
    R.rank = sys.rank;
    R.n_incons = sys.n_incons;
    R.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
    R.dual = sys.best_dual;
    R.active = (int)sys.active_pts.size();
    R.seconds = now_sec() - t0;
    return R;
}

// Cheap score for annealing: sample zeros, exact F2 on the sample.
struct Score {
    long long value = 0;  // lower better
    int n_incons = 0;
    int min_dual = 0;
    int sample_zeros = 0;
    int rank = 0;
    DualCert dual;
    bool sample_feasible = false;
};

static Score score_sample(const Poly& b, Rng& rng, int sample_want, int low_w) {
    Score S;
    std::vector<u32> zeros;
    sample_zeros(b, nullptr, rng, sample_want, low_w, zeros);
    S.sample_zeros = (int)zeros.size();
    F2System sys;
    sys.init(b.ix->M, sample_want + 64);
    for (u32 p : zeros) sys.add_point(*b.ix, p);
    S.n_incons = sys.n_incons;
    S.rank = sys.rank;
    S.min_dual = sys.min_dual == (1 << 30) ? 0 : sys.min_dual;
    S.dual = sys.best_dual;
    S.sample_feasible = sys.n_incons == 0 && !zeros.empty();
    // Prefer fewer independent duals, then smaller duals, then higher rank
    // (more of RM constrained), then more zeros in sample as a weak tie-break.
    S.value = (long long)S.n_incons * 1000000LL + (long long)S.min_dual * 1000LL +
              (S.sample_feasible ? 0 : 100) - S.rank;
    if (zeros.empty()) S.value = 1LL << 50;  // b never zero: degenerate
    return S;
}

// -------------------- constructions --------------------

static void set_symmetric_d3(Poly& q, Poly& b) {
    const Index& ix = *b.ix;
    std::fill(q.c.begin(), q.c.end(), 1);
    std::fill(b.c.begin(), b.c.end(), 0);
    for (int m = 0; m < ix.M; m++) {
        int deg = ix.mon[m][1] < 0 ? 1 : (ix.mon[m][2] < 0 ? 2 : 3);
        if (deg == 2) b.c[m] = 2;
        if (deg == 3) b.c[m] = 1;
    }
}

static void set_matching_d2(Poly& q, Poly& b) {
    const Index& ix = *b.ix;
    int N = ix.N;
    std::fill(q.c.begin(), q.c.end(), 0);
    std::fill(b.c.begin(), b.c.end(), 0);
    for (int i = 0; i < N; i++) {
        q.c[i] = 1;
        b.c[i] = 1;
    }
    for (int p = 0; p + 1 < N; p += 2) {
        int id = ix.pair(p, p + 1);
        q.c[id] = 1;
        b.c[id] = 2;
    }
}

static void random_matching_d2(Poly& b, Rng& rng) {
    const Index& ix = *b.ix;
    int N = ix.N;
    std::fill(b.c.begin(), b.c.end(), 0);
    for (int i = 0; i < N; i++) b.c[i] = 1;
    std::vector<int> perm(N);
    std::iota(perm.begin(), perm.end(), 0);
    std::shuffle(perm.begin(), perm.end(), rng.g);
    for (int p = 0; p + 1 < N; p += 2) b.c[ix.pair(perm[p], perm[p + 1])] = 2;
}

static void random_sparse_b(Poly& b, Rng& rng, int avg_deg, int quad_mode, int lin_mode) {
    const Index& ix = *b.ix;
    int N = ix.N;
    std::fill(b.c.begin(), b.c.end(), 0);
    if (ix.d >= 3) {
        int target = std::max(1, (N * avg_deg) / 3);
        int placed = 0, guard = 0;
        while (placed < target && guard < target * 50) {
            int i = rng(N), j = rng(N), k = rng(N);
            guard++;
            if (i == j || i == k || j == k) continue;
            if (i > j) std::swap(i, j);
            if (j > k) std::swap(j, k);
            if (i > j) std::swap(i, j);
            int id = ix.triple(i, j, k);
            if (b.c[id]) continue;
            b.c[id] = rng.coin() ? 1 : 2;
            placed++;
        }
    } else if (ix.d >= 2) {
        int target = std::max(1, (N * avg_deg) / 2);
        int placed = 0, guard = 0;
        while (placed < target && guard < target * 50) {
            int i = rng(N), j = rng(N);
            guard++;
            if (i == j) continue;
            if (i > j) std::swap(i, j);
            int id = ix.pair(i, j);
            if (b.c[id]) continue;
            b.c[id] = rng.coin() ? 1 : 2;
            placed++;
        }
    }
    if (ix.d >= 2) {
        if (quad_mode == 1) {  // sparse random quadratic
            int t = std::max(1, N);
            for (int s = 0; s < t; s++) {
                int i = rng(N), j = rng(N);
                if (i == j) continue;
                b.c[ix.pair(std::min(i, j), std::max(i, j))] = rng.coin() ? 1 : 2;
            }
        } else if (quad_mode == 2) {  // dense
            for (int i = 0; i < N; i++)
                for (int j = i + 1; j < N; j++) b.c[ix.pair(i, j)] = rng.coin() ? 1 : 2;
        } else if (quad_mode == 3) {  // all 2, like the symmetric seed
            for (int i = 0; i < N; i++)
                for (int j = i + 1; j < N; j++) b.c[ix.pair(i, j)] = 2;
        }
    }
    if (lin_mode == 1) {
        for (int i = 0; i < N; i++) b.c[i] = (uint8_t)rng(3);
    } else if (lin_mode == 2) {
        for (int i = 0; i < N; i++) b.c[i] = 1;
    }
}

static void circulant_b(Poly& b, Rng& rng, int avg_deg) {
    const Index& ix = *b.ix;
    int N = ix.N;
    std::fill(b.c.begin(), b.c.end(), 0);
    if (ix.d < 3) {
        random_sparse_b(b, rng, avg_deg, 1, 1);
        return;
    }
    int jumps = std::max(1, avg_deg / 2);
    for (int t = 0; t < jumps; t++) {
        int a = 1 + rng(N - 1);
        int c = 1 + rng(N - 1);
        if (a == c) continue;
        uint8_t coef = rng.coin() ? 1 : 2;
        for (int i = 0; i < N; i++) {
            int x = i, y = (i + a) % N, z = (i + c) % N;
            if (x == y || x == z || y == z) continue;
            int id = ix.triple(x, y, z);
            if (!b.c[id]) b.c[id] = coef;
        }
    }
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++)
            if (rng(8) == 0) b.c[ix.pair(i, j)] = rng.coin() ? 1 : 2;
    for (int i = 0; i < N; i++)
        if (rng(4) == 0) b.c[i] = (uint8_t)(1 + rng(2));
}

// Steiner-like packing: greedy STS / partial triple system, then random signs.
static void steiner_b(Poly& b, Rng& rng) {
    const Index& ix = *b.ix;
    int N = ix.N;
    std::fill(b.c.begin(), b.c.end(), 0);
    if (ix.d < 3) {
        random_sparse_b(b, rng, 4, 1, 1);
        return;
    }
    std::vector<int> pair_cov(N * N, 0);
    std::vector<std::array<int, 3>> triples;
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++)
            for (int k = j + 1; k < N; k++) triples.push_back({i, j, k});
    std::shuffle(triples.begin(), triples.end(), rng.g);
    for (auto t : triples) {
        int i = t[0], j = t[1], k = t[2];
        if (pair_cov[i * N + j] || pair_cov[i * N + k] || pair_cov[j * N + k]) continue;
        pair_cov[i * N + j] = pair_cov[j * N + i] = 1;
        pair_cov[i * N + k] = pair_cov[k * N + i] = 1;
        pair_cov[j * N + k] = pair_cov[k * N + j] = 1;
        b.c[ix.triple(i, j, k)] = rng.coin() ? 1 : 2;
    }
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++)
            if (rng(6) == 0) b.c[ix.pair(i, j)] = 2;
}

static void perturb_symmetric(Poly& b, Rng& rng, int flips) {
    Poly qtmp;
    qtmp.init(b.ix);
    set_symmetric_d3(qtmp, b);
    for (int t = 0; t < flips; t++) {
        int m = rng(b.ix->M);
        if (b.ix->d >= 3 && b.ix->mon[m][2] >= 0)
            b.c[m] = (uint8_t)((b.c[m] + 1 + rng(2)) % 3);
        else
            b.c[m] = (uint8_t)rng(3);
    }
}

// -------------------- moves --------------------

struct MoveUndo {
    std::vector<std::pair<int, uint8_t>> ch;
};

static void apply_undo(Poly& b, const MoveUndo& u) {
    for (auto it = u.ch.rbegin(); it != u.ch.rend(); ++it) b.c[it->first] = it->second;
}

static void change_coeff(Poly& b, MoveUndo& u, int id, uint8_t nv) {
    if (b.c[id] == nv) return;
    u.ch.push_back({id, b.c[id]});
    b.c[id] = nv;
}

static MoveUndo random_move(Poly& b, Rng& rng, const DualCert* dual) {
    MoveUndo u;
    const Index& ix = *b.ix;
    int N = ix.N;
    int kind = rng(100);

    auto flip_id = [&](int id) {
        uint8_t nv;
        if (ix.d >= 2 && ix.mon[id][1] >= 0 && ix.mon[id][2] < 0) {
            nv = (uint8_t)rng(3);  // quadratic/linear free in {0,1,2}
        } else if (ix.mon[id][1] < 0) {
            nv = (uint8_t)rng(3);
        } else {
            // cubic: stay in {0,1,2}, prefer keeping sparsity
            if (b.c[id] == 0)
                nv = rng.coin() ? 1 : 2;
            else if (rng(3) == 0)
                nv = 0;
            else
                nv = (uint8_t)(3 - b.c[id]);  // 1 <-> 2
        }
        change_coeff(b, u, id, nv);
    };

    // Dual-guided: try to kick a dual point out of Z(b).
    if (dual && !dual->points.empty() && kind < 35) {
        u32 pt = dual->points[rng((int)dual->points.size())];
        std::vector<int> cols;
        int bits[32], w = 0;
        for (int i = 0; i < N; i++)
            if (pt & (1u << i)) bits[w++] = i;
        for (int a = 0; a < w; a++) {
            cols.push_back(bits[a]);
            if (ix.d >= 2)
                for (int c = a + 1; c < w; c++) {
                    cols.push_back(ix.pair(bits[a], bits[c]));
                    if (ix.d >= 3)
                        for (int e = c + 1; e < w; e++)
                            cols.push_back(ix.triple(bits[a], bits[c], bits[e]));
                }
        }
        if (!cols.empty()) {
            int id = cols[rng((int)cols.size())];
            uint8_t nv = (uint8_t)((b.c[id] + 1 + rng(2)) % 3);
            change_coeff(b, u, id, nv);
            return u;
        }
    }

    if (ix.d >= 3 && kind < 55) {
        // Hyperedge swap: move a present triple to an absent one.
        std::vector<int> present, absent;
        for (int m = ix.n1 + ix.n2; m < ix.M; m++) {
            if (b.c[m]) present.push_back(m);
            else if ((int)absent.size() < 4096) absent.push_back(m);
        }
        if (!present.empty() && !absent.empty()) {
            int a = present[rng((int)present.size())];
            int c = absent[rng((int)absent.size())];
            uint8_t coef = b.c[a];
            change_coeff(b, u, a, 0);
            change_coeff(b, u, c, coef);
            return u;
        }
    }

    if (ix.d >= 3 && kind < 70) {
        // 2-edge swap: replace two triples by two others on the same 4-6 vertices.
        std::vector<int> present;
        for (int m = ix.n1 + ix.n2; m < ix.M; m++)
            if (b.c[m]) present.push_back(m);
        if (present.size() >= 2) {
            int a = present[rng((int)present.size())];
            int c = present[rng((int)present.size())];
            if (a != c) {
                auto A = ix.mon[a], C = ix.mon[c];
                int verts[6] = {A[0], A[1], A[2], C[0], C[1], C[2]};
                int i = verts[rng(6)], j = verts[rng(6)], k = verts[rng(6)];
                if (i != j && i != k && j != k) {
                    int id = ix.triple(i, j, k);
                    change_coeff(b, u, a, 0);
                    if (!b.c[id]) change_coeff(b, u, id, rng.coin() ? 1 : 2);
                    return u;
                }
            }
        }
    }

    if (kind < 82) {
        // Coefficient flip on a random monomial of random degree.
        flip_id(rng(ix.M));
        return u;
    }

    if (ix.d >= 2 && kind < 92) {
        int i = rng(N), j = rng(N);
        if (i != j) {
            int id = ix.pair(std::min(i, j), std::max(i, j));
            change_coeff(b, u, id, (uint8_t)rng(3));
        }
        return u;
    }

    // Linear flip.
    change_coeff(b, u, rng(N), (uint8_t)rng(3));
    return u;
}

// -------------------- I/O --------------------

static void save_witness(const std::string& path, int N, int d, const std::vector<uint8_t>& q,
                         const std::vector<uint8_t>& b) {
    std::ofstream out(path);
    out << "N " << N << "\nD " << d << "\nQ";
    for (auto v : q) out << " " << (int)v;
    out << "\nB";
    for (auto v : b) out << " " << (int)v;
    out << "\n";
}

static bool load_witness(const std::string& path, Index& ix, Poly& q, Poly& b) {
    std::ifstream in(path);
    if (!in) return false;
    std::string tag;
    int N, d;
    in >> tag >> N >> tag >> d;
    ix.init(N, d);
    q.init(&ix);
    b.init(&ix);
    in >> tag;
    for (int i = 0; i < ix.M; i++) {
        int v;
        in >> v;
        q.c[i] = (uint8_t)v;
    }
    in >> tag;
    for (int i = 0; i < ix.M; i++) {
        int v;
        in >> v;
        b.c[i] = (uint8_t)v;
    }
    return true;
}

static long long count_violations(const Poly& q, const Poly& b) {
    std::vector<uint8_t> qv, bv;
    eval_all_f2(q, qv);
    eval_all_f3(b, bv);
    long long v = 0;
    u32 U = 1u << q.ix->N;
    for (u32 m = 1; m < U; m++)
        if (qv[m] == 0 && bv[m] == 0) v++;
    return v;
}

static void print_stats(const char* tag, const BStats& s) {
    std::printf("%s cub=%d quad=%d lin=%d deg=[%d,%.2f,%d] ess=%d flatten=%d core=%d |Z\\0|=%lld sym=%d\n",
                tag, s.n_cub, s.n_quad, s.n_lin, s.min_deg, s.avg_deg, s.max_deg, s.essential,
                s.flatten_rank, s.max_core, s.zeros, (int)s.symmetric);
}

// -------------------- selftest --------------------

static int selftest() {
    int fails = 0;
    auto check = [&](bool cond, const char* msg) {
        std::printf("%s %s\n", cond ? "PASS" : "FAIL", msg);
        if (!cond) fails++;
    };

    // Zeta vs direct evaluation.
    {
        Index ix;
        ix.init(10, 3);
        Poly b;
        b.init(&ix);
        Rng rng(1);
        random_sparse_b(b, rng, 6, 1, 1);
        std::vector<uint8_t> val;
        eval_all_f3(b, val);
        int bad = 0;
        for (u32 m = 0; m < (1u << 10); m++)
            if (val[m] != eval_f3_point(b, m)) bad++;
        check(bad == 0, "zeta_f3 matches direct eval N=10");
        Poly q;
        q.init(&ix);
        for (int i = 0; i < ix.M; i++) q.c[i] = rng.coin();
        eval_all_f2(q, val);
        bad = 0;
        for (u32 m = 0; m < (1u << 10); m++)
            if (val[m] != eval_f2_point(q, m)) bad++;
        check(bad == 0, "zeta_f2 matches direct eval N=10");
    }

    // Matching d=2 N=10 is a weak-OR pair; N=12 matching is not.
    {
        Index ix;
        ix.init(10, 2);
        Poly q, b;
        q.init(&ix);
        b.init(&ix);
        set_matching_d2(q, b);
        long long v = count_violations(q, b);
        check(v == 0, "matching d=2 N=10 has 0 violations");
        Rng rng(2);
        auto D = decide_q(b, rng, true, 0);
        check(D.feasible, "decide_q recovers a partner for matching F at d=2 N=10");
        if (D.feasible) {
            Poly qq;
            qq.init(&ix);
            qq.c = D.q;
            check(count_violations(qq, b) == 0, "recovered d=2 N=10 q verifies");
        }
    }
    {
        Index ix;
        ix.init(12, 2);
        Poly q, b;
        q.init(&ix);
        b.init(&ix);
        set_matching_d2(q, b);
        long long v = count_violations(q, b);
        check(v > 0, "matching d=2 N=12 has violations");
        Rng rng(3);
        auto D = decide_q(b, rng, true, 0);
        check(!D.feasible, "matching F at d=2 N=12 admits no degree-2 q");
    }

    // Symmetric d=3 N=27 works, N=28 fails.
    {
        Index ix;
        ix.init(27, 3);
        Poly q, b;
        q.init(&ix);
        b.init(&ix);
        set_symmetric_d3(q, b);
        check(count_violations(q, b) == 0, "symmetric d=3 N=27 has 0 violations");
        Rng rng(4);
        auto D = decide_q(b, rng, true, 0);
        check(D.feasible, "decide_q finds q for symmetric b at N=27");
        if (D.feasible) {
            Poly qq;
            qq.init(&ix);
            qq.c = D.q;
            check(count_violations(qq, b) == 0, "recovered N=27 q verifies");
        }
    }
    {
        Index ix;
        ix.init(28, 3);
        Poly q, b;
        q.init(&ix);
        b.init(&ix);
        set_symmetric_d3(q, b);
        check(count_violations(q, b) > 0, "symmetric d=3 N=28 seed has violations");
        Rng rng(5);
        auto D = decide_q(b, rng, true, 0);
        check(!D.feasible, "symmetric b at N=28 admits no degree-3 q");
        std::printf("  N=28 symmetric dual min=%d incons=%d zeros=%lld time=%.3fs\n",
                    D.min_dual, D.n_incons, D.zeros, D.seconds);
    }

    std::printf(fails ? "SELFTEST FAILED %d\n" : "SELFTEST OK\n", fails);
    return fails ? 1 : 0;
}

// -------------------- annealing driver --------------------

struct AnnealConfig {
    int d = 3, N = 16;
    int iters = 10000;
    double time_limit = 60;
    u64 seed = 1;
    std::string family = "sparse";
    int avg_deg = 8;
    int quad_mode = 1;
    int lin_mode = 1;
    int sample_want = 0;
    std::string out_path;
    std::string start_path;
    int core_cap = 0;  // 0 = no cap
    bool verbose = true;
};

static void init_family(Poly& b, Rng& rng, const AnnealConfig& cfg) {
    if (cfg.family == "sparse")
        random_sparse_b(b, rng, cfg.avg_deg, cfg.quad_mode, cfg.lin_mode);
    else if (cfg.family == "dense")
        random_sparse_b(b, rng, std::max(cfg.avg_deg, cfg.N), 2, 1);
    else if (cfg.family == "circulant")
        circulant_b(b, rng, cfg.avg_deg);
    else if (cfg.family == "steiner")
        steiner_b(b, rng);
    else if (cfg.family == "perturb")
        perturb_symmetric(b, rng, std::max(24, cfg.N * 3));
    else if (cfg.family == "sym") {
        Poly qtmp;
        qtmp.init(b.ix);
        set_symmetric_d3(qtmp, b);
    } else if (cfg.family == "matching")
        random_matching_d2(b, rng);
    else if (cfg.family == "pure")
        random_sparse_b(b, rng, cfg.avg_deg, 0, 0);
    else
        random_sparse_b(b, rng, cfg.avg_deg, cfg.quad_mode, cfg.lin_mode);
}

static int anneal(const AnnealConfig& cfg) {
    Index ix;
    ix.init(cfg.N, cfg.d);
    Poly b, q;
    b.init(&ix);
    q.init(&ix);
    Rng rng(cfg.seed);
    if (!cfg.start_path.empty()) {
        Index ix2;
        Poly q2, b2;
        if (!load_witness(cfg.start_path, ix2, q2, b2) || ix2.N != cfg.N || ix2.d != cfg.d) {
            std::fprintf(stderr, "failed to load start witness\n");
            return 2;
        }
        b.c = b2.c;
    } else {
        init_family(b, rng, cfg);
    }

    int sample_want = cfg.sample_want;
    if (sample_want <= 0) {
        if (cfg.N >= 26) sample_want = 2500;
        else sample_want = std::min(1 << 16, std::max(ix.M * 2, 512));
    }
    int low_w = std::min(cfg.N, cfg.d + 3);
    bool exact_score = cfg.N <= 22;

    auto eval_score = [&](const Poly& cand, DualCert& dual_out) -> Score {
        Score S;
        if (exact_score) {
            Rng rng2(rng.next());
            auto D = decide_q(cand, rng2, true, 0);
            S.n_incons = D.n_incons;
            S.min_dual = D.min_dual;
            S.rank = D.rank;
            S.sample_zeros = (int)std::min<long long>(D.zeros, 1 << 30);
            S.dual = D.dual;
            S.sample_feasible = D.feasible;
            S.value = D.feasible ? 0
                                 : (long long)D.n_incons * 1000000LL + D.violations * 10 + D.min_dual;
            dual_out = D.dual;
            if (D.feasible) q.c = D.q;
        } else {
            S = score_sample(cand, rng, sample_want, low_w);
            dual_out = S.dual;
        }
        return S;
    };

    double t0 = now_sec();
    DualCert last_dual;
    Score curS = eval_score(b, last_dual);
    Score bestS = curS;
    Poly bestb = b;
    double T = exact_score ? 1.5 : 2.5;
    int acc = 0, improved = 0;
    long long best_exact_score = curS.value;
    DecideResult best_fail;
    best_fail.n_incons = curS.n_incons;
    best_fail.min_dual = curS.min_dual;
    bool found = curS.sample_feasible && exact_score;
    DecideResult win;

    auto maybe_exact = [&](const Poly& cand, const char* why) -> bool {
        Rng rng2(rng.next());
        auto D = decide_q(cand, rng2, true, 0);
        if (cfg.verbose) {
            std::printf("  exact[%s] feas=%d rank=%d incons=%d dual=%d zeros=%lld viol=%lld cegar=%d t=%.3fs\n",
                        why, (int)D.feasible, D.rank, D.n_incons, D.min_dual, D.zeros, D.violations,
                        D.cegar_iters, D.seconds);
        }
        long long sc = D.feasible ? 0
                                  : (long long)D.n_incons * 1000000LL + D.violations * 10 + D.min_dual;
        if (sc < best_exact_score) {
            best_exact_score = sc;
            best_fail = D;
        }
        if (D.feasible) {
            found = true;
            win = D;
            q.c = D.q;
            b.c = cand.c;
            return true;
        }
        if (!D.dual.points.empty()) last_dual = D.dual;
        return false;
    };

    if (cfg.verbose) {
        std::printf("  init score=%lld incons=%d dual=%d feas=%d exact=%d\n", curS.value, curS.n_incons,
                    curS.min_dual, (int)curS.sample_feasible, (int)exact_score);
    }
    if (!found) {
        if (maybe_exact(b, "init")) {
            bestb = b;
            bestS = curS;
        }
    }
    if (found) {
        b = bestb;
    }

    auto try_set = [&](int id, uint8_t nv) {
        if (b.c[id] == nv) return false;
        uint8_t old = b.c[id];
        b.c[id] = nv;
        DualCert nd;
        Score ns = eval_score(b, nd);
        if (ns.value <= curS.value) {
            curS = ns;
            if (!nd.points.empty()) last_dual = nd;
            if (ns.value < bestS.value) {
                bestS = ns;
                bestb = b;
                improved++;
            }
            if (ns.sample_feasible && maybe_exact(b, "local")) found = true;
            return true;
        }
        b.c[id] = old;
        return false;
    };

    auto local_descent = [&](int passes) {
        for (int p = 0; p < passes && !found; p++) {
            if (now_sec() - t0 > cfg.time_limit) return;
            bool changed = false;
            // Dual-guided repair on a small certificate only.
            if (!last_dual.points.empty() && last_dual.weight > 0 && last_dual.weight <= 24) {
                int used_pts = 0;
                for (u32 pt : last_dual.points) {
                    if (now_sec() - t0 > cfg.time_limit) return;
                    if (used_pts++ >= 8) break;
                    int bits[32], w = 0;
                    for (int i = 0; i < ix.N; i++)
                        if (pt & (1u << i)) bits[w++] = i;
                    std::vector<int> cols;
                    for (int a = 0; a < w; a++) {
                        cols.push_back(bits[a]);
                        if (ix.d >= 2)
                            for (int c = a + 1; c < w; c++) {
                                cols.push_back(ix.pair(bits[a], bits[c]));
                                if (ix.d >= 3)
                                    for (int e = c + 1; e < w; e++)
                                        cols.push_back(ix.triple(bits[a], bits[c], bits[e]));
                            }
                    }
                    for (int id : cols)
                        for (uint8_t nv = 0; nv < 3; nv++)
                            if (try_set(id, nv)) changed = true;
                    if (found) return;
                }
            }
            if (ix.M <= 120) {
                for (int id = 0; id < ix.M && !found; id++) {
                    uint8_t old = b.c[id];
                    for (uint8_t nv = 0; nv < 3; nv++)
                        if (nv != old && try_set(id, nv)) {
                            changed = true;
                            break;
                        }
                    if (now_sec() - t0 > cfg.time_limit) return;
                }
            } else {
                for (int t = 0; t < 80 && !found; t++) {
                    int id = rng(ix.M);
                    uint8_t nv = (uint8_t)rng(3);
                    if (try_set(id, nv)) changed = true;
                    if (now_sec() - t0 > cfg.time_limit) return;
                }
            }
            if (!changed) return;
        }
    };

    if (exact_score && !found) local_descent(ix.M <= 120 ? 4 : 2);

    for (int it = 0; it < cfg.iters && !found; it++) {
        if (now_sec() - t0 > cfg.time_limit) break;
        MoveUndo undo = random_move(b, rng, last_dual.points.empty() ? nullptr : &last_dual);
        DualCert ndual;
        Score ns = eval_score(b, ndual);
        bool accept = false;
        if (ns.value <= curS.value)
            accept = true;
        else {
            double dlt = (double)(ns.value - curS.value) / 1000000.0;
            if (rng.uniform() < std::exp(-dlt / std::max(T, 1e-6))) accept = true;
        }
        if (cfg.core_cap > 0 && accept) {
            auto st = analyze_b(b, nullptr);
            if (st.max_core > cfg.core_cap && rng(3) != 0) accept = false;
        }
        if (accept) {
            curS = ns;
            acc++;
            if (!ndual.points.empty()) last_dual = ndual;
            if (ns.value < bestS.value) {
                bestS = ns;
                bestb = b;
                improved++;
                if (cfg.verbose && (improved <= 25 || improved % 20 == 0)) {
                    std::printf("  it=%d best incons=%d dual=%d rank=%d zeros=%d T=%.3f t=%.2f\n", it,
                                bestS.n_incons, bestS.min_dual, bestS.rank, bestS.sample_zeros, T,
                                now_sec() - t0);
                }
            }
            if (ns.sample_feasible) {
                if (maybe_exact(b, exact_score ? "confirm" : "sample0")) break;
            }
        } else {
            apply_undo(b, undo);
        }
        T *= exact_score ? 0.999 : 0.9995;
        if (T < 0.05) T = exact_score ? 1.2 : 1.8;
        if (it > 0 && it % 400 == 0) {
            b = bestb;
            curS = eval_score(b, last_dual);
            if (exact_score) local_descent(2);
            for (int k = 0; k < 8; k++) random_move(b, rng, nullptr);
            curS = eval_score(b, last_dual);
        }
        if (!exact_score && it > 0 && it % 150 == 0 && bestS.n_incons <= 3) {
            if (maybe_exact(bestb, "best-low")) break;
        }
    }

    if (!found) {
        maybe_exact(bestb, "final-best");
        if (!found) maybe_exact(b, "final-cur");
    }

    double elapsed = now_sec() - t0;
    std::vector<uint8_t> bval;
    eval_all_f3(found ? b : bestb, bval);
    BStats st = analyze_b(found ? b : bestb, &bval);
    std::printf("RESULT d=%d N=%d family=%s seed=%llu found=%d time=%.3fs acc=%d improved=%d "
                "best_sample_incons=%d best_dual=%d exact_incons=%d exact_dual=%d exact_zeros=%lld\n",
                cfg.d, cfg.N, cfg.family.c_str(), (unsigned long long)cfg.seed, (int)found, elapsed, acc,
                improved, bestS.n_incons, bestS.min_dual, best_fail.n_incons, best_fail.min_dual,
                st.zeros);
    print_stats("STATS", st);

    if (found) {
        std::string path = cfg.out_path.empty() ? "WITNESS.txt" : cfg.out_path;
        save_witness(path, cfg.N, cfg.d, q.c, b.c);
        std::printf("WROTE %s\n", path.c_str());
        long long v = count_violations(q, b);
        std::printf("INTERNAL_VERIFY violations=%lld\n", v);
        return v == 0 ? 0 : 1;
    }
    if (!cfg.out_path.empty()) {
        // Save best b even without q, with q empty/zero, for diagnostics.
        std::vector<uint8_t> zq(ix.M, 0);
        save_witness(cfg.out_path, cfg.N, cfg.d, zq, bestb.c);
    }
    return 1;
}

// -------------------- CLI --------------------

static void usage() {
    std::fprintf(stderr,
                 "usage:\n"
                 "  search selftest\n"
                 "  search decide --d D --N N [--sym|--matching] [--in WITNESS]\n"
                 "  search anneal --d D --N N [--family sparse|dense|circulant|steiner|perturb|pure]\n"
                 "                [--deg K] [--quad 0-3] [--lin 0-2] [--iters I] [--time SEC]\n"
                 "                [--seed S] [--out PATH] [--start WITNESS] [--core-cap C] [--sample K]\n"
        "  search walk --in WITNESS [--steps S] [--time SEC] [--seed S] [--out PATH]\n"
        "  search extend --in WITNESS [--time SEC] [--seed S] [--out PATH]\n"
                 "  search stats --in WITNESS\n");
}

int main(int argc, char** argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    if (argc < 2) {
        usage();
        return 2;
    }
    std::string cmd = argv[1];
    if (cmd == "selftest") return selftest();

    auto get = [&](const char* key, const char* defv) -> std::string {
        for (int i = 2; i < argc - 1; i++)
            if (std::string(argv[i]) == key) return argv[i + 1];
        return defv;
    };
    auto flag = [&](const char* key) {
        for (int i = 2; i < argc; i++)
            if (std::string(argv[i]) == key) return true;
        return false;
    };

    if (cmd == "decide") {
        int d = std::stoi(get("--d", "3"));
        int N = std::stoi(get("--N", "16"));
        Index ix;
        Poly q, b;
        std::string in = get("--in", "");
        if (!in.empty()) {
            if (!load_witness(in, ix, q, b)) {
                std::fprintf(stderr, "load failed\n");
                return 2;
            }
        } else {
            ix.init(N, d);
            q.init(&ix);
            b.init(&ix);
            if (flag("--sym"))
                set_symmetric_d3(q, b);
            else if (flag("--matching"))
                set_matching_d2(q, b);
            else {
                std::fprintf(stderr, "decide needs --in or --sym/--matching\n");
                return 2;
            }
        }
        Rng rng(1);
        auto D = decide_q(b, rng, true, 0);
        std::printf("decide feas=%d rank=%d incons=%d dual=%d zeros=%lld viol=%lld cegar=%d t=%.3fs\n",
                    (int)D.feasible, D.rank, D.n_incons, D.min_dual, D.zeros, D.violations, D.cegar_iters,
                    D.seconds);
        if (D.feasible) {
            q.c = D.q;
            std::string out = get("--out", "");
            if (!out.empty()) save_witness(out, ix.N, ix.d, q.c, b.c);
            std::printf("violations=%lld\n", count_violations(q, b));
            return 0;
        }
        if (!D.dual.points.empty()) {
            std::printf("dual_weight=%d points:", D.dual.weight);
            for (size_t i = 0; i < D.dual.points.size() && i < 32; i++)
                std::printf(" %u", D.dual.points[i]);
            std::printf("\n");
        }
        return 1;
    }

    if (cmd == "stats") {
        std::string in = get("--in", "");
        Index ix;
        Poly q, b;
        if (in.empty() || !load_witness(in, ix, q, b)) {
            std::fprintf(stderr, "stats needs --in WITNESS\n");
            return 2;
        }
        std::vector<uint8_t> bval;
        eval_all_f3(b, bval);
        print_stats("STATS", analyze_b(b, &bval));
        std::printf("violations=%lld\n", count_violations(q, b));
        return 0;
    }

    if (cmd == "walk") {
        std::string in = get("--in", "");
        Index ix;
        Poly q, b;
        if (in.empty() || !load_witness(in, ix, q, b)) {
            std::fprintf(stderr, "walk needs --in WITNESS\n");
            return 2;
        }
        int steps = std::stoi(get("--steps", "400"));
        double time_limit = std::stod(get("--time", "30"));
        u64 seed = std::stoull(get("--seed", "1"));
        std::string outp = get("--out", "WALK.txt");
        Rng rng(seed);
        auto D0 = decide_q(b, rng, true, 0);
        if (!D0.feasible) {
            std::fprintf(stderr, "start witness b is not feasible\n");
            return 1;
        }
        q.c = D0.q;
        Poly bestq = q, bestb = b;
        std::vector<uint8_t> bval;
        eval_all_f3(b, bval);
        BStats st0 = analyze_b(b, &bval);
        int best_core = st0.max_core;
        int kept = 0, tried = 0;
        double t0 = now_sec();
        for (int s = 0; s < steps; s++) {
            if (now_sec() - t0 > time_limit) break;
            Poly cand = b;
            int kicks = 1 + (rng(5) == 0 ? 2 + rng(6) : 0);
            for (int k = 0; k < kicks; k++) random_move(cand, rng, nullptr);
            tried++;
            Rng rng2(rng.next());
            auto D = decide_q(cand, rng2, true, 0);
            if (!D.feasible) continue;
            b = cand;
            q.c = D.q;
            kept++;
            eval_all_f3(b, bval);
            BStats st = analyze_b(b, &bval);
            if (!st.symmetric) {
                if (st.max_core <= best_core) best_core = st.max_core;
                bestb = b;
                bestq = q;
            }
        }
        eval_all_f3(bestb, bval);
        BStats st = analyze_b(bestb, &bval);
        save_witness(outp, ix.N, ix.d, bestq.c, bestb.c);
        std::printf("WALK tried=%d kept=%d time=%.3fs core=%d sym=%d zeros=%lld\n", tried, kept,
                    now_sec() - t0, st.max_core, (int)st.symmetric, st.zeros);
        print_stats("STATS", st);
        std::printf("INTERNAL_VERIFY violations=%lld\n", count_violations(bestq, bestb));
        return 0;
    }

    if (cmd == "extend") {
        std::string in = get("--in", "");
        Index ix0;
        Poly q0, b0;
        if (in.empty() || !load_witness(in, ix0, q0, b0)) {
            std::fprintf(stderr, "extend needs --in WITNESS\n");
            return 2;
        }
        int N = ix0.N + 1, d = ix0.d;
        if (N > 28) {
            std::fprintf(stderr, "N too large\n");
            return 2;
        }
        double time_limit = std::stod(get("--time", "30"));
        u64 seed = std::stoull(get("--seed", "1"));
        std::string outp = get("--out", "EXTEND.txt");
        Index ix;
        ix.init(N, d);
        Poly b;
        b.init(&ix);
        // Copy old coefficients; new vertex is N-1.
        for (int m = 0; m < ix0.M; m++) {
            auto t = ix0.mon[m];
            int id;
            if (t[1] < 0) id = t[0];
            else if (t[2] < 0) id = ix.pair(t[0], t[1]);
            else id = ix.triple(t[0], t[1], t[2]);
            b.c[id] = b0.c[m];
        }
        Rng rng(seed);
        auto new_ids = [&]() {
            std::vector<int> ids;
            ids.push_back(N - 1);
            if (d >= 2)
                for (int i = 0; i < N - 1; i++) ids.push_back(ix.pair(i, N - 1));
            if (d >= 3)
                for (int i = 0; i < N - 1; i++)
                    for (int j = i + 1; j < N - 1; j++) ids.push_back(ix.triple(i, j, N - 1));
            return ids;
        }();
        double t0 = now_sec();
        long long best = 1LL << 60;
        Poly bestb = b;
        int trials = 0;
        // Random restarts on the new slice, then greedy descent on that slice.
        while (now_sec() - t0 < time_limit) {
            for (int id : new_ids) b.c[id] = (uint8_t)rng(3);
            long long sc;
            bool sample_ok = false;
            if (N >= 24) {
                Score S = score_sample(b, rng, std::min(ix.M * 2, 8000), std::min(N, 6));
                sc = S.value;
                sample_ok = S.sample_feasible;
            } else {
                Rng rng2(rng.next());
                auto D = decide_q(b, rng2, true, 0);
                sc = D.feasible ? 0 : (long long)D.n_incons * 1000000LL + D.violations;
                sample_ok = D.feasible;
            }
            trials++;
            if (sc < best) {
                best = sc;
                bestb = b;
            }
            if (sample_ok) {
                Rng rng2(rng.next());
                auto D = decide_q(b, rng2, true, 0);
                if (D.feasible) {
                    Poly q;
                    q.init(&ix);
                    q.c = D.q;
                    save_witness(outp, N, d, q.c, b.c);
                    std::printf("EXTEND found=1 N=%d trials=%d time=%.3fs\n", N, trials, now_sec() - t0);
                    return 0;
                }
            }
            // Occasional old-coefficient kick to escape a frozen face.
            if (rng(3) == 0) {
                int id = rng(ix0.M);
                auto t = ix0.mon[id];
                int nid = t[1] < 0 ? t[0] : (t[2] < 0 ? ix.pair(t[0], t[1]) : ix.triple(t[0], t[1], t[2]));
                b.c[nid] = (uint8_t)rng(3);
            }
            // Descent on the new slice. Use sampled scores at large N.
            int slice_passes = (N >= 24 ? 1 : 1);
            (void)slice_passes;
            for (int id : new_ids) {
                if (now_sec() - t0 >= time_limit) break;
                uint8_t old = b.c[id];
                uint8_t bestv = old;
                long long bestsc = sc;
                for (uint8_t nv = 0; nv < 3; nv++) {
                    if (nv == old) continue;
                    b.c[id] = nv;
                    long long s2;
                    bool ok = false;
                    if (N >= 24) {
                        Score S = score_sample(b, rng, std::min(ix.M * 2, 6000), std::min(N, 6));
                        s2 = S.value;
                        ok = S.sample_feasible;
                    } else {
                        Rng r3(rng.next());
                        auto E = decide_q(b, r3, true, 0);
                        s2 = E.feasible ? 0 : (long long)E.n_incons * 1000000LL + E.violations;
                        ok = E.feasible;
                    }
                    trials++;
                    if (s2 < bestsc) {
                        bestsc = s2;
                        bestv = nv;
                    }
                    if (ok) {
                        Rng r4(rng.next());
                        auto E = decide_q(b, r4, true, 0);
                        if (E.feasible) {
                            Poly q;
                            q.init(&ix);
                            q.c = E.q;
                            save_witness(outp, N, d, q.c, b.c);
                            std::printf("EXTEND found=1 N=%d trials=%d time=%.3fs\n", N, trials,
                                        now_sec() - t0);
                            return 0;
                        }
                    }
                }
                b.c[id] = bestv;
                sc = bestsc;
                if (sc < best) {
                    best = sc;
                    bestb = b;
                }
            }
        }
        std::printf("EXTEND found=0 N=%d trials=%d best_score=%lld time=%.3fs\n", N, trials, best,
                    now_sec() - t0);
        Poly qz;
        qz.init(&ix);
        save_witness(outp, N, d, qz.c, bestb.c);
        return 1;
    }

    if (cmd == "anneal") {
        AnnealConfig cfg;
        cfg.d = std::stoi(get("--d", "3"));
        cfg.N = std::stoi(get("--N", "16"));
        cfg.family = get("--family", "sparse");
        cfg.avg_deg = std::stoi(get("--deg", "8"));
        cfg.quad_mode = std::stoi(get("--quad", "1"));
        cfg.lin_mode = std::stoi(get("--lin", "1"));
        cfg.iters = std::stoi(get("--iters", "20000"));
        cfg.time_limit = std::stod(get("--time", "60"));
        cfg.seed = std::stoull(get("--seed", "1"));
        cfg.out_path = get("--out", "");
        cfg.start_path = get("--start", "");
        cfg.core_cap = std::stoi(get("--core-cap", "0"));
        cfg.sample_want = std::stoi(get("--sample", "0"));
        cfg.verbose = !flag("--quiet");
        return anneal(cfg);
    }

    usage();
    return 2;
}
