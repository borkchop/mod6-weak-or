// Wave 30F: fix a degree-d ternary polynomial F with F(0)=0, then solve the
// exact F2 linear system for a degree-d binary partner q with q(0)=0 and
// q(x)=1 on every nonzero zero of F.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u32 = uint32_t;
using u64 = uint64_t;
using std::vector;

static double now_sec() {
    using clock = std::chrono::steady_clock;
    static const auto t0 = clock::now();
    return std::chrono::duration<double>(clock::now() - t0).count();
}

static int popcnt64(u64 x) { return __builtin_popcountll(x); }

static int add3(int a, int b) {
    int s = a + b;
    return s >= 3 ? s - 3 : s;
}
static int sub3(int a, int b) {
    int s = a - b;
    return s < 0 ? s + 3 : s;
}
static int mul3(int a, int b) { return (a * b) % 3; }

// ---------------------------------------------------------------------------
// Monomial indexing for degree <= d on N bits. Masks use bit i for variable i.
// ---------------------------------------------------------------------------
struct Monomials {
    int N = 0, d = 0;
    vector<u64> masks;          // size D, degrees 1..d
    vector<int> deg;
    vector<int> by_deg_begin;   // index of first monomial of each degree, plus end

    void build(int N_, int d_) {
        N = N_;
        d = d_;
        masks.clear();
        deg.clear();
        by_deg_begin.assign(d + 2, 0);
        for (int k = 1; k <= d; ++k) {
            by_deg_begin[k] = (int)masks.size();
            vector<int> idx(k);
            std::iota(idx.begin(), idx.end(), 0);
            while (true) {
                u64 m = 0;
                for (int t = 0; t < k; ++t) m |= 1ULL << idx[t];
                masks.push_back(m);
                deg.push_back(k);
                int p = k - 1;
                while (p >= 0 && idx[p] == N - k + p) --p;
                if (p < 0) break;
                ++idx[p];
                for (int t = p + 1; t < k; ++t) idx[t] = idx[t - 1] + 1;
            }
        }
        by_deg_begin[d + 1] = (int)masks.size();
    }
    int D() const { return (int)masks.size(); }
};

// ---------------------------------------------------------------------------
// Dense coefficient tables for degree <= 4.
// ---------------------------------------------------------------------------
struct PolyF3 {
    int N = 0, d = 0;
    vector<int> c1;                 // N
    vector<int> c2;                 // N*N, only i<j used, symmetric
    vector<int> c3;                 // packed i<j<k
    vector<int> c4;                 // packed i<j<k<l
    vector<int> off3, off4;

    void init(int N_, int d_) {
        N = N_;
        d = d_;
        c1.assign(N, 0);
        c2.assign(N * N, 0);
        off3.assign(N + 1, 0);
        for (int i = 0; i < N; ++i) off3[i + 1] = off3[i] + (N - 1 - i) * (N - 2 - i) / 2;
        // The formula above is wrong for the triple packing; rebuild properly.
        off3.assign(N, 0);
        int acc = 0;
        for (int i = 0; i < N; ++i) {
            off3[i] = acc;
            int rem = N - 1 - i;
            acc += rem * (rem - 1) / 2;
        }
        c3.assign(std::max(acc, 1), 0);
        acc = 0;
        off4.assign(N, 0);
        for (int i = 0; i < N; ++i) {
            off4[i] = acc;
            for (int j = i + 1; j < N; ++j) {
                int rem = N - 1 - j;
                acc += rem * (rem - 1) / 2;
            }
        }
        c4.assign(std::max(acc, 1), 0);
    }

    int idx2(int i, int j) const {
        if (i > j) std::swap(i, j);
        return i * N + j;
    }
    int idx3(int i, int j, int k) const {
        if (i > j) std::swap(i, j);
        if (j > k) std::swap(j, k);
        if (i > j) std::swap(i, j);
        // i<j<k
        int base = off3[i];
        // number of pairs (j',k') with i<j'<k' and j'<j, plus those with j'=j and k'<k
        for (int jj = i + 1; jj < j; ++jj) base += (N - 1 - jj);
        base += (k - j - 1);
        return base;
    }
    int idx4(int i, int j, int k, int l) const {
        int a[4] = {i, j, k, l};
        std::sort(a, a + 4);
        i = a[0]; j = a[1]; k = a[2]; l = a[3];
        int base = off4[i];
        for (int jj = i + 1; jj < j; ++jj) {
            int rem = N - 1 - jj;
            base += rem * (rem - 1) / 2;
        }
        for (int kk = j + 1; kk < k; ++kk) base += (N - 1 - kk);
        base += (l - k - 1);
        return base;
    }

    void set_monomial(u64 mask, int coeff) {
        coeff %= 3;
        if (coeff < 0) coeff += 3;
        int bits[8], w = 0;
        u64 m = mask;
        while (m) {
            bits[w++] = __builtin_ctzll(m);
            m &= m - 1;
        }
        if (w == 1) c1[bits[0]] = coeff;
        else if (w == 2) {
            int id = idx2(bits[0], bits[1]);
            c2[id] = coeff;
            c2[idx2(bits[1], bits[0])] = coeff;
        } else if (w == 3) c3[idx3(bits[0], bits[1], bits[2])] = coeff;
        else if (w == 4) c4[idx4(bits[0], bits[1], bits[2], bits[3])] = coeff;
    }

    int get_monomial(u64 mask) const {
        int bits[8], w = 0;
        u64 m = mask;
        while (m) {
            bits[w++] = __builtin_ctzll(m);
            m &= m - 1;
        }
        if (w == 0) return 0;
        if (w == 1) return c1[bits[0]];
        if (w == 2) return c2[idx2(bits[0], bits[1])];
        if (w == 3) return c3[idx3(bits[0], bits[1], bits[2])];
        if (w == 4) return c4[idx4(bits[0], bits[1], bits[2], bits[3])];
        return 0;
    }

    int eval(u64 x) const {
        int bits[64], w = 0;
        u64 m = x;
        while (m) {
            bits[w++] = __builtin_ctzll(m);
            m &= m - 1;
        }
        int s = 0;
        for (int a = 0; a < w; ++a) {
            int i = bits[a];
            s = add3(s, c1[i]);
            if (d >= 2) {
                for (int b = 0; b < a; ++b) {
                    int j = bits[b];
                    s = add3(s, c2[idx2(i, j)]);
                    if (d >= 3) {
                        for (int c = 0; c < b; ++c) {
                            int k = bits[c];
                            s = add3(s, c3[idx3(i, j, k)]);
                            if (d >= 4) {
                                for (int e = 0; e < c; ++e) {
                                    s = add3(s, c4[idx4(i, j, k, bits[e])]);
                                }
                            }
                        }
                    }
                }
            }
        }
        return s;
    }

    int degree() const {
        int dg = 0;
        for (int i = 0; i < N; ++i) if (c1[i]) dg = std::max(dg, 1);
        if (d >= 2) {
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j)
                    if (c2[idx2(i, j)]) dg = std::max(dg, 2);
        }
        if (d >= 3) {
            for (int v : c3) if (v) { dg = std::max(dg, 3); break; }
        }
        if (d >= 4) {
            for (int v : c4) if (v) { dg = std::max(dg, 4); break; }
        }
        return dg;
    }
};

struct PolyF2 {
    int N = 0, d = 0;
    vector<uint8_t> c1, c2, c3, c4;
    vector<int> off3, off4;

    void init(int N_, int d_) {
        N = N_;
        d = d_;
        c1.assign(N, 0);
        c2.assign(N * N, 0);
        off3.assign(N, 0);
        int acc = 0;
        for (int i = 0; i < N; ++i) {
            off3[i] = acc;
            int rem = N - 1 - i;
            acc += rem * (rem - 1) / 2;
        }
        c3.assign(std::max(acc, 1), 0);
        acc = 0;
        off4.assign(N, 0);
        for (int i = 0; i < N; ++i) {
            off4[i] = acc;
            for (int j = i + 1; j < N; ++j) {
                int rem = N - 1 - j;
                acc += rem * (rem - 1) / 2;
            }
        }
        c4.assign(std::max(acc, 1), 0);
    }
    int idx2(int i, int j) const {
        if (i > j) std::swap(i, j);
        return i * N + j;
    }
    int idx3(int i, int j, int k) const {
        if (i > j) std::swap(i, j);
        if (j > k) std::swap(j, k);
        if (i > j) std::swap(i, j);
        int base = off3[i];
        for (int jj = i + 1; jj < j; ++jj) base += (N - 1 - jj);
        base += (k - j - 1);
        return base;
    }
    int idx4(int i, int j, int k, int l) const {
        int a[4] = {i, j, k, l};
        std::sort(a, a + 4);
        i = a[0]; j = a[1]; k = a[2]; l = a[3];
        int base = off4[i];
        for (int jj = i + 1; jj < j; ++jj) {
            int rem = N - 1 - jj;
            base += rem * (rem - 1) / 2;
        }
        for (int kk = j + 1; kk < k; ++kk) base += (N - 1 - kk);
        base += (l - k - 1);
        return base;
    }
    void set_monomial(u64 mask, int coeff) {
        coeff &= 1;
        int bits[8], w = 0;
        u64 m = mask;
        while (m) {
            bits[w++] = __builtin_ctzll(m);
            m &= m - 1;
        }
        if (w == 1) c1[bits[0]] = (uint8_t)coeff;
        else if (w == 2) {
            c2[idx2(bits[0], bits[1])] = (uint8_t)coeff;
            c2[idx2(bits[1], bits[0])] = (uint8_t)coeff;
        } else if (w == 3) c3[idx3(bits[0], bits[1], bits[2])] = (uint8_t)coeff;
        else if (w == 4) c4[idx4(bits[0], bits[1], bits[2], bits[3])] = (uint8_t)coeff;
    }
    int get_monomial(u64 mask) const {
        int bits[8], w = 0;
        u64 m = mask;
        while (m) {
            bits[w++] = __builtin_ctzll(m);
            m &= m - 1;
        }
        if (w == 0) return 0;
        if (w == 1) return c1[bits[0]];
        if (w == 2) return c2[idx2(bits[0], bits[1])];
        if (w == 3) return c3[idx3(bits[0], bits[1], bits[2])];
        if (w == 4) return c4[idx4(bits[0], bits[1], bits[2], bits[3])];
        return 0;
    }
    int eval(u64 x) const {
        int bits[64], w = 0;
        u64 m = x;
        while (m) {
            bits[w++] = __builtin_ctzll(m);
            m &= m - 1;
        }
        int s = 0;
        for (int a = 0; a < w; ++a) {
            int i = bits[a];
            s ^= c1[i];
            if (d >= 2) {
                for (int b = 0; b < a; ++b) {
                    int j = bits[b];
                    s ^= c2[idx2(i, j)];
                    if (d >= 3) {
                        for (int c = 0; c < b; ++c) {
                            int k = bits[c];
                            s ^= c3[idx3(i, j, k)];
                            if (d >= 4) {
                                for (int e = 0; e < c; ++e)
                                    s ^= c4[idx4(i, j, k, bits[e])];
                            }
                        }
                    }
                }
            }
        }
        return s;
    }
    int degree() const {
        int dg = 0;
        for (int i = 0; i < N; ++i) if (c1[i]) dg = std::max(dg, 1);
        if (d >= 2)
            for (int i = 0; i < N; ++i)
                for (int j = i + 1; j < N; ++j)
                    if (c2[idx2(i, j)]) dg = std::max(dg, 2);
        if (d >= 3)
            for (auto v : c3) if (v) { dg = std::max(dg, 3); break; }
        if (d >= 4)
            for (auto v : c4) if (v) { dg = std::max(dg, 4); break; }
        return dg;
    }
    void load_solution(const Monomials& M, const vector<uint8_t>& sol) {
        init(M.N, M.d);
        for (int i = 0; i < M.D(); ++i) if (sol[i]) set_monomial(M.masks[i], 1);
    }
};

static void fill_f3_from_poly(PolyF3& P, const Monomials& M, const vector<int>& coeff) {
    P.init(M.N, M.d);
    for (int i = 0; i < M.D(); ++i) if (coeff[i]) P.set_monomial(M.masks[i], coeff[i]);
}

// ---------------------------------------------------------------------------
// Incremental Gaussian elimination over F2.
// ---------------------------------------------------------------------------
struct F2Solver {
    int n = 0, words = 0;
    vector<vector<u64>> pivot_row;  // pivot_row[c] empty if free
    vector<int> pivot_of_col;
    vector<int> col_of_rank;
    int rank = 0;
    bool inconsistent = false;

    void init(int n_) {
        n = n_;
        words = (n + 1 + 63) / 64;  // extra bit for rhs
        pivot_row.assign(n, {});
        pivot_of_col.assign(n, -1);
        col_of_rank.clear();
        rank = 0;
        inconsistent = false;
    }

    static void xor_row(vector<u64>& a, const vector<u64>& b) {
        for (size_t i = 0; i < a.size(); ++i) a[i] ^= b[i];
    }
    static int get_bit(const vector<u64>& r, int i) {
        return (int)((r[i >> 6] >> (i & 63)) & 1ULL);
    }
    static void set_bit(vector<u64>& r, int i) { r[i >> 6] |= 1ULL << (i & 63); }

    // Returns false if the new constraint makes the system inconsistent.
    bool add_row(vector<u64> row) {
        if (inconsistent) return false;
        for (int c : col_of_rank) {
            if (get_bit(row, c)) xor_row(row, pivot_row[c]);
        }
        int piv = -1;
        for (int c = 0; c < n; ++c) {
            if (get_bit(row, c)) { piv = c; break; }
        }
        int rhs = get_bit(row, n);
        if (piv < 0) {
            if (rhs) { inconsistent = true; return false; }
            return true;
        }
        // Back-eliminate this pivot from previous rows so the system stays RREF.
        for (int c : col_of_rank) {
            if (get_bit(pivot_row[c], piv)) xor_row(pivot_row[c], row);
        }
        pivot_row[piv] = std::move(row);
        pivot_of_col[piv] = piv;
        col_of_rank.push_back(piv);
        ++rank;
        return true;
    }

    bool add_constraint(const Monomials& M, u64 x, int rhs) {
        vector<u64> row(words, 0);
        for (int j = 0; j < n; ++j) {
            if ((x & M.masks[j]) == M.masks[j]) set_bit(row, j);
        }
        if (rhs) set_bit(row, n);
        return add_row(std::move(row));
    }

    vector<uint8_t> solution() const {
        vector<uint8_t> sol(n, 0);
        for (int c : col_of_rank) sol[c] = (uint8_t)get_bit(pivot_row[c], n);
        return sol;
    }
};

// ---------------------------------------------------------------------------
// Zero-set collection for N <= 28 by Möbius transform of the ANF table.
// ---------------------------------------------------------------------------
static bool mobius_zeros_u32(const PolyF3& F, int N, vector<uint8_t>& table) {
    if (N > 28) return false;
    u32 U = 1u << N;
    table.assign(U, 0);
    // Place ANF coefficients.
    table[0] = 0;
    for (int i = 0; i < N; ++i) table[1u << i] = (uint8_t)F.c1[i];
    if (F.d >= 2) {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                table[(1u << i) | (1u << j)] = (uint8_t)F.c2[F.idx2(i, j)];
    }
    if (F.d >= 3) {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                for (int k = j + 1; k < N; ++k)
                    table[(1u << i) | (1u << j) | (1u << k)] =
                        (uint8_t)F.c3[F.idx3(i, j, k)];
    }
    if (F.d >= 4) {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                for (int k = j + 1; k < N; ++k)
                    for (int l = k + 1; l < N; ++l)
                        table[(1u << i) | (1u << j) | (1u << k) | (1u << l)] =
                            (uint8_t)F.c4[F.idx4(i, j, k, l)];
    }
    for (int b = 0; b < N; ++b) {
        u32 bit = 1u << b;
        u32 step = bit << 1;
#pragma omp parallel for schedule(static)
        for (u32 base = 0; base < U; base += step) {
            for (u32 off = 0; off < bit; ++off) {
                uint8_t v = table[base + bit + off] + table[base + off];
                table[base + bit + off] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
        }
    }
    return true;
}

static bool mobius_q_u32(const PolyF2& q, int N, vector<uint8_t>& table) {
    if (N > 28) return false;
    u32 U = 1u << N;
    table.assign(U, 0);
    for (int i = 0; i < N; ++i) table[1u << i] = q.c1[i];
    if (q.d >= 2) {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                table[(1u << i) | (1u << j)] = q.c2[q.idx2(i, j)];
    }
    if (q.d >= 3) {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                for (int k = j + 1; k < N; ++k)
                    table[(1u << i) | (1u << j) | (1u << k)] =
                        q.c3[q.idx3(i, j, k)];
    }
    if (q.d >= 4) {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                for (int k = j + 1; k < N; ++k)
                    for (int l = k + 1; l < N; ++l)
                        table[(1u << i) | (1u << j) | (1u << k) | (1u << l)] =
                            q.c4[q.idx4(i, j, k, l)];
    }
    for (int b = 0; b < N; ++b) {
        u32 bit = 1u << b;
        u32 step = bit << 1;
#pragma omp parallel for schedule(static)
        for (u32 base = 0; base < U; base += step) {
            for (u32 off = 0; off < bit; ++off) {
                table[base + bit + off] ^= table[base + off];
            }
        }
    }
    return true;
}

static void collect_zeros_from_table(const vector<uint8_t>& table, vector<u32>& zeros) {
    zeros.clear();
    zeros.push_back(0);
    u32 U = (u32)table.size();
    // Parallel collect then merge to keep a deterministic order.
    int T = 1;
#ifdef _OPENMP
    T = omp_get_max_threads();
#endif
    vector<vector<u32>> parts(T);
#pragma omp parallel
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        auto& out = parts[tid];
#pragma omp for schedule(static)
        for (u32 x = 1; x < U; ++x) {
            if (table[x] == 0) out.push_back(x);
        }
    }
    size_t extra = 0;
    for (auto& p : parts) extra += p.size();
    zeros.reserve(1 + extra);
    for (auto& p : parts) zeros.insert(zeros.end(), p.begin(), p.end());
}

// ---------------------------------------------------------------------------
// Solve for q given zeros of F.
// ---------------------------------------------------------------------------
struct SolveResult {
    bool sat = false;
    bool timeout = false;
    int rank = 0;
    int zeros = 0;
    int scans = 0;
    PolyF2 q;
};

static SolveResult solve_q_from_zeros(const Monomials& M, const vector<u32>& zeros,
                                      double deadline, int batch = 2048) {
    SolveResult R;
    R.zeros = (int)zeros.size();
    F2Solver S;
    S.init(M.D());
    PolyF2 q;
    q.init(M.N, M.d);

    auto apply_q = [&](const vector<uint8_t>& sol) {
        q.load_solution(M, sol);
    };
    apply_q(S.solution());

    // If the zero set is modest, insert every constraint.
    if ((int)zeros.size() <= std::max(4 * M.D(), 20000)) {
        for (u32 x : zeros) {
            if (x == 0) continue;
            if (now_sec() > deadline) { R.timeout = true; return R; }
            if (!S.add_constraint(M, x, 1)) {
                R.rank = S.rank;
                R.sat = false;
                return R;
            }
        }
        apply_q(S.solution());
        for (u32 x : zeros) {
            if (x == 0) continue;
            if (q.eval(x) != 1) {
                R.rank = S.rank;
                R.sat = false;
                return R;
            }
        }
        R.q = std::move(q);
        R.rank = S.rank;
        R.sat = true;
        R.scans = 1;
        return R;
    }

    // Batched CEGAR. Sample violators across the whole zero list so the
    // added rows are not clustered on low-weight masks.
    vector<uint8_t> qtable;
    vector<u32> viol;
    viol.reserve(batch);
    while (true) {
        if (now_sec() > deadline) { R.timeout = true; R.rank = S.rank; return R; }
        viol.clear();
        ++R.scans;
        if (!mobius_q_u32(q, M.N, qtable)) {
            R.timeout = true;
            return R;
        }
        int nz = (int)zeros.size();
        int stride = std::max(1, nz / std::max(batch * 8, 1));
        int start = (R.scans * 9973) % std::max(stride, 1);
        for (int pass = 0; pass < 2 && (int)viol.size() < batch; ++pass) {
            int step = (pass == 0) ? stride : 1;
            int begin = (pass == 0) ? start : 0;
            for (int i = begin; i < nz && (int)viol.size() < batch; i += step) {
                u32 x = zeros[i];
                if (x == 0) continue;
                if (qtable[x] == 0) viol.push_back(x);
            }
        }
        if (viol.empty()) {
            R.q = std::move(q);
            R.rank = S.rank;
            R.sat = true;
            return R;
        }
        int rank_before = S.rank;
        for (u32 x : viol) {
            if (!S.add_constraint(M, x, 1)) {
                R.rank = S.rank;
                R.sat = false;
                return R;
            }
        }
        apply_q(S.solution());
        if ((R.scans <= 5) || (R.scans % 10 == 0) || S.rank == rank_before) {
            std::printf("  CEGAR scan=%d viol=%d rank=%d/%d batch=%d t=%.2f\n",
                        R.scans, (int)viol.size(), S.rank, M.D(), batch, now_sec());
            std::fflush(stdout);
        }
        if (S.rank == rank_before) {
            // Sample missed the remaining independent directions: take a
            // dense prefix of violators on the next scan by forcing stride 1.
            batch = std::min(batch * 2, 16384);
        }
    }
}

// ---------------------------------------------------------------------------
// Witness I/O
// ---------------------------------------------------------------------------
static void write_witness(const std::string& path, const std::string& name,
                          int N, int d, const PolyF2& q, const PolyF3& F) {
    std::ofstream out(path);
    out << "name " << name << "\n";
    out << "N " << N << "\n";
    out << "d " << d << "\n";
    out << "q\n";
    Monomials M;
    M.build(N, d);
    for (u64 m : M.masks) {
        if (q.get_monomial(m)) {
            int bits[8], w = 0;
            u64 t = m;
            while (t) { bits[w++] = __builtin_ctzll(t); t &= t - 1; }
            for (int i = 0; i < w; ++i) {
                if (i) out << ' ';
                out << bits[i];
            }
            out << "\n";
        }
    }
    out << "F\n";
    for (u64 m : M.masks) {
        int c = F.get_monomial(m);
        if (c) {
            int bits[8], w = 0;
            u64 t = m;
            while (t) { bits[w++] = __builtin_ctzll(t); t &= t - 1; }
            for (int i = 0; i < w; ++i) {
                if (i) out << ' ';
                out << bits[i];
            }
            out << " " << c << "\n";
        }
    }
}

// ---------------------------------------------------------------------------
// Known partners
// ---------------------------------------------------------------------------
static PolyF3 matching_F(int pairs) {
    int N = 2 * pairs;
    PolyF3 F;
    F.init(N, 2);
    for (int i = 0; i < N; ++i) F.c1[i] = 1;
    for (int p = 0; p < pairs; ++p) {
        int a = 2 * p, b = 2 * p + 1;
        F.c2[F.idx2(a, b)] = 2;
        F.c2[F.idx2(b, a)] = 2;
    }
    return F;
}

static PolyF2 matching_Q(int pairs) {
    int N = 2 * pairs;
    PolyF2 q;
    q.init(N, 2);
    for (int i = 0; i < N; ++i) q.c1[i] = 1;
    for (int p = 0; p < pairs; ++p) {
        int a = 2 * p, b = 2 * p + 1;
        q.c2[q.idx2(a, b)] = 1;
        q.c2[q.idx2(b, a)] = 1;
    }
    return q;
}

static PolyF3 symmetric_F(int N, int d, const vector<int>& fc) {
    PolyF3 F;
    F.init(N, d);
    Monomials M;
    M.build(N, d);
    for (int i = 0; i < M.D(); ++i) {
        int k = M.deg[i];
        int c = (k - 1 < (int)fc.size()) ? fc[k - 1] : 0;
        if (c) F.set_monomial(M.masks[i], c);
    }
    return F;
}

static PolyF2 symmetric_Q(int N, int d, const vector<int>& qc) {
    PolyF2 q;
    q.init(N, d);
    Monomials M;
    M.build(N, d);
    for (int i = 0; i < M.D(); ++i) {
        int k = M.deg[i];
        int c = (k - 1 < (int)qc.size()) ? qc[k - 1] : 0;
        if (c) q.set_monomial(M.masks[i], 1);
    }
    return q;
}

static bool full_cube_weak_or(const PolyF2& q, const PolyF3& F, int N, u64& bad_x) {
    if (N > 28) return false;
    vector<uint8_t> qt, ft;
    if (!mobius_q_u32(q, N, qt) || !mobius_zeros_u32(F, N, ft)) return false;
    u32 U = 1u << N;
    u64 bad = ~0ULL;
#pragma omp parallel
    {
        u64 local = ~0ULL;
#pragma omp for schedule(static)
        for (u32 x = 1; x < U; ++x) {
            if (local != ~0ULL) continue;
            if (qt[x] == 0 && ft[x] == 0) local = x;
        }
#pragma omp critical
        {
            if (local != ~0ULL && (bad == ~0ULL || local < bad)) bad = local;
        }
    }
    if (bad != ~0ULL) { bad_x = bad; return false; }
    return qt[0] == 0 && ft[0] == 0;
}

// ---------------------------------------------------------------------------
// Finite field F_{3^k} for k<=4, polynomial basis.
// ---------------------------------------------------------------------------
struct GF3k {
    int k = 1;
    int mod[5]{};  // modulus coeffs, mod[k]=1, low-first; x^k = -mod[0]-...
    int Q = 1;     // 3^k

    void init(int k_) {
        k = k_;
        Q = 1;
        for (int i = 0; i < k; ++i) Q *= 3;
        // monic irreducibles
        // k=1: x
        // k=2: x^2 + 1
        // k=3: x^3 + 2x + 1
        // k=4: x^4 + x + 2
        std::fill(mod, mod + 5, 0);
        mod[k] = 1;
        if (k == 2) { mod[0] = 1; }
        else if (k == 3) { mod[0] = 1; mod[1] = 2; }
        else if (k == 4) { mod[0] = 2; mod[1] = 1; }
    }

    void unpack(int a, int* c) const {
        for (int i = 0; i < k; ++i) { c[i] = a % 3; a /= 3; }
    }
    int pack(const int* c) const {
        int a = 0, p = 1;
        for (int i = 0; i < k; ++i) { a += c[i] * p; p *= 3; }
        return a;
    }
    int add(int A, int B) const {
        int a[4], b[4], c[4];
        unpack(A, a); unpack(B, b);
        for (int i = 0; i < k; ++i) c[i] = add3(a[i], b[i]);
        return pack(c);
    }
    int mul(int A, int B) const {
        int a[4] = {}, b[4] = {}, t[8] = {};
        unpack(A, a); unpack(B, b);
        for (int i = 0; i < k; ++i)
            for (int j = 0; j < k; ++j)
                t[i + j] = add3(t[i + j], mul3(a[i], b[j]));
        for (int i = 2 * k - 2; i >= k; --i) {
            int f = t[i];
            if (!f) continue;
            t[i] = 0;
            for (int j = 0; j < k; ++j)
                t[i - k + j] = sub3(t[i - k + j], mul3(f, mod[j]));
        }
        int c[4] = {};
        for (int i = 0; i < k; ++i) c[i] = t[i];
        return pack(c);
    }
    int pow(int A, int e) const {
        int r = 1;  // 1 in F3 is constant 1
        while (e) {
            if (e & 1) r = mul(r, A);
            A = mul(A, A);
            e >>= 1;
        }
        return r;
    }
    int frob(int A) const { return pow(A, 3); }
    int norm(int A) const {
        // N(A) = A^{(3^k-1)/2} wait, field norm is A * A^3 * ... * A^{3^{k-1}}
        int r = 1, x = A;
        for (int i = 0; i < k; ++i) {
            r = mul(r, x);
            x = frob(x);
        }
        // r should lie in F3
        return r % 3;
    }
    int trace(int A) const {
        int r = 0, x = A;
        for (int i = 0; i < k; ++i) {
            int c[4]; unpack(x, c);
            r = add3(r, c[0]);
            x = frob(x);
        }
        return r;
    }
};

// Build F(x) = Norm(sum_i x_i * v_i) as a multilinear polynomial by interpolation
// from evaluations on the cube. Only feasible for N<=16; for larger N we keep
// the evaluation form and expand via inclusion of derivatives on small supports.
static bool expand_norm_poly(int N, int d, const vector<int>& cols, const GF3k& Fld,
                             PolyF3& out) {
    // Multilinear expansion: coeff(S) = sum_{T subset S} (-1)^{|S|-|T|} f(T)
    // over F3, (-1)=2.
    out.init(N, d);
    if (N > 16) return false;
    u32 U = 1u << N;
    vector<int> val(U, 0);
    for (u32 x = 0; x < U; ++x) {
        int s = 0;
        for (int i = 0; i < N; ++i) if (x & (1u << i)) s = Fld.add(s, cols[i]);
        val[x] = Fld.norm(s);
    }
    Monomials M; M.build(N, std::min(d, N));
    // Also need to verify higher coefficients vanish for a true degree-d claim.
    for (int k = 1; k <= N; ++k) {
        vector<int> idx(k);
        std::iota(idx.begin(), idx.end(), 0);
        while (true) {
            u32 S = 0;
            for (int t = 0; t < k; ++t) S |= 1u << idx[t];
            int c = 0;
            // iterate T subset S
            for (u32 T = S;; T = (T - 1) & S) {
                int sign = ((k - __builtin_popcount(T)) & 1) ? 2 : 1;
                c = add3(c, mul3(sign, val[T]));
                if (T == 0) break;
            }
            if (k <= d) {
                if (c) out.set_monomial(S, c);
            } else if (c) {
                return false;  // not degree <= d
            }
            int p = k - 1;
            while (p >= 0 && idx[p] == N - k + p) --p;
            if (p < 0) break;
            ++idx[p];
            for (int t = p + 1; t < k; ++t) idx[t] = idx[t - 1] + 1;
        }
    }
    return true;
}

// Evaluate F(x) = Norm(sum x_i v_i) without expanding.
static int eval_norm(u64 x, const vector<int>& cols, const GF3k& Fld) {
    int s = 0;
    int N = (int)cols.size();
    for (int i = 0; i < N; ++i) if (x & (1ULL << i)) s = Fld.add(s, cols[i]);
    return Fld.norm(s);
}

static u64 count_norm_zeros(int N, const vector<int>& cols, const GF3k& Fld) {
    // DP over columns: count subsets by field sum. Only for 3^k *  something small.
    int Q = Fld.Q;
    vector<u64> dp(Q, 0), ndp(Q, 0);
    dp[0] = 1;
    for (int i = 0; i < N; ++i) {
        std::fill(ndp.begin(), ndp.end(), 0);
        int v = cols[i];
        for (int s = 0; s < Q; ++s) {
            if (!dp[s]) continue;
            ndp[s] += dp[s];
            ndp[Fld.add(s, v)] += dp[s];
        }
        dp.swap(ndp);
    }
    return dp[0];
}

// Quadratic / cubic forms on r ternary coordinates.
static int form_quad_aniso2(int x, int y) {
    // x^2 + y^2 over F3: anisotropic
    return add3(mul3(x, x), mul3(y, y));
}
static int form_norm_coords(const GF3k& Fld, const int* c) {
    return Fld.norm(Fld.pack(c));
}

// ---------------------------------------------------------------------------
// Block-sum polynomials: F = sum_b f_b(block_b).
// ---------------------------------------------------------------------------
struct BlockPoly {
    int b = 0;          // block size
    int d = 0;
    vector<int> coeff;  // monomial coeffs in local bits, same order as Monomials
};

static int eval_block(const BlockPoly& bp, int local_mask, const Monomials& Mloc) {
    int s = 0;
    for (int i = 0; i < Mloc.D(); ++i) {
        if (!bp.coeff[i]) continue;
        if ((local_mask & (int)Mloc.masks[i]) == (int)Mloc.masks[i])
            s = add3(s, bp.coeff[i]);
    }
    return s;
}

static void block_distribution(const BlockPoly& bp, const Monomials& Mloc, int dist[3]) {
    dist[0] = dist[1] = dist[2] = 0;
    int U = 1 << bp.b;
    for (int x = 0; x < U; ++x) dist[eval_block(bp, x, Mloc)]++;
}

static u64 zeros_block_sum(const vector<BlockPoly>& blocks, const vector<Monomials>& Ms) {
    // DP distribution of the sum, times leftover? blocks cover all bits.
    u64 dp[3] = {1, 0, 0};
    for (size_t t = 0; t < blocks.size(); ++t) {
        int dist[3];
        block_distribution(blocks[t], Ms[t], dist);
        u64 nd[3] = {0, 0, 0};
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                nd[add3(a, b)] += dp[a] * (u64)dist[b];
        dp[0] = nd[0]; dp[1] = nd[1]; dp[2] = nd[2];
    }
    return dp[0];
}

// ---------------------------------------------------------------------------
// Campaign helpers
// ---------------------------------------------------------------------------
struct AttemptLog {
    std::string family;
    int d = 0, N = 0;
    u64 zeros = 0;
    std::string status;
};

static vector<AttemptLog> LOG;
static int CAPTURES = 0;
static std::string CAPTURE_PATH;

static bool try_poly_N28(const std::string& family, int d, int N, PolyF3& F,
                         double deadline, bool save_cal, const std::string& cal_name) {
    AttemptLog L;
    L.family = family;
    L.d = d;
    L.N = N;
    if (F.eval(0) != 0) {
        L.status = "F(0)!=0";
        LOG.push_back(L);
        std::printf("SKIP %s d=%d N=%d F(0)!=0\n", family.c_str(), d, N);
        return false;
    }
    if (N > 28) {
        L.status = "N>28 needs structured engine";
        LOG.push_back(L);
        return false;
    }
    vector<uint8_t> table;
    double t1 = now_sec();
    if (!mobius_zeros_u32(F, N, table)) {
        L.status = "mobius_fail";
        LOG.push_back(L);
        return false;
    }
    vector<u32> zeros;
    collect_zeros_from_table(table, zeros);
    L.zeros = zeros.size();
    std::printf("TRY %s d=%d N=%d zeros=%llu mobius=%.3fs\n",
                family.c_str(), d, N, (unsigned long long)zeros.size(), now_sec() - t1);
    std::fflush(stdout);
    if (d + 1 <= N && d <= 3) {
        int cd = d + 1;
        bool cube = false;
        vector<int> idx(cd);
        std::iota(idx.begin(), idx.end(), 0);
        while (!cube) {
            u32 base = 0;
            for (int t = 0; t < cd; ++t) base |= 1u << idx[t];
            bool allz = true;
            for (u32 sub = base;; sub = (sub - 1) & base) {
                if (table[sub] != 0) { allz = false; break; }
                if (sub == 0) break;
            }
            if (allz) cube = true;
            int p = cd - 1;
            while (p >= 0 && idx[p] == N - cd + p) --p;
            if (p < 0) break;
            ++idx[p];
            for (int t = p + 1; t < cd; ++t) idx[t] = idx[t - 1] + 1;
        }
        if (cube) {
            L.status = "CUBE_OBSTRUCTION";
            LOG.push_back(L);
            std::printf("  CUBE_OBSTRUCTION dim=%d zeros=%llu\n",
                        cd, (unsigned long long)zeros.size());
            return false;
        }
    }

    Monomials M;
    M.build(N, d);
    auto SR = solve_q_from_zeros(M, zeros, deadline);
    if (SR.timeout) {
        L.status = "TIMEOUT";
        LOG.push_back(L);
        std::printf("  TIMEOUT rank=%d scans=%d\n", SR.rank, SR.scans);
        return false;
    }
    if (!SR.sat) {
        L.status = "UNSAT";
        LOG.push_back(L);
        std::printf("  UNSAT rank=%d scans=%d zeros=%d\n", SR.rank, SR.scans, SR.zeros);
        return false;
    }
    u64 bad = 0;
    bool ok = full_cube_weak_or(SR.q, F, N, bad);
    if (!ok) {
        L.status = "SOLVER_BUG";
        LOG.push_back(L);
        std::printf("  SOLVER_BUG bad=%llu\n", (unsigned long long)bad);
        return false;
    }
    L.status = "SAT";
    LOG.push_back(L);
    std::printf("  SAT qdeg=%d Fdeg=%d rank=%d scans=%d\n",
                SR.q.degree(), F.degree(), SR.rank, SR.scans);
    std::string path = save_cal
        ? ("results/" + cal_name + ".txt")
        : ("results/CAPTURE_d" + std::to_string(d) + "_N" + std::to_string(N) + ".txt");
    write_witness(path, save_cal ? cal_name : family, N, d, SR.q, F);
    if (!save_cal && ((d == 3 && N >= 28) || (d == 4 && N >= 37) || (d == 5 && N >= 54)
                      || (d == 2 && N >= 11))) {
        ++CAPTURES;
        CAPTURE_PATH = path;
        std::printf("CAPTURE %s\n", path.c_str());
    } else if (save_cal) {
        std::printf("CALIBRATION_WITNESS %s\n", path.c_str());
    }
    return true;
}

static bool calibrate_known_q(const std::string& name, int d, int N,
                              const PolyF2& q, const PolyF3& F) {
    u64 bad = 0;
    bool ok = full_cube_weak_or(q, F, N, bad);
    std::printf("KNOWN %s d=%d N=%d qdeg=%d Fdeg=%d ok=%d bad=%llu\n",
                name.c_str(), d, N, q.degree(), F.degree(), (int)ok,
                (unsigned long long)(ok ? 0 : bad));
    return ok;
}

// ---------------------------------------------------------------------------
// Modes
// ---------------------------------------------------------------------------
static int mode_calibrate(double budget) {
    double deadline = now_sec() + budget;
    std::printf("MODE calibrate budget=%.1f\n", budget);

    // d=2 N=10 matching partner: solver must rediscover a quadratic q.
    {
        PolyF3 F = matching_F(5);
        PolyF2 qk = matching_Q(5);
        if (!calibrate_known_q("matching10", 2, 10, qk, F)) return 2;
        if (!try_poly_N28("cal_matching_F", 2, 10, F, deadline, true, "cal_d2_N10")) {
            std::printf("CALIBRATION_FAIL d=2 N=10 solver did not recover a partner\n");
            return 2;
        }
    }

    // d=3 N=27 symmetric partner F=2 e2 + e3.
    {
        PolyF3 F = symmetric_F(27, 3, {0, 2, 1});
        PolyF2 qk = symmetric_Q(27, 3, {1, 1, 1});
        if (!calibrate_known_q("sym27", 3, 27, qk, F)) return 2;
        {
            vector<uint8_t> tab;
            mobius_q_u32(qk, 27, tab);
            int mism = 0;
            for (u32 x = 0; x < (1u << 16); ++x) if (tab[x] != (uint8_t)qk.eval(x)) ++mism;
            std::printf("MOBIUS_Q_CHECK mism=%d\n", mism);
            if (mism) return 2;
        }
        if (!try_poly_N28("cal_sym_F27", 3, 27, F, deadline, true, "cal_d3_N27")) {
            std::printf("CALIBRATION_FAIL d=3 N=27 solver did not recover a partner\n");
            return 2;
        }
    }

    std::printf("CALIBRATION_OK\n");
    return 0;
}

static void survey_print(const char* tag, int d, int N, u64 zeros) {
    std::printf("ZEROS %s d=%d N=%d zeros=%llu nonzero=%llu\n",
                tag, d, N, (unsigned long long)zeros,
                (unsigned long long)(zeros ? zeros - 1 : 0));
}

static int mode_attack_d3(double budget, bool do_symmetric) {
    double deadline = now_sec() + budget;
    std::printf("MODE attack_d3 budget=%.1f symmetric=%d\n", budget, (int)do_symmetric);
    const int d = 3, N = 28;

    // 1. Symmetric exhaustive: F coefficients of e1,e2,e3.
    if (do_symmetric) {
        int best_unsat = 0;
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                for (int c = 0; c < 3; ++c) {
                    if (now_sec() > deadline) goto done_d3;
                    if (a == 0 && b == 0 && c == 0) continue;
                    PolyF3 F = symmetric_F(N, 3, {a, b, c});
                    char name[64];
                    std::snprintf(name, sizeof(name), "sym_%d%d%d", a, b, c);
                    if (try_poly_N28(name, d, N, F, deadline, false, "")) {
                        return 0;
                    }
                    ++best_unsat;
                }
        std::printf("SYMMETRIC_D3_N28 exhausted %d partners, no capture\n", best_unsat);
    }

    // 2. F3 norm forms: N vectors in F_27. Olson cap forbids a weak-OR pair
    // whose zeros are exactly the zero-sum subsets, but the solver still
    // records the interpolation outcome.
    {
        GF3k Fld; Fld.init(3);
        std::mt19937 rng(20261221);
        u64 bestZ = ~0ULL;
        vector<int> bestCols;
        // structured columns: 1, g, g^2, ... plus repeats / scaled
        for (int seed = 0; seed < 12; ++seed) {
            vector<int> cols(N);
            if (seed == 0) {
                for (int i = 0; i < N; ++i) cols[i] = 1 + (i % (Fld.Q - 1));
            } else if (seed == 1) {
                int g = 2; // try generator search
                for (int cand = 2; cand < Fld.Q; ++cand) {
                    int x = 1, ord = 0;
                    do { x = Fld.mul(x, cand); ++ord; } while (x != 1 && ord < Fld.Q);
                    if (ord == Fld.Q - 1) { g = cand; break; }
                }
                int x = 1;
                for (int i = 0; i < N; ++i) { cols[i] = x; x = Fld.mul(x, g); }
            } else {
                for (int i = 0; i < N; ++i) cols[i] = 1 + (int)(rng() % (Fld.Q - 1));
            }
            u64 z = count_norm_zeros(N, cols, Fld);
            if (z < bestZ) { bestZ = z; bestCols = cols; }
            char tag[64];
            std::snprintf(tag, sizeof(tag), "norm27_seed%d", seed);
            survey_print(tag, d, N, z);
        }
        // Local search to shrink the zero-sum count.
        if (!bestCols.empty()) {
            auto cols = bestCols;
            u64 cur = bestZ;
            for (int it = 0; it < 400 && now_sec() < deadline; ++it) {
                int i = (int)(rng() % N);
                int old = cols[i];
                cols[i] = 1 + (int)(rng() % (Fld.Q - 1));
                u64 z = count_norm_zeros(N, cols, Fld);
                if (z <= cur) cur = z;
                else cols[i] = old;
            }
            survey_print("norm27_local", d, N, cur);
            // Expand is impossible at N=28; evaluate interpolation via Möbius
            // after building the multilinear polynomial from evaluations on
            // small supports. Degree of Norm on F_27 is 3, and the pullback
            // along linear forms has degree <= 3.
            PolyF3 F; F.init(N, 3);
            // Recover ANF by evaluating on every subset of size <=3 and
            // Möbius inversion locally. For degree 3 this is exact iff the
            // true degree is <=3, which we check by sampling a 4-set.
            Monomials M; M.build(N, 3);
            auto evalF = [&](u64 x) { return eval_norm(x, cols, Fld); };
            for (int i = 0; i < M.D(); ++i) {
                u64 S = M.masks[i];
                int k = M.deg[i];
                int c = 0;
                for (u64 T = S;; T = (T - 1) & S) {
                    int sign = ((k - popcnt64(T)) & 1) ? 2 : 1;
                    c = add3(c, mul3(sign, evalF(T)));
                    if (T == 0) break;
                }
                if (c) F.set_monomial(S, c);
            }
            // Degree check on random 4-sets: coeff must vanish.
            bool deg_ok = true;
            for (int t = 0; t < 40 && deg_ok; ++t) {
                int a = rng() % N, b = rng() % N, c = rng() % N, e = rng() % N;
                if (a==b||a==c||a==e||b==c||b==e||c==e) continue;
                u64 S = (1ULL<<a)|(1ULL<<b)|(1ULL<<c)|(1ULL<<e);
                int coeff = 0;
                for (u64 T = S;; T = (T - 1) & S) {
                    int sign = ((4 - popcnt64(T)) & 1) ? 2 : 1;
                    coeff = add3(coeff, mul3(sign, evalF(T)));
                    if (T == 0) break;
                }
                if (coeff) deg_ok = false;
            }
            std::printf("NORM27_DEG_OK %d Fdeg=%d F0=%d\n", (int)deg_ok, F.degree(), F.eval(0));
            if (deg_ok) try_poly_N28("norm27_best", d, N, F, deadline, false, "");
        }
    }

    // 3. Anisotropic quadratic / cubic forms of linear images.
    {
        // F = L1^2 + L2^2 with Li = sum_j A[i][j] x_j over F3.
        std::mt19937 rng(7);
        u64 bestZ = ~0ULL;
        PolyF3 bestF;
        for (int trial = 0; trial < 30 && now_sec() < deadline; ++trial) {
            int A[2][28];
            for (int r = 0; r < 2; ++r)
                for (int j = 0; j < N; ++j)
                    A[r][j] = (trial == 0) ? ((j + r) % 3) : (int)(rng() % 3);
            // Count zeros by DP on (L1,L2)
            u64 dp[3][3] = {};
            dp[0][0] = 1;
            for (int j = 0; j < N; ++j) {
                u64 nd[3][3] = {};
                for (int x = 0; x < 3; ++x)
                    for (int y = 0; y < 3; ++y) {
                        nd[x][y] += dp[x][y];
                        nd[add3(x, A[0][j])][add3(y, A[1][j])] += dp[x][y];
                    }
                std::memcpy(dp, nd, sizeof(dp));
            }
            u64 z = 0;
            for (int x = 0; x < 3; ++x)
                for (int y = 0; y < 3; ++y)
                    if (form_quad_aniso2(x, y) == 0) z += dp[x][y];
            if (z < bestZ) {
                bestZ = z;
                bestF.init(N, 2);
                // F = L1^2 + L2^2 = sum_j (A0j^2+A1j^2) xj + 2 sum_{j<k} (A0j A0k + A1j A1k) xj xk
                for (int j = 0; j < N; ++j) {
                    bestF.c1[j] = add3(mul3(A[0][j], A[0][j]), mul3(A[1][j], A[1][j]));
                    for (int k = j + 1; k < N; ++k) {
                        int c = mul3(2, add3(mul3(A[0][j], A[0][k]), mul3(A[1][j], A[1][k])));
                        bestF.c2[bestF.idx2(j, k)] = c;
                        bestF.c2[bestF.idx2(k, j)] = c;
                    }
                }
            }
        }
        if (bestZ == ~0ULL) std::printf("ZEROS aniso_quad2 skipped\n");
        else survey_print("aniso_quad2", 2, N, bestZ);
        // Degree-2 partners cannot beat the standing N=10 record; skip the
        // expensive interpolation and keep the zero-set count only.
    }

    // 4. Cubic form: F = L1^3 + L2^3 + L3^3 = L1+L2+L3 on F3, too weak.
    // Use F = L1 L2 L3, zeros whenever any Li=0: large zero set, skip full
    // interpolation unless zeros are few.
    {
        std::mt19937 rng(99);
        int A[3][28];
        for (int r = 0; r < 3; ++r)
            for (int j = 0; j < N; ++j) A[r][j] = (int)(rng() % 3);
        PolyF3 F; F.init(N, 3);
        Monomials M; M.build(N, 3);
        auto evalF = [&](u64 x) {
            int L[3] = {0, 0, 0};
            for (int j = 0; j < N; ++j) if (x & (1ULL << j))
                for (int r = 0; r < 3; ++r) L[r] = add3(L[r], A[r][j]);
            return mul3(L[0], mul3(L[1], L[2]));
        };
        for (int i = 0; i < M.D(); ++i) {
            u64 S = M.masks[i];
            int k = M.deg[i];
            int c = 0;
            for (u64 T = S;; T = (T - 1) & S) {
                int sign = ((k - popcnt64(T)) & 1) ? 2 : 1;
                c = add3(c, mul3(sign, evalF(T)));
                if (T == 0) break;
            }
            if (c) F.set_monomial(S, c);
        }
        try_poly_N28("product_L1L2L3", d, N, F, deadline, false, "");
    }

    // 5. Trace forms Tr(z^e) for z = sum x_i v_i in F_27, e chosen so the
    // pullback has degree <= 3. Tr(z) is linear. Tr(z^2) has degree <= 2.
    // Tr(z^4)=Tr(z^{1+3})=Tr(z * z^3) degree <= 2 after Frobenius.
    // Tr(z^5)=Tr(z^{2+3}) similarly low. The first interesting cubic traces
    // come from F_{81}: Tr(z^4) etc. Use F_{81} with N=28 columns.
    {
        GF3k Fld; Fld.init(4);
        std::mt19937 rng(123);
        vector<int> cols(N);
        for (int i = 0; i < N; ++i) cols[i] = 1 + (int)(rng() % (Fld.Q - 1));
        auto make_trace_poly = [&](int expn, PolyF3& F) {
            F.init(N, 3);
            Monomials M; M.build(N, 3);
            auto evalF = [&](u64 x) {
                int s = 0;
                for (int i = 0; i < N; ++i) if (x & (1ULL << i)) s = Fld.add(s, cols[i]);
                return Fld.trace(Fld.pow(s, expn));
            };
            if (evalF(0) != 0) {
                // Trace powers vanish at 0 automatically.
            }
            for (int i = 0; i < M.D(); ++i) {
                u64 S = M.masks[i];
                int k = M.deg[i];
                int c = 0;
                for (u64 T = S;; T = (T - 1) & S) {
                    int sign = ((k - popcnt64(T)) & 1) ? 2 : 1;
                    c = add3(c, mul3(sign, evalF(T)));
                    if (T == 0) break;
                }
                if (c) F.set_monomial(S, c);
            }
            return evalF;
        };
        for (int expn : {2, 4, 5, 7, 8}) {
            if (now_sec() > deadline) goto done_d3;
            PolyF3 F;
            make_trace_poly(expn, F);
            // Count zeros by scanning with the expanded poly via Möbius later.
            char name[64];
            std::snprintf(name, sizeof(name), "trace81_z%d", expn);
            try_poly_N28(name, d, N, F, deadline, false, "");
        }
        // Norm of F_81 has degree 4, skip for d=3.
    }

    // 6. Decoupled blocks with zero-avoiding residues.
    {
        // 7 blocks of size 4. On each block search a cubic whose nonzero
        // assignments avoid residue 0 as much as possible, then combine.
        const int B = 4, NB = 7;
        Monomials Mloc; Mloc.build(B, 3);
        std::mt19937 rng(2026);
        vector<BlockPoly> blocks(NB);
        vector<Monomials> Ms(NB, Mloc);
        // Enumerate a sample of local cubics and keep those with few local zeros
        // and a biased residue.
        struct Cand { vector<int> coeff; int z; int n1, n2; };
        vector<Cand> cands;
        // Deterministic: all linear combinations of e1,e2,e3 on 4 bits: 27
        for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
                for (int c = 0; c < 3; ++c) {
                    Cand C; C.coeff.assign(Mloc.D(), 0);
                    for (int i = 0; i < Mloc.D(); ++i) {
                        int k = Mloc.deg[i];
                        C.coeff[i] = (k==1?a:k==2?b:c);
                    }
                    BlockPoly bp{B, 3, C.coeff};
                    int dist[3]; block_distribution(bp, Mloc, dist);
                    C.z = dist[0]; C.n1 = dist[1]; C.n2 = dist[2];
                    cands.push_back(C);
                }
        // Random cubics
        for (int t = 0; t < 400; ++t) {
            Cand C; C.coeff.assign(Mloc.D(), 0);
            for (int i = 0; i < Mloc.D(); ++i) C.coeff[i] = (int)(rng() % 3);
            BlockPoly bp{B, 3, C.coeff};
            int dist[3]; block_distribution(bp, Mloc, dist);
            C.z = dist[0]; C.n1 = dist[1]; C.n2 = dist[2];
            cands.push_back(C);
        }
        std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y) {
            if (x.z != y.z) return x.z < y.z;
            int bx = std::min(x.n1, x.n2), by = std::min(y.n1, y.n2);
            return bx > by;
        });
        std::printf("BLOCK4 local best zeros %d / 16  n1=%d n2=%d\n",
                    cands[0].z, cands[0].n1, cands[0].n2);

        auto assemble = [&](const vector<BlockPoly>& bl) {
            PolyF3 F; F.init(N, 3);
            for (int t = 0; t < NB; ++t) {
                int base = t * B;
                const auto& bp = bl[t];
                for (int i = 0; i < Mloc.D(); ++i) {
                    if (!bp.coeff[i]) continue;
                    u64 loc = Mloc.masks[i];
                    u64 glob = 0;
                    for (int b = 0; b < B; ++b) if (loc & (1ULL << b)) glob |= 1ULL << (base + b);
                    F.set_monomial(glob, bp.coeff[i]);
                }
            }
            return F;
        };

        // Homogeneous: every block uses the same best few local polynomials.
        u64 bestZ = ~0ULL;
        PolyF3 bestF;
        int limit = std::min(12, (int)cands.size());
        for (int a = 0; a < limit; ++a) {
            for (int t = 0; t < NB; ++t) blocks[t] = BlockPoly{B, 3, cands[a].coeff};
            u64 z = zeros_block_sum(blocks, Ms);
            if (z < bestZ) { bestZ = z; bestF = assemble(blocks); }
        }
        // Mixed: first blocks use the locally zero-avoiding cubic, last blocks
        // rotate through the next candidates.
        for (int rot = 0; rot < limit; ++rot) {
            for (int t = 0; t < NB; ++t)
                blocks[t] = BlockPoly{B, 3, cands[(rot + t) % limit].coeff};
            u64 z = zeros_block_sum(blocks, Ms);
            if (z < bestZ) { bestZ = z; bestF = assemble(blocks); }
        }
        survey_print("block4x7", d, N, bestZ);
        if (bestF.N) try_poly_N28("block4x7", d, N, bestF, deadline, false, "");

        // Also 4 blocks of size 7, random cubics with few zeros, DP count.
        {
            const int B7 = 7, NB7 = 4;
            Monomials M7; M7.build(B7, 3);
            vector<Cand> c7;
            for (int t = 0; t < 250; ++t) {
                Cand C; C.coeff.assign(M7.D(), 0);
                for (int i = 0; i < M7.D(); ++i) C.coeff[i] = (int)(rng() % 3);
                BlockPoly bp{B7, 3, C.coeff};
                int dist[3]; block_distribution(bp, M7, dist);
                C.z = dist[0]; C.n1 = dist[1]; C.n2 = dist[2];
                c7.push_back(C);
            }
            std::sort(c7.begin(), c7.end(), [](const Cand& x, const Cand& y){ return x.z < y.z; });
            std::printf("BLOCK7 local best zeros %d / 128\n", c7[0].z);
            vector<BlockPoly> bl(NB7);
            vector<Monomials> MM(NB7, M7);
            for (int t = 0; t < NB7; ++t) bl[t] = BlockPoly{B7, 3, c7[t].coeff};
            u64 z = zeros_block_sum(bl, MM);
            survey_print("block7x4", d, N, z);
            PolyF3 F; F.init(N, 3);
            for (int t = 0; t < NB7; ++t) {
                int base = t * B7;
                for (int i = 0; i < M7.D(); ++i) {
                    if (!bl[t].coeff[i]) continue;
                    u64 loc = M7.masks[i], glob = 0;
                    for (int b = 0; b < B7; ++b) if (loc & (1ULL << b)) glob |= 1ULL << (base + b);
                    F.set_monomial(glob, bl[t].coeff[i]);
                }
            }
            try_poly_N28("block7x4", d, N, F, deadline, false, "");
        }
    }

    // 7. One-bit extensions of the N=27 symmetric partner.
    {
        PolyF3 F27 = symmetric_F(27, 3, {0, 2, 1});
        std::mt19937 rng(28);
        // F = F27 + x_27 * G, G degree <= 2 on the first 27 bits, plus optional
        // linear/quadratic terms already included in G (G(0) may be nonzero).
        auto try_ext = [&](const PolyF3& G, int extra_lin, const char* tag) {
            if (now_sec() > deadline) return false;
            PolyF3 F; F.init(28, 3);
            // copy F27
            for (int i = 0; i < 27; ++i) {
                F.c1[i] = F27.c1[i];
                for (int j = i + 1; j < 27; ++j) {
                    int c = F27.c2[F27.idx2(i, j)];
                    F.c2[F.idx2(i, j)] = c;
                    F.c2[F.idx2(j, i)] = c;
                }
            }
            for (int i = 0; i < 27; ++i)
                for (int j = i + 1; j < 27; ++j)
                    for (int k = j + 1; k < 27; ++k)
                        F.c3[F.idx3(i, j, k)] = F27.c3[F27.idx3(i, j, k)];
            F.c1[27] = extra_lin % 3;
            // x_27 * G: G constant term contributes extra_lin already handled;
            // G linear -> quadratic; G quadratic -> cubic.
            for (int i = 0; i < 27; ++i) {
                if (G.c1[i]) {
                    int c = add3(F.c2[F.idx2(i, 27)], G.c1[i]);
                    F.c2[F.idx2(i, 27)] = c;
                    F.c2[F.idx2(27, i)] = c;
                }
                for (int j = i + 1; j < 27; ++j) {
                    int g = G.c2[G.idx2(i, j)];
                    if (g) F.c3[F.idx3(i, j, 27)] = add3(F.c3[F.idx3(i, j, 27)], g);
                }
            }
            return try_poly_N28(tag, 3, 28, F, deadline, false, "");
        };
        PolyF3 G0; G0.init(27, 2);
        if (try_ext(G0, 1, "ext27_x27")) return 0;
        if (try_ext(G0, 2, "ext27_2x27")) return 0;
        // G = e1, 2 e1, e2, 2e2
        for (int which = 1; which <= 2; ++which) {
            for (int c = 1; c <= 2; ++c) {
                PolyF3 G; G.init(27, 2);
                Monomials M; M.build(27, 2);
                for (int i = 0; i < M.D(); ++i)
                    if (M.deg[i] == which) G.set_monomial(M.masks[i], c);
                char tag[64];
                std::snprintf(tag, sizeof(tag), "ext27_e%d_c%d", which, c);
                if (try_ext(G, 0, tag)) return 0;
                if (try_ext(G, 1, tag)) return 0;
            }
        }
        // Random sparse quadratic G
        for (int t = 0; t < 8 && now_sec() < deadline; ++t) {
            PolyF3 G; G.init(27, 2);
            for (int i = 0; i < 27; ++i) G.c1[i] = (int)(rng() % 3);
            for (int i = 0; i < 27; ++i)
                for (int j = i + 1; j < 27; ++j)
                    if ((rng() % 5) == 0) {
                        int c = 1 + (int)(rng() % 2);
                        G.c2[G.idx2(i, j)] = c;
                        G.c2[G.idx2(j, i)] = c;
                    }
            char tag[64];
            std::snprintf(tag, sizeof(tag), "ext27_rand%d", t);
            if (try_ext(G, (int)(rng() % 3), tag)) return 0;
        }
    }

    // 8. Two-block F at splits near 14+14, sample coefficient patterns.
    {
        std::mt19937 rng(1414);
        int splits[][2] = {{1,27},{4,24},{7,21},{9,19},{13,15},{14,14}};
        for (auto& sp : splits) {
            if (now_sec() > deadline) goto done_d3;
            int A = sp[0], B = sp[1];
            // Types of cubic monomials: (kA,kB) with kA+kB<=3.
            // Sample random type-coefficients.
            for (int trial = 0; trial < 4 && now_sec() < deadline; ++trial) {
                int tc[4][4] = {};
                for (int ka = 0; ka <= 3; ++ka)
                    for (int kb = 0; kb <= 3 - ka; ++kb)
                        if (ka + kb >= 1) tc[ka][kb] = (int)(rng() % 3);
                if (trial == 0) {
                    // symmetric seed lifted: ignore split and use global 2e2+e3
                    continue;
                }
                PolyF3 F; F.init(N, 3);
                Monomials M; M.build(N, 3);
                for (int i = 0; i < M.D(); ++i) {
                    u64 m = M.masks[i];
                    int ka = 0, kb = 0;
                    for (int b = 0; b < N; ++b) if (m & (1ULL << b)) {
                        if (b < A) ++ka; else ++kb;
                    }
                    int c = tc[ka][kb];
                    if (c) F.set_monomial(m, c);
                }
                char tag[64];
                std::snprintf(tag, sizeof(tag), "twoblock_%d_%d_t%d", A, B, trial);
                if (try_poly_N28(tag, 3, 28, F, deadline, false, "")) return 0;
            }
        }
    }

done_d3:
    std::printf("ATTACK_D3_DONE captures=%d t=%.2f\n", CAPTURES, now_sec());
    return 0;
}

static int eval_q_masks(u64 x, const Monomials& M, const vector<uint8_t>& sol) {
    int s = 0;
    for (int i = 0; i < M.D(); ++i) {
        if (sol[i] && (x & M.masks[i]) == M.masks[i]) s ^= 1;
    }
    return s;
}

static PolyF3 expand_norm_N(int N, int d, const vector<int>& cols, const GF3k& Fld) {
    PolyF3 F;
    F.init(N, d);
    Monomials M;
    M.build(N, d);
    auto evalF = [&](u64 x) {
        int s = 0;
        for (int i = 0; i < N; ++i) if (x & (1ULL << i)) s = Fld.add(s, cols[i]);
        return Fld.norm(s);
    };
    for (int i = 0; i < M.D(); ++i) {
        u64 S = M.masks[i];
        int k = M.deg[i];
        int c = 0;
        for (u64 T = S;; T = (T - 1) & S) {
            int sign = ((k - popcnt64(T)) & 1) ? 2 : 1;
            c = add3(c, mul3(sign, evalF(T)));
            if (T == 0) break;
        }
        if (c) F.set_monomial(S, c);
    }
    return F;
}

// Exhaustive / batched scan of zero-sum points of a F_81 column map.
static int field_neg(const GF3k& Fld, int a) {
    if (a == 0) return 0;
    for (int b = 1; b < Fld.Q; ++b) if (Fld.add(a, b) == 0) return b;
    return 0;
}

static void collect_norm_violators(int N, const vector<int>& cols, const GF3k& Fld,
                                   const PolyF2& q, int batch, vector<u64>& viol,
                                   bool only_sample, std::mt19937& rng, int sample_trials) {
    viol.clear();
    if (only_sample) {
        for (int t = 0; t < sample_trials && (int)viol.size() < batch; ++t) {
            u64 x = 0;
            for (int i = 0; i < N; ++i) if (rng() & 1) x |= 1ULL << i;
            if (x == 0) continue;
            if (eval_norm(x, cols, Fld) != 0) continue;
            if (q.eval(x) == 0) viol.push_back(x);
        }
        return;
    }
    int R = N / 2;
    int L = N - R;
    u32 UR = 1u << R;
    u32 UL = 1u << L;
    vector<vector<u32>> bucket(Fld.Q);
    for (u32 r = 0; r < UR; ++r) {
        int s = 0;
        for (int i = 0; i < R; ++i) if (r & (1u << i)) s = Fld.add(s, cols[L + i]);
        bucket[s].push_back(r);
    }
    int T = 1;
#ifdef _OPENMP
    T = omp_get_max_threads();
#endif
    vector<vector<u64>> parts(T);
#pragma omp parallel
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        auto& out = parts[tid];
#pragma omp for schedule(dynamic, 64)
        for (u32 left = 0; left < UL; ++left) {
            if ((int)out.size() >= batch) continue;
            int sl = 0;
            for (int i = 0; i < L; ++i) if (left & (1u << i)) sl = Fld.add(sl, cols[i]);
            int inv = field_neg(Fld, sl);
            for (u32 right : bucket[inv]) {
                if ((int)out.size() >= batch) break;
                u64 x = (u64)left | ((u64)right << L);
                if (x == 0) continue;
                if (q.eval(x) == 0) out.push_back(x);
            }
        }
    }
    for (auto& p : parts) {
        for (u64 x : p) {
            viol.push_back(x);
            if ((int)viol.size() >= batch) return;
        }
    }
}

static int mode_attack_d4(double budget) {
    double deadline = now_sec() + budget;
    std::printf("MODE attack_d4 budget=%.1f\n", budget);

    // Recover a partner for the known N=36 symmetric F, as an extra check.
    {
        PolyF3 F = symmetric_F(36, 4, {0, 2, 2, 2});
        // N=36 > 28, so the u32 Möbius path is unavailable. Use a 64-bit scan
        // only for |Z|, and skip full interpolation if it would exceed budget.
        u64 z = 0;
        // Weight-only: F depends on weight.
        auto fe = [&](int w) {
            int s = 0;
            auto C = [](int n, int k) -> int {
                if (k < 0 || k > n) return 0;
                long long r = 1;
                for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
                return (int)r;
            };
            s = add3(s, mul3(2, C(w, 2) % 3));
            s = add3(s, mul3(2, C(w, 3) % 3));
            s = add3(s, mul3(2, C(w, 4) % 3));
            return s;
        };
        auto binom = [](int n, int k) -> u64 {
            if (k < 0 || k > n) return 0;
            if (k > n - k) k = n - k;
            u64 r = 1;
            for (int i = 1; i <= k; ++i) r = r * (u64)(n - k + i) / (u64)i;
            return r;
        };
        for (int w = 0; w <= 36; ++w) if (fe(w) == 0) z += binom(36, w);
        survey_print("sym_d4_N36_F", 4, 36, z);
        std::printf("NOTE d=4 N=36 interpolation skipped in this timed mode; "
                    "known witness remains the standing record.\n");
    }

    // Symmetric exhaustive at N=37: 3^4 = 81 partners, weight scan only.
    {
        auto Cmod3 = [](int n, int k) {
            int r = 1;
            // Lucas
            int nn = n, kk = k, acc = 1;
            while (nn || kk) {
                int ni = nn % 3, ki = kk % 3;
                int c = 0;
                if (ki <= ni) {
                    c = 1;
                    for (int i = 0; i < ki; ++i) c = c * (ni - i) / (i + 1);
                }
                acc = (acc * c) % 3;
                nn /= 3; kk /= 3;
            }
            (void)r;
            return acc;
        };
        auto qmod2 = [](int n, int k) {
            // Lucas mod 2: k subset n in binary
            return ((k & ~n) == 0) ? 1 : 0;
        };
        int sat_sym = 0;
        for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
        for (int c = 0; c < 3; ++c)
        for (int e = 0; e < 3; ++e) {
            if (a==0 && b==0 && c==0 && e==0) continue;
            for (int qa = 0; qa < 2; ++qa)
            for (int qb = 0; qb < 2; ++qb)
            for (int qc = 0; qc < 2; ++qc)
            for (int qd = 0; qd < 2; ++qd) {
                if (qa==0 && qb==0 && qc==0 && qd==0) continue;
                bool ok = true;
                for (int w = 1; w <= 37 && ok; ++w) {
                    int qv = (qa * qmod2(w,1) + qb * qmod2(w,2) + qc * qmod2(w,3) + qd * qmod2(w,4)) & 1;
                    int fv = (a * Cmod3(w,1) + b * Cmod3(w,2) + c * Cmod3(w,3) + e * Cmod3(w,4)) % 3;
                    if (qv == 0 && fv == 0) ok = false;
                }
                if (ok) {
                    ++sat_sym;
                    std::printf("SYM_D4_N37_PAIR q=%d%d%d%d F=%d%d%d%d\n",
                                qa,qb,qc,qd,a,b,c,e);
                }
            }
        }
        std::printf("SYMMETRIC_D4_N37 pairs=%d\n", sat_sym);
        if (sat_sym) {
            std::printf("NOTE symmetric pair reported; full coefficient witness still required\n");
        }
    }

    // Norm forms in F_81: zeros = zero-sum subsets. Olson cap is N<=44, so
    // N=37 is not excluded. Count zeros by DP; interpolation on ~1e9 zeros is
    // not feasible inside the per-script cap, so record the counts and try
    // CEGAR only if a bias search finds a dramatically smaller zero set.
    {
        GF3k Fld; Fld.init(4);
        std::mt19937 rng(37);
        u64 bestZ = ~0ULL;
        vector<int> best(37);
        for (int seed = 0; seed < 20; ++seed) {
            vector<int> cols(37);
            if (seed == 0) {
                for (int i = 0; i < 37; ++i) cols[i] = 1 + (i % (Fld.Q - 1));
            } else {
                for (int i = 0; i < 37; ++i) cols[i] = 1 + (int)(rng() % (Fld.Q - 1));
            }
            u64 z = count_norm_zeros(37, cols, Fld);
            if (z < bestZ) { bestZ = z; best = cols; }
        }
        u64 cur = bestZ;
        auto cols = best;
        for (int it = 0; it < 800; ++it) {
            int i = (int)(rng() % 37);
            int old = cols[i];
            cols[i] = 1 + (int)(rng() % (Fld.Q - 1));
            u64 z = count_norm_zeros(37, cols, Fld);
            if (z <= cur) cur = z;
            else cols[i] = old;
        }
        survey_print("norm81_N37_best", 4, 37, cur);

        // Exact F2 interpolation on the zero-sum set. Sampled CEGAR first;
        // an exhaustive zero scan is required before any SAT claim.
        {
            const int N = 37, d = 4;
            Monomials M; M.build(N, d);
            PolyF3 F = expand_norm_N(N, d, cols, Fld);
            std::printf("NORM81_EXPAND Fdeg=%d F0=%d D=%d\n", F.degree(), F.eval(0), M.D());
            F2Solver S; S.init(M.D());
            PolyF2 q; q.init(N, d);
            q.load_solution(M, S.solution());
            vector<u64> viol;
            std::mt19937 rng2(91);
            bool unsat = false, sat = false, timed = false;
            int scans = 0;
            // Phase 1: sampled violators.
            while (now_sec() < deadline && scans < 8) {
                ++scans;
                collect_norm_violators(N, cols, Fld, q, 1024, viol, true, rng2, 200000);
                if (viol.empty()) break;
                for (u64 x : viol) {
                    if (!S.add_constraint(M, x, 1)) { unsat = true; break; }
                }
                if (unsat) break;
                q.load_solution(M, S.solution());
                std::printf("  N37 sample scan=%d viol=%d rank=%d/%d t=%.2f\n",
                            scans, (int)viol.size(), S.rank, M.D(), now_sec());
                std::fflush(stdout);
            }
            if (!unsat && now_sec() < deadline) {
                // Phase 2: exhaustive MITM scan of every zero-sum point.
                collect_norm_violators(N, cols, Fld, q, 2048, viol, false, rng2, 0);
                std::printf("  N37 exhaustive viol_batch=%d t=%.2f\n", (int)viol.size(), now_sec());
                if (viol.empty()) sat = true;
                else {
                    for (u64 x : viol) {
                        if (!S.add_constraint(M, x, 1)) { unsat = true; break; }
                    }
                    if (!unsat) {
                        q.load_solution(M, S.solution());
                        collect_norm_violators(N, cols, Fld, q, 1, viol, false, rng2, 0);
                        sat = viol.empty();
                    }
                }
            } else if (!unsat) timed = true;
            if (unsat) std::printf("NORM81_N37 UNSAT rank=%d\n", S.rank);
            else if (sat) {
                std::printf("NORM81_N37 SAT rank=%d\n", S.rank);
                write_witness("results/CAPTURE_d4_N37.txt", "norm81_N37", N, d, q, F);
                ++CAPTURES;
                CAPTURE_PATH = "results/CAPTURE_d4_N37.txt";
            } else if (timed) std::printf("NORM81_N37 TIMEOUT rank=%d\n", S.rank);
            else std::printf("NORM81_N37 INCONCLUSIVE rank=%d\n", S.rank);
        }

        // Restriction test: if a 28-coordinate face already admits no degree-4
        // binary partner, the 37-bit norm form is impossible.
        {
            std::mt19937 rng3(5);
            for (int trial = 0; trial < 6 && now_sec() < deadline; ++trial) {
                vector<int> idx(37);
                std::iota(idx.begin(), idx.end(), 0);
                for (int i = 36; i > 0; --i) std::swap(idx[i], idx[rng3() % (i + 1)]);
                vector<int> sub(28);
                for (int i = 0; i < 28; ++i) sub[i] = cols[idx[i]];
                PolyF3 Fr = expand_norm_N(28, 4, sub, Fld);
                char tag[64];
                std::snprintf(tag, sizeof(tag), "norm81_restrict28_t%d", trial);
                if (try_poly_N28(tag, 4, 28, Fr, deadline, false, "")) {
                    std::printf("NOTE restricted SAT does not lift automatically\n");
                }
            }
        }
    }

    // Block sums at N=36 = 9*4 and N=37 = 9*4 + 1, minimize zeros by DP.
    {
        const int B = 4;
        Monomials Mloc; Mloc.build(B, 4);
        std::mt19937 rng(404);
        struct Cand { vector<int> coeff; int z; };
        vector<Cand> cands;
        for (int t = 0; t < 300; ++t) {
            Cand C; C.coeff.assign(Mloc.D(), 0);
            for (int i = 0; i < Mloc.D(); ++i) C.coeff[i] = rng() % 3;
            BlockPoly bp{B, 4, C.coeff};
            int dist[3]; block_distribution(bp, Mloc, dist);
            C.z = dist[0];
            cands.push_back(C);
        }
        std::sort(cands.begin(), cands.end(), [](const Cand& x, const Cand& y){ return x.z < y.z; });
        std::printf("BLOCK4_D4 local best zeros %d / 16\n", cands[0].z);
        for (int N : {36, 37}) {
            int NB = N / B;
            int rem = N % B;
            vector<BlockPoly> bl;
            vector<Monomials> MM;
            for (int t = 0; t < NB; ++t) {
                bl.push_back(BlockPoly{B, 4, cands[t % 8].coeff});
                MM.push_back(Mloc);
            }
            if (rem) {
                Monomials Mr; Mr.build(rem, std::min(4, rem));
                BlockPoly bp; bp.b = rem; bp.d = 4; bp.coeff.assign(Mr.D(), 0);
                if (Mr.D()) bp.coeff[0] = 1;
                bl.push_back(bp);
                MM.push_back(Mr);
            }
            u64 z = zeros_block_sum(bl, MM);
            survey_print(N==36 ? "block4_d4_N36" : "block4_d4_N37", 4, N, z);
        }
    }

    // Trace / norm on F_{81} restricted through 37 columns, degree of Norm is 4.
    {
        GF3k Fld; Fld.init(4);
        vector<int> cols(37);
        for (int i = 0; i < 37; ++i) cols[i] = 1 + (i % 80);
        u64 z = count_norm_zeros(37, cols, Fld);
        survey_print("norm81_cyclic_cols", 4, 37, z);
        // Trace(z^5) etc. Zero counts by DP on field elements.
        for (int expn : {4, 5, 7, 8, 10}) {
            vector<u64> dp(Fld.Q, 0), ndp(Fld.Q, 0);
            dp[0] = 1;
            for (int i = 0; i < 37; ++i) {
                std::fill(ndp.begin(), ndp.end(), 0);
                for (int s = 0; s < Fld.Q; ++s) if (dp[s]) {
                    ndp[s] += dp[s];
                    ndp[Fld.add(s, cols[i])] += dp[s];
                }
                dp.swap(ndp);
            }
            u64 zz = 0;
            for (int s = 0; s < Fld.Q; ++s)
                if (Fld.trace(Fld.pow(s, expn)) == 0) zz += dp[s];
            char tag[64];
            std::snprintf(tag, sizeof(tag), "trace81_N37_z%d", expn);
            survey_print(tag, 4, 37, zz);
        }
    }

    std::printf("ATTACK_D4_DONE captures=%d t=%.2f\n", CAPTURES, now_sec());
    (void)deadline;
    return 0;
}

static void dump_log(const std::string& mode) {
    std::ofstream out("results/search_log_" + mode + ".tsv");
    out << "family\td\tN\tzeros\tstatus\n";
    for (auto& L : LOG) {
        out << L.family << '\t' << L.d << '\t' << L.N << '\t' << L.zeros << '\t' << L.status << '\n';
    }
}

int main(int argc, char** argv) {
    std::string mode = argc > 1 ? argv[1] : "calibrate";
    double budget = 170.0;
    if (argc > 2) budget = std::atof(argv[2]);
#ifdef _OPENMP
    std::printf("OpenMP threads=%d\n", omp_get_max_threads());
#endif
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    int rc = 0;
    if (mode == "calibrate") rc = mode_calibrate(budget);
    else if (mode == "attack_d3") rc = mode_attack_d3(budget, true);
    else if (mode == "attack_d3b") rc = mode_attack_d3(budget, false);
    else if (mode == "attack_d4") rc = mode_attack_d4(budget);
    else {
        std::fprintf(stderr, "usage: %s calibrate|attack_d3|attack_d3b|attack_d4 [seconds]\n", argv[0]);
        return 1;
    }
    dump_log(mode);
    if (CAPTURES) std::printf("CAPTURES %d path=%s\n", CAPTURES, CAPTURE_PATH.c_str());
    else std::printf("CAPTURES 0\n");
    return rc;
}
