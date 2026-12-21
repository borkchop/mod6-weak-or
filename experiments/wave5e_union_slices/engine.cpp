// Wave 5E: union-of-1-step-slices origin-degree engine.
// Exact F3 separators, sparse duals, slice unions, zero-flat dimension.
// Build: g++ -O3 -std=c++17 -fopenmp -o /tmp/wave5e_engine engine.cpp
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using Word = uint64_t;
using Vec = vector<int>;

static int wt(int x) { return __builtin_popcount((unsigned)x); }
static int wt64(uint64_t x) { return __builtin_popcountll(x); }

static int choose3[33][33];
static void init_choose3() {
    for (int n = 0; n <= 32; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

struct Block { Word one, two; };
using Row = vector<Block>;

static int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static int read_cell_b(const Block *a, int i) {
    Block b = a[i >> 6];
    return (int)((b.one >> (i & 63)) & 1) + 2 * (int)((b.two >> (i & 63)) & 1);
}
static void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}
static void write_cell_b(Block *a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    a[i >> 6].one &= ~bit;
    a[i >> 6].two &= ~bit;
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

template <bool flip>
static void eliminate(Block *__restrict a, const Block *__restrict b, int len) {
    for (int j = 0; j < len; ++j) {
        Word p = a[j].one, m = a[j].two;
        Word s = flip ? b[j].one : b[j].two;
        Word t = flip ? b[j].two : b[j].one;
        Word z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}
static void eliminate_row(Block *a, const Block *b, int len, int f) {
    if (f == 1) eliminate<false>(a, b, len);
    else if (f == 2) eliminate<true>(a, b, len);
}
static void scale2(Block *a, int len) {
    for (int j = 0; j < len; j++) {
        Word t = a[j].one;
        a[j].one = a[j].two;
        a[j].two = t;
    }
}

static void transform(Vec &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) v[x] = (v[x] + sign * v[x ^ b]) % 3;
}

static Vec solve_sep_allowed(int n, const vector<char> &zero, int k) {
    // Origin separator of the zero set: F may be nonzero only at 0 and at q=1 points.
    // Columns are the q=1 positions, matching the Wave 5B engine.
    const int M = 1 << n;
    Vec index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && !zero[u]) {
                index[u] = (int)col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    Vec leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[33] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt(x) != w || !zero[x]) continue;
            Row row(len);
            for (int u = x; u; u = (u - 1) & x)
                if (index[u] >= 0) write_cell(row, index[u], coeff[wt(u)]);
            write_cell(row, last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == last) return {};
                int v = read_cell(row, i);
                if (!leading[i]) {
                    leading[i] = v;
                    pivot[i] = std::move(row);
                    break;
                }
                if (leading[i] == v)
                    eliminate<false>(row.data() + b, pivot[i].data() + b, len - b);
                else
                    eliminate<true>(row.data() + b, pivot[i].data() + b, len - b);
            }
        }
    }
    Vec values(M);
    values[0] = 1;
    for (int i = last - 1; i >= 0 && wt(col[i]) == 1; --i) {
        if (!leading[i]) {
            values[col[i]] = 1;
            break;
        }
    }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j)
            s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt(x) > k) values[x] = 0;
    transform(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (zero[x] && values[x]) return {};
    // values[x] may be nonzero on q=1; zeros other than origin must stay 0. Already checked.
    return values;
}

static int exact_origin_zero(int n, const vector<char> &zero, Vec *sep_out) {
    int lo = 0, hi = n, best = n;
    Vec best_sep;
    while (lo <= hi) {
        int mid = (lo + hi) / 2;
        Vec p = solve_sep_allowed(n, zero, mid);
        if (!p.empty()) {
            best = mid;
            best_sep = std::move(p);
            hi = mid - 1;
        } else lo = mid + 1;
    }
    if (best_sep.empty()) {
        best_sep.assign(1 << n, 0);
        best_sep[0] = 1;
        best = n;
    }
    if (sep_out) *sep_out = best_sep;
    return best;
}

static vector<char> zeros_from_qbits(const string &q) {
    vector<char> z(q.size());
    for (size_t i = 0; i < q.size(); ++i) z[i] = (q[i] == '0');
    return z;
}

static string read_q(int n) {
    string q;
    if (!(cin >> q)) {
        fprintf(stderr, "missing q\n");
        exit(1);
    }
    if ((int)q.size() != (1 << n) || q[0] != '0') {
        fprintf(stderr, "bad q n=%d size=%zu\n", n, q.size());
        exit(1);
    }
    return q;
}

static uint32_t *monomials(int N, int K, int *outM) {
    int cap = 1;
    for (int d = 1; d <= K; d++) {
        long long c = 1;
        for (int i = 1; i <= d; i++) c = c * (N - d + i) / i;
        cap += (int)c;
    }
    uint32_t *mons = (uint32_t *)malloc((size_t)cap * sizeof(uint32_t));
    int M = 0;
    mons[M++] = 0;
    int idx[32];
    for (int d = 1; d <= K; d++) {
        for (int i = 0; i < d; i++) idx[i] = i;
        for (;;) {
            uint32_t m = 0;
            for (int i = 0; i < d; i++) m |= 1u << idx[i];
            mons[M++] = m;
            int t = d - 1;
            while (t >= 0 && idx[t] == N - d + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < d; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    *outM = M;
    return mons;
}

// Dual on an explicit point list. Points must include 0.
static int extract_dual_points(int N, int K, const vector<uint32_t> &pts, int verbose) {
    if (pts.empty() || pts[0] != 0) {
        fprintf(stderr, "origin missing\n");
        return 1;
    }
    int nZ = (int)pts.size();
    int M = 0;
    uint32_t *mons = monomials(N, K, &M);
    int vars = nZ;
    int width = vars + 1;
    int len = (width + 63) >> 6;
    Block *A = (Block *)calloc((size_t)M * (size_t)len, sizeof(Block));
    if (!A) {
        fprintf(stderr, "oom\n");
        free(mons);
        return 1;
    }
    for (int e = 0; e < M; e++) {
        Block *row = A + (size_t)e * len;
        uint32_t m = mons[e];
        for (int v = 1; v < nZ; v++)
            if ((pts[v] & m) == m) write_cell_b(row, v, 1);
        if (m == 0) write_cell_b(row, vars, 2);  // mu(0)=1 => constant moment 1, move to rhs as 2? 
        // Wait: we want sum mu(x) m(x) = 0 for ALL monomials including constant?
        // Origin-degree dual: orthogonal to monomials of degree <= K, INCLUDING the constant.
        // And mu(0) != 0. Wave 5B set the constant equation as sum mu = 0, with rhs encoded
        // by writing 2 in the rhs column because they fix mu(0)=1 and move it: sum_{x!=0} mu(x) m(x) = -m(0).
        // For m=0, m(0)=1, so sum_{x!=0} mu = -1 = 2 mod 3. They wrote 2. Good.
        // For m!=0, m(0)=0, so they wrote nothing (0). I only wrote 2 when m==0. Good.
    }
    // The loop above writes 2 for every row with m==0, but I placed it inside the e-loop after
    // filling columns. For m!=0 I must not write rhs. Correct as written.

    int rank = 0;
    int *where = (int *)malloc((size_t)vars * sizeof(int));
    for (int c = 0; c < vars; c++) where[c] = -1;

    for (int col = 1; col < vars && rank < M; col++) {
        int piv = -1;
        for (int r = rank; r < M; r++)
            if (read_cell_b(A + (size_t)r * len, col)) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        if (piv != rank) {
            Block *rp = A + (size_t)piv * len;
            Block *rr = A + (size_t)rank * len;
            for (int j = 0; j < len; j++) {
                Block tmp = rp[j];
                rp[j] = rr[j];
                rr[j] = tmp;
            }
        }
        Block *prow = A + (size_t)rank * len;
        if (read_cell_b(prow, col) == 2) scale2(prow, len);
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int r = 0; r < M; r++) {
            if (r == rank) continue;
            Block *row = A + (size_t)r * len;
            int f = read_cell_b(row, col);
            if (f) eliminate_row(row, prow, len, f);
        }
        where[col] = rank++;
    }

    for (int r = 0; r < M; r++) {
        Block *row = A + (size_t)r * len;
        int nz = 0;
        for (int c = 1; c < vars; c++)
            if (read_cell_b(row, c)) {
                nz = 1;
                break;
            }
        if (!nz && read_cell_b(row, vars)) {
            if (verbose) fprintf(stderr, "NO_DUAL N=%d K=%d zeros=%d mons=%d\n", N, K, nZ, M);
            free(A); free(where); free(mons);
            return 2;
        }
    }

    vector<uint8_t> mu(nZ, 0);
    mu[0] = 1;
    for (int c = 1; c < vars; c++)
        if (where[c] >= 0) mu[c] = (uint8_t)read_cell_b(A + (size_t)where[c] * len, vars);

    for (int e = 0; e < M; e++) {
        int s = 0;
        for (int v = 0; v < nZ; v++)
            if ((pts[v] & mons[e]) == mons[e]) s += mu[v];
        if (s % 3 != 0) {
            fprintf(stderr, "SELF_CHECK_FAIL mon=%u\n", mons[e]);
            free(A); free(where); free(mons);
            return 3;
        }
    }

    int supp = 0;
    for (int v = 0; v < nZ; v++) if (mu[v]) supp++;
    printf("DUAL %d\n", supp);
    for (int v = 0; v < nZ; v++)
        if (mu[v]) printf("%u %u\n", pts[v], mu[v]);

    free(A); free(where); free(mons);
    return 0;
}

static int cube_dim_zero(int n, const vector<char> &zero) {
    int L = 1 << n;
    vector<char> full(L, 0);
    full[0] = 1;
    int best = 0;
    for (int m = 1; m < L; m++) {
        int ok = zero[m];
        if (ok) {
            int mm = m;
            while (mm && ok) {
                int b = mm & -mm;
                if (!full[m ^ b]) ok = 0;
                mm ^= b;
            }
        }
        full[m] = (char)ok;
        if (ok) best = max(best, wt(m));
    }
    return best;
}

// Maximum dimension of a linear zero flat through the origin.
static int flat_dim_zero(int n, const vector<char> &zero) {
    int best = cube_dim_zero(n, zero);
    // Greedy randomized search for larger independent zero directions.
    mt19937 rng(1234567);
    vector<int> zeros;
    int L = 1 << n;
    zeros.reserve(L);
    for (int x = 1; x < L; x++) if (zero[x]) zeros.push_back(x);
    int trials = (n <= 16) ? 80 : 24;
    for (int t = 0; t < trials; t++) {
        vector<int> basis;
        vector<int> span = {0};
        // shuffle a sample of zeros
        for (int s = 0; s < 400 && (int)basis.size() < n; s++) {
            int x = zeros[rng() % zeros.size()];
            int y = x;
            for (int b : basis) y = min(y, y ^ b);
            if (y == 0) continue;
            // check span{basis, x} subset zeros
            int ok = 1;
            int sz = (int)span.size();
            for (int i = 0; i < sz; i++) {
                int z = span[i] ^ x;
                if (!zero[z]) { ok = 0; break; }
            }
            if (!ok) continue;
            for (int i = 0; i < sz; i++) span.push_back(span[i] ^ x);
            // keep basis reduced
            for (int &b : basis) x = min(x, x ^ b);
            basis.push_back(x);
            sort(basis.begin(), basis.end(), greater<int>());
            best = max(best, (int)basis.size());
        }
    }
    return best;
}

static vector<char> affine_slice_mask(int n, const string &q, uint32_t a) {
    int L = 1 << n;
    vector<char> S(L, 0);
    int qa = q[a] - '0';
    for (int x = 0; x < L; x++) {
        if (q[x] != '0') continue;
        int d = (q[x ^ a] - '0') ^ (q[x] - '0') ^ qa;
        if (d == 0) S[x] = 1;
    }
    return S;
}

static vector<uint32_t> mask_points(const vector<char> &S) {
    vector<uint32_t> pts;
    for (int x = 0; x < (int)S.size(); x++) if (S[x]) pts.push_back((uint32_t)x);
    return pts;
}

static vector<char> union_slices(int n, const string &q, const vector<uint32_t> &dirs) {
    int L = 1 << n;
    vector<char> U(L, 0);
    U[0] = 1;
    for (uint32_t a : dirs) {
        auto S = affine_slice_mask(n, q, a);
        for (int x = 0; x < L; x++) if (S[x]) U[x] = 1;
    }
    return U;
}

static int popcnt_mask(const vector<char> &S) {
    int c = 0;
    for (char v : S) c += v;
    return c;
}

static void cmd_slicesearch(int n, int target, int maxm, int include_ones) {
    string q = read_q(n);
    int L = 1 << n;
    vector<uint32_t> dirs;
    for (int i = 0; i < n; i++) dirs.push_back(1u << i);
    if (include_ones) dirs.push_back((1u << n) - 1);

    vector<vector<char>> slices(dirs.size());
    vector<int> sizes(dirs.size()), qa(dirs.size()), o1(dirs.size());
    int best_single = 0;
    for (int i = 0; i < (int)dirs.size(); i++) {
        slices[i] = affine_slice_mask(n, q, dirs[i]);
        sizes[i] = popcnt_mask(slices[i]);
        qa[i] = q[dirs[i]] - '0';
        o1[i] = exact_origin_zero(n, slices[i], nullptr);
        best_single = max(best_single, o1[i]);
        printf("SLICE a=%u wt=%d qa=%d size=%d o=%d paired=%d\n",
               dirs[i], wt(dirs[i]), qa[i], sizes[i], o1[i], qa[i] == 0);
    }
    printf("BEST_SINGLE %d\n", best_single);

    auto eval_union = [&](const vector<int> &idx, int *osz, int *oo) {
        vector<char> U(L, 0);
        for (int i : idx)
            for (int x = 0; x < L; x++) if (slices[i][x]) U[x] = 1;
        *osz = popcnt_mask(U);
        // Fast reject / accept via separator of degree target-1
        Vec sep = solve_sep_allowed(n, U, target - 1);
        if (sep.empty()) *oo = target;  // certified o >= target; exact may be higher
        else *oo = target - 1;
    };

    int found_m = -1;
    int best_o_m = best_single;
    int min_U = 0;
    vector<int> best_idx;
    int hits = 0;

    if (best_single >= target) {
        found_m = 1;
        min_U = 1 << 30;
        for (int i = 0; i < (int)dirs.size(); i++) if (o1[i] >= target && sizes[i] < min_U) {
            min_U = sizes[i];
            best_idx = {i};
        }
    }

    for (int m = 2; found_m < 0 && m <= maxm; m++) {
        vector<int> idx(m);
        iota(idx.begin(), idx.end(), 0);
        int local_best_o = 0, local_min_U = 1 << 30;
        vector<int> local_best;
        int local_hits = 0;
        // Enumerate combinations
        while (true) {
            int osz, oo;
            eval_union(idx, &osz, &oo);
            local_best_o = max(local_best_o, oo);
            if (oo >= target) {
                local_hits++;
                if (osz < local_min_U) {
                    local_min_U = osz;
                    local_best = idx;
                }
            }
            // next combination
            int t = m - 1;
            while (t >= 0 && idx[t] == (int)dirs.size() - m + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < m; i++) idx[i] = idx[i - 1] + 1;
        }
        printf("M %d best_o=%d hits=%d minU=%d\n", m, local_best_o, local_hits,
               local_hits ? local_min_U : -1);
        best_o_m = max(best_o_m, local_best_o);
        if (local_hits) {
            found_m = m;
            hits = local_hits;
            min_U = local_min_U;
            best_idx = local_best;
            break;
        }
    }

    // Full coordinate union
    vector<int> all(n);
    iota(all.begin(), all.end(), 0);
    int Uall_sz, Uall_o;
    eval_union(all, &Uall_sz, &Uall_o);
    {
        vector<char> U(L, 0);
        for (int i : all)
            for (int x = 0; x < L; x++) if (slices[i][x]) U[x] = 1;
        Uall_o = exact_origin_zero(n, U, nullptr);
        Uall_sz = popcnt_mask(U);
    }
    printf("UNION_COORD size=%d o=%d\n", Uall_sz, Uall_o);

    if (found_m < 0) {
        printf("MIN_M NONE best_o=%d\n", best_o_m);
    } else {
        printf("MIN_M %d hits=%d minU=%d dirs=", found_m, hits, min_U);
        for (int i : best_idx) printf("%u,", dirs[i]);
        printf(" qa=");
        for (int i : best_idx) printf("%d,", qa[i]);
        printf("\n");
        vector<char> U(L, 0);
        for (int i : best_idx)
            for (int x = 0; x < L; x++) if (slices[i][x]) U[x] = 1;
        auto pts = mask_points(U);
        int oexact = exact_origin_zero(n, U, nullptr);
        printf("MIN_UNION_EXACT_O %d\n", oexact);
        int rc = extract_dual_points(n, target - 1, pts, 1);
        if (rc != 0) printf("DUAL_FAIL rc=%d\n", rc);
    }
}

static int anf_degree_f2_bits(int n, const string &q) {
    int L = 1 << n;
    vector<int> a(L);
    for (int i = 0; i < L; i++) a[i] = q[i] - '0';
    for (int i = 0; i < n; i++)
        for (int m = 0; m < L; m++)
            if (m & (1 << i)) a[m] ^= a[m ^ (1 << i)];
    int deg = 0;
    for (int m = 0; m < L; m++) if (a[m]) deg = max(deg, wt(m));
    return deg;
}

int main(int argc, char **argv) {
    init_choose3();
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr,
                "usage:\n"
                "  engine exacto N\n"
                "  engine can N K\n"
                "  engine dual N K\n"
                "  engine dualpts N K   # npts then masks, origin first\n"
                "  engine stats N\n"
                "  engine slicesearch N target maxm [ones]\n"
                "  engine uniono N      # ndirs then dirs, then qbits\n"
                "  engine flatdim N\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "exacto") {
        int n = atoi(argv[2]);
        if (n < 1 || n > 23) return 1;
        string q = read_q(n);
        auto z = zeros_from_qbits(q);
        Vec sep;
        int o = exact_origin_zero(n, z, &sep);
        int viol = 0;
        for (int x = 1; x < (1 << n); x++) if (z[x] && sep[x]) viol++;
        printf("%d %d %d\n", o, sep[0], viol);
        return 0;
    }
    if (cmd == "can") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        auto z = zeros_from_qbits(q);
        Vec p = solve_sep_allowed(n, z, K);
        printf("%d\n", p.empty() ? 0 : 1);
        return 0;
    }
    if (cmd == "dual") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        string q = read_q(n);
        vector<uint32_t> pts;
        for (int x = 0; x < (1 << n); x++) if (q[x] == '0') pts.push_back((uint32_t)x);
        return extract_dual_points(n, K, pts, 1);
    }
    if (cmd == "dualpts") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int npts;
        if (!(cin >> npts) || npts <= 0) return 1;
        vector<uint32_t> pts(npts);
        for (int i = 0; i < npts; i++) cin >> pts[i];
        // move origin first
        int zpos = -1;
        for (int i = 0; i < npts; i++) if (pts[i] == 0) zpos = i;
        if (zpos < 0) {
            fprintf(stderr, "origin missing\n");
            return 1;
        }
        swap(pts[0], pts[zpos]);
        return extract_dual_points(n, K, pts, 1);
    }
    if (cmd == "stats") {
        int n = atoi(argv[2]);
        string q = read_q(n);
        auto z = zeros_from_qbits(q);
        int zeros = 0;
        for (char v : z) zeros += v;
        printf("N=%d zeros=%d degF2=%d cube=%d flat=%d\n", n, zeros, anf_degree_f2_bits(n, q),
               cube_dim_zero(n, z), flat_dim_zero(n, z));
        return 0;
    }
    if (cmd == "flatdim") {
        int n = atoi(argv[2]);
        string q = read_q(n);
        auto z = zeros_from_qbits(q);
        printf("%d %d\n", cube_dim_zero(n, z), flat_dim_zero(n, z));
        return 0;
    }
    if (cmd == "slicesearch") {
        int n = atoi(argv[2]), target = atoi(argv[3]), maxm = atoi(argv[4]);
        int ones = (argc >= 6) ? atoi(argv[5]) : 1;
        if (n < 1 || n > 16) {
            fprintf(stderr, "slicesearch N<=16\n");
            return 1;
        }
        cmd_slicesearch(n, target, maxm, ones);
        return 0;
    }
    if (cmd == "uniono") {
        int n = atoi(argv[2]);
        int nd;
        if (!(cin >> nd)) return 1;
        vector<uint32_t> dirs(nd);
        for (int i = 0; i < nd; i++) cin >> dirs[i];
        string q = read_q(n);
        auto U = union_slices(n, q, dirs);
        int o = exact_origin_zero(n, U, nullptr);
        printf("UNION size=%d o=%d\n", popcnt_mask(U), o);
        return 0;
    }
    if (cmd == "uniondual") {
        int n = atoi(argv[2]), K = atoi(argv[3]);
        int nd;
        if (!(cin >> nd)) return 1;
        vector<uint32_t> dirs(nd);
        for (int i = 0; i < nd; i++) cin >> dirs[i];
        string q = read_q(n);
        auto U = union_slices(n, q, dirs);
        auto pts = mask_points(U);
        printf("UNION size=%d\n", (int)pts.size());
        return extract_dual_points(n, K, pts, 1);
    }
    fprintf(stderr, "unknown command\n");
    return 1;
}
