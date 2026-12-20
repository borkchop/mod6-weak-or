// Exact F3 analysis of the coefficient-correlation combiner
//   G_c(x) = sum_a c_a P(x) P(x+a) (1 - x_{i(a)})
// and of linear combinations of shifted evaluations P(x+a).
//
// Input (stdin), one instance:
//   n
//   q bits, length 2^n, q[0]=0
//   P values in {0,1,2}, length 2^n
// Output: TSV summary on stdout, witnesses on the path given by argv[1].
//
// c++ -O3 -std=c++17 experiments/coeff_correlation/gate.cpp -o /tmp/coeff_gate

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

static int N, M;
static vector<int> Q, P;

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static int anf_degree_f3(vector<int> v) {
    // Möbius inversion over F3: if x has bit b, c[x] -= c[x without b].
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] = (v[x] + 2 * v[x ^ b]) % 3;
    int deg = -1;
    for (int s = 0; s < M; ++s)
        if (v[s] % 3) deg = max(deg, popcnt(s));
    return deg;
}

static vector<int> anf_f3(const vector<int> &f) {
    vector<int> v = f;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] = (v[x] + 2 * v[x ^ b]) % 3;
    return v;
}

static int degree_of_anf(const vector<int> &c) {
    int deg = -1;
    for (int s = 0; s < M; ++s)
        if (c[s] % 3) deg = max(deg, popcnt(s));
    return deg;
}

static int anf_degree_f2(vector<int> v) {
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] ^= v[x ^ b];
    int deg = -1;
    for (int s = 0; s < M; ++s)
        if (v[s] & 1) deg = max(deg, popcnt(s));
    return deg;
}

// Packed F3 column: bit i of `one` / `two` records value 1 / 2.
struct Col {
    int len = 0;
    vector<uint64_t> one, two;
    void resize(int L) {
        len = L;
        int w = (L + 63) >> 6;
        one.assign(w, 0);
        two.assign(w, 0);
    }
    int get(int i) const {
        uint64_t b = uint64_t(1) << (i & 63);
        return int((one[i >> 6] & b) != 0) + 2 * int((two[i >> 6] & b) != 0);
    }
    void set(int i, int v) {
        uint64_t b = uint64_t(1) << (i & 63);
        one[i >> 6] &= ~b;
        two[i >> 6] &= ~b;
        if (v == 1) one[i >> 6] |= b;
        if (v == 2) two[i >> 6] |= b;
    }
    int first_nz() const {
        for (int w = 0; w < (int)one.size(); ++w) {
            uint64_t bits = one[w] | two[w];
            if (bits) return w * 64 + __builtin_ctzll(bits);
        }
        return -1;
    }
};

// col := col - f * piv, over F3, 64 entries at a time.
static void sub_scaled(Col &col, const Col &piv, int f) {
    if (!f) return;
    for (int w = 0; w < (int)col.one.size(); ++w) {
        uint64_t p = col.one[w], m = col.two[w];
        uint64_t s = piv.one[w], t = piv.two[w];
        // f=1: subtract piv = add 2*piv; f=2: subtract 2*piv = add piv.
        if (f == 1) swap(s, t);
        uint64_t z = ~(p | m), ww = ~(s | t);
        col.one[w] = (p & ww) | (m & t) | (z & s);
        col.two[w] = (m & ww) | (p & s) | (z & t);
    }
}

static void scale_col(Col &col, int inv) {
    if (inv == 1) return;
    // multiply by 2: swap 1 and 2
    swap(col.one, col.two);
}

// Rank engine: incremental column insertion over F3.
struct RankF3 {
    int len;
    int rank = 0;
    vector<Col> piv;       // piv[lead] valid if lead_of[lead] != -1
    vector<int> lead_of;

    explicit RankF3(int L) : len(L), piv(L), lead_of(L, -1) {}

    int reduce(Col &col) const {
        while (true) {
            int L = col.first_nz();
            if (L < 0) return -1;
            if (lead_of[L] < 0) return L;
            int f = col.get(L);
            sub_scaled(col, piv[L], f);
        }
    }

    bool insert(Col col) {
        int L = reduce(col);
        if (L < 0) return false;
        scale_col(col, col.get(L) == 1 ? 1 : 2);
        piv[L] = std::move(col);
        lead_of[L] = rank;
        ++rank;
        return true;
    }
};

static int lowest_bit(int a) {
    return __builtin_ctz((unsigned)a);
}

static vector<int> derivative(int a) {
    vector<int> d(M);
    int qa = Q[a];
    for (int x = 0; x < M; ++x) d[x] = Q[x ^ a] ^ Q[x] ^ qa;
    return d;
}

static vector<int> shift_sep_table(int a) {
    // G_a(x) = P(x) P(x+a) (1 - x_i), i = lowest bit of a.
    int i = lowest_bit(a);
    vector<int> g(M);
    for (int x = 0; x < M; ++x) {
        int factor = ((x >> i) & 1) ? 0 : 1;
        g[x] = (P[x] * P[x ^ a] * factor) % 3;
    }
    return g;
}

static vector<int> shifted_P(int a) {
    vector<int> g(M);
    for (int x = 0; x < M; ++x) g[x] = P[x ^ a];
    return g;
}

struct ComboResult {
    int min_deg = -1;          // least D with a combination of deg <= D and nonzero origin; -1 if none
    int class_size = 0;
    int rank_high_at_K1 = 0;
    int rank_aug_at_K1 = 0;
    int origin_alive_K1 = 0;
    int origin_alive_lt_2K = 0;
    int origin_alive_3K2 = 0;
    int best_origin = 0;
    vector<int> best_c;        // coefficients, same order as shifts
    int best_deg = -1;
};

static Col high_column(const vector<int> &anf, int D, bool with_origin, int origin) {
    int H = 0;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) > D) ++H;
    Col col;
    col.resize(H + (with_origin ? 1 : 0));
    int k = 0;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) > D) col.set(k++, anf[s] % 3);
    if (with_origin) col.set(k, origin % 3);
    return col;
}

static pair<int, int> ranks_at(const vector<vector<int>> &anfs, const vector<int> &origins, int D) {
    int H = 0;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) > D) ++H;
    RankF3 high(H), aug(H + 1);
    for (size_t j = 0; j < anfs.size(); ++j) {
        high.insert(high_column(anfs[j], D, false, 0));
        aug.insert(high_column(anfs[j], D, true, origins[j]));
    }
    return {high.rank, aug.rank};
}

static bool exists_origin_alive(const vector<vector<int>> &anfs, const vector<int> &origins, int D) {
    if (anfs.empty()) return false;
    auto r = ranks_at(anfs, origins, D);
    return r.second > r.first;
}

// Recover one coefficient vector with High * c = 0 and origin · c != 0.
// Incremental RREF: at most C pivot rows of length C are stored.
static bool recover_coeffs(const vector<vector<int>> &anfs, const vector<int> &origins, int D,
                           vector<int> &c_out, int &origin_out) {
    const int C = (int)anfs.size();
    if (C == 0) return false;
    vector<vector<int>> rows;
    vector<int> pivot_col;
    rows.reserve(C);
    auto reduce_against = [&](vector<int> &row) {
        for (size_t r = 0; r < rows.size(); ++r) {
            int col = pivot_col[r];
            int f = row[col];
            if (!f) continue;
            for (int j = 0; j < C; ++j)
                row[j] = (row[j] + (3 - f) * rows[r][j]) % 3;
        }
    };
    auto insert_row = [&](vector<int> row) {
        reduce_against(row);
        int lead = -1;
        for (int j = 0; j < C; ++j)
            if (row[j]) {
                lead = j;
                break;
            }
        if (lead < 0) return;
        int inv = row[lead] == 1 ? 1 : 2;
        for (int j = 0; j < C; ++j) row[j] = (row[j] * inv) % 3;
        // Eliminate the new lead from previous pivots to keep RREF.
        for (size_t r = 0; r < rows.size(); ++r) {
            int f = rows[r][lead];
            if (!f) continue;
            for (int j = 0; j < C; ++j)
                rows[r][j] = (rows[r][j] + (3 - f) * row[j]) % 3;
        }
        rows.push_back(std::move(row));
        pivot_col.push_back(lead);
    };
    for (int s = 0; s < M; ++s) {
        if (popcnt(s) <= D) continue;
        vector<int> row(C);
        bool nz = false;
        for (int j = 0; j < C; ++j) {
            row[j] = anfs[j][s] % 3;
            nz |= row[j] != 0;
        }
        if (nz) insert_row(std::move(row));
        if ((int)rows.size() == C) break;
    }
    vector<int> o(C);
    for (int j = 0; j < C; ++j) o[j] = origins[j] % 3;
    reduce_against(o);
    vector<char> is_pivot(C, 0);
    for (int col : pivot_col) is_pivot[col] = 1;
    int free = -1;
    for (int j = 0; j < C; ++j)
        if (!is_pivot[j] && o[j] % 3) {
            free = j;
            break;
        }
    if (free < 0) return false;
    vector<int> c(C, 0);
    int inv = o[free] == 1 ? 1 : 2;
    c[free] = inv;
    // Back-substitute: pivot rows are in RREF, so each pivot equals minus the
    // later free contribution.
    for (size_t r = 0; r < rows.size(); ++r) {
        int col = pivot_col[r];
        int sum = 0;
        for (int j = 0; j < C; ++j)
            if (j != col) sum = (sum + rows[r][j] * c[j]) % 3;
        c[col] = (3 - sum) % 3;
    }
    int org = 0;
    for (int j = 0; j < C; ++j) org = (org + origins[j] * c[j]) % 3;
    if (org == 0) return false;
    // Confirm high coefficients vanished.
    vector<int> comb_anf(M, 0);
    for (int j = 0; j < C; ++j)
        if (c[j])
            for (int s = 0; s < M; ++s)
                comb_anf[s] = (comb_anf[s] + c[j] * anfs[j][s]) % 3;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) > D && comb_anf[s] % 3) return false;
    c_out = std::move(c);
    origin_out = org;
    return true;
}

static ComboResult analyse_family(const vector<int> &shifts, const vector<vector<int>> &tables,
                                  int K, bool want_witness) {
    ComboResult res;
    res.class_size = (int)shifts.size();
    if (shifts.empty()) return res;
    vector<vector<int>> anfs(shifts.size());
    vector<int> origins(shifts.size());
    int maxdeg = 0;
    for (size_t j = 0; j < shifts.size(); ++j) {
        anfs[j] = anf_f3(tables[j]);
        origins[j] = tables[j][0] % 3;
        maxdeg = max(maxdeg, degree_of_anf(anfs[j]));
    }
    // A one-shift class cannot cancel anything. Its least degree is the
    // degree of that single table, provided the origin value is nonzero.
    if (shifts.size() == 1) {
        int dg = degree_of_anf(anfs[0]);
        res.min_deg = origins[0] ? dg : -1;
        res.origin_alive_K1 = (origins[0] && dg <= K + 1) ? 1 : 0;
        res.origin_alive_3K2 = (origins[0] && dg <= (3 * K) / 2) ? 1 : 0;
        res.origin_alive_lt_2K = (origins[0] && dg <= max(0, 2 * K - 1)) ? 1 : 0;
        res.best_deg = res.min_deg;
        if (want_witness && origins[0]) {
            res.best_c = {1};
            res.best_origin = origins[0];
        }
        return res;
    }
    int target_K1 = K + 1;
    int target_3K2 = (3 * K) / 2;
    int target_lt2K = max(0, 2 * K - 1);

    auto alive = [&](int D) { return exists_origin_alive(anfs, origins, D); };
    res.origin_alive_K1 = alive(target_K1) ? 1 : 0;
    res.origin_alive_3K2 = alive(target_3K2) ? 1 : 0;
    res.origin_alive_lt_2K = alive(target_lt2K) ? 1 : 0;

    auto rk = ranks_at(anfs, origins, target_K1);
    res.rank_high_at_K1 = rk.first;
    res.rank_aug_at_K1 = rk.second;

    // Degree feasibility is monotone in D, so binary search the minimum.
    int minD = -1;
    if (alive(max(maxdeg, 0))) {
        int lo = 0, hi = max(maxdeg, 0);
        while (lo < hi) {
            int mid = (lo + hi) / 2;
            if (alive(mid)) hi = mid;
            else lo = mid + 1;
        }
        minD = lo;
    }
    res.min_deg = minD;
    // Coefficient recovery is O(class^2 * 2^N); keep it for moderate classes.
    if (want_witness && minD >= 0 && (int)shifts.size() <= 384) {
        vector<int> c;
        int org = 0;
        if (recover_coeffs(anfs, origins, minD, c, org)) {
            res.best_c = std::move(c);
            res.best_origin = org;
            // exact degree of the combination
            vector<int> comb(M, 0);
            for (size_t j = 0; j < tables.size(); ++j)
                if (res.best_c[j])
                    for (int x = 0; x < M; ++x)
                        comb[x] = (comb[x] + res.best_c[j] * tables[j][x]) % 3;
            res.best_deg = anf_degree_f3(comb);
        }
    }
    return res;
}

static int jacobian_rank_PK(const vector<int> &anfP, int K) {
    if (K <= 0) return 0;
    // Rows: coordinates i. Columns: monomials T of weight K-1.
    // Entry = coeff of (T union {i}) if i not in T, else 0.
    vector<int> cols;
    for (int s = 0; s < M; ++s)
        if (popcnt(s) == K - 1) cols.push_back(s);
    // Rank of N x C matrix over F3, N small.
    int C = (int)cols.size();
    vector<vector<uint8_t>> mat(N, vector<uint8_t>(C, 0));
    unordered_map<int, int> col_index;
    col_index.reserve(C * 2);
    for (int j = 0; j < C; ++j) col_index[cols[j]] = j;
    for (int i = 0; i < N; ++i) {
        for (int s = 0; s < M; ++s) {
            if (popcnt(s) != K) continue;
            if (((s >> i) & 1) == 0) continue;
            int t = s ^ (1 << i);
            auto it = col_index.find(t);
            if (it != col_index.end()) mat[i][it->second] = (uint8_t)(anfP[s] % 3);
        }
    }
    // Gaussian elimination on rows.
    int rank = 0;
    vector<int> used(C, 0);
    for (int col = 0; col < C && rank < N; ++col) {
        int piv = -1;
        for (int i = rank; i < N; ++i)
            if (mat[i][col]) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        swap(mat[rank], mat[piv]);
        int inv = mat[rank][col] == 1 ? 1 : 2;
        for (int j = col; j < C; ++j) mat[rank][j] = (uint8_t)((mat[rank][j] * inv) % 3);
        for (int i = 0; i < N; ++i) {
            if (i == rank || !mat[i][col]) continue;
            int f = mat[i][col];
            for (int j = col; j < C; ++j) {
                int t = mat[i][j] + (3 - f) * mat[rank][j];
                mat[i][j] = (uint8_t)(t % 3);
            }
        }
        ++rank;
    }
    return rank;
}

static int polar_rank_of_deriv(int a) {
    // Polar form of D_a q: B(u,v) = D(u+v)+D(u)+D(v)+D(0), D = derivative.
    auto Dval = [&](int x) { return Q[x ^ a] ^ Q[x] ^ Q[a] ^ Q[0]; };
    // Row basis over F2.
    vector<int> pivots(N, 0);
    int rank = 0;
    for (int i = 0; i < N; ++i) {
        int row = 0;
        for (int j = 0; j < N; ++j) {
            int bit = Dval((1 << i) ^ (1 << j)) ^ Dval(1 << i) ^ Dval(1 << j) ^ Dval(0);
            if (bit) row |= 1 << j;
        }
        for (int b = N - 1; b >= 0; --b) {
            if (((row >> b) & 1) == 0) continue;
            if (!pivots[b]) {
                pivots[b] = row;
                ++rank;
                break;
            }
            row ^= pivots[b];
        }
    }
    return rank;
}

static string deriv_key(const vector<int> &d) {
    string s;
    s.resize(M);
    for (int i = 0; i < M; ++i) s[i] = char('0' + d[i]);
    return s;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string witness_path = argc > 1 ? argv[1] : "/tmp/coeff_witness.txt";
    ofstream wit(witness_path);
    if (!(cin >> N)) return 0;
    M = 1 << N;
    string qs, ps;
    cin >> qs >> ps;
    if ((int)qs.size() != M || (int)ps.size() != M) {
        cerr << "bad input sizes\n";
        return 1;
    }
    Q.resize(M);
    P.resize(M);
    for (int i = 0; i < M; ++i) Q[i] = qs[i] - '0';
    for (int i = 0; i < M; ++i) P[i] = ps[i] - '0';

    // Separator checks.
    int sep_ok = 1;
    if (Q[0] != 0 || P[0] == 0) sep_ok = 0;
    int viol = 0;
    for (int x = 1; x < M; ++x)
        if (Q[x] == 0 && P[x] != 0) ++viol;
    if (viol) sep_ok = 0;

    vector<int> anfP = anf_f3(P);
    int K = degree_of_anf(anfP);
    int qdeg2 = anf_degree_f2(Q);
    int qdeg3 = anf_degree_f3(Q);  // F3 lift of the {0,1}-valued table

    // Identity gate: ((-1)^{q(x)}+1) P(x) == 2 P(0) delta_0, with P(0) expected 1
    // so the right-hand side is -delta_0 when P(0)=1.
    int ident_ok = 1;
    int rhs0 = (2 * P[0]) % 3;
    for (int x = 0; x < M; ++x) {
        int lift = Q[x] == 0 ? 2 : 0;  // (-1)^q + 1 mod 3
        int lhs = (lift * P[x]) % 3;
        int rhs = (x == 0 ? rhs0 : 0);
        if (lhs != rhs) ident_ok = 0;
    }
    int ident_is_neg_delta = (P[0] == 1 && rhs0 == 2 && ident_ok) ? 1 : 0;

    // Usable shifts.
    vector<int> usable;
    int active = 0, hard_zero = 0;
    for (int a = 1; a < M; ++a) {
        if (Q[a] != 1) continue;
        ++active;
        if (P[a] == 0) {
            ++hard_zero;
            continue;
        }
        usable.push_back(a);
    }

    // Common-derivative classes among usable shifts.
    unordered_map<string, vector<int>> classes;
    classes.reserve(usable.size() * 2 + 1);
    int max_polar = 0, min_polar = N + 1;
    for (int a : usable) {
        auto d = derivative(a);
        classes[deriv_key(d)].push_back(a);
        int pr = polar_rank_of_deriv(a);
        max_polar = max(max_polar, pr);
        min_polar = min(min_polar, pr);
    }
    if (usable.empty()) min_polar = 0;

    int n_classes = (int)classes.size();
    int max_class = 0, n_class_ge2 = 0, usable_in_ge2 = 0;
    vector<int> class_sizes;
    for (auto &kv : classes) {
        int sz = (int)kv.second.size();
        class_sizes.push_back(sz);
        max_class = max(max_class, sz);
        if (sz >= 2) {
            ++n_class_ge2;
            usable_in_ge2 += sz;
        }
    }
    sort(class_sizes.begin(), class_sizes.end());
    int median_class = class_sizes.empty() ? 0 : class_sizes[class_sizes.size() / 2];

    // Intersection sizes: zeros of each distinct derivative, and a global
    // intersection over one representative of each class (capped).
    auto zero_count = [&](const vector<int> &d) {
        int z = 0;
        for (int x = 0; x < M; ++x) z += d[x] == 0;
        return z;
    };
    int min_Z = M, max_Z = 0;
    vector<vector<int>> reps;
    for (auto &kv : classes) {
        auto d = derivative(kv.second[0]);
        int z = zero_count(d);
        min_Z = min(min_Z, z);
        max_Z = max(max_Z, z);
        if ((int)reps.size() < 64) reps.push_back(std::move(d));
    }
    if (classes.empty()) {
        min_Z = 0;
        max_Z = 0;
    }
    int inter_all_reps = M;
    if (!reps.empty()) {
        inter_all_reps = 0;
        for (int x = 0; x < M; ++x) {
            bool ok = true;
            for (auto &d : reps)
                if (d[x]) {
                    ok = false;
                    break;
                }
            inter_all_reps += ok;
        }
    } else {
        inter_all_reps = 0;
    }

    // Pair intersection sample: first up to 32 usable shifts.
    int pair_inter_min = M, pair_inter_max = 0, pair_n = 0;
    long long pair_sum = 0;
    int sample = min((int)usable.size(), 32);
    vector<vector<int>> sample_d;
    for (int i = 0; i < sample; ++i) sample_d.push_back(derivative(usable[i]));
    for (int i = 0; i < sample; ++i)
        for (int j = i + 1; j < sample; ++j) {
            int z = 0;
            for (int x = 0; x < M; ++x) z += (sample_d[i][x] == 0 && sample_d[j][x] == 0);
            pair_inter_min = min(pair_inter_min, z);
            pair_inter_max = max(pair_inter_max, z);
            pair_sum += z;
            ++pair_n;
        }
    if (!pair_n) {
        pair_inter_min = 0;
        pair_inter_max = 0;
    }
    int pair_inter_avg = pair_n ? (int)(pair_sum / pair_n) : 0;

    int jac = jacobian_rank_PK(anfP, K);

    // Analyse each common-derivative class for G_c and for sum c_a P(x+a).
    int best_Gc_deg = N + 1;
    int best_Gc_class = 0;
    int classes_Gc_le_K1 = 0;
    int classes_Gc_lt_2K = 0;
    int classes_Gc_le_3K2 = 0;
    int classes_with_drop = 0;  // min deg < max single-term formal 2K+1 and < min single deg
    int best_shiftP_deg = N + 1;
    int classes_shiftP_le_K1 = 0;
    int n_analysed = 0;

    // Also track the best class witness.
    vector<int> best_shifts, best_c;
    int best_origin = 0, best_wit_deg = -1;
    string best_kind = "none";

    for (auto &kv : classes) {
        const vector<int> &shifts = kv.second;
        vector<vector<int>> Gtables, Stables;
        Gtables.reserve(shifts.size());
        Stables.reserve(shifts.size());
        int min_single_G = N + 1;
        for (int a : shifts) {
            auto g = shift_sep_table(a);
            min_single_G = min(min_single_G, anf_degree_f3(g));
            Gtables.push_back(std::move(g));
            Stables.push_back(shifted_P(a));
        }
        bool want = true;
        ComboResult gc = analyse_family(shifts, Gtables, K, want);
        ComboResult sp = analyse_family(shifts, Stables, K, false);
        ++n_analysed;
        if (gc.min_deg >= 0) {
            if (gc.min_deg < best_Gc_deg) {
                best_Gc_deg = gc.min_deg;
                best_Gc_class = (int)shifts.size();
            }
            if (gc.min_deg <= K + 1) ++classes_Gc_le_K1;
            if (gc.min_deg < 2 * K) ++classes_Gc_lt_2K;
            if (gc.min_deg <= (3 * K) / 2) ++classes_Gc_le_3K2;
            if (gc.min_deg < min_single_G) ++classes_with_drop;
        }
        if (sp.min_deg >= 0) {
            best_shiftP_deg = min(best_shiftP_deg, sp.min_deg);
            if (sp.min_deg <= K + 1) ++classes_shiftP_le_K1;
        }
        // Does a min-degree shift combination vanish on the class derivative zeros?
        int shiftP_vanishes = -1;
        if (sp.min_deg >= 0 && (int)shifts.size() <= 384) {
            vector<int> c;
            int org = 0;
            vector<vector<int>> anfs(Stables.size());
            vector<int> origins(Stables.size());
            for (size_t j = 0; j < Stables.size(); ++j) {
                anfs[j] = anf_f3(Stables[j]);
                origins[j] = Stables[j][0] % 3;
            }
            if (recover_coeffs(anfs, origins, sp.min_deg, c, org)) {
                auto d = derivative(shifts[0]);
                vector<int> comb(M, 0);
                for (size_t j = 0; j < Stables.size(); ++j)
                    if (c[j])
                        for (int x = 0; x < M; ++x)
                            comb[x] = (comb[x] + c[j] * Stables[j][x]) % 3;
                shiftP_vanishes = 1;
                for (int x = 1; x < M; ++x)
                    if (d[x] == 0 && comb[x] != 0) shiftP_vanishes = 0;
            }
        }
        wit << "SHIFTP_VANISH n=" << N << " size=" << shifts.size()
            << " vanishes_on_Da=" << shiftP_vanishes << "\n";
        if (!gc.best_c.empty() && (best_wit_deg < 0 || gc.best_deg < best_wit_deg)) {
            best_shifts = shifts;
            best_c = gc.best_c;
            best_origin = gc.best_origin;
            best_wit_deg = gc.best_deg;
            best_kind = "Gc";
        }

        // Per-class line for the witness file.
        wit << "CLASS n=" << N << " size=" << shifts.size()
            << " Gc_min_deg=" << gc.min_deg
            << " Gc_le_K1=" << gc.origin_alive_K1
            << " Gc_lt_2K=" << gc.origin_alive_lt_2K
            << " Gc_le_3K2=" << gc.origin_alive_3K2
            << " rank_high_K1=" << gc.rank_high_at_K1
            << " rank_aug_K1=" << gc.rank_aug_at_K1
            << " single_min_G=" << min_single_G
            << " shiftP_min_deg=" << sp.min_deg
            << " Da_zeros=" << zero_count(derivative(shifts[0]))
            << "\n";
    }
    if (best_Gc_deg == N + 1) best_Gc_deg = -1;
    if (best_shiftP_deg == N + 1) best_shiftP_deg = -1;

    // Unrestricted combination of all usable G_a. This ignores the
    // common-derivative trap and is reported separately. Full minimum-degree
    // search is limited to moderate pools; larger pools only test the
    // degree thresholds K+1, floor(3K/2) and 2K-1.
    int unrestricted_Gc_min = -2;  // -2 = skipped
    int unrestricted_le_K1 = -2;
    int unrestricted_le_3K2 = -2;
    int unrestricted_lt_2K = -2;
    if ((int)usable.size() <= 12000) {
        vector<vector<int>> tables;
        vector<vector<int>> anfs;
        vector<int> origins;
        for (int a : usable) {
            auto g = shift_sep_table(a);
            origins.push_back(g[0] % 3);
            anfs.push_back(anf_f3(g));
            tables.push_back(std::move(g));
        }
        if ((int)usable.size() <= 1600) {
            ComboResult u = analyse_family(usable, tables, K, false);
            unrestricted_Gc_min = u.min_deg;
        }
        unrestricted_le_K1 = exists_origin_alive(anfs, origins, K + 1) ? 1 : 0;
        unrestricted_le_3K2 = exists_origin_alive(anfs, origins, (3 * K) / 2) ? 1 : 0;
        unrestricted_lt_2K = exists_origin_alive(anfs, origins, max(0, 2 * K - 1)) ? 1 : 0;
        // Recover the least-degree unrestricted combination when the pool is
        // small enough, and test whether it separates q or any derivative.
        if ((int)usable.size() <= 3200) {
            int maxdeg = 0;
            for (auto &anf : anfs) maxdeg = max(maxdeg, degree_of_anf(anf));
            int minD = -1;
            if (exists_origin_alive(anfs, origins, maxdeg)) {
                int lo = 0, hi = maxdeg;
                while (lo < hi) {
                    int mid = (lo + hi) / 2;
                    if (exists_origin_alive(anfs, origins, mid)) hi = mid;
                    else lo = mid + 1;
                }
                minD = lo;
            }
            unrestricted_Gc_min = minD;
            vector<int> c;
            int org = 0;
            if (minD >= 0 && recover_coeffs(anfs, origins, minD, c, org)) {
                vector<int> comb(M, 0);
                vector<int> used;
                for (size_t j = 0; j < usable.size(); ++j)
                    if (c[j]) {
                        used.push_back(usable[j]);
                        for (int x = 0; x < M; ++x)
                            comb[x] = (comb[x] + c[j] * tables[j][x]) % 3;
                    }
                int zq_fail = 0;
                for (int x = 1; x < M; ++x)
                    if (Q[x] == 0 && comb[x]) ++zq_fail;
                int deriv_sep = 0;
                for (int a : used) {
                    auto d = derivative(a);
                    bool ok = comb[0] != 0;
                    for (int x = 1; x < M && ok; ++x)
                        if (d[x] == 0 && comb[x]) ok = false;
                    deriv_sep += ok;
                }
                wit << "UNRESTRICTED n=" << N << " deg=" << degree_of_anf(anf_f3(comb))
                    << " minD=" << minD << " origin=" << comb[0]
                    << " terms=" << used.size()
                    << " Zq_fail=" << zq_fail
                    << " deriv_separators=" << deriv_sep << "\n";
                wit << "USHIFTS";
                for (size_t j = 0; j < usable.size(); ++j)
                    if (c[j]) wit << " " << usable[j] << ":" << c[j];
                wit << "\n";
            }
        }
    }

    // Pair and greedy-cluster tests on common zero intersections.
    // A combination is accepted as a separator only on the intersection of
    // the participating derivative zero sets.
    int pair_tests = 0, pair_drop = 0, pair_le_K1 = 0, pair_sep_ok = 0;
    int cluster_tests = 0, cluster_drop = 0, cluster_le_K1 = 0, cluster_sep_ok = 0;
    int cluster_max_size = 0, cluster_min_inter = M;
    {
        int sample_n = min((int)usable.size(), 20);
        vector<int> sample(usable.begin(), usable.begin() + sample_n);
        vector<vector<char>> zflag(sample_n, vector<char>(M, 0));
        for (int i = 0; i < sample_n; ++i) {
            auto d = derivative(sample[i]);
            for (int x = 0; x < M; ++x) zflag[i][x] = d[x] == 0;
        }
        auto zeros_inter = [&](const vector<int> &idx) {
            int z = 0;
            for (int x = 1; x < M; ++x) {
                bool ok = true;
                for (int i : idx)
                    if (!zflag[i][x]) {
                        ok = false;
                        break;
                    }
                z += ok;
            }
            return z;
        };
        for (int i = 0; i < sample_n; ++i)
            for (int j = i + 1; j < sample_n; ++j) {
                vector<int> shifts = {sample[i], sample[j]};
                vector<vector<int>> tables = {shift_sep_table(sample[i]), shift_sep_table(sample[j])};
                int single = min(anf_degree_f3(tables[0]), anf_degree_f3(tables[1]));
                ComboResult pr = analyse_family(shifts, tables, K, true);
                ++pair_tests;
                if (pr.min_deg >= 0 && pr.min_deg < single) ++pair_drop;
                if (pr.min_deg >= 0 && pr.min_deg <= K + 1) ++pair_le_K1;
                if (!pr.best_c.empty()) {
                    vector<int> comb(M, 0);
                    for (int t = 0; t < 2; ++t)
                        if (pr.best_c[t])
                            for (int x = 0; x < M; ++x)
                                comb[x] = (comb[x] + pr.best_c[t] * tables[t][x]) % 3;
                    bool vanishes = comb[0] != 0;
                    for (int x = 1; x < M && vanishes; ++x)
                        if (zflag[i][x] && zflag[j][x] && comb[x] != 0) vanishes = false;
                    if (vanishes) ++pair_sep_ok;
                }
            }
        int bases = min(sample_n, 6);
        for (int b = 0; b < bases; ++b) {
            vector<int> idx = {b};
            int base_zeros = 0;
            for (int x = 1; x < M; ++x) base_zeros += zflag[b][x];
            int thresh = max(1, base_zeros / 2);
            for (int j = 0; j < sample_n && (int)idx.size() < 16; ++j) {
                if (j == b) continue;
                vector<int> trial = idx;
                trial.push_back(j);
                if (zeros_inter(trial) >= thresh) idx.push_back(j);
            }
            cluster_max_size = max(cluster_max_size, (int)idx.size());
            int inter = zeros_inter(idx);
            cluster_min_inter = min(cluster_min_inter, inter);
            vector<int> shifts;
            vector<vector<int>> tables;
            int single = N + 1;
            for (int i : idx) {
                shifts.push_back(sample[i]);
                tables.push_back(shift_sep_table(sample[i]));
                single = min(single, anf_degree_f3(tables.back()));
            }
            ComboResult cr = analyse_family(shifts, tables, K, true);
            ++cluster_tests;
            if (cr.min_deg >= 0 && cr.min_deg < single) ++cluster_drop;
            if (cr.min_deg >= 0 && cr.min_deg <= K + 1) ++cluster_le_K1;
            if (!cr.best_c.empty()) {
                vector<int> comb(M, 0);
                for (size_t t = 0; t < tables.size(); ++t)
                    if (cr.best_c[t])
                        for (int x = 0; x < M; ++x)
                            comb[x] = (comb[x] + cr.best_c[t] * tables[t][x]) % 3;
                bool vanishes = comb[0] != 0;
                for (int x = 1; x < M && vanishes; ++x) {
                    bool inz = true;
                    for (int i : idx)
                        if (!zflag[i][x]) {
                            inz = false;
                            break;
                        }
                    if (inz && comb[x] != 0) vanishes = false;
                }
                if (vanishes) ++cluster_sep_ok;
            }
            wit << "CLUSTER n=" << N << " size=" << idx.size() << " inter=" << inter
                << " min_deg=" << cr.min_deg << " single=" << single << "\n";
        }
    }
    if (!cluster_tests) cluster_min_inter = 0;

    // Single-shift baseline: min degree of G_a over usable shifts.
    int min_single_G_all = N + 1, max_single_G_all = -1;
    for (int a : usable) {
        int dg = anf_degree_f3(shift_sep_table(a));
        min_single_G_all = min(min_single_G_all, dg);
        max_single_G_all = max(max_single_G_all, dg);
    }
    if (usable.empty()) {
        min_single_G_all = -1;
        max_single_G_all = -1;
    }

    // Verify best witness vanishing on its class derivative zeros, if present.
    int wit_vanishes = -1;
    int wit_zeros = -1;
    if (!best_shifts.empty() && !best_c.empty()) {
        auto d = derivative(best_shifts[0]);
        vector<int> comb(M, 0);
        for (size_t j = 0; j < best_shifts.size(); ++j) {
            if (!best_c[j]) continue;
            auto g = shift_sep_table(best_shifts[j]);
            for (int x = 0; x < M; ++x) comb[x] = (comb[x] + best_c[j] * g[x]) % 3;
        }
        wit_vanishes = 1;
        wit_zeros = 0;
        for (int x = 1; x < M; ++x) {
            if (d[x] == 0) {
                ++wit_zeros;
                if (comb[x] != 0) wit_vanishes = 0;
            }
        }
        if (comb[0] == 0) wit_vanishes = 0;
        wit << "BEST n=" << N << " kind=" << best_kind << " deg=" << best_wit_deg
            << " origin=" << best_origin << " vanishes=" << wit_vanishes
            << " class_size=" << best_shifts.size() << "\n";
        wit << "SHIFTS";
        for (size_t j = 0; j < best_shifts.size(); ++j)
            if (best_c[j]) wit << " " << best_shifts[j] << ":" << best_c[j];
        wit << "\n";
        wit << "Q " << qs << "\n";
        wit << "P " << ps << "\n";
    }

    cout << "n=" << N
         << " K=" << K
         << " qdeg2=" << qdeg2
         << " qdeg3=" << qdeg3
         << " sep_ok=" << sep_ok
         << " sep_viol=" << viol
         << " P0=" << P[0]
         << " ident_ok=" << ident_ok
         << " ident_neg_delta=" << ident_is_neg_delta
         << " active=" << active
         << " usable=" << usable.size()
         << " P_vanishes_on_active=" << hard_zero
         << " n_classes=" << n_classes
         << " max_class=" << max_class
         << " median_class=" << median_class
         << " n_class_ge2=" << n_class_ge2
         << " usable_in_ge2=" << usable_in_ge2
         << " min_Da_zeros=" << min_Z
         << " max_Da_zeros=" << max_Z
         << " pair_inter_min=" << pair_inter_min
         << " pair_inter_avg=" << pair_inter_avg
         << " pair_inter_max=" << pair_inter_max
         << " inter_class_reps=" << inter_all_reps
         << " jac_rank_PK=" << jac
         << " polar_min=" << min_polar
         << " polar_max=" << max_polar
         << " min_single_G=" << min_single_G_all
         << " max_single_G=" << max_single_G_all
         << " best_Gc_deg=" << best_Gc_deg
         << " best_Gc_class=" << best_Gc_class
         << " classes_Gc_le_K1=" << classes_Gc_le_K1
         << " classes_Gc_lt_2K=" << classes_Gc_lt_2K
         << " classes_Gc_le_3K2=" << classes_Gc_le_3K2
         << " classes_with_drop=" << classes_with_drop
         << " best_shiftP_deg=" << best_shiftP_deg
         << " classes_shiftP_le_K1=" << classes_shiftP_le_K1
         << " unrestricted_Gc_min=" << unrestricted_Gc_min
         << " unrestricted_le_K1=" << unrestricted_le_K1
         << " unrestricted_le_3K2=" << unrestricted_le_3K2
         << " unrestricted_lt_2K=" << unrestricted_lt_2K
         << " pair_tests=" << pair_tests
         << " pair_drop=" << pair_drop
         << " pair_le_K1=" << pair_le_K1
         << " pair_sep_ok=" << pair_sep_ok
         << " cluster_tests=" << cluster_tests
         << " cluster_drop=" << cluster_drop
         << " cluster_le_K1=" << cluster_le_K1
         << " cluster_sep_ok=" << cluster_sep_ok
         << " cluster_max_size=" << cluster_max_size
         << " cluster_min_inter=" << cluster_min_inter
         << " wit_deg=" << best_wit_deg
         << " wit_vanishes=" << wit_vanishes
         << " wit_Da_zeros=" << wit_zeros
         << "\n";
    return sep_ok ? 0 : 2;
}
