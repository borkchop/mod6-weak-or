// Exact origin degrees, polar ranks and derivative reductions for small cubics.
// Compile: c++ -O3 -std=c++17 experiments/deriv_origin.cpp -o /tmp/deriv_origin
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static int N, M;
static int wt(int x) { return __builtin_popcount((unsigned)x); }

static int add3(int a, int b) {
    int s = a + b;
    return s >= 3 ? s - 3 : s;
}
static int sub3(int a, int b) {
    int s = a - b;
    return s < 0 ? s + 3 : s;
}
static int mul3(int a, int b) { return (a * b) % 3; }
static int inv3(int a) { return a; } // 1^{-1}=1, 2^{-1}=2

// Incremental F3 row-span of monomial evaluations on the zero set.
struct Span {
    int z;
    vector<vector<int>> piv; // piv[c] is the echelon row with lead c, or empty
    vector<char> has;
    Span(int z_) : z(z_), piv(z_), has(z_, 0) {}
    void add(vector<int> row) {
        for (int c = 0; c < z; ++c)
            if (row[c] && has[c]) {
                int f = row[c];
                for (int j = c; j < z; ++j) row[j] = sub3(row[j], mul3(f, piv[c][j]));
            }
        int lead = -1;
        for (int c = 0; c < z; ++c)
            if (row[c]) {
                lead = c;
                break;
            }
        if (lead < 0) return;
        int inv = inv3(row[lead]);
        if (inv != 1)
            for (int j = lead; j < z; ++j) row[j] = mul3(row[j], inv);
        for (int c = 0; c < z; ++c)
            if (has[c] && piv[c][lead]) {
                int f = piv[c][lead];
                for (int j = lead; j < z; ++j) piv[c][j] = sub3(piv[c][j], mul3(f, row[j]));
            }
        piv[lead] = move(row);
        has[lead] = 1;
    }
    bool contains(vector<int> row) const {
        for (int c = 0; c < z; ++c)
            if (row[c] && has[c]) {
                int f = row[c];
                for (int j = c; j < z; ++j) row[j] = sub3(row[j], mul3(f, piv[c][j]));
            }
        for (int c = 0; c < z; ++c)
            if (row[c]) return false;
        return true;
    }
};

// Least k such that the origin indicator on Z lies in the span of
// monomials of degree <= k, evaluated on Z. Returns n if even the full
// space is needed; -1 if origin is not in Z (should not happen).
static int origin_degree(const vector<int> &q) {
    if (q[0]) return -1;
    vector<int> Z;
    Z.push_back(0);
    for (int x = 1; x < M; ++x)
        if (!q[x]) Z.push_back(x);
    int z = (int)Z.size();
    vector<int> delta(z, 0);
    delta[0] = 1;
    Span sp(z);
    vector<int> order(M);
    iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [](int a, int b) {
        int wa = wt(a), wb = wt(b);
        return wa < wb || (wa == wb && a < b);
    });
    int k = 0;
    for (int t : order) {
        while (k < wt(t)) {
            if (sp.contains(delta)) return k;
            ++k;
        }
        vector<int> row(z);
        for (int i = 0; i < z; ++i) row[i] = ((Z[i] & t) == t) ? 1 : 0;
        sp.add(move(row));
    }
    while (k <= N) {
        if (sp.contains(delta)) return k;
        ++k;
    }
    return N;
}

static void anf_from_values(vector<int> &a) {
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) a[x] ^= a[x ^ b];
}

static int polar_rank_from_deriv(const vector<int> &Qa) {
    // B(e_i,e_j) = Qa(e_i+e_j)+Qa(e_i)+Qa(e_j)+Qa(0)
    vector<int> basis;
    for (int i = 0; i < N; ++i) {
        int row = 0;
        for (int j = 0; j < N; ++j) {
            int ei = 1 << i, ej = 1 << j;
            int b = Qa[ei ^ ej] ^ Qa[ei] ^ Qa[ej] ^ Qa[0];
            if (b) row |= 1 << j;
        }
        for (int p : basis) {
            int hb = 31 - __builtin_clz((unsigned)p);
            if (row & (1 << hb)) row ^= p;
        }
        if (row) {
            int hb = 31 - __builtin_clz((unsigned)row);
            for (int &p : basis)
                if (p & (1 << hb)) p ^= row;
            basis.push_back(row);
        }
    }
    return (int)basis.size();
}

struct Cubic {
    vector<int> q; // values
};

static void fill_cubic_from_mask(uint64_t mask, vector<int> &coeff, vector<int> &q) {
    // coeff indexed by monomial mask, degree 1..3
    fill(coeff.begin(), coeff.end(), 0);
    int bit = 0;
    for (int t = 1; t < M; ++t)
        if (wt(t) <= 3) {
            coeff[t] = (mask >> bit) & 1;
            ++bit;
        }
    for (int x = 0; x < M; ++x) {
        int v = 0;
        for (int t = 1; t < M; ++t)
            if (wt(t) <= 3 && (x & t) == t) v ^= coeff[t];
        q[x] = v;
    }
}

static int n_cubic_bits() {
    int c = 0;
    for (int t = 1; t < M; ++t)
        if (wt(t) <= 3) ++c;
    return c;
}

static vector<int> deriv_values(const vector<int> &q, int a) {
    vector<int> Qa(M);
    for (int x = 0; x < M; ++x) Qa[x] = q[x ^ a] ^ q[x] ^ q[a] ^ q[0];
    return Qa;
}

static vector<int> unnormalized_deriv(const vector<int> &q, int a) {
    vector<int> D(M);
    for (int x = 0; x < M; ++x) D[x] = q[x ^ a] ^ q[x];
    return D;
}

static vector<int> common_zeros_indicator_q(const vector<int> &q, const vector<int> &Qa) {
    // Return a "q-like" table: 0 on common zeros, 1 elsewhere. Origin degree
    // of the common zero set uses this as the vanishing predicate.
    vector<int> r(M);
    for (int x = 0; x < M; ++x) r[x] = (q[x] == 0 && Qa[x] == 0) ? 0 : 1;
    r[0] = 0;
    return r;
}

struct Stats {
    long long cubics = 0;
    long long pos_shifts = 0;
    long long viol_2o1 = 0;
    long long viol_2o = 0;
    long long viol_o_plus_rank = 0;
    long long exist_shift_ok = 0;
    long long exist_shift_fail = 0;
    int max_gap = -1000; // max o(Qa) - (2 o(q) + 1)
    int min_o = 1000, max_o = -1;
    int min_o_high = 1000; // cubics with a rank>=6 positive shift
    int min_o_all_low = 1000;
    int min_o_all_high = 1000;
    int max_o_Qa_minus_oq = -1000;
    int max_common = -1;
    long long common_gt_oq = 0;
    long long high_shift_oQa_lt5 = 0;
    long long high_shifts = 0;
    long long unnorm_origin_zero = 0;
    long long unnorm_origin_one = 0;
    vector<array<int, 4>> cex; // n, mask or id, a, oq, oQa — stored separately
};

static void consider(const vector<int> &q, Stats &st, bool record_cex, uint64_t id) {
    int oq = origin_degree(q);
    st.cubics++;
    st.min_o = min(st.min_o, oq);
    st.max_o = max(st.max_o, oq);
    bool any_high = false, any_low = false, any_pos = false;
    bool some_ok = false;
    int best_oQa = 1000;
    for (int a = 1; a < M; ++a) {
        if (!q[a]) continue;
        any_pos = true;
        auto Qa = deriv_values(q, a);
        int oQa = origin_degree(Qa);
        int rk = polar_rank_from_deriv(Qa);
        if (rk >= 6) {
            any_high = true;
            st.high_shifts++;
            if (oQa < 5) st.high_shift_oQa_lt5++;
        } else any_low = true;
        st.pos_shifts++;
        int gap = oQa - (2 * oq + 1);
        st.max_gap = max(st.max_gap, gap);
        st.max_o_Qa_minus_oq = max(st.max_o_Qa_minus_oq, oQa - oq);
        auto common = common_zeros_indicator_q(q, Qa);
        int oc = origin_degree(common);
        st.max_common = max(st.max_common, oc);
        if (oc > oq) st.common_gt_oq++;
        if (oQa > 2 * oq + 1) {
            st.viol_2o1++;
            if (record_cex && st.cex.size() < 12)
                st.cex.push_back({(int)id, a, oq, oQa});
        }
        if (oQa > 2 * oq) st.viol_2o++;
        if (oQa <= 2 * oq + 1) some_ok = true;
        best_oQa = min(best_oQa, oQa);

        auto D = unnormalized_deriv(q, a);
        if (D[0] == 0) st.unnorm_origin_zero++;
        else st.unnorm_origin_one++;
    }
    if (any_pos) {
        if (some_ok) st.exist_shift_ok++;
        else st.exist_shift_fail++;
    }
    if (any_high) st.min_o_high = min(st.min_o_high, oq);
    if (any_pos && !any_high) st.min_o_all_low = min(st.min_o_all_low, oq);
    if (any_pos && !any_low) st.min_o_all_high = min(st.min_o_all_high, oq);
}

static void print_stats(const string &title, const Stats &st) {
    cout << title << "\n";
    cout << "  cubics=" << st.cubics << " positive_shifts=" << st.pos_shifts << "\n";
    cout << "  origin_degree range=[" << st.min_o << "," << st.max_o << "]\n";
    cout << "  violations o(Qa)>2o(q)+1: " << st.viol_2o1 << "\n";
    cout << "  violations o(Qa)>2o(q): " << st.viol_2o << "\n";
    cout << "  max [o(Qa)-(2o(q)+1)] = " << st.max_gap << "\n";
    cout << "  max [o(Qa)-o(q)] = " << st.max_o_Qa_minus_oq << "\n";
    cout << "  max o(common zero set) = " << st.max_common
         << "  cases o(common)>o(q): " << st.common_gt_oq << "\n";
    cout << "  rank>=6 shifts=" << st.high_shifts
         << " of which o(Qa)<5: " << st.high_shift_oQa_lt5 << "\n";
    cout << "  cubics with some positive a satisfying o(Qa)<=2o+1: " << st.exist_shift_ok
         << "\n";
    cout << "  cubics with NO such positive a: " << st.exist_shift_fail << "\n";
    cout << "  min o among cubics with a rank>=6 positive shift: " << st.min_o_high << "\n";
    cout << "  min o among cubics whose positive shifts all have rank<=4: " << st.min_o_all_low
         << "\n";
    cout << "  min o among cubics whose positive shifts all have rank>=6: " << st.min_o_all_high
         << "\n";
    cout << "  unnormalized D_a q(0)=0 count=" << st.unnorm_origin_zero
         << "  D_a q(0)=1 count=" << st.unnorm_origin_one << "\n";
    for (auto c : st.cex)
        cout << "  cex id=" << c[0] << " a=" << c[1] << " o(q)=" << c[2] << " o(Qa)=" << c[3]
             << "\n";
}

static void exhaustive(Stats &st) {
    int bits = n_cubic_bits();
    uint64_t total = 1ULL << bits;
    vector<int> coeff(M), q(M);
    for (uint64_t mask = 0; mask < total; ++mask) {
        fill_cubic_from_mask(mask, coeff, q);
        consider(q, st, true, mask);
    }
}

static void random_sample(int trials, uint64_t seed, Stats &st) {
    mt19937_64 rng(seed);
    int bits = n_cubic_bits();
    vector<int> coeff(M), q(M);
    uint64_t mod = bits == 64 ? ~0ULL : ((1ULL << bits) - 1);
    for (int t = 0; t < trials; ++t) {
        uint64_t mask = rng() & mod;
        fill_cubic_from_mask(mask, coeff, q);
        consider(q, st, true, mask);
    }
}

// Quadratic exhaustive / sample: origin degree vs polar rank.
static void quadratic_rank_scan(bool exhaustive_q, int trials, uint64_t seed) {
    int bits = 0;
    for (int t = 1; t < M; ++t)
        if (wt(t) <= 2) ++bits;
    vector<int> min_o(N + 1, 1000), max_o(N + 1, -1), cnt(N + 1, 0);
    auto handle = [&](uint64_t mask) {
        vector<int> q(M, 0);
        int bit = 0;
        vector<int> coeff(M, 0);
        for (int t = 1; t < M; ++t)
            if (wt(t) <= 2) {
                coeff[t] = (mask >> bit) & 1;
                ++bit;
            }
        for (int x = 0; x < M; ++x) {
            int v = 0;
            for (int t = 1; t < M; ++t)
                if (wt(t) <= 2 && (x & t) == t) v ^= coeff[t];
            q[x] = v;
        }
        int o = origin_degree(q);
        int rk = polar_rank_from_deriv(q); // for quadratic, polar of q itself: use Q_0? 
        // polar rank of a quadratic is rank of B(x,y)=q(x+y)+q(x)+q(y)+q(0)
        rk = polar_rank_from_deriv(q);
        min_o[rk] = min(min_o[rk], o);
        max_o[rk] = max(max_o[rk], o);
        cnt[rk]++;
    };
    if (exhaustive_q) {
        uint64_t total = 1ULL << bits;
        for (uint64_t mask = 0; mask < total; ++mask) handle(mask);
    } else {
        mt19937_64 rng(seed);
        uint64_t mod = (bits == 64) ? ~0ULL : ((1ULL << bits) - 1);
        for (int t = 0; t < trials; ++t) handle(rng() & mod);
    }
    cout << "quadratic origin degree by polar rank, N=" << N
         << (exhaustive_q ? " exhaustive" : " sample") << "\n";
    for (int r = 0; r <= N; ++r)
        if (cnt[r])
            cout << "  rank " << r << " count=" << cnt[r] << " o in [" << min_o[r] << ","
                 << max_o[r] << "]\n";
}

static void check_example(const string &name, const vector<int> &q) {
    int oq = origin_degree(q);
    cout << "example " << name << " N=" << N << " o(q)=" << oq << " zeros="
         << count(q.begin(), q.end(), 0) << "\n";
    int max_gap = -1000;
    int npos = 0, nviol = 0;
    int min_rank = 100, max_rank = -1;
    for (int a = 1; a < M; ++a) {
        if (!q[a]) continue;
        ++npos;
        auto Qa = deriv_values(q, a);
        int oQa = origin_degree(Qa);
        int rk = polar_rank_from_deriv(Qa);
        min_rank = min(min_rank, rk);
        max_rank = max(max_rank, rk);
        max_gap = max(max_gap, oQa - (2 * oq + 1));
        if (oQa > 2 * oq + 1) {
            ++nviol;
            if (nviol <= 8)
                cout << "  viol a=" << a << " rank=" << rk << " o(Qa)=" << oQa
                     << " 2o+1=" << (2 * oq + 1) << "\n";
        }
        auto common = common_zeros_indicator_q(q, Qa);
        int oc = origin_degree(common);
        if (a == 1 || nviol <= 3)
            cout << "  a=" << a << " rank=" << rk << " o(Qa)=" << oQa
                 << " o(common)=" << oc << "\n";
    }
    cout << "  positive=" << npos << " rank_range=[" << min_rank << "," << max_rank
         << "] viol=" << nviol << " max_gap=" << max_gap << "\n";
}

static vector<int> punctured_cubic() {
    vector<int> q(M);
    for (int x = 0; x < M; ++x) {
        int w = wt(x);
        int v = (w % 4 == 0) ? 0 : 1;
        if ((x & 7) == 7) v ^= 1; // drop x0 x1 x2, bits 0,1,2
        q[x] = v;
    }
    q[0] = 0;
    return q;
}

static vector<int> xor_triples(int t) {
    vector<int> q(M, 0);
    for (int x = 0; x < M; ++x) {
        int v = 0;
        for (int j = 0; j < t; ++j) {
            int u = (x >> (3 * j)) & 7;
            v ^= (wt(u) == 2);
        }
        q[x] = v;
    }
    return q;
}

static vector<int> elem_sym() {
    // e1+e2+e3
    vector<int> q(M);
    for (int x = 0; x < M; ++x) {
        int w = wt(x);
        q[x] = ((w >= 1) + (w >= 2) + (w >= 3)) & 1; // not quite: e_k = C(w,k) mod 2
        int e1 = w & 1;
        int e2 = (w * (w - 1) / 2) & 1;
        int e3 = (w * (w - 1) * (w - 2) / 6) & 1;
        q[x] = e1 ^ e2 ^ e3;
    }
    q[0] = 0;
    return q;
}

int main(int argc, char **argv) {
    string mode = argc > 1 ? argv[1] : "n4";
    if (mode == "n4") {
        N = 4;
        M = 16;
        Stats st;
        exhaustive(st);
        print_stats("exhaustive cubics N=4", st);
        quadratic_rank_scan(true, 0, 1);
    } else if (mode == "n5") {
        N = 5;
        M = 32;
        Stats st;
        exhaustive(st);
        print_stats("exhaustive cubics N=5", st);
        quadratic_rank_scan(true, 0, 1);
    } else if (mode == "self") {
        for (int n = 1; n <= 6; ++n) {
            N = n;
            M = 1 << n;
            vector<int> zero(M, 0), only0(M, 1);
            only0[0] = 0;
            cout << "N=" << n << " o(0)=" << origin_degree(zero)
                 << " o(delta complement)=" << origin_degree(only0) << "\n";
            vector<int> lin(M);
            for (int x = 0; x < M; ++x) lin[x] = x & 1;
            cout << "  o(x0)=" << origin_degree(lin) << " rank=" << polar_rank_from_deriv(lin)
                 << "\n";
        }
    } else if (mode == "n5sample") {
        N = 5;
        M = 32;
        Stats st;
        random_sample(20000, 1, st);
        print_stats("sample cubics N=5", st);
    } else if (mode == "n6") {
        N = 6;
        M = 64;
        Stats st;
        random_sample(argc > 2 ? atoi(argv[2]) : 4000, 2, st);
        print_stats("sample cubics N=6", st);
        quadratic_rank_scan(true, 0, 1);
    } else if (mode == "n7") {
        N = 7;
        M = 128;
        Stats st;
        random_sample(argc > 2 ? atoi(argv[2]) : 800, 3, st);
        print_stats("sample cubics N=7", st);
        quadratic_rank_scan(false, 3000, 4);
    } else if (mode == "n8") {
        N = 8;
        M = 256;
        Stats st;
        random_sample(argc > 2 ? atoi(argv[2]) : 200, 5, st);
        print_stats("sample cubics N=8", st);
        quadratic_rank_scan(false, 1500, 6);
        check_example("punctured", punctured_cubic());
        check_example("e1e2e3", elem_sym());
        if (N >= 6) check_example("xor2", xor_triples(2));
    } else if (mode == "examples") {
        for (int n : {4, 5, 6, 7, 8}) {
            N = n;
            M = 1 << n;
            check_example("e1e2e3", elem_sym());
            if (n >= 3) check_example("punctured", punctured_cubic());
            if (n % 3 == 0) check_example("xor", xor_triples(n / 3));
        }
        N = 8;
        M = 256;
        check_example("xor2", xor_triples(2));
    } else if (mode == "quad") {
        N = atoi(argv[2]);
        M = 1 << N;
        bool ex = N <= 6;
        quadratic_rank_scan(ex, 4000, 7);
    } else {
        cerr << "unknown mode\n";
        return 1;
    }
    return 0;
}
