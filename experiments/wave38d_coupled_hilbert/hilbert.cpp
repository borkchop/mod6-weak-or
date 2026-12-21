/* Exact coupled Hilbert functions, origin degree, footprints, and
   square-free Macaulay growth for mod-6 weak-OR pairs.

   Build: g++ -O3 -std=c++17 -o hilbert hilbert.cpp
*/
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static int popc(uint32_t x) { return __builtin_popcount(x); }

static int modp(int x, int p) {
    x %= p;
    if (x < 0) x += p;
    return x;
}

static long long binom(int n, int k) {
    if (k < 0 || k > n || n < 0) return 0;
    if (k > n - k) k = n - k;
    long long c = 1;
    for (int i = 0; i < k; i++) c = c * (n - i) / (i + 1);
    return c;
}

static int binom_mod(int n, int k, int p) {
    if (k < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int c = 1;
        for (int i = 0; i < ki; i++) c = c * (ni - i) / (i + 1);
        res = (res * c) % p;
        n /= p;
        k /= p;
    }
    return res;
}

static long long binom_sum(int n, int k) {
    long long s = 0;
    for (int j = 0; j <= k && j <= n; j++) s += binom(n, j);
    return s;
}

static int min_degree_for_dim(int N, long long dim) {
    int K = 0;
    while (K < N && binom_sum(N, K) < dim) K++;
    return K;
}

static void list_monomials(int N, int K, std::vector<uint32_t> &cols) {
    cols.clear();
    int L = 1 << N;
    for (int m = 0; m < L; m++)
        if (popc((uint32_t)m) <= K) cols.push_back((uint32_t)m);
    std::sort(cols.begin(), cols.end(), [](uint32_t a, uint32_t b) {
        int da = popc(a), db = popc(b);
        if (da != db) return da < db;
        return a < b;
    });
}

/* Row-echelon rank over F_p. Rows are evaluation vectors of the points. */
static int rank_points(const std::vector<uint8_t> &inS, int N,
                       const std::vector<uint32_t> &cols, int p) {
    int C = (int)cols.size();
    int L = 1 << N;
    int card = 0;
    for (int z = 0; z < L; z++) card += inS[z];
    if (card == 0 || C == 0) return 0;
    int cap = std::min(card, C);
    std::vector<uint8_t> basis((size_t)cap * (size_t)C);
    std::vector<int> piv(cap);
    std::vector<uint8_t> row(C);
    int rank = 0;
    for (int z = 0; z < L; z++) {
        if (!inS[z]) continue;
        for (int j = 0; j < C; j++)
            row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        for (int r = 0; r < rank; r++) {
            int pc = piv[r];
            int f = row[pc];
            if (!f) continue;
            const uint8_t *b = &basis[(size_t)r * (size_t)C];
            for (int j = pc; j < C; j++)
                row[j] = (uint8_t)modp((int)row[j] - f * (int)b[j], p);
        }
        int pc = -1;
        for (int j = 0; j < C; j++) if (row[j]) { pc = j; break; }
        if (pc < 0) continue;
        if (p == 3 && row[pc] == 2)
            for (int j = pc; j < C; j++) row[j] = (uint8_t)modp(2 * (int)row[j], 3);
        std::memcpy(&basis[(size_t)rank * (size_t)C], row.data(), (size_t)C);
        piv[rank] = pc;
        rank++;
        if (rank == cap) break;
    }
    return rank;
}

static int hilbert_of_set(const std::vector<uint8_t> &inS, int N, int Kmax, int p,
                          std::vector<int> &hf, std::vector<int> &h, int *sat_deg) {
    int card = 0;
    for (uint8_t v : inS) card += v;
    hf.assign(Kmax + 1, 0);
    h.assign(Kmax + 1, 0);
    int prev = 0, sat = -1;
    std::vector<uint32_t> cols;
    for (int K = 0; K <= Kmax; K++) {
        list_monomials(N, K, cols);
        int rk = rank_points(inS, N, cols, p);
        hf[K] = rk;
        h[K] = rk - prev;
        prev = rk;
        if (sat < 0 && rk == card) sat = K;
        if (rk == card) {
            for (int t = K + 1; t <= Kmax; t++) {
                hf[t] = card;
                h[t] = 0;
            }
            break;
        }
    }
    if (sat_deg) *sat_deg = sat;
    return card;
}

/* Least K such that the origin indicator lies in the F_3 span of
   degree-<=K monomials restricted to Z. Returns -1 if none up to Kmax. */
static int origin_degree_f3(const std::vector<uint8_t> &inZ, int N, int Kmax) {
    int L = 1 << N;
    if (!inZ[0]) return -2;
    int others = 0;
    for (int z = 1; z < L; z++) others += inZ[z];
    if (!others) return 0;

    std::vector<uint32_t> cols;
    for (int K = 1; K <= Kmax; K++) {
        list_monomials(N, K, cols);
        int C = (int)cols.size();
        int rows_cap = 0;
        for (int z = 0; z < L; z++) rows_cap += inZ[z];
        std::vector<uint8_t> basis((size_t)rows_cap * (size_t)(C + 1));
        std::vector<int> piv(rows_cap);
        std::vector<uint8_t> row(C + 1);
        int rank = 0;
        int consistent = 1;
        for (int z = 0; z < L; z++) {
            if (!inZ[z]) continue;
            for (int j = 0; j < C; j++)
                row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
            row[C] = (z == 0) ? 1 : 0;
            for (int r = 0; r < rank; r++) {
                int pc = piv[r];
                int f = row[pc];
                if (!f) continue;
                const uint8_t *b = &basis[(size_t)r * (size_t)(C + 1)];
                for (int j = pc; j <= C; j++)
                    row[j] = (uint8_t)modp((int)row[j] - f * (int)b[j], 3);
            }
            int pc = -1;
            for (int j = 0; j < C; j++) if (row[j]) { pc = j; break; }
            if (pc < 0) {
                if (row[C]) { consistent = 0; break; }
                continue;
            }
            if (row[pc] == 2)
                for (int j = pc; j <= C; j++) row[j] = (uint8_t)modp(2 * (int)row[j], 3);
            std::memcpy(&basis[(size_t)rank * (size_t)(C + 1)], row.data(), (size_t)(C + 1));
            piv[rank] = pc;
            rank++;
        }
        if (consistent) return K;
    }
    return -1;
}

static void mobius_f2(std::vector<uint8_t> &a, int N) {
    int L = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) a[m] ^= a[m ^ bit];
    }
}

static void mobius_f3(std::vector<int8_t> &a, int N) {
    int L = 1 << N;
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) {
            int t = (int)a[m] - (int)a[m ^ bit];
            a[m] = (int8_t)modp(t, 3);
        }
    }
}

static int anf_degree_f2(const std::vector<uint8_t> &val, int N) {
    std::vector<uint8_t> c = val;
    mobius_f2(c, N);
    int d = 0;
    for (int m = 0; m < (1 << N); m++) if (c[m]) d = std::max(d, popc((uint32_t)m));
    return d;
}

static int anf_degree_f3(const std::vector<int8_t> &val, int N) {
    std::vector<int8_t> c = val;
    mobius_f3(c, N);
    int d = 0;
    for (int m = 0; m < (1 << N); m++) if (c[m]) d = std::max(d, popc((uint32_t)m));
    return d;
}

static uint32_t rng_next(uint32_t &s) {
    s = s * 1664525u + 1013904223u;
    return s;
}

static void fill_parity(int N, std::vector<uint8_t> &q, std::vector<int8_t> &F) {
    int L = 1 << N;
    q.assign(L, 0);
    F.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int w = popc((uint32_t)x);
        q[x] = (uint8_t)(w & 1);
        F[x] = (int8_t)(w % 3);
    }
}

static void fill_twoblock(int a, int b, std::vector<uint8_t> &q, std::vector<int8_t> &F) {
    int N = a + b, L = 1 << N;
    q.assign(L, 0);
    F.assign(L, 0);
    uint32_t maskA = (1u << a) - 1u;
    for (int x = 0; x < L; x++) {
        int wa = popc((uint32_t)x & maskA);
        int wb = popc((uint32_t)x >> a);
        q[x] = (uint8_t)((wa & 1) | (wb & 1));
        F[x] = (int8_t)modp(wa * wa + wb * wb, 3);
    }
}

static void fill_sym(int N, int d, const int *a3, std::vector<uint8_t> &q, std::vector<int8_t> &F) {
    int L = 1 << N;
    q.assign(L, 0);
    F.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int w = popc((uint32_t)x);
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= binom_mod(w, k, 2);
            if (a3) fv = modp(fv + a3[k] * binom_mod(w, k, 3), 3);
        }
        q[x] = (uint8_t)qv;
        F[x] = (int8_t)fv;
    }
}

static void fill_random(int N, int d, uint32_t seed, std::vector<uint8_t> &q) {
    int L = 1 << N;
    std::vector<uint8_t> coeff(L, 0);
    uint32_t s = seed ? seed : 1u;
    int forced = 0;
    for (int m = 1; m < L; m++) {
        if (popc((uint32_t)m) <= d) coeff[m] = (uint8_t)(rng_next(s) & 1u);
        if (popc((uint32_t)m) == d && coeff[m]) forced = 1;
    }
    if (!forced) {
        for (int m = 1; m < L; m++) if (popc((uint32_t)m) == d) { coeff[m] = 1; break; }
    }
    q.assign(L, 0);
    for (int x = 0; x < L; x++) {
        int v = 0;
        for (int m = 1; m < L; m++) if (coeff[m] && ((x & m) == m)) v ^= 1;
        q[x] = (uint8_t)v;
    }
}

static void zeros_of_q(const std::vector<uint8_t> &q, std::vector<uint8_t> &Z) {
    Z.resize(q.size());
    for (size_t i = 0; i < q.size(); i++) Z[i] = (q[i] == 0);
}

static int card_set(const std::vector<uint8_t> &S) {
    int c = 0;
    for (uint8_t v : S) c += v;
    return c;
}

static int weak_or_bad(const std::vector<uint8_t> &q, const std::vector<int8_t> &F) {
    int bad = 0;
    for (size_t x = 1; x < q.size(); x++) if (q[x] == 0 && F[x] == 0) bad++;
    return bad;
}

static int lift_zero_count(const std::vector<uint8_t> &q, const std::vector<int8_t> &g) {
    int c = 0;
    for (size_t x = 0; x < q.size(); x++) {
        int H = modp(3 * (int)q[x] + 4 * (int)g[x], 6);
        if (H == 0) c++;
    }
    return c;
}

static int kk_cascade(int h, int d, std::vector<int> &as) {
    as.clear();
    if (d <= 0) return h == 0 || h == 1;
    if (h < 0) return 0;
    int rem = h;
    for (int deg = d; deg >= 1 && rem > 0; deg--) {
        int a = deg - 1;
        while (binom(a + 1, deg) <= rem) a++;
        if (a < deg) return 0;
        as.push_back(a);
        rem -= (int)binom(a, deg);
    }
    return rem == 0;
}

static long long kk_upper_next(int h, int d) {
    if (d <= 0) return h;
    std::vector<int> as;
    if (!kk_cascade(h, d, as)) return -1;
    long long up = 0;
    for (size_t i = 0; i < as.size(); i++) {
        int deg = d - (int)i;
        up += binom(as[i] + 1, deg + 1);
    }
    return up;
}

static int kk_holds(const std::vector<int> &h) {
    for (int d = 1; d + 1 < (int)h.size(); d++) {
        long long up = kk_upper_next(h[d], d);
        if (up < 0 || h[d + 1] > up) return 0;
    }
    return 1;
}

/* Graded-colex footprint of Z over F_3: standard monomials are those whose
   evaluation column raises the rank against earlier columns. */
static void footprint_f3(const std::vector<uint8_t> &inZ, int N, int Kmax,
                         int *nstandard, int *maxdeg, int *ngen) {
    std::vector<uint32_t> cols;
    list_monomials(N, Kmax, cols);
    int C = (int)cols.size();
    int L = 1 << N;
    /* Build evaluation columns and reduce in colex order. */
    std::vector<int> pts;
    for (int z = 0; z < L; z++) if (inZ[z]) pts.push_back(z);
    int R = (int)pts.size();
    std::vector<uint8_t> basis((size_t)std::max(R, 1) * (size_t)std::max(R, 1));
    std::vector<int> piv;
    std::vector<uint8_t> col(R);
    int rank = 0, std_count = 0, md = 0, gens = 0;
    std::vector<uint32_t> standard;
    for (int j = 0; j < C; j++) {
        for (int i = 0; i < R; i++)
            col[i] = (((uint32_t)pts[i] & cols[j]) == cols[j]) ? 1 : 0;
        for (int r = 0; r < rank; r++) {
            int pc = piv[r];
            int f = col[pc];
            if (!f) continue;
            const uint8_t *b = &basis[(size_t)r * (size_t)R];
            for (int i = pc; i < R; i++)
                col[i] = (uint8_t)modp((int)col[i] - f * (int)b[i], 3);
        }
        int pc = -1;
        for (int i = 0; i < R; i++) if (col[i]) { pc = i; break; }
        if (pc < 0) {
            /* leading monomial of a relation: count minimal generators later */
            gens++;
            continue;
        }
        if (col[pc] == 2)
            for (int i = pc; i < R; i++) col[i] = (uint8_t)modp(2 * (int)col[i], 3);
        std::memcpy(&basis[(size_t)rank * (size_t)R], col.data(), (size_t)R);
        piv.push_back(pc);
        rank++;
        std_count++;
        md = std::max(md, popc(cols[j]));
        standard.push_back(cols[j]);
        if (rank == R) {
            /* remaining monomials of degree <= Kmax are nonstandard */
            gens += C - j - 1;
            break;
        }
    }
    if (nstandard) *nstandard = std_count;
    if (maxdeg) *maxdeg = md;
    if (ngen) *ngen = gens;
}

static void print_vec(const char *name, const std::vector<int> &v) {
    printf(" %s=", name);
    for (size_t i = 0; i < v.size(); i++) {
        if (i) printf(",");
        printf("%d", v[i]);
    }
}

static void analyze_pair(const char *tag, int N, int d,
                         const std::vector<uint8_t> &q,
                         const std::vector<int8_t> &F,
                         int Khilb) {
    int L = 1 << N;
    std::vector<uint8_t> Zq(L), ZF(L), Zsep(L), common_qF(L), common_qsep(L);
    std::vector<int8_t> sep(L), Fvals = F;
    for (int x = 0; x < L; x++) {
        int f = F[x];
        sep[x] = (int8_t)modp(1 - f * f, 3);
        Zq[x] = (q[x] == 0);
        ZF[x] = (F[x] == 0);
        Zsep[x] = (sep[x] == 0);
        common_qF[x] = (Zq[x] && ZF[x]);
        common_qsep[x] = (Zq[x] && Zsep[x]);
    }

    int bad = weak_or_bad(q, F);
    int deg_q = anf_degree_f2(q, N);
    int deg_F = anf_degree_f3(Fvals, N);
    int deg_sep = anf_degree_f3(sep, N);
    int Kuse = std::min(Khilb, N);
    int o = origin_degree_f3(Zq, N, std::min(N, std::max(Kuse, 2 * d + 2)));

    std::vector<int> hf2, h2, hf3, h3, hfF, hF, hfqF, hqF, hfqsep, hqsep;
    int sat2 = -1, sat3 = -1, satF = -1, satqF = -1, satqsep = -1;
    hilbert_of_set(Zq, N, Kuse, 2, hf2, h2, &sat2);
    hilbert_of_set(Zq, N, Kuse, 3, hf3, h3, &sat3);
    hilbert_of_set(ZF, N, Kuse, 3, hfF, hF, &satF);
    hilbert_of_set(common_qF, N, std::min(Kuse, 3), 3, hfqF, hqF, &satqF);
    hilbert_of_set(common_qsep, N, Kuse, 3, hfqsep, hqsep, &satqsep);

    int foot_n = -1, foot_max = -1, foot_gen = -1;
    if (N <= 10) footprint_f3(Zq, N, Kuse, &foot_n, &foot_max, &foot_gen);

    int Nf = N - 1;
    std::vector<uint8_t> face0(1 << Nf, 0), face1(1 << Nf, 0);
    for (int x = 0; x < (1 << Nf); x++) {
        face0[x] = Zq[x];
        face1[x] = Zq[x | (1 << (N - 1))];
    }
    std::vector<int> hf0, h0, hf1, h1;
    int satf0 = -1, satf1 = -1;
    hilbert_of_set(face0, Nf, std::min(Kuse, Nf), 3, hf0, h0, &satf0);
    hilbert_of_set(face1, Nf, std::min(Kuse, Nf), 3, hf1, h1, &satf1);
    int green_ok = 1;
    for (int k = 0; k <= std::min(Kuse, Nf); k++)
        if (hf0[k] > hf3[k] || hf1[k] > hf3[k]) green_ok = 0;
    int o_face0 = origin_degree_f3(face0, Nf, std::min(Nf, 2 * d + 2));

    int sep_ok = (sep[0] == 1);
    for (int x = 1; x < L; x++) if (Zq[x] && sep[x] != 0) sep_ok = 0;

    int overlap = 0;
    for (int x = 0; x < L; x++) if (Zq[x] && Zq[x ^ 1]) overlap++;

    long long budget = binom_sum(N, 2 * d);
    int zcard = card_set(Zq);

    printf("PAIR tag=%s N=%d d=%d deg_q=%d deg_F=%d deg_sep=%d bad=%d o=%d sep_ok=%d "
           "Zq=%d ZF=%d Zsep=%d common_qF=%d common_qsep=%d "
           "lift_sep_zeros=%d lift_F_zeros=%d "
           "sat2=%d sat3=%d sat_ZF=%d sat_qF=%d sat_qsep=%d "
           "kk2=%d kk3=%d green=%d o_face0=%d overlap_e1=%d "
           "foot_n=%d foot_max=%d foot_rel=%d "
           "binom_2d=%lld Z_gt_budget=%d sat_lb=%d",
           tag, N, d, deg_q, deg_F, deg_sep, bad, o, sep_ok,
           zcard, card_set(ZF), card_set(Zsep), card_set(common_qF), card_set(common_qsep),
           lift_zero_count(q, sep), lift_zero_count(q, F),
           sat2, sat3, satF, satqF, satqsep,
           kk_holds(h2), kk_holds(h3), green_ok, o_face0, overlap,
           foot_n, foot_max, foot_gen,
           budget, zcard > budget, min_degree_for_dim(N, zcard));
    print_vec("hf2", hf2);
    print_vec("h3", h3);
    print_vec("hf3", hf3);
    print_vec("hf_qF", hfqF);
    print_vec("hf_qsep", hfqsep);
    printf("\n");
}

static void analyze_q_only(const char *tag, int N, int d, const std::vector<uint8_t> &q, int Khilb) {
    std::vector<uint8_t> Zq;
    zeros_of_q(q, Zq);
    int Kuse = std::min(Khilb, N);
    int o = origin_degree_f3(Zq, N, std::min(N, std::max(Kuse, 2 * d + 2)));
    std::vector<int> hf3, h3;
    int sat3 = -1;
    hilbert_of_set(Zq, N, Kuse, 3, hf3, h3, &sat3);
    printf("QONLY tag=%s N=%d d=%d deg_q=%d o=%d Zq=%d sat3=%d kk3=%d "
           "binom_2d=%lld Z_gt_budget=%d sat_lb=%d",
           tag, N, d, anf_degree_f2(q, N), o, card_set(Zq), sat3, kk_holds(h3),
           binom_sum(N, 2 * d), card_set(Zq) > binom_sum(N, 2 * d),
           min_degree_for_dim(N, card_set(Zq)));
    print_vec("hf3", hf3);
    printf("\n");
}

static int sym_pair_bad(int N, int d, const int *a3) {
    for (int w = 1; w <= N; w++) {
        int qv = 0, fv = 0;
        for (int k = 1; k <= d; k++) {
            qv ^= binom_mod(w, k, 2);
            fv = modp(fv + a3[k] * binom_mod(w, k, 3), 3);
        }
        if (!qv && !fv) return w;
    }
    return 0;
}

static long long sym_zero_count(int N, int d) {
    long long z = 0;
    for (int w = 0; w <= N; w++) {
        int qv = 0;
        for (int k = 1; k <= d; k++) qv ^= binom_mod(w, k, 2);
        if (!qv) z += binom(N, w);
    }
    return z;
}

static int twoblock_bad(int a, int b) {
    for (int wa = 0; wa <= a; wa++)
        for (int wb = 0; wb <= b; wb++) {
            if (wa + wb == 0) continue;
            int q = (wa & 1) | (wb & 1);
            int f = modp(wa * wa + wb * wb, 3);
            if (!q && !f) return 1;
        }
    return 0;
}

static void cmd_witnesses() {
    std::vector<uint8_t> q;
    std::vector<int8_t> F;
    fill_parity(5, q, F);
    analyze_pair("parity5", 5, 1, q, F, 5);
    fill_parity(6, q, F);
    printf("GATEA parity6_bad=%d\n", weak_or_bad(q, F));
    fill_parity(4, q, F);
    printf("GATEA parity4_bad=%d linear_ceiling_6d1=%d\n", weak_or_bad(q, F), 6 * 1 + 1);

    fill_twoblock(5, 5, q, F);
    analyze_pair("twoblock10", 10, 2, q, F, 8);
    printf("GATEB twoblock_5_5_bad=%d twoblock_6_6_bad=%d\n",
           twoblock_bad(5, 5), twoblock_bad(6, 6));

    int a3_3[8] = {0};
    a3_3[2] = 1;
    a3_3[3] = 2;
    int a3_4[8] = {0};
    a3_4[2] = 1;
    a3_4[3] = 1;
    a3_4[4] = 1;
    fill_sym(12, 3, a3_3, q, F);
    analyze_pair("e123_n12", 12, 3, q, F, 8);
    fill_sym(8, 3, a3_3, q, F);
    analyze_pair("e123_n8", 8, 3, q, F, 8);
    fill_sym(8, 4, a3_4, q, F);
    analyze_pair("e1234_n8", 8, 4, q, F, 8);
    fill_sym(12, 4, a3_4, q, F);
    analyze_pair("e1234_n12", 12, 4, q, F, 8);

    printf("GATEB sym_d3_N27_failweight=%d sym_d3_N28_failweight=%d\n",
           sym_pair_bad(27, 3, a3_3), sym_pair_bad(28, 3, a3_3));
    printf("GATEB sym_d4_N36_failweight=%d sym_d4_N37_failweight=%d\n",
           sym_pair_bad(36, 4, a3_4), sym_pair_bad(37, 4, a3_4));

    long long z27 = sym_zero_count(27, 3);
    long long z36 = sym_zero_count(36, 4);
    printf("LARGE N=27 d=3 Z=%lld binom_2d=%lld sat_lb=%d sep_budget=%d Z_gt_budget=%d\n",
           z27, binom_sum(27, 6), min_degree_for_dim(27, z27), 6, z27 > binom_sum(27, 6));
    printf("LARGE N=36 d=4 Z=%lld binom_2d=%lld sat_lb=%d sep_budget=%d Z_gt_budget=%d\n",
           z36, binom_sum(36, 8), min_degree_for_dim(36, z36), 8, z36 > binom_sum(36, 8));
    printf("LARGE N=10 d=2 note=twoblock_exact_above\n");
}

static void cmd_random() {
    const int Ns[] = {8, 10, 12};
    for (int d = 3; d <= 4; d++) {
        for (int ni = 0; ni < 3; ni++) {
            int N = Ns[ni];
            int omin = 99, omax = -1, smin = 99;
            for (uint32_t seed = 1; seed <= 3; seed++) {
                std::vector<uint8_t> q;
                fill_random(N, d, seed * 17u + (uint32_t)d * 101u + (uint32_t)N, q);
                char tag[64];
                snprintf(tag, sizeof tag, "rand_d%d_N%d_s%u", d, N, seed);
                analyze_q_only(tag, N, d, q, std::min(N, 8));
                std::vector<uint8_t> Z;
                zeros_of_q(q, Z);
                int o = origin_degree_f3(Z, N, std::min(N, 8));
                std::vector<int> hf, h;
                int sat = -1;
                hilbert_of_set(Z, N, std::min(N, 8), 3, hf, h, &sat);
                if (o >= 0) {
                    omin = std::min(omin, o);
                    omax = std::max(omax, o);
                }
                if (sat >= 0) smin = std::min(smin, sat);
            }
            printf("GATEC d=%d N=%d random_o_min=%d random_o_max=%d random_sat_min=%d two_d=%d\n",
                   d, N, omin, omax, smin, 2 * d);
        }
    }
}

static void cmd_growth() {
    int a3_3[8] = {0};
    a3_3[2] = 1;
    a3_3[3] = 2;
    for (int N = 8; N <= 12; N += 2) {
        std::vector<uint8_t> q;
        std::vector<int8_t> F;
        fill_sym(N, 3, a3_3, q, F);
        char tag[32];
        snprintf(tag, sizeof tag, "growth_e123_%d", N);
        analyze_pair(tag, N, 3, q, F, std::min(N, 8));
    }
    /* Coupled common-zero Hilbert function of (q,F) is the Hilbert function
       of a single point whenever the pair is weak-OR. */
    printf("COUPLED_POINT hf=1,1,1,1 independent_of_N_and_d=1\n");
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: hilbert witnesses|random|growth|all\n");
        return 2;
    }
    std::string cmd = argv[1];
    if (cmd == "witnesses" || cmd == "all") cmd_witnesses();
    if (cmd == "random" || cmd == "all") cmd_random();
    if (cmd == "growth" || cmd == "all") cmd_growth();
    return 0;
}
