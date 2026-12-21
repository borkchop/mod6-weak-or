/* Fast census and dichotomy stress tests. 3-minute budget. */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>

static int popc(uint32_t x) { return __builtin_popcount(x); }

static void anf_eval_all(const uint8_t *anf, int N, uint8_t *val) {
    int L = 1 << N;
    memcpy(val, anf, (size_t)L);
    for (int i = 0; i < N; i++) {
        int bit = 1 << i;
        for (int m = 0; m < L; m++) if (m & bit) val[m] ^= val[m ^ bit];
    }
}

static int anf_degree(const uint8_t *anf, int N) {
    int L = 1 << N, d = 0;
    for (int m = 0; m < L; m++) if (anf[m]) d = std::max(d, popc((uint32_t)m));
    return d;
}

static uint32_t rng_step(uint32_t *s) {
    uint32_t x = *s;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    *s = x ? x : 1u;
    return *s;
}

static int origin_leq(const uint8_t *Z, int N, int K) {
    int L = 1 << N;
    std::vector<uint32_t> cols;
    for (uint32_t m = 1; m < (uint32_t)L; m++) if (popc(m) <= K) cols.push_back(m);
    int M = (int)cols.size();
    if (M > 4000) return -1;
    std::vector<int8_t> basis((size_t)(M + 1) * (M + 1), 0);
    std::vector<int> piv(M + 1, 0);
    int rank = 0, contradiction = 0;
    std::vector<int8_t> row(M + 1);
    auto insert = [&](int8_t *r) {
        if (contradiction) return;
        for (int i = 0; i < rank; i++) {
            int pc = piv[i];
            int factor = r[pc];
            if (!factor) continue;
            int8_t *b = &basis[(size_t)i * (M + 1)];
            if (factor == 1) {
                for (int j = pc; j <= M; j++) {
                    int t = r[j] - b[j]; if (t < 0) t += 3; r[j] = (int8_t)t;
                }
            } else {
                for (int j = pc; j <= M; j++) {
                    int t = r[j] + b[j]; if (t >= 3) t -= 3; r[j] = (int8_t)t;
                }
            }
        }
        int pc = -1;
        for (int j = 0; j < M; j++) if (r[j]) { pc = j; break; }
        if (pc < 0) { if (r[M]) contradiction = 1; return; }
        if (r[pc] == 2) for (int j = pc; j <= M; j++) r[j] = (int8_t)((2 * r[j]) % 3);
        for (int i = 0; i < rank; i++) {
            int8_t *b = &basis[(size_t)i * (M + 1)];
            int factor = b[pc];
            if (!factor) continue;
            if (factor == 1) {
                for (int j = pc; j <= M; j++) {
                    int t = b[j] - r[j]; if (t < 0) t += 3; b[j] = (int8_t)t;
                }
            } else {
                for (int j = pc; j <= M; j++) {
                    int t = b[j] + r[j]; if (t >= 3) t -= 3; b[j] = (int8_t)t;
                }
            }
        }
        memcpy(&basis[(size_t)rank * (M + 1)], r, (size_t)(M + 1));
        piv[rank++] = pc;
    };
    int any = 0;
    for (int z = 1; z < L; z++) if (Z[z]) { any = 1; break; }
    if (!any) return 1;
    if (K <= 0) return 0;
    for (int z = 1; z < L; z++) if (Z[z]) {
        for (int j = 0; j < M; j++) row[j] = (((uint32_t)z & cols[j]) == cols[j]) ? 1 : 0;
        row[M] = 2;
        insert(row.data());
        if (contradiction) return 0;
    }
    return 1;
}

static int origin_degree(const uint8_t *Z, int N, int Kmax) {
    for (int K = 0; K <= Kmax; K++) {
        int a = origin_leq(Z, N, K);
        if (a < 0) return -1;
        if (a == 1) return K;
    }
    return Kmax + 1;
}

static int quadratic_polar_rank(const uint8_t *anf, int N) {
    std::vector<uint32_t> row(N, 0);
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) if (i != j) {
            uint32_t m = (1u << i) | (1u << j);
            if (anf[m]) row[i] |= 1u << j;
        }
    int rank = 0;
    for (int col = 0; col < N; col++) {
        int piv = -1;
        for (int r = rank; r < N; r++) if ((row[r] >> col) & 1u) { piv = r; break; }
        if (piv < 0) continue;
        std::swap(row[rank], row[piv]);
        for (int r = 0; r < N; r++) if (r != rank && ((row[r] >> col) & 1u))
            row[r] ^= row[rank];
        rank++;
    }
    return rank;
}

static int greedy_zero_sub(const uint8_t *Z, int N) {
    int L = 1 << N;
    std::vector<uint32_t> basis;
    for (int v = 1; v < L; v++) {
        if (!Z[v]) continue;
        /* independent? */
        std::vector<uint32_t> tmp = basis;
        tmp.push_back((uint32_t)v);
        int k = (int)tmp.size(), lim = 1 << k, ok = 1, indep = 1;
        std::vector<uint8_t> seen(L, 0);
        for (int m = 0; m < lim; m++) {
            uint32_t w = 0;
            for (int i = 0; i < k; i++) if (m & (1 << i)) w ^= tmp[i];
            if (seen[w]) indep = 0;
            seen[w] = 1;
            if (!Z[w]) ok = 0;
        }
        if (ok && indep) basis.push_back((uint32_t)v);
    }
    return (int)basis.size();
}

static double polar_frac(const uint8_t *qval, int N, int d, int samples, uint32_t seed) {
    int L = 1 << N, nz = 0;
    std::vector<uint8_t> cur(L), nxt(L);
    for (int s = 0; s < samples; s++) {
        memcpy(cur.data(), qval, L);
        for (int t = 0; t < d; t++) {
            int h = (int)(rng_step(&seed) & (L - 1));
            if (!h) h = 1;
            for (int x = 0; x < L; x++) nxt[x] = cur[x] ^ cur[x ^ h];
            cur.swap(nxt);
        }
        if (cur[0]) nz++;
    }
    return (double)nz / samples;
}

static void census_n6_d2() {
    int N = 6, L = 1 << N, d = 2;
    std::vector<int> mons;
    for (int m = 1; m < L; m++) if (popc((uint32_t)m) <= d) mons.push_back(m);
    int nmon = (int)mons.size();
    int lim = 1 << nmon;
    int count = 0, min_o = 99, max_o = -1;
    int min_o_rankge4 = 99, cnt_rankge4 = 0;
    int min_o_rankle2 = 99, cnt_rankle2 = 0;
    int neither = 0, branchA = 0, branchB = 0;
    std::vector<uint8_t> anf(L), qval(L), Z(L);
    for (int mask = 1; mask < lim; mask++) {
        memset(anf.data(), 0, L);
        for (int i = 0; i < nmon; i++) if (mask & (1 << i)) anf[mons[i]] = 1;
        if (anf_degree(anf.data(), N) != 2) continue;
        anf_eval_all(anf.data(), N, qval.data());
        for (int x = 0; x < L; x++) Z[x] = qval[x] == 0;
        int o = origin_degree(Z.data(), N, N);
        int rk = quadratic_polar_rank(anf.data(), N);
        int sub = greedy_zero_sub(Z.data(), N);
        count++;
        min_o = std::min(min_o, o);
        max_o = std::max(max_o, o);
        if (rk >= 4) { cnt_rankge4++; min_o_rankge4 = std::min(min_o_rankge4, o); }
        if (rk <= 2) { cnt_rankle2++; min_o_rankle2 = std::min(min_o_rankle2, o); }
        int A = sub >= 2;
        /* evaluation fullness through K=2 is cheap; skip and use origin vs sub */
        if (A) branchA++;
        else neither++;
        (void)branchB;
    }
    printf("census N=6 d=2 count=%d min_o=%d max_o=%d rank>=4 count=%d min_o=%d "
           "rank<=2 count=%d min_o=%d greedy_sub>=2 count=%d greedy_sub<2 count=%d\n",
           count, min_o, max_o, cnt_rankge4, cnt_rankge4 ? min_o_rankge4 : -1,
           cnt_rankle2, cnt_rankle2 ? min_o_rankle2 : -1, branchA, neither);
}

static void sample_search(int N, int d, int trials, uint32_t seed0) {
    int L = 1 << N;
    int min_o = 99, max_o = -1;
    int min_o_high = 99, high = 0;
    int min_o_lowsub = 99, lowsub = 0;
    int neither_and_small_o = 0;
    std::vector<uint8_t> anf(L), qval(L), Z(L);
    uint32_t seed = seed0;
    int got = 0;
    while (got < trials) {
        memset(anf.data(), 0, L);
        for (int m = 1; m < L; m++) if (popc((uint32_t)m) <= d) anf[m] = rng_step(&seed) & 1;
        if (anf_degree(anf.data(), N) != d) continue;
        got++;
        anf_eval_all(anf.data(), N, qval.data());
        for (int x = 0; x < L; x++) Z[x] = qval[x] == 0;
        int o = origin_degree(Z.data(), N, std::min(N, 6));
        int sub = greedy_zero_sub(Z.data(), N);
        double frac = polar_frac(qval.data(), N, d, 48, seed + got);
        min_o = std::min(min_o, o);
        max_o = std::max(max_o, o);
        if (frac >= 0.25) { high++; min_o_high = std::min(min_o_high, o); }
        if (sub <= 2) { lowsub++; min_o_lowsub = std::min(min_o_lowsub, o); }
        int Klog = 0; while ((1 << Klog) < N) Klog++;
        if (sub < std::max(2, (N + 2) / 3) && o <= Klog) neither_and_small_o++;
    }
    printf("sample N=%d d=%d trials=%d min_o=%d max_o=%d highrank=%d min_o_high=%d "
           "lowsub=%d min_o_lowsub=%d small_sub_and_origin_le_log=%d\n",
           N, d, trials, min_o, max_o, high, high ? min_o_high : -1,
           lowsub, lowsub ? min_o_lowsub : -1, neither_and_small_o);
}

/* Iterated derivative regularization: pick h maximizing a crude rank drop,
   restrict to the hyperplane D_h q = 0 or 1, recurse d times, report the
   dimension of the resulting affine piece inside Z(q) if the restricted q is 0. */
static void regularize_once(const char *name, uint8_t *anf, int N) {
    int L = 1 << N;
    std::vector<uint8_t> qval(L), Z(L);
    anf_eval_all(anf, N, qval.data());
    for (int x = 0; x < L; x++) Z[x] = qval[x] == 0;
    int d0 = anf_degree(anf, N);
    int best_h = 1, best_score = -1;
    std::vector<uint8_t> der(L);
    for (int h = 1; h < L; h++) {
        int zeros = 0;
        for (int x = 0; x < L; x++) {
            der[x] = qval[x] ^ qval[x ^ h];
            zeros += der[x] == 0;
        }
        /* prefer a derivative that is biased (low rank proxy) */
        int score = zeros > L - zeros ? zeros : L - zeros;
        if (score > best_score) { best_score = score; best_h = h; }
    }
    /* On the set D_h q = 0, q(x)=q(x+h). Count zeros of q there. */
    int agree_zero = 0, agree = 0;
    for (int x = 0; x < L; x++) if ((qval[x] ^ qval[x ^ best_h]) == 0) {
        agree++;
        if (qval[x] == 0) agree_zero++;
    }
    printf("regularize name=%s N=%d deg=%d best_h=%d deriv_bias_count=%d "
           "agree=%d agree_and_q0=%d origin=%d greedy_sub=%d\n",
           name, N, d0, best_h, best_score, agree, agree_zero,
           origin_degree(Z.data(), N, std::min(N, 6)), greedy_zero_sub(Z.data(), N));
}

int main() {
    census_n6_d2();
    sample_search(8, 3, 300, 1);
    sample_search(8, 4, 300, 2);
    sample_search(10, 3, 150, 3);
    sample_search(10, 4, 150, 4);

    /* Named adversaries */
    for (int N : {10, 12}) {
        int L = 1 << N;
        std::vector<uint8_t> anf(L, 0);
        for (int i = 0; i < N; i++) anf[1 << i] = 1;
        for (int m = 0; m < L; m++) if (popc((uint32_t)m) == 4) anf[m] = 1;
        regularize_once("e1e4", anf.data(), N);
        memset(anf.data(), 0, L);
        for (int k = 1; k <= 3; k++)
            for (int m = 0; m < L; m++) if (popc((uint32_t)m) == k) anf[m] = 1;
        regularize_once("e1e2e3", anf.data(), N);
        memset(anf.data(), 0, L);
        for (int i = 0; i + 1 < N; i += 2) anf[(1 << i) | (1 << (i + 1))] = 1;
        regularize_once("dickson_quad", anf.data(), N);
        memset(anf.data(), 0, L);
        for (int i = 0; i < N; i++) anf[1 << i] = 1;
        for (int i = 0; i + 2 < N; i++)
            anf[(1 << i) | (1 << (i + 1)) | (1 << (i + 2))] = 1;
        regularize_once("dickson_cubic", anf.data(), N);
    }
    printf("CENSUS_DONE\n");
    return 0;
}
