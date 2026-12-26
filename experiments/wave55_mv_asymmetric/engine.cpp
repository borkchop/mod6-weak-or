/* Wave 55: asymmetric / CRT / S-restricted Z/6Z matching-vector search.
 *
 * Compile:
 *   g++ -O3 -march=native -std=c++17 -fopenmp -o engine engine.cpp
 *
 * Modes:
 *   count N
 *   exact N SMASK TIMELIMIT_MS OUT
 *   exact_alpha N SMASK UMASK VMASK TIMELIMIT_MS OUT
 *   greedy N SMASK RESTARTS SEED UMASK VMASK OUT
 *   anneal N SMASK STEPS SEED UMASK VMASK IN OUT
 *   insert N SMASK IN OUT
 *   pool N SMASK UMASK VMASK TIMELIMIT_MS OUT
 *   check FILE SMASK
 *
 * SMASK bit r (r=1..5) set means residue r is allowed off-diagonal.
 * Full S = {1,2,3,4,5} is SMASK 62.
 * Alphabet masks: bit k set means coordinate value k is allowed.
 * Full alphabet is 63.
 *
 * Family file:
 *   n M
 *   M lines of n left coordinates
 *   M lines of n right coordinates
 */
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static const int MAXN = 9;
static const int MAXM = 8192;

static int NDIM = 0, NVEC = 0, SMASK = 62, UMASK = 63, VMASK = 63;
static uint8_t COORD[10077696][MAXN]; /* 6^9 */
static int POW6[MAXN + 1];

static inline int now_ms() {
    using clock = chrono::steady_clock;
    static const auto t0 = clock::now();
    return (int)chrono::duration_cast<chrono::milliseconds>(clock::now() - t0).count();
}

static uint64_t rng_state = 1;
static uint64_t rng_u64() {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}
static int rng_int(int m) { return m <= 0 ? 0 : (int)(rng_u64() % (uint64_t)m); }

static void decode(int idx, uint8_t *v) {
    for (int i = 0; i < NDIM; ++i) {
        v[i] = (uint8_t)(idx % 6);
        idx /= 6;
    }
}

static int encode_u8(const uint8_t *v) {
    int idx = 0, p = 1;
    for (int i = 0; i < NDIM; ++i) {
        idx += v[i] * p;
        p *= 6;
    }
    return idx;
}

static inline int ip_idx(int a, int b) {
    int s = 0;
    const uint8_t *ua = COORD[a];
    const uint8_t *vb = COORD[b];
    for (int i = 0; i < NDIM; ++i) s += ua[i] * vb[i];
    return s % 6;
}

static inline int allowed_off(int r) { return r != 0 && ((SMASK >> r) & 1); }

static int in_mask_coords(int idx, int mask) {
    const uint8_t *c = COORD[idx];
    for (int i = 0; i < NDIM; ++i)
        if (((mask >> c[i]) & 1) == 0) return 0;
    return 1;
}

static void setup(int n, int smask, int umask = 63, int vmask = 63) {
    if (n < 1 || n > MAXN) {
        fprintf(stderr, "n must be in 1..%d for exhaustive pools\n", MAXN);
        exit(1);
    }
    NDIM = n;
    SMASK = smask;
    UMASK = umask;
    VMASK = vmask;
    POW6[0] = 1;
    for (int i = 1; i <= n; ++i) POW6[i] = POW6[i - 1] * 6;
    NVEC = POW6[n];
    for (int i = 0; i < NVEC; ++i) decode(i, COORD[i]);
}

static int load_family(const char *path, int *n, int *M, vector<int> &Uraw, vector<int> &Vraw) {
    FILE *fp = fopen(path, "r");
    if (!fp) return 0;
    if (fscanf(fp, "%d %d", n, M) != 2) {
        fclose(fp);
        return 0;
    }
    Uraw.assign((*M) * (*n), 0);
    Vraw.assign((*M) * (*n), 0);
    for (int i = 0; i < *M; ++i)
        for (int k = 0; k < *n; ++k)
            if (fscanf(fp, "%d", &Uraw[i * (*n) + k]) != 1) {
                fclose(fp);
                return 0;
            }
    for (int i = 0; i < *M; ++i)
        for (int k = 0; k < *n; ++k)
            if (fscanf(fp, "%d", &Vraw[i * (*n) + k]) != 1) {
                fclose(fp);
                return 0;
            }
    fclose(fp);
    return 1;
}

static void save_family_idx(const char *path, int M, const int *U, const int *V) {
    if (!path || M <= 0) return;
    FILE *fp = fopen(path, "w");
    fprintf(fp, "%d %d\n", NDIM, M);
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < NDIM; ++k)
            fprintf(fp, "%d%c", COORD[U[i]][k], k + 1 == NDIM ? '\n' : ' ');
    }
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < NDIM; ++k)
            fprintf(fp, "%d%c", COORD[V[i]][k], k + 1 == NDIM ? '\n' : ' ');
    }
    fclose(fp);
}

static int family_from_file(const char *path, int *M, vector<int> &U, vector<int> &V) {
    int n, m;
    vector<int> Ur, Vr;
    if (!load_family(path, &n, &m, Ur, Vr)) return 0;
    if (n != NDIM || m > MAXM) return 0;
    *M = m;
    U.resize(m);
    V.resize(m);
    for (int i = 0; i < m; ++i) {
        uint8_t a[MAXN], b[MAXN];
        for (int k = 0; k < n; ++k) {
            a[k] = (uint8_t)Ur[i * n + k];
            b[k] = (uint8_t)Vr[i * n + k];
        }
        U[i] = encode_u8(a);
        V[i] = encode_u8(b);
    }
    return 1;
}

static int check_idx(int M, const int *U, const int *V) {
    if (M <= 0) return 0;
    for (int i = 0; i < M; ++i) {
        if (U[i] <= 0 || V[i] <= 0 || U[i] >= NVEC || V[i] >= NVEC) return 0;
        if (ip_idx(U[i], V[i]) != 0) return 0;
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            if (U[i] == U[j] || V[i] == V[j]) return 0;
            if (!allowed_off(ip_idx(U[i], V[j]))) return 0;
        }
    }
    return 1;
}

static int run_count(int n) {
    setup(n, 62);
    long long iso = 0, pairs = 0;
    for (int u = 1; u < NVEC; ++u) {
        int self = 1;
        int s = 0;
        for (int i = 0; i < NDIM; ++i) s += COORD[u][i] * COORD[u][i];
        if (s % 6 == 0) iso++;
        (void)self;
        for (int v = 1; v < NVEC; ++v)
            if (ip_idx(u, v) == 0) pairs++;
    }
    printf("COUNT n=%d N=%d isotropic_nonzero=%lld isotropic_pairs=%lld\n", n, NVEC, iso, pairs);
    return 0;
}

/* ---------- greedy ---------- */
static int greedy_once(vector<int> &U, vector<int> &V, int maxM) {
    U.clear();
    V.clear();
    vector<int> u_conflict(NVEC, 0), v_conflict(NVEC, 0);
    vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
    vector<int> order;
    order.reserve(NVEC);
    for (int u = 1; u < NVEC; ++u)
        if (in_mask_coords(u, UMASK)) order.push_back(u);
    for (int i = (int)order.size() - 1; i > 0; --i) {
        int j = rng_int(i + 1);
        swap(order[i], order[j]);
    }
    int M = 0;
    for (int t = 0; t < (int)order.size() && M < maxM; ++t) {
        int u = order[t];
        if (usedU[u] || v_conflict[u]) continue;
        int chosen = -1;
        int start = rng_int(NVEC);
        for (int s = 0; s < NVEC; ++s) {
            int v = 1 + (start + s) % (NVEC - 1);
            if (usedV[v] || u_conflict[v]) continue;
            if (!in_mask_coords(v, VMASK)) continue;
            if (ip_idx(u, v) != 0) continue;
            chosen = v;
            break;
        }
        if (chosen < 0) continue;
        U.push_back(u);
        V.push_back(chosen);
        usedU[u] = 1;
        usedV[chosen] = 1;
        for (int x = 1; x < NVEC; ++x) {
            if (!allowed_off(ip_idx(u, x))) u_conflict[x]++;
            if (!allowed_off(ip_idx(x, chosen))) v_conflict[x]++;
        }
        M++;
    }
    return M;
}

static int run_greedy(int n, int smask, int restarts, uint64_t seed, int umask, int vmask,
                      const char *out) {
    setup(n, smask, umask, vmask);
    int best = 0;
    vector<int> bU, bV;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        vector<int> U, V;
#ifdef _OPENMP
#pragma omp for schedule(dynamic)
#endif
        for (int r = 0; r < restarts; ++r) {
#ifdef _OPENMP
            rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(r + 1) +
                        (uint64_t)omp_get_thread_num();
#else
            rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(r + 1);
#endif
            if (!rng_state) rng_state = 1;
            int M = greedy_once(U, V, MAXM);
            if (M && check_idx(M, U.data(), V.data())) {
#ifdef _OPENMP
#pragma omp critical
#endif
                {
                    if (M > best) {
                        best = M;
                        bU = U;
                        bV = V;
                    }
                }
            }
        }
    }
    if (out && best) save_family_idx(out, best, bU.data(), bV.data());
    printf("GREEDY n=%d smask=%d umask=%d vmask=%d restarts=%d M=%d verified=%d\n", n, smask,
           umask, vmask, restarts, best, best ? check_idx(best, bU.data(), bV.data()) : 0);
    return 0;
}

/* ---------- insertion ---------- */
static int compatible_add(int M, const vector<int> &U, const vector<int> &V, int u, int v) {
    if (u <= 0 || v <= 0) return 0;
    if (!in_mask_coords(u, UMASK) || !in_mask_coords(v, VMASK)) return 0;
    if (ip_idx(u, v) != 0) return 0;
    for (int i = 0; i < M; ++i) {
        if (U[i] == u || V[i] == v) return 0;
        if (!allowed_off(ip_idx(u, V[i]))) return 0;
        if (!allowed_off(ip_idx(U[i], v))) return 0;
    }
    return 1;
}

static int try_insert_all(vector<int> &U, vector<int> &V) {
    int M = (int)U.size();
    vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
    for (int i = 0; i < M; ++i) {
        usedU[U[i]] = 1;
        usedV[V[i]] = 1;
    }
    int added = 0;
    int changed = 1;
    while (changed && M < MAXM) {
        changed = 0;
        vector<char> u_ok(NVEC, 0), v_ok(NVEC, 0);
        for (int u = 1; u < NVEC; ++u) {
            if (usedU[u] || !in_mask_coords(u, UMASK)) continue;
            int ok = 1;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(u, V[i]))) {
                    ok = 0;
                    break;
                }
            u_ok[u] = ok;
        }
        for (int v = 1; v < NVEC; ++v) {
            if (usedV[v] || !in_mask_coords(v, VMASK)) continue;
            int ok = 1;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(U[i], v))) {
                    ok = 0;
                    break;
                }
            v_ok[v] = ok;
        }
        for (int u = 1; u < NVEC && M < MAXM; ++u) {
            if (!u_ok[u]) continue;
            for (int v = 1; v < NVEC; ++v) {
                if (!v_ok[v]) continue;
                if (ip_idx(u, v) != 0) continue;
                U.push_back(u);
                V.push_back(v);
                usedU[u] = 1;
                usedV[v] = 1;
                M++;
                added++;
                changed = 1;
                break;
            }
            if (changed) break;
        }
    }
    return added;
}

static int run_insert(int n, int smask, const char *in, const char *out) {
    setup(n, smask);
    vector<int> U, V;
    int M = 0;
    if (!family_from_file(in, &M, U, V)) {
        fprintf(stderr, "failed to load %s\n", in);
        return 1;
    }
    int added = try_insert_all(U, V);
    M = (int)U.size();
    if (out) save_family_idx(out, M, U.data(), V.data());
    printf("INSERT n=%d smask=%d added=%d M=%d verified=%d\n", n, smask, added, M,
           check_idx(M, U.data(), V.data()));
    return 0;
}

/* ---------- anneal / ruin-recreate ---------- */
static int recreate(vector<int> &U, vector<int> &V, int maxM, int trials) {
    int M = (int)U.size();
    vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
    for (int i = 0; i < M; ++i) {
        usedU[U[i]] = 1;
        usedV[V[i]] = 1;
    }
    int added = 0;
    for (int t = 0; t < trials && M < maxM; ++t) {
        int u = 1 + rng_int(NVEC - 1);
        int v = 1 + rng_int(NVEC - 1);
        if (usedU[u] || usedV[v]) continue;
        if (!compatible_add(M, U, V, u, v)) continue;
        U.push_back(u);
        V.push_back(v);
        usedU[u] = 1;
        usedV[v] = 1;
        M++;
        added++;
    }
    return added;
}

static int run_anneal(int n, int smask, int steps, uint64_t seed, int umask, int vmask,
                      const char *in, const char *out) {
    setup(n, smask, umask, vmask);
    rng_state = seed ? seed : 1;
    vector<int> U, V;
    int M = 0;
    if (in && in[0] && family_from_file(in, &M, U, V)) {
        try_insert_all(U, V);
    } else {
        greedy_once(U, V, MAXM);
        try_insert_all(U, V);
    }
    vector<int> bestU = U, bestV = V;
    int best = (int)U.size();
    for (int step = 0; step < steps; ++step) {
        if (U.empty()) {
            greedy_once(U, V, MAXM);
            try_insert_all(U, V);
        }
        /* Ruin: drop a random subset, sometimes a large fraction to escape
           insertion-maximal local optima. */
        int drop;
        if (rng_int(3) == 0)
            drop = max(1, (int)U.size() / 3 + rng_int(max(1, (int)U.size() / 3)));
        else
            drop = 1 + rng_int(max(1, (int)U.size() / 6));
        for (int d = 0; d < drop && !U.empty(); ++d) {
            int i = rng_int((int)U.size());
            U.erase(U.begin() + i);
            V.erase(V.begin() + i);
        }
        /* Occasional coordinate mutation of a surviving pair. */
        if (!U.empty() && rng_int(3) == 0) {
            int i = rng_int((int)U.size());
            int u = U[i], v = V[i];
            U.erase(U.begin() + i);
            V.erase(V.begin() + i);
            uint8_t cu[MAXN], cv[MAXN];
            memcpy(cu, COORD[u], NDIM);
            memcpy(cv, COORD[v], NDIM);
            cu[rng_int(NDIM)] = (uint8_t)rng_int(6);
            cv[rng_int(NDIM)] = (uint8_t)rng_int(6);
            int nu = encode_u8(cu), nv = encode_u8(cv);
            if (compatible_add((int)U.size(), U, V, nu, nv)) {
                U.push_back(nu);
                V.push_back(nv);
            }
        }
        {
            int trials = 20000 + 8 * NVEC;
            if (trials > 250000) trials = 250000;
            recreate(U, V, MAXM, trials);
        }
        try_insert_all(U, V);
        if ((int)U.size() > best && check_idx((int)U.size(), U.data(), V.data())) {
            best = (int)U.size();
            bestU = U;
            bestV = V;
        } else if ((int)U.size() * 10 < best * 7) {
            U = bestU;
            V = bestV;
        }
    }
    if (out && best) save_family_idx(out, best, bestU.data(), bestV.data());
    printf("ANNEAL n=%d smask=%d umask=%d vmask=%d steps=%d M=%d verified=%d\n", n, smask, umask,
           vmask, steps, best, best ? check_idx(best, bestU.data(), bestV.data()) : 0);
    return 0;
}

/* ---------- exact / pool clique ---------- */
struct CliqueSearch {
    int N = 0;
    int words = 0;
    vector<int> PU, PV;
    vector<uint64_t> adj; /* N * words */
    vector<int> best;
    vector<int> cur;
    int tlimit = 0;
    int t0 = 0;
    int timed_out = 0;
    long long nodes = 0;

    inline uint64_t *row(int i) { return &adj[(size_t)i * words]; }
    inline const uint64_t *row(int i) const { return &adj[(size_t)i * words]; }

    int bit_count_and(const uint64_t *a, const uint64_t *b) const {
        int c = 0;
        for (int w = 0; w < words; ++w) c += __builtin_popcountll(a[w] & b[w]);
        return c;
    }
    int bit_count(const uint64_t *a) const {
        int c = 0;
        for (int w = 0; w < words; ++w) c += __builtin_popcountll(a[w]);
        return c;
    }
    int empty(const uint64_t *a) const {
        for (int w = 0; w < words; ++w)
            if (a[w]) return 0;
        return 1;
    }

    void greedy_lb() {
        vector<int> order(N);
        for (int i = 0; i < N; ++i) order[i] = i;
        sort(order.begin(), order.end(), [&](int i, int j) {
            return bit_count(row(i)) > bit_count(row(j));
        });
        vector<int> clique;
        vector<uint64_t> cand(words, ~0ULL);
        if (N % 64) cand[words - 1] = (N % 64 == 0) ? ~0ULL : ((1ULL << (N % 64)) - 1);
        for (int idx : order) {
            if (((cand[idx >> 6] >> (idx & 63)) & 1ULL) == 0) continue;
            clique.push_back(idx);
            const uint64_t *r = row(idx);
            for (int w = 0; w < words; ++w) cand[w] &= r[w];
        }
        if ((int)clique.size() > (int)best.size()) best = clique;
    }

    /* Greedy coloring of P: returns vertices in color order and color numbers. */
    int color_sort(const vector<uint64_t> &P, vector<int> &order, vector<int> &color) {
        order.clear();
        color.clear();
        vector<int> verts;
        verts.reserve(bit_count(P.data()));
        for (int w = 0; w < words; ++w) {
            uint64_t bits = P[w];
            while (bits) {
                int b = __builtin_ctzll(bits);
                int v = (w << 6) + b;
                bits &= bits - 1;
                if (v < N) verts.push_back(v);
            }
        }
        vector<char> left(N, 0);
        for (int v : verts) left[v] = 1;
        int remaining = (int)verts.size();
        int c = 0;
        while (remaining) {
            ++c;
            vector<uint64_t> forbidden(words, 0);
            for (int v : verts) {
                if (!left[v]) continue;
                if ((forbidden[v >> 6] >> (v & 63)) & 1ULL) continue;
                left[v] = 0;
                --remaining;
                order.push_back(v);
                color.push_back(c);
                const uint64_t *rv = row(v);
                for (int w = 0; w < words; ++w) forbidden[w] |= rv[w];
            }
        }
        return c;
    }

    void expand(vector<uint64_t> P, vector<uint64_t> X) {
        if (timed_out) return;
        if ((++nodes & 4095) == 0 && tlimit > 0 && now_ms() - t0 > tlimit) {
            timed_out = 1;
            return;
        }
        if (empty(P.data()) && empty(X.data())) {
            if ((int)cur.size() > (int)best.size()) best = cur;
            return;
        }
        int pc = bit_count(P.data());
        if ((int)cur.size() + pc <= (int)best.size()) return;

        vector<int> order, color;
        int ncolors = color_sort(P, order, color);
        if ((int)cur.size() + ncolors <= (int)best.size()) return;

        /* Branch high colors first. */
        for (int i = (int)order.size() - 1; i >= 0; --i) {
            int v = order[i];
            if ((int)cur.size() + color[i] <= (int)best.size()) return;
            if (((P[v >> 6] >> (v & 63)) & 1ULL) == 0) continue;
            cur.push_back(v);
            vector<uint64_t> P2(words), X2(words);
            const uint64_t *rv = row(v);
            for (int k = 0; k < words; ++k) {
                P2[k] = P[k] & rv[k];
                X2[k] = X[k] & rv[k];
            }
            expand(P2, X2);
            cur.pop_back();
            P[v >> 6] &= ~(1ULL << (v & 63));
            X[v >> 6] |= 1ULL << (v & 63);
            if (timed_out) return;
        }
        (void)X;
    }

    void run(int limit_ms) {
        tlimit = limit_ms;
        t0 = now_ms();
        greedy_lb();
        vector<uint64_t> P(words, ~0ULL), X(words, 0);
        if (N % 64) P[words - 1] = (1ULL << (N % 64)) - 1;
        /* Drop isolated vertices from P to shrink the root. */
        expand(P, X);
    }
};

static int build_pairs(vector<int> &PU, vector<int> &PV) {
    PU.clear();
    PV.clear();
    for (int u = 1; u < NVEC; ++u) {
        if (!in_mask_coords(u, UMASK)) continue;
        for (int v = 1; v < NVEC; ++v) {
            if (!in_mask_coords(v, VMASK)) continue;
            if (ip_idx(u, v) == 0) {
                PU.push_back(u);
                PV.push_back(v);
            }
        }
    }
    return (int)PU.size();
}

static int pairs_compatible(int u1, int v1, int u2, int v2) {
    if (u1 == u2 || v1 == v2) return 0;
    int a = ip_idx(u1, v2);
    int b = ip_idx(u2, v1);
    return allowed_off(a) && allowed_off(b);
}

static int run_exact_like(int n, int smask, int umask, int vmask, int tlimit, const char *out,
                          const char *tag) {
    setup(n, smask, umask, vmask);
    CliqueSearch cs;
    int np = build_pairs(cs.PU, cs.PV);
    cs.N = np;
    cs.words = (np + 63) / 64;
    fprintf(stderr, "%s n=%d pairs=%d words=%d\n", tag, n, np, cs.words);
    if (np == 0) {
        printf("%s n=%d M=0 exact=1 timeout=0\n", tag, n);
        return 0;
    }
    if ((long long)np * cs.words * 8 > 1500LL * 1000 * 1000) {
        fprintf(stderr, "adjacency too large (%lld bytes)\n", (long long)np * cs.words * 8);
        return 1;
    }
    cs.adj.assign((size_t)np * cs.words, 0);
    for (int i = 0; i < np; ++i) {
        uint64_t *ri = cs.row(i);
        for (int j = i + 1; j < np; ++j) {
            if (pairs_compatible(cs.PU[i], cs.PV[i], cs.PU[j], cs.PV[j])) {
                ri[j >> 6] |= 1ULL << (j & 63);
                cs.row(j)[i >> 6] |= 1ULL << (i & 63);
            }
        }
        if ((i & 1023) == 0 && tlimit > 0 && now_ms() > tlimit) {
            fprintf(stderr, "timeout during adjacency build at i=%d\n", i);
            printf("%s n=%d M=0 exact=0 timeout=1\n", tag, n);
            return 0;
        }
    }
    cs.run(tlimit);
    int M = (int)cs.best.size();
    vector<int> U(M), V(M);
    for (int i = 0; i < M; ++i) {
        U[i] = cs.PU[cs.best[i]];
        V[i] = cs.PV[cs.best[i]];
    }
    int ver = M ? check_idx(M, U.data(), V.data()) : 0;
    if (out && M) save_family_idx(out, M, U.data(), V.data());
    printf("%s n=%d smask=%d umask=%d vmask=%d pairs=%d M=%d verified=%d exact=%d timeout=%d nodes=%lld\n",
           tag, n, smask, umask, vmask, np, M, ver, cs.timed_out ? 0 : 1, cs.timed_out, cs.nodes);
    return 0;
}

/* Min-conflicts walk: add a low-conflict isotropic pair, delete the pairs it
 * hits, and keep the largest verified family. */
static int conflict_count(int M, const vector<int> &U, const vector<int> &V, int u, int v,
                          vector<int> &hits) {
    hits.clear();
    if (ip_idx(u, v) != 0) return 1 << 20;
    for (int i = 0; i < M; ++i) {
        if (U[i] == u || V[i] == v || !allowed_off(ip_idx(u, V[i])) ||
            !allowed_off(ip_idx(U[i], v)))
            hits.push_back(i);
    }
    return (int)hits.size();
}

static void delete_indices(vector<int> &U, vector<int> &V, vector<int> hits) {
    sort(hits.begin(), hits.end());
    hits.erase(unique(hits.begin(), hits.end()), hits.end());
    for (int k = (int)hits.size() - 1; k >= 0; --k) {
        int i = hits[k];
        U.erase(U.begin() + i);
        V.erase(V.begin() + i);
    }
}

static int run_walk(int n, int smask, int steps, uint64_t seed, const char *in, const char *out) {
    setup(n, smask);
    rng_state = seed ? seed : 1;
    vector<int> U, V;
    int M = 0;
    if (in && in[0] && family_from_file(in, &M, U, V)) {
        try_insert_all(U, V);
    } else {
        greedy_once(U, V, MAXM);
        try_insert_all(U, V);
    }
    vector<int> bestU = U, bestV = V;
    int best = (int)U.size();
    vector<int> hits;
    for (int step = 0; step < steps; ++step) {
        int u = 1 + rng_int(NVEC - 1);
        int best_v = -1, best_c = 1 << 20;
        int samples = min(NVEC - 1, 64 + NDIM * 32);
        for (int s = 0; s < samples; ++s) {
            int v = 1 + rng_int(NVEC - 1);
            int c = conflict_count((int)U.size(), U, V, u, v, hits);
            if (c < best_c) {
                best_c = c;
                best_v = v;
                if (c == 0) break;
            }
        }
        if (best_v < 0) continue;
        conflict_count((int)U.size(), U, V, u, best_v, hits);
        if (best_c == 0) {
            U.push_back(u);
            V.push_back(best_v);
        } else if (best_c <= 2 || rng_int(20) == 0) {
            delete_indices(U, V, hits);
            /* After deletion the candidate may still collide with a remaining
             * identical vector; skip if so. */
            int ok = 1;
            for (int i = 0; i < (int)U.size(); ++i)
                if (U[i] == u || V[i] == best_v) ok = 0;
            if (ok && ip_idx(u, best_v) == 0) {
                U.push_back(u);
                V.push_back(best_v);
            }
        }
        if ((step & 63) == 0) try_insert_all(U, V);
        if ((int)U.size() > best && check_idx((int)U.size(), U.data(), V.data())) {
            best = (int)U.size();
            bestU = U;
            bestV = V;
        }
        if ((int)U.size() + 8 < best && rng_int(4) == 0) {
            U = bestU;
            V = bestV;
        }
    }
    try_insert_all(bestU, bestV);
    best = (int)bestU.size();
    if (out && best) save_family_idx(out, best, bestU.data(), bestV.data());
    printf("WALK n=%d smask=%d steps=%d M=%d verified=%d\n", n, smask, steps, best,
           best ? check_idx(best, bestU.data(), bestV.data()) : 0);
    return 0;
}

static int run_check(const char *path, int smask) {
    int n, M;
    vector<int> Ur, Vr;
    if (!load_family(path, &n, &M, Ur, Vr)) {
        fprintf(stderr, "failed to load %s\n", path);
        return 1;
    }
    if (n <= MAXN) setup(n, smask);
    else {
        /* Fall back to raw modular arithmetic without the table. */
        int bad = 0;
        for (int i = 0; i < M; ++i) {
            int diag = 0;
            for (int k = 0; k < n; ++k) diag += Ur[i * n + k] * Vr[i * n + k];
            if (diag % 6) bad = 1;
            for (int j = 0; j < M; ++j) {
                if (i == j) continue;
                int s = 0;
                for (int k = 0; k < n; ++k) s += Ur[i * n + k] * Vr[j * n + k];
                int r = s % 6;
                if (!allowed_off(r)) bad = 1;
            }
        }
        printf("CHECK file=%s n=%d M=%d smask=%d ok=%d\n", path, n, M, smask, bad ? 0 : 1);
        return bad ? 1 : 0;
    }
    vector<int> U(M), V(M);
    int MM = 0;
    family_from_file(path, &MM, U, V);
    int ok = check_idx(MM, U.data(), V.data());
    printf("CHECK file=%s n=%d M=%d smask=%d ok=%d\n", path, n, MM, smask, ok);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine MODE ...\n");
        return 1;
    }
    string mode = argv[1];
    if (mode == "count" && argc >= 3) return run_count(atoi(argv[2]));
    if (mode == "exact" && argc >= 6)
        return run_exact_like(atoi(argv[2]), atoi(argv[3]), 63, 63, atoi(argv[4]), argv[5], "EXACT");
    if (mode == "exact_alpha" && argc >= 8)
        return run_exact_like(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
                              atoi(argv[6]), argv[7], "EXACT_ALPHA");
    if (mode == "pool" && argc >= 8)
        return run_exact_like(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
                              atoi(argv[6]), argv[7], "POOL");
    if (mode == "greedy" && argc >= 9)
        return run_greedy(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], nullptr, 10),
                          atoi(argv[6]), atoi(argv[7]), argv[8]);
    if (mode == "anneal" && argc >= 10)
        return run_anneal(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                          strtoull(argv[5], nullptr, 10), atoi(argv[6]), atoi(argv[7]), argv[8],
                          argv[9]);
    if (mode == "insert" && argc >= 6)
        return run_insert(atoi(argv[2]), atoi(argv[3]), argv[4], argv[5]);
    if (mode == "walk" && argc >= 8)
        return run_walk(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                        strtoull(argv[5], nullptr, 10), argv[6], argv[7]);
    if (mode == "check" && argc >= 4) {
        SMASK = atoi(argv[3]);
        return run_check(argv[2], SMASK);
    }
    fprintf(stderr, "bad args\n");
    return 1;
}
