/* Wave 56: Z/6Z matching-vector search for the 6^{n/2} wall.
 *
 * Compile:
 *   g++ -O3 -march=native -std=c++17 -fopenmp -o engine engine.cpp
 *
 * Modes:
 *   check FILE SMASK
 *   greedy N SMASK RESTARTS SEED OUT
 *   anneal N SMASK STEPS SEED IN OUT
 *   insert N SMASK IN OUT
 *   walk N SMASK STEPS SEED IN OUT
 *   orbit N SMASK MAXSUP OUT
 *   crt N OUT
 *
 * SMASK bit r (r=1..5) set means residue r is allowed off-diagonal.
 * Full S = {1,2,3,4,5} is SMASK 62.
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
#include <functional>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static const int MAXN = 10;
static const int MAXM = 16384;

static int NDIM = 0, NVEC = 0, SMASK = 62;
static vector<uint8_t> COORD; /* NVEC * NDIM */
static int POW6[MAXN + 1];

static inline uint8_t *coord_ptr(int idx) { return COORD.data() + (size_t)idx * NDIM; }
static inline const uint8_t *coord_ptr_c(int idx) { return COORD.data() + (size_t)idx * NDIM; }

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
    const uint8_t *ua = coord_ptr_c(a);
    const uint8_t *vb = coord_ptr_c(b);
    int s = 0;
    for (int i = 0; i < NDIM; ++i) s += ua[i] * vb[i];
    return s % 6;
}

static inline int allowed_off(int r) { return r != 0 && ((SMASK >> r) & 1); }

static void setup(int n, int smask) {
    if (n < 1 || n > MAXN) {
        fprintf(stderr, "n must be in 1..%d\n", MAXN);
        exit(1);
    }
    NDIM = n;
    SMASK = smask;
    POW6[0] = 1;
    for (int i = 1; i <= n; ++i) POW6[i] = POW6[i - 1] * 6;
    NVEC = POW6[n];
    COORD.assign((size_t)NVEC * NDIM, 0);
    for (int i = 0; i < NVEC; ++i) decode(i, coord_ptr(i));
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
        const uint8_t *u = coord_ptr_c(U[i]);
        for (int k = 0; k < NDIM; ++k) fprintf(fp, "%d%c", u[k], k + 1 == NDIM ? '\n' : ' ');
    }
    for (int i = 0; i < M; ++i) {
        const uint8_t *v = coord_ptr_c(V[i]);
        for (int k = 0; k < NDIM; ++k) fprintf(fp, "%d%c", v[k], k + 1 == NDIM ? '\n' : ' ');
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

static int compatible_add(int M, const vector<int> &U, const vector<int> &V, int u, int v) {
    if (u <= 0 || v <= 0 || u >= NVEC || v >= NVEC) return 0;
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
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int u = 1; u < NVEC; ++u) {
            if (usedU[u]) continue;
            int ok = 1;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(u, V[i]))) {
                    ok = 0;
                    break;
                }
            u_ok[u] = (char)ok;
        }
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (int v = 1; v < NVEC; ++v) {
            if (usedV[v]) continue;
            int ok = 1;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(U[i], v))) {
                    ok = 0;
                    break;
                }
            v_ok[v] = (char)ok;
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

static int greedy_once(vector<int> &U, vector<int> &V, int maxM) {
    U.clear();
    V.clear();
    vector<int> u_conflict(NVEC, 0), v_conflict(NVEC, 0);
    vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
    vector<int> order;
    order.reserve(NVEC);
    for (int u = 1; u < NVEC; ++u) order.push_back(u);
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

static int run_greedy(int n, int smask, int restarts, uint64_t seed, const char *out) {
    setup(n, smask);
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
    if (best) try_insert_all(bU, bV);
    best = (int)bU.size();
    if (out && best) save_family_idx(out, best, bU.data(), bV.data());
    printf("GREEDY n=%d smask=%d restarts=%d M=%d verified=%d\n", n, smask, restarts, best,
           best ? check_idx(best, bU.data(), bV.data()) : 0);
    return 0;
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

static int recreate_random(vector<int> &U, vector<int> &V, int trials) {
    int M = (int)U.size();
    vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
    for (int i = 0; i < M; ++i) {
        usedU[U[i]] = 1;
        usedV[V[i]] = 1;
    }
    int added = 0;
    int scan_cap = NVEC <= 300000 ? NVEC : 200000;
    for (int t = 0; t < trials && M < MAXM; ++t) {
        int u = 1 + rng_int(NVEC - 1);
        if (usedU[u]) continue;
        int left_ok = 1;
        for (int i = 0; i < M; ++i)
            if (!allowed_off(ip_idx(u, V[i]))) {
                left_ok = 0;
                break;
            }
        if (!left_ok) continue;
        int start = rng_int(NVEC);
        int chosen = -1;
        for (int s = 0; s < scan_cap; ++s) {
            int v = 1 + (start + s) % (NVEC - 1);
            if (usedV[v]) continue;
            if (ip_idx(u, v) != 0) continue;
            int ok = 1;
            for (int i = 0; i < M; ++i)
                if (!allowed_off(ip_idx(U[i], v))) {
                    ok = 0;
                    break;
                }
            if (ok) {
                chosen = v;
                break;
            }
        }
        if (chosen < 0) continue;
        U.push_back(u);
        V.push_back(chosen);
        usedU[u] = 1;
        usedV[chosen] = 1;
        M++;
        added++;
    }
    return added;
}

static int run_anneal(int n, int smask, int steps, uint64_t seed, const char *in, const char *out) {
    setup(n, smask);
    rng_state = seed ? seed : 1;
    vector<int> U, V;
    int M = 0;
    if (in && in[0] && strcmp(in, "-") != 0 && family_from_file(in, &M, U, V)) {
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
        } else {
            int ruin = 1 + rng_int(max(1, (int)U.size() / 8));
            for (int r = 0; r < ruin && !U.empty(); ++r) {
                int i = rng_int((int)U.size());
                U.erase(U.begin() + i);
                V.erase(V.begin() + i);
            }
        }
        try_insert_all(U, V);
        recreate_random(U, V, NVEC <= 300000 ? 200 : 40);
        try_insert_all(U, V);
        if ((int)U.size() < best) {
            /* keep exploring from a near-best state with small probability */
            if (rng_int(5) != 0) {
                U = bestU;
                V = bestV;
            }
        }
        if ((int)U.size() > best && check_idx((int)U.size(), U.data(), V.data())) {
            best = (int)U.size();
            bestU = U;
            bestV = V;
            fprintf(stderr, "anneal n=%d step=%d M=%d\n", n, step, best);
        }
    }
    try_insert_all(bestU, bestV);
    best = (int)bestU.size();
    if (out && best) save_family_idx(out, best, bestU.data(), bestV.data());
    printf("ANNEAL n=%d smask=%d steps=%d M=%d verified=%d\n", n, smask, steps, best,
           best ? check_idx(best, bestU.data(), bestV.data()) : 0);
    return 0;
}

/* Random walk: replace one pair by a compatible alternative, accept if size
 * can be restored by insertion sampling. */
static int run_walk(int n, int smask, int steps, uint64_t seed, const char *in, const char *out) {
    setup(n, smask);
    rng_state = seed ? seed : 1;
    vector<int> U, V;
    int M = 0;
    if (!family_from_file(in, &M, U, V)) {
        fprintf(stderr, "failed to load %s\n", in);
        return 1;
    }
    try_insert_all(U, V);
    vector<int> bestU = U, bestV = V;
    int best = (int)U.size();
    for (int step = 0; step < steps; ++step) {
        if (U.empty()) break;
        int i = rng_int((int)U.size());
        int oldU = U[i], oldV = V[i];
        U.erase(U.begin() + i);
        V.erase(V.begin() + i);
        int before = (int)U.size();
        try_insert_all(U, V);
        int added = (int)U.size() - before;
        if (added == 0) {
            U.push_back(oldU);
            V.push_back(oldV);
        }
        if ((int)U.size() > best && check_idx((int)U.size(), U.data(), V.data())) {
            best = (int)U.size();
            bestU = U;
            bestV = V;
            fprintf(stderr, "walk n=%d step=%d M=%d\n", n, step, best);
        } else if ((int)U.size() + 1 < best && rng_int(8) == 0) {
            U = bestU;
            V = bestV;
        }
    }
    try_insert_all(bestU, bestV);
    best = (int)bestU.size();
    if (out) save_family_idx(out, best, bestU.data(), bestV.data());
    printf("WALK n=%d smask=%d steps=%d M=%d verified=%d\n", n, smask, steps, best,
           best ? check_idx(best, bestU.data(), bestV.data()) : 0);
    return 0;
}

/* Translated coordinate orbits: background (a,b) plus marked increments. */
struct Orbit {
    int a = 0, b = 0;
    vector<pair<int, int>> marks;
};

static void materialize_orbit(const Orbit &o, vector<int> &U, vector<int> &V) {
    int k = (int)o.marks.size();
    vector<int> idx(k);
    function<void(int, int)> rec = [&](int pos, int start) {
        if (pos == k) {
            uint8_t u[MAXN], v[MAXN];
            for (int i = 0; i < NDIM; ++i) {
                u[i] = (uint8_t)o.a;
                v[i] = (uint8_t)o.b;
            }
            for (int t = 0; t < k; ++t) {
                u[idx[t]] = (uint8_t)((o.a + o.marks[t].first) % 6);
                v[idx[t]] = (uint8_t)((o.b + o.marks[t].second) % 6);
            }
            U.push_back(encode_u8(u));
            V.push_back(encode_u8(v));
            return;
        }
        for (int p = start; p < NDIM; ++p) {
            idx[pos] = p;
            rec(pos + 1, p + 1);
        }
    };
    rec(0, 0);
}

static int orbit_self_ok(const Orbit &o) {
    vector<int> U, V;
    materialize_orbit(o, U, V);
    if (U.empty()) return 0;
    return check_idx((int)U.size(), U.data(), V.data());
}

static int families_compatible(const vector<int> &U1, const vector<int> &V1, const vector<int> &U2,
                               const vector<int> &V2) {
    unordered_set<int> su(U1.begin(), U1.end()), sv(V1.begin(), V1.end());
    for (int u : U2)
        if (su.count(u)) return 0;
    for (int v : V2)
        if (sv.count(v)) return 0;
    for (size_t i = 0; i < U1.size(); ++i)
        for (size_t j = 0; j < U2.size(); ++j) {
            if (!allowed_off(ip_idx(U1[i], V2[j]))) return 0;
            if (!allowed_off(ip_idx(U2[j], V1[i]))) return 0;
        }
    return 1;
}

static int run_orbit(int n, int smask, int maxsup, const char *out) {
    setup(n, smask);
    vector<Orbit> pool;
    vector<pair<int, int>> marks_alpha = {{1, 1}, {1, 2}, {1, 5}, {2, 1}, {2, 2}, {2, 3},
                                          {3, 1}, {3, 2}, {3, 3}, {4, 4}, {5, 1}, {5, 5},
                                          {1, 3}, {4, 1}, {2, 4}, {5, 2}};
    for (int a = 0; a < 6; ++a) {
        for (int b = 0; b < 6; ++b) {
            for (int k = 1; k <= maxsup; ++k) {
                /* identical marks only, to keep the pool searchable */
                for (auto mk : marks_alpha) {
                    Orbit o;
                    o.a = a;
                    o.b = b;
                    o.marks.assign(k, mk);
                    if (orbit_self_ok(o)) pool.push_back(o);
                }
            }
        }
    }
    fprintf(stderr, "orbit pool n=%d size=%zu\n", n, pool.size());
    vector<vector<int>> OU(pool.size()), OV(pool.size());
    for (size_t i = 0; i < pool.size(); ++i) materialize_orbit(pool[i], OU[i], OV[i]);

    int best = 0;
    vector<int> bU, bV;
    /* greedy union of compatible orbits, several orders */
    int trials = min(40, max(8, (int)pool.size()));
    rng_state = 12345;
    for (int t = 0; t < trials; ++t) {
        vector<int> order(pool.size());
        for (size_t i = 0; i < pool.size(); ++i) order[i] = (int)i;
        for (int i = (int)order.size() - 1; i > 0; --i) swap(order[i], order[rng_int(i + 1)]);
        /* bias first trial toward larger orbits */
        if (t == 0) {
            sort(order.begin(), order.end(), [&](int i, int j) { return OU[i].size() > OU[j].size(); });
        }
        vector<int> U, V;
        for (int id : order) {
            if (U.empty() || families_compatible(U, V, OU[id], OV[id])) {
                U.insert(U.end(), OU[id].begin(), OU[id].end());
                V.insert(V.end(), OV[id].begin(), OV[id].end());
            }
        }
        if ((int)U.size() > best && check_idx((int)U.size(), U.data(), V.data())) {
            best = (int)U.size();
            bU = U;
            bV = V;
        }
    }
    if (best) try_insert_all(bU, bV);
    best = (int)bU.size();
    if (out && best) save_family_idx(out, best, bU.data(), bV.data());
    printf("ORBIT n=%d smask=%d pool=%zu M=%d verified=%d\n", n, smask, pool.size(), best,
           best ? check_idx(best, bU.data(), bV.data()) : 0);
    return 0;
}

static int crt_lift_coord(int a2, int a3) {
    for (int x = 0; x < 6; ++x)
        if (x % 2 == (a2 & 1) && x % 3 == a3 % 3) return x;
    return 0;
}

static int run_crt(int n, const char *out) {
    setup(n, 62);
    /* Build a modest F2 family on {0,1}^n and an F3 family on {0,1,2}^n by greedy,
     * then CRT-multiply them. */
    rng_state = 99;
    auto greedy_mod = [&](int mod, int alph, vector<int> &U, vector<int> &V) {
        U.clear();
        V.clear();
        vector<int> cand;
        for (int idx = 0; idx < NVEC; ++idx) {
            const uint8_t *c = coord_ptr_c(idx);
            int ok = 1;
            for (int i = 0; i < NDIM; ++i)
                if (c[i] >= alph) {
                    ok = 0;
                    break;
                }
            if (ok) cand.push_back(idx);
        }
        for (int i = (int)cand.size() - 1; i > 0; --i) swap(cand[i], cand[rng_int(i + 1)]);
        vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
        for (int u : cand) {
            if (usedU[u]) continue;
            int chosen = -1;
            for (int v : cand) {
                if (usedV[v]) continue;
                int s = 0;
                const uint8_t *uu = coord_ptr_c(u);
                const uint8_t *vv = coord_ptr_c(v);
                for (int k = 0; k < NDIM; ++k) s += uu[k] * vv[k];
                if (s % mod != 0) continue;
                int good = 1;
                for (size_t i = 0; i < U.size(); ++i) {
                    int s1 = 0, s2 = 0;
                    const uint8_t *ui = coord_ptr_c(U[i]);
                    const uint8_t *vi = coord_ptr_c(V[i]);
                    for (int k = 0; k < NDIM; ++k) {
                        s1 += uu[k] * vi[k];
                        s2 += ui[k] * vv[k];
                    }
                    if (s1 % mod == 0 || s2 % mod == 0) {
                        good = 0;
                        break;
                    }
                }
                if (good) {
                    chosen = v;
                    break;
                }
            }
            if (chosen < 0) continue;
            U.push_back(u);
            V.push_back(chosen);
            usedU[u] = 1;
            usedV[chosen] = 1;
        }
    };
    vector<int> U2, V2, U3, V3;
    greedy_mod(2, 2, U2, V2);
    greedy_mod(3, 3, U3, V3);
    vector<int> U, V;
    unordered_set<int> seenU, seenV;
    for (size_t i = 0; i < U2.size(); ++i) {
        for (size_t j = 0; j < U3.size(); ++j) {
            uint8_t u[MAXN], v[MAXN];
            const uint8_t *u2 = coord_ptr_c(U2[i]);
            const uint8_t *v2 = coord_ptr_c(V2[i]);
            const uint8_t *u3 = coord_ptr_c(U3[j]);
            const uint8_t *v3 = coord_ptr_c(V3[j]);
            for (int k = 0; k < NDIM; ++k) {
                u[k] = (uint8_t)crt_lift_coord(u2[k], u3[k]);
                v[k] = (uint8_t)crt_lift_coord(v2[k], v3[k]);
            }
            int iu = encode_u8(u), iv = encode_u8(v);
            if (seenU.count(iu) || seenV.count(iv)) continue;
            U.push_back(iu);
            V.push_back(iv);
            seenU.insert(iu);
            seenV.insert(iv);
        }
    }
    /* The raw CRT product can contain duplicate-free vectors that still fail
     * matching if the greedy prime families were imperfect; keep a greedy
     * matching subfamily. */
    vector<int> UU, VV;
    for (size_t i = 0; i < U.size(); ++i) {
        if (compatible_add((int)UU.size(), UU, VV, U[i], V[i]) ||
            (UU.empty() && ip_idx(U[i], V[i]) == 0 && U[i] > 0 && V[i] > 0)) {
            if (UU.empty()) {
                if (ip_idx(U[i], V[i]) == 0) {
                    UU.push_back(U[i]);
                    VV.push_back(V[i]);
                }
            } else {
                UU.push_back(U[i]);
                VV.push_back(V[i]);
            }
        }
    }
    /* re-filter strictly */
    vector<int> FU, FV;
    for (size_t i = 0; i < U.size(); ++i) {
        int ok = 1;
        if (U[i] <= 0 || V[i] <= 0 || ip_idx(U[i], V[i]) != 0) ok = 0;
        for (size_t j = 0; ok && j < FU.size(); ++j) {
            if (FU[j] == U[i] || FV[j] == V[i]) ok = 0;
            if (!allowed_off(ip_idx(U[i], FV[j]))) ok = 0;
            if (!allowed_off(ip_idx(FU[j], V[i]))) ok = 0;
        }
        if (ok) {
            FU.push_back(U[i]);
            FV.push_back(V[i]);
        }
    }
    try_insert_all(FU, FV);
    int M = (int)FU.size();
    if (out && M) save_family_idx(out, M, FU.data(), FV.data());
    printf("CRT n=%d M2=%zu M3=%zu raw=%zu M=%d verified=%d\n", n, U2.size(), U3.size(), U.size(), M,
           M ? check_idx(M, FU.data(), FV.data()) : 0);
    return 0;
}

static int ip_mod(int a, int b, int mod) {
    const uint8_t *ua = coord_ptr_c(a);
    const uint8_t *vb = coord_ptr_c(b);
    int s = 0;
    for (int i = 0; i < NDIM; ++i) s += ua[i] * vb[i];
    return s % mod;
}

static int in_alphabet(int idx, int alph) {
    const uint8_t *c = coord_ptr_c(idx);
    for (int i = 0; i < NDIM; ++i)
        if (c[i] >= alph) return 0;
    return 1;
}

static int greedy_prime_once(int mod, int alph, vector<int> &U, vector<int> &V) {
    U.clear();
    V.clear();
    vector<int> cand;
    for (int idx = 1; idx < NVEC; ++idx)
        if (in_alphabet(idx, alph)) cand.push_back(idx);
    for (int i = (int)cand.size() - 1; i > 0; --i) swap(cand[i], cand[rng_int(i + 1)]);
    vector<int> left_bad(NVEC, 0), right_bad(NVEC, 0);
    vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
    for (int u : cand) {
        if (usedU[u] || left_bad[u]) continue;
        int chosen = -1;
        int start = rng_int((int)cand.size());
        for (int s = 0; s < (int)cand.size(); ++s) {
            int v = cand[(start + s) % (int)cand.size()];
            if (usedV[v] || right_bad[v]) continue;
            if (ip_mod(u, v, mod) != 0) continue;
            chosen = v;
            break;
        }
        if (chosen < 0) continue;
        U.push_back(u);
        V.push_back(chosen);
        usedU[u] = 1;
        usedV[chosen] = 1;
        for (int x : cand) {
            if (ip_mod(u, x, mod) == 0) right_bad[x]++;
            if (ip_mod(x, chosen, mod) == 0) left_bad[x]++;
        }
    }
    return (int)U.size();
}

static int insert_prime(int mod, int alph, vector<int> &U, vector<int> &V) {
    int added = 0;
    int changed = 1;
    while (changed) {
        changed = 0;
        vector<char> usedU(NVEC, 0), usedV(NVEC, 0);
        vector<int> u_ok, v_ok;
        for (size_t i = 0; i < U.size(); ++i) {
            usedU[U[i]] = 1;
            usedV[V[i]] = 1;
        }
        for (int u = 1; u < NVEC; ++u) {
            if (usedU[u] || !in_alphabet(u, alph)) continue;
            int ok = 1;
            for (size_t i = 0; i < U.size(); ++i)
                if (ip_mod(u, V[i], mod) == 0) {
                    ok = 0;
                    break;
                }
            if (ok) u_ok.push_back(u);
        }
        for (int v = 1; v < NVEC; ++v) {
            if (usedV[v] || !in_alphabet(v, alph)) continue;
            int ok = 1;
            for (size_t i = 0; i < U.size(); ++i)
                if (ip_mod(U[i], v, mod) == 0) {
                    ok = 0;
                    break;
                }
            if (ok) v_ok.push_back(v);
        }
        for (int u : u_ok) {
            for (int v : v_ok) {
                if (ip_mod(u, v, mod) != 0) continue;
                U.push_back(u);
                V.push_back(v);
                added++;
                changed = 1;
                break;
            }
            if (changed) break;
        }
    }
    return added;
}

static int check_prime(int mod, int M, const vector<int> &U, const vector<int> &V) {
    for (int i = 0; i < M; ++i) {
        if (ip_mod(U[i], V[i], mod) != 0) return 0;
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            if (U[i] == U[j] || V[i] == V[j]) return 0;
            if (ip_mod(U[i], V[j], mod) == 0) return 0;
        }
    }
    return 1;
}

static int run_prime_crt(int n, int restarts, uint64_t seed, const char *out) {
    setup(n, 62);
    rng_state = seed ? seed : 1;
    vector<int> best2U, best2V, best3U, best3V;
    for (int r = 0; r < restarts; ++r) {
        rng_state = seed + 0x9e3779b97f4a7c15ULL * (uint64_t)(r + 1);
        if (!rng_state) rng_state = 1;
        vector<int> U, V;
        greedy_prime_once(2, 2, U, V);
        insert_prime(2, 2, U, V);
        if (U.size() > best2U.size() && check_prime(2, (int)U.size(), U, V)) {
            best2U = U;
            best2V = V;
        }
        greedy_prime_once(3, 3, U, V);
        insert_prime(3, 3, U, V);
        if (U.size() > best3U.size() && check_prime(3, (int)U.size(), U, V)) {
            best3U = U;
            best3V = V;
        }
    }
    fprintf(stderr, "prime n=%d M2=%zu M3=%zu\n", n, best2U.size(), best3U.size());

    vector<int> U, V;
    unordered_set<int> seenU, seenV;
    for (size_t i = 0; i < best2U.size(); ++i) {
        for (size_t j = 0; j < best3U.size(); ++j) {
            uint8_t u[MAXN], v[MAXN];
            const uint8_t *u2 = coord_ptr_c(best2U[i]);
            const uint8_t *v2 = coord_ptr_c(best2V[i]);
            const uint8_t *u3 = coord_ptr_c(best3U[j]);
            const uint8_t *v3 = coord_ptr_c(best3V[j]);
            for (int k = 0; k < NDIM; ++k) {
                u[k] = (uint8_t)crt_lift_coord(u2[k], u3[k]);
                v[k] = (uint8_t)crt_lift_coord(v2[k], v3[k]);
            }
            int iu = encode_u8(u), iv = encode_u8(v);
            if (iu <= 0 || iv <= 0 || seenU.count(iu) || seenV.count(iv)) continue;
            if (ip_idx(iu, iv) != 0) continue;
            int ok = 1;
            for (size_t t = 0; t < U.size(); ++t) {
                if (!allowed_off(ip_idx(iu, V[t])) || !allowed_off(ip_idx(U[t], iv))) {
                    ok = 0;
                    break;
                }
            }
            if (!ok) continue;
            U.push_back(iu);
            V.push_back(iv);
            seenU.insert(iu);
            seenV.insert(iv);
        }
    }
    try_insert_all(U, V);
    int M = (int)U.size();
    if (out && M) save_family_idx(out, M, U.data(), V.data());
    printf("PRIMECRT n=%d restarts=%d M2=%zu M3=%zu M=%d verified=%d\n", n, restarts, best2U.size(),
           best3U.size(), M, M ? check_idx(M, U.data(), V.data()) : 0);
    return 0;
}

static int run_check(const char *path, int smask) {
    int n, M;
    vector<int> Ur, Vr;
    if (!load_family(path, &n, &M, Ur, Vr)) {
        fprintf(stderr, "load failed\n");
        return 1;
    }
    setup(n, smask);
    vector<int> U, V;
    if (!family_from_file(path, &M, U, V)) return 1;
    int ok = check_idx(M, U.data(), V.data());
    printf("CHECK n=%d M=%d smask=%d ok=%d\n", n, M, smask, ok);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: engine MODE ...\n");
        return 1;
    }
    string mode = argv[1];
    if (mode == "check" && argc >= 4) return run_check(argv[2], atoi(argv[3]));
    if (mode == "greedy" && argc >= 6)
        return run_greedy(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], 0, 10),
                          argc >= 7 ? argv[6] : nullptr);
    if (mode == "anneal" && argc >= 7)
        return run_anneal(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], 0, 10),
                          argv[6], argc >= 8 ? argv[7] : nullptr);
    if (mode == "insert" && argc >= 5) return run_insert(atoi(argv[2]), atoi(argv[3]), argv[4], argv[5]);
    if (mode == "walk" && argc >= 7)
        return run_walk(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), strtoull(argv[5], 0, 10), argv[6],
                        argc >= 8 ? argv[7] : nullptr);
    if (mode == "orbit" && argc >= 5)
        return run_orbit(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argv[5]);
    if (mode == "crt" && argc >= 3) return run_crt(atoi(argv[2]), argc >= 4 ? argv[3] : nullptr);
    if (mode == "primecrt" && argc >= 5)
        return run_prime_crt(atoi(argv[2]), atoi(argv[3]), strtoull(argv[4], 0, 10),
                             argc >= 6 ? argv[5] : nullptr);
    fprintf(stderr, "bad args\n");
    return 1;
}
