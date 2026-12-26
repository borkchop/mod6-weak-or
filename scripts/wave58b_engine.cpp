/* Wave 58B: bit-sliced orthogonal-manifold SA + tabu / Kempe / LNS
 * for Z/6Z matching-vector families.
 *
 * Compile:
 *   g++ -O3 -march=native -fopenmp -std=c++17 -o scripts/wave58b_engine \
 *       scripts/wave58b_engine.cpp
 *
 * Family file:
 *   n M
 *   M lines of n left coordinates
 *   M lines of n right coordinates
 *
 * Modes:
 *   check FILE
 *   insert FILE SAMPLES SEED OUT
 *   scan FILE SAMPLES SEED
 *   insert_exact FILE OUT
 *   sa FILE STEPS SEED T0 OUT [NEARDIR]
 *   extend FILE TARGET_M STEPS SEED T0 OUT [NEARDIR]
 *   lns FILE ROUNDS SEED OUT
 *
 * Energy is the number of ordered off-diagonal zeros. Moves stay on the
 * orthogonal manifold: every diagonal inner product remains 0 mod 6.
 * Bit-slicing stores odd-masks for the mod-2 half of each inner product
 * and trit-packs for the mod-3 half.
 */
#include <algorithm>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <new>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

static constexpr int MAXN = 16;
static constexpr int MAXM = 2560;
static constexpr int TABU_CAP = 64;

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    uint64_t u64() {
        uint64_t x = s;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        s = x;
        return x * 0x2545F4914F6CDD1DULL;
    }
    int i32(int m) { return m <= 0 ? 0 : (int)(u64() % (uint64_t)m); }
    double uni() { return (u64() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Family {
    int n = 0;
    int M = 0;
    uint8_t U[MAXM][MAXN];
    uint8_t V[MAXM][MAXN];
    uint16_t U2[MAXM];
    uint16_t V2[MAXM];
    uint32_t U3[MAXM];
    uint32_t V3[MAXM];
    uint8_t G[MAXM][MAXM];
    int bad = 0;
    int deg[MAXM];
};

static inline int mod6(int x) {
    int r = x % 6;
    return r < 0 ? r + 6 : r;
}

static inline uint16_t odd_mask(const uint8_t *a, int n) {
    uint16_t m = 0;
    for (int k = 0; k < n; ++k)
        if (a[k] & 1) m |= (uint16_t)(1u << k);
    return m;
}

static inline uint32_t trit_pack(const uint8_t *a, int n) {
    uint32_t p = 0;
    for (int k = 0; k < n; ++k) p |= (uint32_t)(a[k] % 3) << (2 * k);
    return p;
}

static inline int ip_mod6(const uint8_t *a, const uint8_t *b, int n) {
    int s = 0;
    for (int k = 0; k < n; ++k) s += (int)a[k] * (int)b[k];
    return s % 6;
}

static inline int ip_zero_fast(const Family &F, int i_left, int j_right) {
    if (__builtin_parity((unsigned)(F.U2[i_left] & F.V2[j_right])) != 0) return 0;
    int s3 = 0;
    uint32_t x = F.U3[i_left], y = F.V3[j_right];
    for (int k = 0; k < F.n; ++k) {
        s3 += (int)(x & 3u) * (int)(y & 3u);
        x >>= 2;
        y >>= 2;
    }
    if (s3 % 3) return 0;
    return ip_mod6(F.U[i_left], F.V[j_right], F.n) == 0;
}

static void pack_row(Family &F, int i) {
    F.U2[i] = odd_mask(F.U[i], F.n);
    F.V2[i] = odd_mask(F.V[i], F.n);
    F.U3[i] = trit_pack(F.U[i], F.n);
    F.V3[i] = trit_pack(F.V[i], F.n);
}

static void recompute_gram(Family &F) {
    F.bad = 0;
    std::memset(F.deg, 0, sizeof(int) * F.M);
    for (int i = 0; i < F.M; ++i) {
        pack_row(F, i);
    }
    for (int i = 0; i < F.M; ++i) {
        for (int j = 0; j < F.M; ++j) {
            int r = ip_mod6(F.U[i], F.V[j], F.n);
            F.G[i][j] = (uint8_t)r;
            if (i != j && r == 0) {
                ++F.bad;
                ++F.deg[i];
                ++F.deg[j];
            }
        }
    }
}

static int load_family(const char *path, Family &F) {
    FILE *fp = std::fopen(path, "r");
    if (!fp) return 0;
    if (std::fscanf(fp, "%d %d", &F.n, &F.M) != 2) {
        std::fclose(fp);
        return 0;
    }
    if (F.n < 1 || F.n > MAXN || F.M < 1 || F.M > MAXM) {
        std::fclose(fp);
        return 0;
    }
    for (int i = 0; i < F.M; ++i)
        for (int k = 0; k < F.n; ++k) {
            int x;
            if (std::fscanf(fp, "%d", &x) != 1) {
                std::fclose(fp);
                return 0;
            }
            F.U[i][k] = (uint8_t)mod6(x);
        }
    for (int i = 0; i < F.M; ++i)
        for (int k = 0; k < F.n; ++k) {
            int x;
            if (std::fscanf(fp, "%d", &x) != 1) {
                std::fclose(fp);
                return 0;
            }
            F.V[i][k] = (uint8_t)mod6(x);
        }
    std::fclose(fp);
    recompute_gram(F);
    return 1;
}

static int save_family(const char *path, const Family &F) {
    FILE *fp = std::fopen(path, "w");
    if (!fp) return 0;
    std::fprintf(fp, "%d %d\n", F.n, F.M);
    for (int i = 0; i < F.M; ++i) {
        for (int k = 0; k < F.n; ++k)
            std::fprintf(fp, "%d%c", F.U[i][k], k + 1 == F.n ? '\n' : ' ');
    }
    for (int i = 0; i < F.M; ++i) {
        for (int k = 0; k < F.n; ++k)
            std::fprintf(fp, "%d%c", F.V[i][k], k + 1 == F.n ? '\n' : ' ');
    }
    std::fclose(fp);
    return 1;
}

static int diagonal_ok(const Family &F) {
    for (int i = 0; i < F.M; ++i)
        if (ip_mod6(F.U[i], F.V[i], F.n) != 0) return 0;
    return 1;
}

static void rand_vec(Rng &rng, uint8_t *a, int n) {
    for (int k = 0; k < n; ++k) a[k] = (uint8_t)rng.i32(6);
}

static int sample_orthogonal(Rng &rng, const uint8_t *u, uint8_t *v, int n) {
    for (int t = 0; t < 96; ++t) {
        rand_vec(rng, v, n);
        if (ip_mod6(u, v, n) == 0) return 1;
    }
    /* Deterministic repair: walk coordinates until the residue hits 0. */
    rand_vec(rng, v, n);
    int r = ip_mod6(u, v, n);
    for (int k = 0; k < n && r != 0; ++k) {
        for (int d = 1; d < 6 && r != 0; ++d) {
            uint8_t old = v[k];
            v[k] = (uint8_t)((old + d) % 6);
            int nr = ip_mod6(u, v, n);
            if (nr == 0) return 1;
            if (nr < r || (r > 3 && nr != 0)) r = nr;
            else v[k] = old;
        }
    }
    return ip_mod6(u, v, n) == 0;
}

static int sample_isotropic_pair(Rng &rng, uint8_t *u, uint8_t *v, int n) {
    for (int t = 0; t < 32; ++t) {
        rand_vec(rng, u, n);
        int nz = 0;
        for (int k = 0; k < n; ++k) nz |= u[k];
        if (!nz) continue;
        if (sample_orthogonal(rng, u, v, n)) return 1;
    }
    return 0;
}

static int restore_diagonal(Family &F, int i, Rng &rng, int changed_u) {
    if (ip_mod6(F.U[i], F.V[i], F.n) == 0) return 1;
    int r = ip_mod6(F.U[i], F.V[i], F.n);
    uint8_t *adj = changed_u ? F.V[i] : F.U[i];
    const uint8_t *fix = changed_u ? F.U[i] : F.V[i];
    for (int k = 0; k < F.n; ++k) {
        int coef = fix[k];
        if (!coef) continue;
        for (int nv = 0; nv < 6; ++nv) {
            int old = adj[k];
            if (mod6(r + (nv - old) * coef) == 0) {
                adj[k] = (uint8_t)nv;
                pack_row(F, i);
                return 1;
            }
        }
    }
    if (changed_u) {
        if (!sample_orthogonal(rng, F.U[i], F.V[i], F.n)) return 0;
    } else {
        /* Resample u orthogonal to the mutated v. */
        uint8_t cand[MAXN];
        int ok = 0;
        for (int t = 0; t < 64 && !ok; ++t) {
            rand_vec(rng, cand, F.n);
            if (ip_mod6(cand, F.V[i], F.n) == 0) {
                std::memcpy(F.U[i], cand, F.n);
                ok = 1;
            }
        }
        if (!ok) return 0;
    }
    pack_row(F, i);
    return ip_mod6(F.U[i], F.V[i], F.n) == 0;
}

static void apply_rowcol(Family &F, int i, uint8_t *old_row, uint8_t *old_col) {
    /* Recompute G[i][*] and G[*][i] after pair i changed. old_row/col hold
     * previous residues so the bad-pair count can be updated incrementally. */
    pack_row(F, i);
    for (int j = 0; j < F.M; ++j) {
        int old_ij = old_row[j];
        int neu_ij = ip_mod6(F.U[i], F.V[j], F.n);
        F.G[i][j] = (uint8_t)neu_ij;
        if (i != j) {
            if (old_ij == 0 && neu_ij != 0) {
                --F.bad;
                --F.deg[i];
                --F.deg[j];
            } else if (old_ij != 0 && neu_ij == 0) {
                ++F.bad;
                ++F.deg[i];
                ++F.deg[j];
            }
        }
        if (j == i) continue;
        int old_ji = old_col[j];
        int neu_ji = ip_mod6(F.U[j], F.V[i], F.n);
        F.G[j][i] = (uint8_t)neu_ji;
        if (old_ji == 0 && neu_ji != 0) {
            --F.bad;
            --F.deg[j];
            --F.deg[i];
        } else if (old_ji != 0 && neu_ji == 0) {
            ++F.bad;
            ++F.deg[j];
            ++F.deg[i];
        }
    }
}

static void snapshot_cross(const Family &F, int i, uint8_t *row, uint8_t *col) {
    for (int j = 0; j < F.M; ++j) {
        row[j] = F.G[i][j];
        col[j] = F.G[j][i];
    }
}

struct Tabu {
    int item[TABU_CAP];
    int until[TABU_CAP];
    int head = 0;
    void clear() {
        for (int i = 0; i < TABU_CAP; ++i) {
            item[i] = -1;
            until[i] = 0;
        }
        head = 0;
    }
    int key(int i, int side, int k) { return ((i * 2 + side) * MAXN) + k; }
    int is_tabu(int i, int side, int k, int step) const {
        int ky = ((i * 2 + side) * MAXN) + k;
        for (int t = 0; t < TABU_CAP; ++t)
            if (item[t] == ky && until[t] > step) return 1;
        return 0;
    }
    void add(int i, int side, int k, int step, int tenure) {
        item[head] = key(i, side, k);
        until[head] = step + tenure;
        head = (head + 1) % TABU_CAP;
    }
};

static int pick_hot_index(const Family &F, Rng &rng) {
    if (F.bad == 0) return rng.i32(F.M);
    int best = rng.i32(F.M);
    int bestd = F.deg[best];
    for (int t = 0; t < 6; ++t) {
        int i = rng.i32(F.M);
        if (F.deg[i] > bestd) {
            bestd = F.deg[i];
            best = i;
        }
    }
    return best;
}

static void copy_family(Family &dst, const Family &src) {
    dst.n = src.n;
    dst.M = src.M;
    std::memcpy(dst.U, src.U, sizeof(src.U));
    std::memcpy(dst.V, src.V, sizeof(src.V));
    recompute_gram(dst);
}

static int kempe_swap(Family &F, Rng &rng) {
    int i = pick_hot_index(F, rng);
    int j = pick_hot_index(F, rng);
    if (i == j) j = (i + 1 + rng.i32(F.M - 1)) % F.M;
    /* Partner swap stays on the manifold only when the crossed diagonals vanish. */
    if (ip_mod6(F.U[i], F.V[j], F.n) != 0) return 0;
    if (ip_mod6(F.U[j], F.V[i], F.n) != 0) return 0;
    uint8_t tmp[MAXN];
    std::memcpy(tmp, F.V[i], F.n);
    std::memcpy(F.V[i], F.V[j], F.n);
    std::memcpy(F.V[j], tmp, F.n);
    recompute_gram(F);
    return 1;
}

static int coord_move(Family &F, Rng &rng, Tabu &tabu, int step, int tenure,
                      double T, int *accepted) {
    int i = pick_hot_index(F, rng);
    int side = rng.i32(2);
    int k = rng.i32(F.n);
    if (tabu.is_tabu(i, side, k, step) && rng.uni() > 0.05) return F.bad;
    uint8_t oldU[MAXN], oldV[MAXN];
    std::memcpy(oldU, F.U[i], F.n);
    std::memcpy(oldV, F.V[i], F.n);
    uint8_t old_row[MAXM], old_col[MAXM];
    snapshot_cross(F, i, old_row, old_col);
    int old_bad = F.bad;
    uint8_t *vec = side ? F.V[i] : F.U[i];
    uint8_t oldv = vec[k];
    uint8_t nv = (uint8_t)rng.i32(5);
    if (nv >= oldv) ++nv;
    vec[k] = nv;
    if (!restore_diagonal(F, i, rng, side == 0)) {
        std::memcpy(F.U[i], oldU, F.n);
        std::memcpy(F.V[i], oldV, F.n);
        pack_row(F, i);
        return old_bad;
    }
    apply_rowcol(F, i, old_row, old_col);
    int dE = F.bad - old_bad;
    int aspire = F.bad < old_bad;
    if (dE <= 0 || aspire || rng.uni() < std::exp(-(double)dE / std::max(T, 1e-6))) {
        tabu.add(i, side, k, step, tenure);
        if (accepted) ++*accepted;
        return F.bad;
    }
    std::memcpy(F.U[i], oldU, F.n);
    std::memcpy(F.V[i], oldV, F.n);
    pack_row(F, i);
    /* Reverse the incremental update by treating the rejected Gram as old. */
    uint8_t rej_row[MAXM], rej_col[MAXM];
    snapshot_cross(F, i, rej_row, rej_col);
    for (int j = 0; j < F.M; ++j) {
        old_row[j] = rej_row[j];
        old_col[j] = rej_col[j];
    }
    /* Recompute original cross from restored vectors, using rejected as old. */
    apply_rowcol(F, i, old_row, old_col);
    F.bad = old_bad;
    return F.bad;
}

static int resample_move(Family &F, Rng &rng, double T) {
    int i = pick_hot_index(F, rng);
    uint8_t oldU[MAXN], oldV[MAXN];
    std::memcpy(oldU, F.U[i], F.n);
    std::memcpy(oldV, F.V[i], F.n);
    int old_bad = F.bad;
    if (rng.i32(2) == 0) {
        if (!sample_orthogonal(rng, F.U[i], F.V[i], F.n)) return old_bad;
    } else {
        uint8_t nu[MAXN], nv[MAXN];
        if (!sample_isotropic_pair(rng, nu, nv, F.n)) return old_bad;
        std::memcpy(F.U[i], nu, F.n);
        std::memcpy(F.V[i], nv, F.n);
    }
    recompute_gram(F);
    int dE = F.bad - old_bad;
    if (dE <= 0 || rng.uni() < std::exp(-(double)dE / std::max(T, 1e-6))) return F.bad;
    std::memcpy(F.U[i], oldU, F.n);
    std::memcpy(F.V[i], oldV, F.n);
    recompute_gram(F);
    return F.bad;
}

static int conflict_count_against(const Family &F, const uint8_t *u, const uint8_t *v,
                                  int skip) {
    int c = 0;
    for (int j = 0; j < F.M; ++j) {
        if (j == skip) continue;
        if (ip_mod6(u, F.V[j], F.n) == 0) ++c;
        if (ip_mod6(F.U[j], v, F.n) == 0) ++c;
    }
    return c;
}

static int lns_round(Family &F, Rng &rng, int block) {
    if (block < 1) block = 1;
    if (block > F.M) block = F.M;
    std::vector<int> idx(F.M);
    for (int i = 0; i < F.M; ++i) idx[i] = i;
    std::sort(idx.begin(), idx.end(), [&](int a, int b) { return F.deg[a] > F.deg[b]; });
    int old_bad = F.bad;
    uint8_t savedU[32][MAXN], savedV[32][MAXN];
    if (block > 32) block = 32;
    for (int t = 0; t < block; ++t) {
        int i = idx[t];
        std::memcpy(savedU[t], F.U[i], F.n);
        std::memcpy(savedV[t], F.V[i], F.n);
    }
    for (int t = 0; t < block; ++t) {
        int i = idx[t];
        int bestc = 1e9;
        uint8_t bu[MAXN], bv[MAXN];
        int found = 0;
        for (int s = 0; s < 48; ++s) {
            uint8_t u[MAXN], v[MAXN];
            if (!sample_isotropic_pair(rng, u, v, F.n)) continue;
            int c = conflict_count_against(F, u, v, i);
            if (c < bestc) {
                bestc = c;
                std::memcpy(bu, u, F.n);
                std::memcpy(bv, v, F.n);
                found = 1;
                if (c == 0) break;
            }
        }
        if (found) {
            std::memcpy(F.U[i], bu, F.n);
            std::memcpy(F.V[i], bv, F.n);
        }
    }
    recompute_gram(F);
    if (F.bad <= old_bad) return F.bad;
    for (int t = 0; t < block; ++t) {
        int i = idx[t];
        std::memcpy(F.U[i], savedU[t], F.n);
        std::memcpy(F.V[i], savedV[t], F.n);
    }
    recompute_gram(F);
    return F.bad;
}

static void dump_near(const char *dir, const Family &F, int tag) {
    if (!dir || !dir[0]) return;
    char path[512];
    std::snprintf(path, sizeof(path), "%s/near_n%d_M%d_bad%d_%d.txt", dir, F.n, F.M,
                  F.bad, tag);
    save_family(path, F);
}

struct SearchResult {
    int best_bad = 1e9;
    int best_M = 0;
    long long moves = 0;
    int near_dumps = 0;
};

static SearchResult run_sa(const Family &seed, long long steps, uint64_t seed_rng, double T0,
                           const char *out_path, const char *near_dir, int threads) {
    SearchResult global;
    std::atomic<int> best_bad{seed.bad};
    std::atomic<int> dumps{0};
    Family *best_family = new Family();
    copy_family(*best_family, seed);
#ifdef _OPENMP
    if (threads <= 0) threads = omp_get_max_threads();
#else
    threads = 1;
#endif
    if (threads < 1) threads = 1;

#pragma omp parallel num_threads(threads)
    {
        int tid = 0;
#ifdef _OPENMP
        tid = omp_get_thread_num();
#endif
        Family *Fp = new Family();
        Family &F = *Fp;
        copy_family(F, seed);
        Rng rng(seed_rng + 0x9e3779b97f4a7c15ULL * (uint64_t)(tid + 1));
        Tabu tabu;
        tabu.clear();
        double t0 = T0 * (0.85 + 0.08 * tid);
        if (t0 < 0.12) t0 = 0.12;
        if (t0 > 0.45) t0 = 0.45;
        int local_best = F.bad;
        Family *local_best_Fp = new Family();
        Family &local_best_F = *local_best_Fp;
        copy_family(local_best_F, F);
        long long local_moves = 0;
        int tenure = 7 + tid;
        for (long long step = 0; step < steps; ++step) {
            double T = t0 * (1.0 - (double)step / (double)(steps + 1));
            if (T < 0.02) T = 0.02;
            int kind = rng.i32(10);
            if (kind <= 6) {
                coord_move(F, rng, tabu, (int)step, tenure, T, nullptr);
            } else if (kind <= 8) {
                resample_move(F, rng, T);
            } else {
                if (!kempe_swap(F, rng)) resample_move(F, rng, T);
            }
            if ((step + 1) % 4000 == 0) lns_round(F, rng, 2 + (tid % 3));
            ++local_moves;
            if (F.bad < local_best) {
                local_best = F.bad;
                copy_family(local_best_F, F);
            }
            if (F.bad > 0 && F.bad <= 10 && F.bad < local_best + 1) {
                int d = dumps.fetch_add(1);
                if (d < 24) dump_near(near_dir, F, tid * 100000 + d);
            }
            if (F.bad == 0) break;
            /* Cool restart from local elite if the walk melted. */
            if (F.bad > local_best + 40 && (step % 2000 == 0)) {
                copy_family(F, local_best_F);
            }
        }
#pragma omp critical
        {
            global.moves += local_moves;
            if (local_best < global.best_bad) {
                global.best_bad = local_best;
                global.best_M = local_best_F.M;
                copy_family(*best_family, local_best_F);
            }
        }
        delete local_best_Fp;
        delete Fp;
    }
    global.near_dumps = dumps.load();
    global.best_M = best_family->M;
    if (out_path && out_path[0]) save_family(out_path, *best_family);
    std::printf("SA n=%d M=%d best_bad=%d moves=%lld dumps=%d diag_ok=%d\n",
                best_family->n, best_family->M, global.best_bad, global.moves,
                global.near_dumps, diagonal_ok(*best_family));
    delete best_family;
    return global;
}

static int greedy_insert_one(Family &F, Rng &rng, int trials) {
    if (F.M >= MAXM) return 0;
    int bestc = 1e9;
    uint8_t bu[MAXN], bv[MAXN];
    int found = 0;
    for (int s = 0; s < trials; ++s) {
        uint8_t u[MAXN], v[MAXN];
        if (s % 3 == 0 && F.M > 0) {
            /* Perturb an existing pair, then restore the diagonal. */
            int src = rng.i32(F.M);
            std::memcpy(u, F.U[src], F.n);
            std::memcpy(v, F.V[src], F.n);
            int k = rng.i32(F.n);
            if (rng.i32(2) == 0) u[k] = (uint8_t)rng.i32(6);
            else v[k] = (uint8_t)rng.i32(6);
            if (ip_mod6(u, v, F.n) != 0 && !sample_orthogonal(rng, u, v, F.n)) continue;
        } else if (!sample_isotropic_pair(rng, u, v, F.n)) {
            continue;
        }
        int dup = 0;
        for (int j = 0; j < F.M && !dup; ++j) {
            if (std::memcmp(u, F.U[j], F.n) == 0 || std::memcmp(v, F.V[j], F.n) == 0) dup = 1;
        }
        if (dup) continue;
        int c = conflict_count_against(F, u, v, -1);
        if (c < bestc) {
            bestc = c;
            std::memcpy(bu, u, F.n);
            std::memcpy(bv, v, F.n);
            found = 1;
            if (c == 0) break;
        }
    }
    if (!found) return 0;
    int i = F.M;
    std::memcpy(F.U[i], bu, F.n);
    std::memcpy(F.V[i], bv, F.n);
    F.M += 1;
    recompute_gram(F);
    std::printf("INSERT M=%d conflicts=%d bad=%d\n", F.M, bestc, F.bad);
    return 1;
}

static int ip_idx_coords(long long idx, const uint8_t *b, int n) {
    int s = 0;
    for (int k = 0; k < n; ++k) {
        s += (int)(idx % 6) * (int)b[k];
        idx /= 6;
    }
    return s % 6;
}

static void decode_idx(long long idx, uint8_t *a, int n) {
    for (int k = 0; k < n; ++k) {
        a[k] = (uint8_t)(idx % 6);
        idx /= 6;
    }
}

static int exact_insert(Family &F, const char *out_path) {
    if (F.n > 12) {
        std::printf("INSERT_EXACT skipped n=%d (enumeration cap n<=12)\n", F.n);
        return 0;
    }
    long long nvec = 1;
    for (int k = 0; k < F.n; ++k) nvec *= 6;
    std::vector<long long> goodU;
    std::vector<long long> goodV;
    goodU.reserve(1024);
    goodV.reserve(1024);
#pragma omp parallel
    {
        std::vector<long long> locU, locV;
        uint8_t vec[MAXN];
#pragma omp for schedule(static)
        for (long long idx = 0; idx < nvec; ++idx) {
            decode_idx(idx, vec, F.n);
            int okU = 1, okV = 1;
            for (int i = 0; i < F.M; ++i) {
                if (okU && ip_mod6(vec, F.V[i], F.n) == 0) okU = 0;
                if (okV && ip_mod6(F.U[i], vec, F.n) == 0) okV = 0;
                if (!okU && !okV) break;
            }
            if (okU) locU.push_back(idx);
            if (okV) locV.push_back(idx);
        }
#pragma omp critical
        {
            goodU.insert(goodU.end(), locU.begin(), locU.end());
            goodV.insert(goodV.end(), locV.begin(), locV.end());
        }
    }
    std::printf("INSERT_EXACT n=%d M=%d nvec=%lld goodU=%zu goodV=%zu\n", F.n, F.M, nvec,
                goodU.size(), goodV.size());
    int found = 0;
    uint8_t u[MAXN], v[MAXN];
    for (long long ui : goodU) {
        decode_idx(ui, u, F.n);
        for (long long vi : goodV) {
            if (ip_idx_coords(vi, u, F.n) != 0) continue;
            decode_idx(vi, v, F.n);
            found = 1;
            break;
        }
        if (found) break;
    }
    if (!found) {
        std::printf("INSERT_EXACT result=MAXIMAL no isotropic insertion\n");
        return 0;
    }
    if (F.M < MAXM) {
        std::memcpy(F.U[F.M], u, F.n);
        std::memcpy(F.V[F.M], v, F.n);
        F.M += 1;
        recompute_gram(F);
    }
    if (out_path) save_family(out_path, F);
    std::printf("INSERT_EXACT result=HIT M=%d bad=%d\n", F.M, F.bad);
    return 1;
}

static int mode_check(const char *path) {
    Family *Fp = new Family();
    Family &F = *Fp;
    if (!load_family(path, F)) {
        std::fprintf(stderr, "failed to load %s\n", path);
        delete Fp;
        return 1;
    }
    int diag = 0, off = 0;
    for (int i = 0; i < F.M; ++i) {
        if (F.G[i][i] != 0) ++diag;
        for (int j = 0; j < F.M; ++j)
            if (i != j && F.G[i][j] == 0) ++off;
    }
    std::printf("CHECK n=%d M=%d diag_fail=%d off_zero=%d sliced_agree=", F.n, F.M, diag,
                off);
    int agree = 1;
    for (int i = 0; i < F.M && agree; ++i)
        for (int j = 0; j < F.M; ++j) {
            int z = ip_zero_fast(F, i, j);
            if (z != (F.G[i][j] == 0)) {
                agree = 0;
                break;
            }
        }
    std::printf("%d\n", agree);
    int rc = (diag || off) ? 2 : 0;
    delete Fp;
    return rc;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        std::fprintf(stderr,
                     "usage: %s check|insert|sa|extend|lns ...\n", argv[0]);
        return 1;
    }
    std::string mode = argv[1];
    if (mode == "check" && argc >= 3) return mode_check(argv[2]);
    if (mode == "scan" && argc >= 5) {
        Family *Fp = new Family();
        if (!load_family(argv[2], *Fp)) {
            delete Fp;
            return 1;
        }
        int samples = std::atoi(argv[3]);
        Rng rng(std::strtoull(argv[4], nullptr, 10));
        int bestc = 1000000000;
        int zeros = 0;
        for (int s = 0; s < samples; ++s) {
            uint8_t u[MAXN], v[MAXN];
            if (!sample_isotropic_pair(rng, u, v, Fp->n)) continue;
            int dup = 0;
            for (int j = 0; j < Fp->M && !dup; ++j) {
                if (std::memcmp(u, Fp->U[j], Fp->n) == 0 || std::memcmp(v, Fp->V[j], Fp->n) == 0)
                    dup = 1;
            }
            if (dup) continue;
            int c = conflict_count_against(*Fp, u, v, -1);
            if (c < bestc) bestc = c;
            if (c == 0) ++zeros;
        }
        std::printf("SCAN n=%d M=%d samples=%d min_conflicts=%d zero_inserts=%d\n",
                    Fp->n, Fp->M, samples, bestc, zeros);
        delete Fp;
        return 0;
    }
    if (mode == "insert_exact" && argc >= 4) {
        Family *Fp = new Family();
        if (!load_family(argv[2], *Fp)) {
            delete Fp;
            return 1;
        }
        int hit = exact_insert(*Fp, argv[3]);
        delete Fp;
        return hit ? 0 : 3;
    }
    if (mode == "insert" && argc >= 6) {
        Family *Fp = new Family();
        if (!load_family(argv[2], *Fp)) {
            delete Fp;
            return 1;
        }
        int samples = std::atoi(argv[3]);
        uint64_t seed = std::strtoull(argv[4], nullptr, 10);
        Rng rng(seed);
        greedy_insert_one(*Fp, rng, samples);
        save_family(argv[5], *Fp);
        delete Fp;
        return 0;
    }
    if (mode == "sa" && argc >= 7) {
        Family *Fp = new Family();
        if (!load_family(argv[2], *Fp)) {
            delete Fp;
            return 1;
        }
        long long steps = std::atoll(argv[3]);
        uint64_t seed = std::strtoull(argv[4], nullptr, 10);
        double T0 = std::atof(argv[5]);
        const char *near = argc >= 8 ? argv[7] : "";
        int threads = 0;
        run_sa(*Fp, steps, seed, T0, argv[6], near, threads);
        delete Fp;
        return 0;
    }
    if (mode == "extend" && argc >= 8) {
        Family *Fp = new Family();
        if (!load_family(argv[2], *Fp)) {
            delete Fp;
            return 1;
        }
        int target = std::atoi(argv[3]);
        long long steps = std::atoll(argv[4]);
        uint64_t seed = std::strtoull(argv[5], nullptr, 10);
        double T0 = std::atof(argv[6]);
        const char *near = argc >= 9 ? argv[8] : "";
        Rng rng(seed);
        while (Fp->M < target) {
            if (!greedy_insert_one(*Fp, rng, 20000)) break;
        }
        run_sa(*Fp, steps, seed ^ 0xA5A5A5A5u, T0, argv[7], near, 0);
        delete Fp;
        return 0;
    }
    if (mode == "lns" && argc >= 6) {
        Family *Fp = new Family();
        if (!load_family(argv[2], *Fp)) {
            delete Fp;
            return 1;
        }
        int rounds = std::atoi(argv[3]);
        Rng rng(std::strtoull(argv[4], nullptr, 10));
        for (int r = 0; r < rounds; ++r) lns_round(*Fp, rng, 3);
        save_family(argv[5], *Fp);
        std::printf("LNS n=%d M=%d bad=%d\n", Fp->n, Fp->M, Fp->bad);
        delete Fp;
        return 0;
    }
    std::fprintf(stderr, "bad args\n");
    return 1;
}
