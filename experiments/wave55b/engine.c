/* Wave 55B: constrained subfamilies of Z/6Z matching-vector products.
 *
 * Compile:
 *   gcc -O3 -march=native -o experiments/wave55b/engine experiments/wave55b/engine.c
 *
 * Family file:
 *   n M
 *   M lines of n left coordinates
 *   M lines of n right coordinates
 *
 * Modes:
 *   greedy KIND FILE1 FILE2 RESTARTS SEED MAXM OUT
 *   localsearch KIND FILE1 FILE2 STEPS SEED MAXM OUT
 *   anneal_phi KIND FILE1 FILE2 STEPS SEED OUT
 *   hashes KIND FILE1 FILE2 OUT
 *   clique KIND FILE1 FILE2 TIMELIMIT_MS OUT
 *   extend KIND FILE1 FILE2 PAIRS MAXM OUT
 *   dump_conflicts KIND FILE1 FILE2 OUT
 *   conflicts KIND FILE1 FILE2
 *
 * KIND is concat, tensor, crt, or crt_dual.
 * OUT receives:
 *   M
 *   M lines "i j"
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 16
#define MAXM 512
#define MAXP 40000

enum { K_CONCAT = 0, K_TENSOR = 1, K_CRT = 2, K_CRT_DUAL = 3 };

static int N1, M1, N2, M2, KIND, P;
static uint8_t U1[MAXM][MAXN], V1[MAXM][MAXN], U2[MAXM][MAXN], V2[MAXM][MAXN];
static uint8_t G1[MAXM][MAXM], G2[MAXM][MAXM];
static int PI[MAXP], PJ[MAXP];
static uint64_t *CONF = NULL;
static int WORDS;

static uint64_t rng_state = 1;

static uint64_t rnd(void) {
    rng_state ^= rng_state << 7;
    rng_state ^= rng_state >> 9;
    rng_state ^= rng_state << 8;
    return rng_state;
}

static int rnd_int(int n) {
    return n <= 0 ? 0 : (int)(rnd() % (uint64_t)n);
}

static int parse_kind(const char *s) {
    if (!strcmp(s, "concat")) return K_CONCAT;
    if (!strcmp(s, "tensor")) return K_TENSOR;
    if (!strcmp(s, "crt")) return K_CRT;
    if (!strcmp(s, "crt_dual")) return K_CRT_DUAL;
    fprintf(stderr, "unknown kind %s\n", s);
    exit(1);
}

static void load_family(const char *path, int *n, int *m,
                        uint8_t U[MAXM][MAXN], uint8_t V[MAXM][MAXN]) {
    FILE *f = fopen(path, "r");
    if (!f) {
        perror(path);
        exit(1);
    }
    if (fscanf(f, "%d %d", n, m) != 2) {
        fprintf(stderr, "bad header %s\n", path);
        exit(1);
    }
    if (*n < 1 || *n > MAXN || *m < 1 || *m > MAXM) {
        fprintf(stderr, "family too large %s n=%d M=%d\n", path, *n, *m);
        exit(1);
    }
    for (int i = 0; i < *m; i++) {
        for (int k = 0; k < *n; k++) {
            int x;
            if (fscanf(f, "%d", &x) != 1) {
                fprintf(stderr, "short U %s\n", path);
                exit(1);
            }
            U[i][k] = (uint8_t)(x % 6);
        }
    }
    for (int i = 0; i < *m; i++) {
        for (int k = 0; k < *n; k++) {
            int x;
            if (fscanf(f, "%d", &x) != 1) {
                fprintf(stderr, "short V %s\n", path);
                exit(1);
            }
            V[i][k] = (uint8_t)(x % 6);
        }
    }
    fclose(f);
}

static void build_grams(void) {
    for (int i = 0; i < M1; i++) {
        for (int j = 0; j < M1; j++) {
            int s = 0;
            for (int k = 0; k < N1; k++) s += U1[i][k] * V1[j][k];
            G1[i][j] = (uint8_t)(s % 6);
        }
    }
    for (int i = 0; i < M2; i++) {
        for (int j = 0; j < M2; j++) {
            int s = 0;
            for (int k = 0; k < N2; k++) s += U2[i][k] * V2[j][k];
            G2[i][j] = (uint8_t)(s % 6);
        }
    }
}

static int ip_concat_zero(int i, int j, int k, int l) {
    return ((G1[i][k] + G2[j][l]) % 6) == 0;
}

static int ip_tensor_zero(int i, int j, int k, int l) {
    return ((G1[i][k] * G2[j][l]) % 6) == 0;
}

static int ip_crt_zero(int i, int j, int k, int l) {
    return (G1[i][k] % 2) == 0 && (G2[j][l] % 3) == 0;
}

static int ip_crt_dual_zero(int i, int j, int k, int l) {
    return (G1[i][k] % 3) == 0 && (G2[j][l] % 2) == 0;
}

static int combined_zero(int i, int j, int k, int l) {
    if (KIND == K_CONCAT) return ip_concat_zero(i, j, k, l);
    if (KIND == K_TENSOR) return ip_tensor_zero(i, j, k, l);
    if (KIND == K_CRT) return ip_crt_zero(i, j, k, l);
    return ip_crt_dual_zero(i, j, k, l);
}

static int same_rep_u(int i, int j, int k, int l) {
    if (KIND == K_CONCAT) {
        for (int t = 0; t < N1; t++) if (U1[i][t] != U1[k][t]) return 0;
        for (int t = 0; t < N2; t++) if (U2[j][t] != U2[l][t]) return 0;
        return 1;
    }
    if (KIND == K_TENSOR) {
        for (int a = 0; a < N1; a++)
            for (int b = 0; b < N2; b++)
                if (((U1[i][a] * U2[j][b]) % 6) != ((U1[k][a] * U2[l][b]) % 6))
                    return 0;
        return 1;
    }
    if (KIND == K_CRT) {
        for (int t = 0; t < N1; t++) if ((U1[i][t] & 1) != (U1[k][t] & 1)) return 0;
        for (int t = 0; t < N2; t++) if ((U2[j][t] % 3) != (U2[l][t] % 3)) return 0;
        return 1;
    }
    for (int t = 0; t < N1; t++) if ((U1[i][t] % 3) != (U1[k][t] % 3)) return 0;
    for (int t = 0; t < N2; t++) if ((U2[j][t] & 1) != (U2[l][t] & 1)) return 0;
    return 1;
}

static int same_rep_v(int i, int j, int k, int l) {
    if (KIND == K_CONCAT) {
        for (int t = 0; t < N1; t++) if (V1[i][t] != V1[k][t]) return 0;
        for (int t = 0; t < N2; t++) if (V2[j][t] != V2[l][t]) return 0;
        return 1;
    }
    if (KIND == K_TENSOR) {
        for (int a = 0; a < N1; a++)
            for (int b = 0; b < N2; b++)
                if (((V1[i][a] * V2[j][b]) % 6) != ((V1[k][a] * V2[l][b]) % 6))
                    return 0;
        return 1;
    }
    if (KIND == K_CRT) {
        for (int t = 0; t < N1; t++) if ((V1[i][t] & 1) != (V1[k][t] & 1)) return 0;
        for (int t = 0; t < N2; t++) if ((V2[j][t] % 3) != (V2[l][t] % 3)) return 0;
        return 1;
    }
    for (int t = 0; t < N1; t++) if ((V1[i][t] % 3) != (V1[k][t] % 3)) return 0;
    for (int t = 0; t < N2; t++) if ((V2[j][t] & 1) != (V2[l][t] & 1)) return 0;
    return 1;
}

static int pair_conflict(int a, int b) {
    if (a == b) return 0;
    int i = PI[a], j = PJ[a], k = PI[b], l = PJ[b];
    if (same_rep_u(i, j, k, l) || same_rep_v(i, j, k, l)) return 1;
    if (combined_zero(i, j, k, l) || combined_zero(k, l, i, j)) return 1;
    return 0;
}

static void enumerate_pairs(void) {
    P = M1 * M2;
    if (P > MAXP) {
        fprintf(stderr, "product %d exceeds MAXP\n", P);
        exit(1);
    }
    int t = 0;
    for (int i = 0; i < M1; i++)
        for (int j = 0; j < M2; j++) {
            PI[t] = i;
            PJ[t] = j;
            t++;
        }
}

static void set_bit(uint64_t *row, int b) {
    row[b >> 6] |= 1ULL << (b & 63);
}

static int get_bit(const uint64_t *row, int b) {
    return (int)((row[b >> 6] >> (b & 63)) & 1ULL);
}

static void build_conflicts(void) {
    WORDS = (P + 63) / 64;
    CONF = (uint64_t *)calloc((size_t)P * (size_t)WORDS, sizeof(uint64_t));
    if (!CONF) {
        fprintf(stderr, "oom conflicts\n");
        exit(1);
    }
    for (int a = 0; a < P; a++) {
        uint64_t *row = CONF + (size_t)a * WORDS;
        for (int b = a + 1; b < P; b++) {
            if (pair_conflict(a, b)) {
                set_bit(row, b);
                set_bit(CONF + (size_t)b * WORDS, a);
            }
        }
    }
}

static int conflicts_with_set(int v, const int *S, int m) {
    const uint64_t *row = CONF + (size_t)v * WORDS;
    for (int t = 0; t < m; t++)
        if (get_bit(row, S[t])) return 1;
    return 0;
}

static int conflict_count(int v, const int *S, int m, int *who) {
    const uint64_t *row = CONF + (size_t)v * WORDS;
    int c = 0;
    for (int t = 0; t < m; t++) {
        if (get_bit(row, S[t])) {
            if (who && c < 4) who[c] = t;
            c++;
        }
    }
    return c;
}

static void write_pairs(const char *path, const int *S, int m) {
    FILE *f = stdout;
    if (path && strcmp(path, "-") != 0) {
        f = fopen(path, "w");
        if (!f) {
            perror(path);
            exit(1);
        }
    }
    fprintf(f, "%d\n", m);
    for (int t = 0; t < m; t++) fprintf(f, "%d %d\n", PI[S[t]], PJ[S[t]]);
    if (f != stdout) fclose(f);
}

static void shuffle(int *a, int n) {
    for (int i = n - 1; i > 0; i--) {
        int j = rnd_int(i + 1);
        int tmp = a[i];
        a[i] = a[j];
        a[j] = tmp;
    }
}

static int greedy_once(int *S, int cap) {
    int order[MAXP];
    for (int i = 0; i < P; i++) order[i] = i;
    shuffle(order, P);
    int m = 0;
    for (int t = 0; t < P && m < cap; t++) {
        int v = order[t];
        if (!conflicts_with_set(v, S, m)) S[m++] = v;
    }
    return m;
}

static int local_improve(int *S, int m, int cap, int steps) {
    int bestm = m;
    int best[MAXP];
    memcpy(best, S, (size_t)m * sizeof(int));
    uint8_t inS[MAXP];
    memset(inS, 0, (size_t)P);
    for (int t = 0; t < m; t++) inS[S[t]] = 1;

    for (int step = 0; step < steps; step++) {
        int v = rnd_int(P);
        if (inS[v]) continue;
        int who[4];
        int c = conflict_count(v, S, m, who);
        if (c == 0 && m < cap) {
            S[m++] = v;
            inS[v] = 1;
        } else if (c == 1) {
            int idx = who[0];
            inS[S[idx]] = 0;
            S[idx] = v;
            inS[v] = 1;
        } else if (c == 2 && (rnd() & 3) == 0) {
            /* Drop two blockers and insert v, then try to refill. */
            int a = who[0], b = who[1];
            if (a < b) {
                int tmp = a;
                a = b;
                b = tmp;
            }
            inS[S[a]] = 0;
            inS[S[b]] = 0;
            S[a] = S[m - 1];
            m--;
            if (b < m) S[b] = S[m - 1];
            m--;
            S[m++] = v;
            inS[v] = 1;
            for (int t = 0; t < P && m < cap; t++) {
                int w = rnd_int(P);
                if (!inS[w] && !conflicts_with_set(w, S, m)) {
                    S[m++] = w;
                    inS[w] = 1;
                }
            }
        }
        if (m > bestm) {
            bestm = m;
            memcpy(best, S, (size_t)m * sizeof(int));
        }
    }
    memcpy(S, best, (size_t)bestm * sizeof(int));
    return bestm;
}

static int graph_conflicts(const int *phi) {
    int conf = 0;
    for (int i = 0; i < M1; i++) {
        for (int k = i + 1; k < M1; k++) {
            int j = phi[i], l = phi[k];
            if (same_rep_u(i, j, k, l) || same_rep_v(i, j, k, l) ||
                combined_zero(i, j, k, l) || combined_zero(k, l, i, j))
                conf++;
        }
    }
    return conf;
}

static void graph_to_set(const int *phi, int *S, int *m) {
    *m = 0;
    for (int i = 0; i < M1; i++) {
        /* Map pair (i, phi[i]) back to pair index i * M2 + phi[i]. */
        S[(*m)++] = i * M2 + phi[i];
    }
}

static void write_phi_family(const char *path, const int *phi) {
    int S[MAXM];
    int m = 0;
    graph_to_set(phi, S, &m);
    write_pairs(path, S, m);
}

static int eval_phi_and_store(int *phi, int *best_conf, int *best_phi) {
    int c = graph_conflicts(phi);
    if (c < *best_conf) {
        *best_conf = c;
        memcpy(best_phi, phi, (size_t)M1 * sizeof(int));
    }
    return c;
}

static void mode_greedy(int restarts, int cap, const char *out) {
    int S[MAXP], best[MAXP];
    int bestm = 0;
    for (int r = 0; r < restarts; r++) {
        int m = greedy_once(S, cap);
        m = local_improve(S, m, cap, 2000);
        if (m > bestm) {
            bestm = m;
            memcpy(best, S, (size_t)m * sizeof(int));
        }
    }
    write_pairs(out, best, bestm);
    fprintf(stderr, "GREEDY kind=%d M=%d P=%d restarts=%d\n", KIND, bestm, P, restarts);
}

static void mode_localsearch(int steps, int cap, const char *out) {
    int S[MAXP];
    int m = greedy_once(S, cap);
    m = local_improve(S, m, cap, steps);
    write_pairs(out, S, m);
    fprintf(stderr, "LOCALSEARCH kind=%d M=%d P=%d steps=%d\n", KIND, m, P, steps);
}

static void fill_hash_phi(int hid, int *phi) {
    for (int i = 0; i < M1; i++) {
        int x = 0;
        if (hid == 0) x = i % M2;
        else if (hid == 1) x = (i + 1) % M2;
        else if (hid == 2) x = (M2 - 1 - (i % M2) + M2) % M2;
        else if (hid == 3) x = (2 * i + 1) % M2;
        else if (hid == 4) x = (3 * i + 2) % M2;
        else if (hid == 5) x = (5 * i + 1) % M2;
        else if (hid == 6) x = 0;
        else if (hid == 7) {
            int s = 0;
            for (int k = 0; k < N1; k++) s = (s + U1[i][k]) % M2;
            x = s;
        } else if (hid == 8) {
            int s = 0;
            for (int k = 0; k < N1; k++) s = (2 * s + (U1[i][k] & 1)) % M2;
            x = s;
        } else if (hid == 9) {
            int s = 0;
            for (int k = 0; k < N1; k++) s = (3 * s + (U1[i][k] % 3)) % M2;
            x = s;
        } else if (hid == 10) {
            int s = 0;
            for (int k = 0; k < N1; k++) s ^= (U1[i][k] * (k + 1));
            x = (s % M2 + M2) % M2;
        } else {
            x = rnd_int(M2);
        }
        phi[i] = x;
    }
}

static void mode_hashes(const char *out) {
    int phi[MAXM], best_phi[MAXM];
    int best_conf = M1 * M1;
    int best_id = -1;
    for (int hid = 0; hid <= 10; hid++) {
        fill_hash_phi(hid, phi);
        int c = graph_conflicts(phi);
        fprintf(stderr, "HASH %d conflicts=%d\n", hid, c);
        if (c < best_conf) {
            best_conf = c;
            best_id = hid;
            memcpy(best_phi, phi, (size_t)M1 * sizeof(int));
        }
    }
    fprintf(stderr, "HASH_BEST id=%d conflicts=%d\n", best_id, best_conf);
    if (best_conf == 0) write_phi_family(out, best_phi);
    else {
        /* Store the identity graph as a negative control if nothing matched. */
        fill_hash_phi(0, phi);
        write_phi_family(out, best_conf < graph_conflicts(phi) ? best_phi : phi);
    }
}

static void mode_anneal_phi(int steps, const char *out) {
    int phi[MAXM], best_phi[MAXM], cur_phi[MAXM];
    fill_hash_phi(0, phi);
    int cur = graph_conflicts(phi);
    int best = cur;
    memcpy(best_phi, phi, (size_t)M1 * sizeof(int));
    memcpy(cur_phi, phi, (size_t)M1 * sizeof(int));
    for (int step = 0; step < steps; step++) {
        memcpy(phi, cur_phi, (size_t)M1 * sizeof(int));
        int i = rnd_int(M1);
        if ((rnd() & 1) && M1 > 1) {
            int k = rnd_int(M1);
            int tmp = phi[i];
            phi[i] = phi[k];
            phi[k] = tmp;
        } else {
            phi[i] = rnd_int(M2);
        }
        int nxt = graph_conflicts(phi);
        int delta = nxt - cur;
        int accept = 0;
        if (delta <= 0) accept = 1;
        else {
            /* Occasional uphill move, cooler as steps proceed. */
            int thresh = 1 + (steps - step) / (steps / 8 + 1);
            if (rnd_int(thresh + delta) == 0) accept = 1;
        }
        if (accept) {
            cur = nxt;
            memcpy(cur_phi, phi, (size_t)M1 * sizeof(int));
        }
        if (cur < best) {
            best = cur;
            memcpy(best_phi, cur_phi, (size_t)M1 * sizeof(int));
            if (best == 0) break;
        }
    }
    fprintf(stderr, "ANNEAL_PHI kind=%d conflicts=%d steps=%d\n", KIND, best, steps);
    write_phi_family(out, best_phi);
}

/* Bron-Kerbosch with pivoting and a wall-clock limit, for small products. */
static int BK_best[MAXP], BK_bestm, BK_cur[MAXP], BK_curm;
static clock_t BK_deadline;
static int BK_timeout;

static int popcount_and(const uint64_t *a, const uint64_t *b) {
    int s = 0;
    for (int w = 0; w < WORDS; w++) s += __builtin_popcountll(a[w] & b[w]);
    return s;
}

static void bk_expand(uint64_t *Pset, uint64_t *Xset) {
    if (BK_timeout) return;
    if (clock() > BK_deadline) {
        BK_timeout = 1;
        return;
    }
    int empty = 1;
    for (int w = 0; w < WORDS; w++)
        if (Pset[w] || Xset[w]) {
            empty = 0;
            break;
        }
    if (empty) {
        if (BK_curm > BK_bestm) {
            BK_bestm = BK_curm;
            memcpy(BK_best, BK_cur, (size_t)BK_curm * sizeof(int));
        }
        return;
    }
    /* Pivot u maximising |P ∩ N(u)| over P ∪ X. */
    int pivot = -1, bestn = -1;
    for (int u = 0; u < P; u++) {
        if (!get_bit(Pset, u) && !get_bit(Xset, u)) continue;
        uint64_t tmp[1024];
        int n = 0;
        const uint64_t *Nu = CONF + (size_t)u * WORDS;
        /* Neighbours in the compatibility graph are non-conflicts, excluding self. */
        for (int w = 0; w < WORDS; w++) {
            uint64_t compat = ~Nu[w];
            if (w == (P >> 6) && (P & 63)) compat &= (1ULL << (P & 63)) - 1;
            if (w > (P >> 6)) compat = 0;
            tmp[w] = Pset[w] & compat;
            n += __builtin_popcountll(tmp[w]);
        }
        /* u conflicts with itself in CONF? diagonal is 0, so ~Nu includes u. Remove u. */
        if (get_bit(tmp, u)) n--;
        if (n > bestn) {
            bestn = n;
            pivot = u;
        }
    }
    uint64_t cand[1024];
    const uint64_t *Np = CONF + (size_t)pivot * WORDS;
    for (int w = 0; w < WORDS; w++) {
        uint64_t compat = ~Np[w];
        if (w == (P >> 6) && (P & 63)) compat &= (1ULL << (P & 63)) - 1;
        if (w > (P >> 6)) compat = 0;
        cand[w] = Pset[w] & compat;
    }
    if (pivot >= 0 && get_bit(cand, pivot))
        cand[pivot >> 6] &= ~(1ULL << (pivot & 63));

    for (int v = 0; v < P; v++) {
        if (!get_bit(cand, v)) continue;
        BK_cur[BK_curm++] = v;
        uint64_t P2[1024], X2[1024];
        const uint64_t *Nv = CONF + (size_t)v * WORDS;
        for (int w = 0; w < WORDS; w++) {
            uint64_t compat = ~Nv[w];
            if (w == (P >> 6) && (P & 63)) compat &= (1ULL << (P & 63)) - 1;
            if (w > (P >> 6)) compat = 0;
            /* exclude self from neighbourhood */
            P2[w] = Pset[w] & compat;
            X2[w] = Xset[w] & compat;
        }
        if (get_bit(P2, v)) P2[v >> 6] &= ~(1ULL << (v & 63));
        if (get_bit(X2, v)) X2[v >> 6] &= ~(1ULL << (v & 63));
        bk_expand(P2, X2);
        BK_curm--;
        Pset[v >> 6] &= ~(1ULL << (v & 63));
        set_bit(Xset, v);
        if (BK_timeout) return;
        if (BK_curm + popcount_and(Pset, Pset) <= BK_bestm) return;
    }
}

static void mode_clique(int timelimit_ms, const char *out) {
    if (WORDS > 1024) {
        fprintf(stderr, "clique too large\n");
        exit(1);
    }
    BK_bestm = 0;
    BK_curm = 0;
    BK_timeout = 0;
    BK_deadline = clock() + (clock_t)((double)timelimit_ms * CLOCKS_PER_SEC / 1000.0);
    /* Seed with a greedy clique so the bound is useful. */
    int S[MAXP];
    int gm = greedy_once(S, P);
    gm = local_improve(S, gm, P, 4000);
    BK_bestm = gm;
    memcpy(BK_best, S, (size_t)gm * sizeof(int));

    uint64_t Pset[1024], Xset[1024];
    memset(Pset, 0, sizeof(Pset));
    memset(Xset, 0, sizeof(Xset));
    for (int v = 0; v < P; v++) set_bit(Pset, v);
    bk_expand(Pset, Xset);
    write_pairs(out, BK_best, BK_bestm);
    fprintf(stderr, "CLIQUE kind=%d M=%d timeout=%d P=%d\n", KIND, BK_bestm, BK_timeout, P);
}

static int pair_index(int i, int j) {
    return i * M2 + j;
}

static int load_pair_set(const char *path, int *S) {
    FILE *f = fopen(path, "r");
    if (!f) {
        perror(path);
        exit(1);
    }
    int m = 0;
    if (fscanf(f, "%d", &m) != 1) {
        fprintf(stderr, "bad pair header\n");
        exit(1);
    }
    if (m < 0 || m > MAXP) {
        fprintf(stderr, "pair set too large\n");
        exit(1);
    }
    for (int t = 0; t < m; t++) {
        int i, j;
        if (fscanf(f, "%d %d", &i, &j) != 2) {
            fprintf(stderr, "short pair file\n");
            exit(1);
        }
        if (i < 0 || i >= M1 || j < 0 || j >= M2) {
            fprintf(stderr, "pair out of range\n");
            exit(1);
        }
        S[t] = pair_index(i, j);
    }
    fclose(f);
    return m;
}

static int extend_set(int *S, int m, int cap) {
    uint8_t inS[MAXP];
    memset(inS, 0, (size_t)P);
    for (int t = 0; t < m; t++) inS[S[t]] = 1;
    /* Verify the seed is a clique. */
    for (int a = 0; a < m; a++) {
        for (int b = a + 1; b < m; b++) {
            if (get_bit(CONF + (size_t)S[a] * WORDS, S[b])) {
                fprintf(stderr, "seed is not a valid subfamily\n");
                exit(1);
            }
        }
    }
    int added = 0;
    int changed = 1;
    while (changed && m < cap) {
        changed = 0;
        for (int v = 0; v < P && m < cap; v++) {
            if (inS[v]) continue;
            if (!conflicts_with_set(v, S, m)) {
                S[m++] = v;
                inS[v] = 1;
                added++;
                changed = 1;
            }
        }
    }
    fprintf(stderr, "EXTEND added=%d M=%d\n", added, m);
    return m;
}

static void mode_extend(const char *pairs, int cap, const char *out) {
    int S[MAXP];
    int m = load_pair_set(pairs, S);
    m = extend_set(S, m, cap);
    m = local_improve(S, m, cap, 8000);
    write_pairs(out, S, m);
}

static void mode_dump_conflicts(const char *path) {
    FILE *f = fopen(path, "w");
    if (!f) {
        perror(path);
        exit(1);
    }
    long long edges = 0;
    fprintf(f, "%d\n", P);
    for (int a = 0; a < P; a++) {
        const uint64_t *row = CONF + (size_t)a * WORDS;
        for (int b = a + 1; b < P; b++) {
            if (get_bit(row, b)) {
                fprintf(f, "%d %d\n", a, b);
                edges++;
            }
        }
    }
    fclose(f);
    fprintf(stderr, "DUMP P=%d conflicts=%lld\n", P, edges);
}

static void mode_conflicts(void) {
    long long edges = 0;
    for (int a = 0; a < P; a++)
        for (int b = a + 1; b < P; b++)
            if (get_bit(CONF + (size_t)a * WORDS, b)) edges++;
    long long total = (long long)P * (P - 1) / 2;
    printf("P=%d conflicts=%lld total_pairs=%lld density=%.6f\n",
           P, edges, total, total ? (double)edges / (double)total : 0.0);
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: engine MODE KIND FILE1 FILE2 ...\n");
        return 1;
    }
    const char *mode = argv[1];
    KIND = parse_kind(argv[2]);
    load_family(argv[3], &N1, &M1, U1, V1);
    load_family(argv[4], &N2, &M2, U2, V2);
    build_grams();
    enumerate_pairs();
    rng_state = 0x9e3779b97f4a7c15ULL;

    if (!strcmp(mode, "greedy")) {
        if (argc < 9) return 1;
        int restarts = atoi(argv[5]);
        rng_state ^= (uint64_t)strtoull(argv[6], NULL, 10) + 1;
        int cap = atoi(argv[7]);
        build_conflicts();
        mode_greedy(restarts, cap, argv[8]);
    } else if (!strcmp(mode, "localsearch")) {
        if (argc < 9) return 1;
        int steps = atoi(argv[5]);
        rng_state ^= (uint64_t)strtoull(argv[6], NULL, 10) + 1;
        int cap = atoi(argv[7]);
        build_conflicts();
        mode_localsearch(steps, cap, argv[8]);
    } else if (!strcmp(mode, "anneal_phi")) {
        if (argc < 8) return 1;
        int steps = atoi(argv[5]);
        rng_state ^= (uint64_t)strtoull(argv[6], NULL, 10) + 1;
        mode_anneal_phi(steps, argv[7]);
    } else if (!strcmp(mode, "hashes")) {
        if (argc < 6) return 1;
        mode_hashes(argv[5]);
    } else if (!strcmp(mode, "clique")) {
        if (argc < 7) return 1;
        int tl = atoi(argv[5]);
        build_conflicts();
        mode_clique(tl, argv[6]);
    } else if (!strcmp(mode, "extend")) {
        if (argc < 8) return 1;
        int cap = atoi(argv[6]);
        build_conflicts();
        mode_extend(argv[5], cap, argv[7]);
    } else if (!strcmp(mode, "dump_conflicts")) {
        if (argc < 6) return 1;
        build_conflicts();
        mode_dump_conflicts(argv[5]);
    } else if (!strcmp(mode, "conflicts")) {
        build_conflicts();
        mode_conflicts();
    } else {
        fprintf(stderr, "unknown mode %s\n", mode);
        return 1;
    }
    free(CONF);
    return 0;
}
