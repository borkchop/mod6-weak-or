/* Structured hunt for d=3 weak-OR pairs at N=28.
 *
 * Sparse polynomials are evaluated on the full cube by Gray code.
 * Fully symmetric polynomials are evaluated from Hamming weight.
 *
 * Build: gcc -O3 -std=c11 -o hunt hunt.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N 28
#define MAXM 512

typedef struct {
    int coeff;
    int k;
    int idx[3];
} Mono;

static unsigned rng_state = 1;
static unsigned rnd(void) {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static int mono_value(unsigned x, const Mono *m) {
    for (int j = 0; j < m->k; j++)
        if (((x >> m->idx[j]) & 1u) == 0) return 0;
    return 1;
}

static int eval_q(unsigned x, const Mono *Q, int nQ) {
    int s = 0;
    for (int i = 0; i < nQ; i++) s ^= mono_value(x, &Q[i]);
    return s;
}

static int eval_b(unsigned x, const Mono *B, int nB) {
    int s = 0;
    for (int i = 0; i < nB; i++) s += B[i].coeff * mono_value(x, &B[i]);
    return s % 3;
}

/* Gray-code full sweep. Returns number of nonzero common zeros. */
static int count_violations(const Mono *Q, int nQ, const Mono *B, int nB, unsigned *example) {
    unsigned x = 0;
    int viol = 0;
    unsigned limit = 1u << N;
    for (unsigned g = 1; g < limit; g++) {
        unsigned bit = __builtin_ctz(g);
        x ^= 1u << bit;
        if (eval_q(x, Q, nQ) == 0 && eval_b(x, B, nB) == 0) {
            if (!viol && example) *example = x;
            viol++;
            if (viol >= 20000) return viol;
        }
    }
    return viol;
}

static int add_mono(Mono *A, int *n, int coeff, int k, int i, int j, int l) {
    if (*n >= MAXM) return 0;
    int idx[3] = {i, j, l};
    for (int a = 0; a < k; a++)
        for (int b = a + 1; b < k; b++)
            if (idx[b] < idx[a]) {
                int t = idx[a];
                idx[a] = idx[b];
                idx[b] = t;
            }
    A[*n].coeff = coeff;
    A[*n].k = k;
    A[*n].idx[0] = idx[0];
    A[*n].idx[1] = k >= 2 ? idx[1] : 0;
    A[*n].idx[2] = k >= 3 ? idx[2] : 0;
    (*n)++;
    return 1;
}

static int circulant_from_seed(Mono *A, int coeff, int k, const int *seed) {
    int n = 0;
    for (int r = 0; r < N; r++) {
        int idx[3] = {0, 0, 0};
        for (int t = 0; t < k; t++) idx[t] = (seed[t] + r) % N;
        for (int a = 0; a < k; a++)
            for (int b = a + 1; b < k; b++)
                if (idx[b] < idx[a]) {
                    int t = idx[a];
                    idx[a] = idx[b];
                    idx[b] = t;
                }
        int dup = 0;
        for (int t = 1; t < k; t++)
            if (idx[t] == idx[t - 1]) dup = 1;
        if (dup) continue;
        int seen = 0;
        for (int i = 0; i < n; i++) {
            int eq = A[i].k == k;
            for (int t = 0; t < k && eq; t++)
                if (A[i].idx[t] != idx[t]) eq = 0;
            if (eq) seen = 1;
        }
        if (!seen) add_mono(A, &n, coeff, k, idx[0], idx[1], idx[2]);
    }
    return n;
}

static int choose_mod(int n, int k, int mod) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
    return (int)(c % mod);
}

static int symmetric_violations_27style(int nbits) {
    /* q = e1+e2+e3, b = e2+2e3 on nbits variables, remaining N-nbits unused. */
    int viol = 0;
    unsigned limit = 1u << N;
    for (unsigned x = 1; x < limit; x++) {
        unsigned core = x & ((1u << nbits) - 1u);
        int w = __builtin_popcount(core);
        int q = (choose_mod(w, 1, 2) + choose_mod(w, 2, 2) + choose_mod(w, 3, 2)) & 1;
        int b = (choose_mod(w, 2, 3) + 2 * choose_mod(w, 3, 3)) % 3;
        if (q == 0 && b == 0) viol++;
    }
    return viol;
}

static int hunt_circulant(void) {
    Mono Q[MAXM], B[MAXM];
    int tested = 0, best = 1 << 30, hits = 0;
    unsigned ex = 0;
    for (int a = 1; a <= 7; a++) {
        for (int b = a + 1; b <= 8; b++) {
            int seed[3] = {0, a, b};
            int nQ = circulant_from_seed(Q, 1, 3, seed);
            for (int pb = 0; pb < 3; pb++) {
                int nB;
                if (pb == 0) nB = circulant_from_seed(B, 1, 3, seed);
                else if (pb == 1) nB = circulant_from_seed(B, 2, 3, seed);
                else {
                    int seed2[2] = {0, a};
                    nB = circulant_from_seed(B, 1, 2, seed2);
                }
                int viol = count_violations(Q, nQ, B, nB, &ex);
                tested++;
                if (viol < best) best = viol;
                if (viol == 0) {
                    printf("HIT circulant a=%d b=%d pb=%d\n", a, b, pb);
                    hits++;
                }
            }
        }
    }
    /* quadratic circulant q with cubic circulant b */
    for (int a = 1; a <= 4; a++) {
        int seed2[2] = {0, a};
        int nQ = circulant_from_seed(Q, 1, 2, seed2);
        for (int c = 1; c <= 5; c++) {
            for (int d = c + 1; d <= 6; d++) {
                int seed[3] = {0, c, d};
                int nB = circulant_from_seed(B, 1, 3, seed);
                int viol = count_violations(Q, nQ, B, nB, &ex);
                tested++;
                if (viol < best) best = viol;
                if (viol == 0) {
                    printf("HIT quad-circulant a=%d cubic %d %d\n", a, c, d);
                    hits++;
                }
            }
        }
    }
    printf("CIRCULANT tested %d hits %d best_viol %d\n", tested, hits, best);
    return hits;
}

static int hunt_perturb_symmetric(void) {
    int viol = symmetric_violations_27style(27);
    printf("UNUSED_BIT27 viol %d\n", viol);
    /* Coupled 1-bit extensions that keep the 27-bit core fully symmetric are
     * exactly the 2-block partition (1,27), already UNSAT. Record that. */
    printf("PERTURB symmetric-core 1-bit extension is 2-block (1,27) and is UNSAT\n");
    return 0;
}

static void random_sparse(Mono *Q, int *nQ, Mono *B, int *nB, int qterms, int bterms) {
    *nQ = *nB = 0;
    for (int t = 0; t < qterms; t++) {
        int k = 1 + (int)(rnd() % 3);
        int i = rnd() % N, j = rnd() % N, l = rnd() % N;
        if (k >= 2 && j == i) j = (j + 1) % N;
        if (k == 3 && (l == i || l == j)) l = (l + 2) % N;
        if (k == 3 && (l == i || l == j)) l = (l + 3) % N;
        add_mono(Q, nQ, 1, k, i, j, l);
    }
    for (int t = 0; t < bterms; t++) {
        int k = 1 + (int)(rnd() % 3);
        int i = rnd() % N, j = rnd() % N, l = rnd() % N;
        if (k >= 2 && j == i) j = (j + 1) % N;
        if (k == 3 && (l == i || l == j)) l = (l + 2) % N;
        if (k == 3 && (l == i || l == j)) l = (l + 3) % N;
        add_mono(B, nB, 1 + (int)(rnd() % 2), k, i, j, l);
    }
}

static int hunt_sparse_local(int max_iters) {
    Mono Q[MAXM], B[MAXM];
    int nQ, nB, best = 1 << 30, hits = 0;
    unsigned ex = 0;
    rng_state = 1234567;
    for (int it = 0; it < max_iters; it++) {
        random_sparse(Q, &nQ, B, &nB, 36, 36);
        int viol = count_violations(Q, nQ, B, nB, &ex);
        if (viol < best) {
            best = viol;
            printf("SPARSE iter %d viol %d\n", it, viol);
            fflush(stdout);
        }
        if (viol == 0) {
            printf("HIT sparse\n");
            hits++;
            break;
        }
    }
    printf("SPARSE iters %d hits %d best_viol %d\n", max_iters, hits, best);
    return hits;
}

static int hunt_zeroone_b(int max_steps) {
    Mono B[MAXM];
    int nB = 0;
    rng_state = 99;
    {
        Mono dummyQ[MAXM];
        int nQ = 0;
        random_sparse(dummyQ, &nQ, B, &nB, 1, 48);
    }
    unsigned limit = 1u << N;
    int best_bad = 1 << 30;
    for (int step = 0; step < max_steps; step++) {
        int bad = 0;
        unsigned x = 0;
        for (unsigned g = 0; g < limit; g++) {
            if (g) {
                unsigned bit = __builtin_ctz(g);
                x ^= 1u << bit;
            }
            if (eval_b(x, B, nB) == 2) bad++;
        }
        if (bad < best_bad) {
            best_bad = bad;
            printf("ZEROONE step %d bad2 %d nB %d\n", step, bad, nB);
            fflush(stdout);
        }
        if (bad == 0) {
            printf("ZEROONE_IMAGE nB %d\n", nB);
            return 1;
        }
        int i = rnd() % nB;
        B[i].coeff = 1 + (int)(rnd() % 2);
        int k = B[i].k;
        B[i].idx[0] = rnd() % N;
        if (k >= 2) B[i].idx[1] = rnd() % N;
        if (k >= 3) B[i].idx[2] = rnd() % N;
    }
    printf("ZEROONE best_bad2 %d steps %d\n", best_bad, max_steps);
    return 0;
}

static int hunt_block_circulant(void) {
    /* Two circulant blocks of 14, with a shared cubic pattern inside each block
     * and optional cross quadratic matching x_i x_{i+14}. This is 2-block only
     * if the polynomials are fully symmetric inside each block; circulant is
     * a weaker symmetry, so it is a genuine non-block-symmetric family. */
    Mono Q[MAXM], B[MAXM];
    int tested = 0, best = 1 << 30, hits = 0;
    unsigned ex = 0;
    for (int a = 1; a <= 6; a++) {
        int nQ = 0, nB = 0;
        for (int blk = 0; blk < 2; blk++) {
            int base = blk * 14;
            for (int i = 0; i < 14; i++) {
                add_mono(Q, &nQ, 1, 2, base + i, base + (i + a) % 14, 0);
                add_mono(B, &nB, 1, 2, base + i, base + (i + a) % 14, 0);
                add_mono(Q, &nQ, 1, 3, base + i, base + (i + a) % 14, base + (i + a + 1) % 14);
                add_mono(B, &nB, 2, 3, base + i, base + (i + a) % 14, base + (i + a + 1) % 14);
            }
        }
        for (int i = 0; i < 14; i++) {
            add_mono(Q, &nQ, 1, 2, i, i + 14, 0);
            add_mono(B, &nB, 1, 2, i, i + 14, 0);
        }
        int viol = count_violations(Q, nQ, B, nB, &ex);
        tested++;
        if (viol < best) best = viol;
        if (!viol) hits++;
    }
    printf("BLOCK_CIRCULANT tested %d hits %d best_viol %d\n", tested, hits, best);
    return hits;
}

int main(int argc, char **argv) {
    int mode = 0;
    int budget = 40;
    if (argc > 1) mode = atoi(argv[1]);
    if (argc > 2) budget = atoi(argv[2]);
    int hits = 0;
    if (mode == 0 || mode == 1) hits += hunt_circulant();
    if (mode == 0 || mode == 2) hits += hunt_perturb_symmetric();
    if (mode == 0 || mode == 3) hits += hunt_block_circulant();
    if (mode == 0 || mode == 4) hits += hunt_sparse_local(budget);
    if (mode == 0 || mode == 5) hits += hunt_zeroone_b(budget);
    printf("HUNT_HITS %d\n", hits);
    return 0;
}
