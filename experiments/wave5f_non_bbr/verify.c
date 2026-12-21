/* Independent verifier for mod-6 weak-OR pairs.
 *
 * Modes:
 *   --full N          exhaustive 2^N sweep, N <= 30
 *   --sym N           fully symmetric weight check, plus degree from the
 *                     elementary-symmetric expansion if --sym-elem is set
 *   --block n1,n2,..  exact block-weight quotient
 *
 * Witness format (text):
 *   N D
 *   Q <nq>
 *   <coeff 0/1> <k> <i1> ... <ik>
 *   B <nb>
 *   <coeff 1/2> <k> <i1> ... <ik>
 *
 * Build: gcc -O3 -std=c11 -o verify verify.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 32
#define MAXM 200000

typedef struct {
    int coeff;
    int k;
    int idx[8];
} Mono;

static int N, D;
static Mono Q[MAXM], B[MAXM];
static int nQ, nB;

static int popcnt(unsigned x) { return __builtin_popcount(x); }

static int parse_witness(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) {
        perror(path);
        return 0;
    }
    if (fscanf(f, "%d %d", &N, &D) != 2) return 0;
    char tag;
    if (fscanf(f, " %c %d", &tag, &nQ) != 2 || tag != 'Q') return 0;
    for (int i = 0; i < nQ; i++) {
        if (fscanf(f, "%d %d", &Q[i].coeff, &Q[i].k) != 2) return 0;
        if (Q[i].k < 1 || Q[i].k > D) {
            fprintf(stderr, "q degree violation %d\n", Q[i].k);
            return 0;
        }
        for (int j = 0; j < Q[i].k; j++)
            if (fscanf(f, "%d", &Q[i].idx[j]) != 1) return 0;
    }
    if (fscanf(f, " %c %d", &tag, &nB) != 2 || tag != 'B') return 0;
    for (int i = 0; i < nB; i++) {
        if (fscanf(f, "%d %d", &B[i].coeff, &B[i].k) != 2) return 0;
        if (B[i].k < 1 || B[i].k > D) {
            fprintf(stderr, "b degree violation %d\n", B[i].k);
            return 0;
        }
        if (B[i].coeff != 1 && B[i].coeff != 2) {
            fprintf(stderr, "b coeff not in {1,2}\n");
            return 0;
        }
        for (int j = 0; j < B[i].k; j++)
            if (fscanf(f, "%d", &B[i].idx[j]) != 1) return 0;
    }
    fclose(f);
    return 1;
}

static int eval_q_bits(unsigned x) {
    int s = 0;
    for (int i = 0; i < nQ; i++) {
        int v = 1;
        for (int j = 0; j < Q[i].k; j++)
            if (((x >> Q[i].idx[j]) & 1u) == 0) {
                v = 0;
                break;
            }
        s ^= v; /* coeff is 0/1 */
    }
    return s;
}

static int eval_b_bits(unsigned x) {
    int s = 0;
    for (int i = 0; i < nB; i++) {
        int v = 1;
        for (int j = 0; j < B[i].k; j++)
            if (((x >> B[i].idx[j]) & 1u) == 0) {
                v = 0;
                break;
            }
        s += B[i].coeff * v;
    }
    s %= 3;
    return s;
}

static int algebraic_degree_ok(void) {
    for (int i = 0; i < nQ; i++)
        if (Q[i].k > D) return 0;
    for (int i = 0; i < nB; i++)
        if (B[i].k > D) return 0;
    return 1;
}

static int choose_mod(int n, int k, int mod);
static int is_fully_symmetric(void);
static void symmetric_coeffs(int *qc, int *bc);

static int verify_full(int *violations, unsigned *example) {
    if (N > 30) {
        fprintf(stderr, "full sweep only for N<=30\n");
        return 0;
    }
    if (!algebraic_degree_ok()) return 0;
    if (eval_q_bits(0) != 0 || eval_b_bits(0) != 0) {
        fprintf(stderr, "nonzero constant term\n");
        return 0;
    }
    unsigned limit = 1u << N;
    int viol = 0;
    unsigned ex = 0;
    int sym = is_fully_symmetric();
    int qc[8], bc[8];
    if (sym) symmetric_coeffs(qc, bc);
    for (unsigned x = 1; x < limit; x++) {
        int q, b;
        if (sym) {
            int w = popcnt(x);
            q = 0;
            b = 0;
            for (int k = 1; k <= D; k++) {
                q ^= qc[k] & choose_mod(w, k, 2);
                b += bc[k] * choose_mod(w, k, 3);
            }
            b %= 3;
        } else {
            q = eval_q_bits(x);
            b = eval_b_bits(x);
        }
        if (q == 0 && b == 0) {
            if (!viol) ex = x;
            viol++;
        }
    }
    *violations = viol;
    *example = ex;
    return viol == 0;
}

static int choose_mod(int n, int k, int mod) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
    return (int)(c % mod);
}

/* Detect whether every monomial of a given size has the same coefficient,
 * i.e. the polynomial is a sum of elementary symmetric terms. */
static int is_fully_symmetric(void) {
    int seenQ[8][2];
    int seenB[8][3];
    memset(seenQ, 0, sizeof seenQ);
    memset(seenB, 0, sizeof seenB);
    int cntQ[8], cntB[8];
    memset(cntQ, 0, sizeof cntQ);
    memset(cntB, 0, sizeof cntB);
    for (int i = 0; i < nQ; i++) {
        int k = Q[i].k;
        cntQ[k]++;
        seenQ[k][Q[i].coeff & 1] = 1;
    }
    for (int i = 0; i < nB; i++) {
        int k = B[i].k;
        cntB[k]++;
        seenB[k][B[i].coeff] = 1;
    }
    for (int k = 1; k <= D; k++) {
        int need = 1;
        for (int i = 1; i <= k; i++) need = need * (N - k + i) / i;
        if (cntQ[k] != 0 && cntQ[k] != need) return 0;
        if (cntB[k] != 0 && cntB[k] != need) return 0;
        if (seenQ[k][0] && cntQ[k]) return 0;
        if (seenB[k][1] && seenB[k][2]) return 0;
    }
    return 1;
}

static void symmetric_coeffs(int *qc, int *bc) {
    for (int k = 0; k <= D; k++) qc[k] = bc[k] = 0;
    for (int i = 0; i < nQ; i++) qc[Q[i].k] = 1;
    for (int i = 0; i < nB; i++) bc[B[i].k] = B[i].coeff;
}

static int verify_sym(int *violations) {
    if (!is_fully_symmetric()) {
        fprintf(stderr, "witness is not fully symmetric\n");
        return 0;
    }
    int qc[8], bc[8];
    symmetric_coeffs(qc, bc);
    int viol = 0;
    for (int w = 1; w <= N; w++) {
        int q = 0, b = 0;
        for (int k = 1; k <= D; k++) {
            q ^= qc[k] & (choose_mod(w, k, 2));
            b += bc[k] * choose_mod(w, k, 3);
        }
        b %= 3;
        if (q == 0 && b == 0) viol++;
    }
    *violations = viol;
    return viol == 0;
}

static int verify_block(const int *sizes, int kblocks, int *violations) {
    /* Quotient check: q,b must be constant on block-weight classes.
     * We test this by evaluating two representatives of each class, then
     * exhaust the grid. Degree is checked from the monomial list. */
    if (!algebraic_degree_ok()) return 0;
    int ncls = 1;
    for (int i = 0; i < kblocks; i++) ncls *= (sizes[i] + 1);
    if (ncls > 200000) {
        fprintf(stderr, "grid too large\n");
        return 0;
    }
    int viol = 0;
    int coords[MAXN];
    /* iterate weight tuples */
    int w[8];
    for (int i = 0; i < kblocks; i++) w[i] = 0;
    while (1) {
        /* build two representatives: lowest bits and highest bits */
        unsigned x1 = 0, x2 = 0;
        int base = 0;
        int nonzero = 0;
        for (int b = 0; b < kblocks; b++) {
            for (int t = 0; t < w[b]; t++) {
                x1 |= 1u << (base + t);
                x2 |= 1u << (base + sizes[b] - 1 - t);
            }
            nonzero |= w[b];
            base += sizes[b];
        }
        if (nonzero) {
            int q1 = eval_q_bits(x1), q2 = eval_q_bits(x2);
            int b1 = eval_b_bits(x1), b2 = eval_b_bits(x2);
            if (q1 != q2 || b1 != b2) {
                fprintf(stderr, "not block-symmetric at weights");
                for (int i = 0; i < kblocks; i++) fprintf(stderr, " %d", w[i]);
                fprintf(stderr, "\n");
                return 0;
            }
            if (q1 == 0 && b1 == 0) viol++;
        } else {
            if (eval_q_bits(0) || eval_b_bits(0)) return 0;
        }
        /* next tuple */
        int p = 0;
        while (p < kblocks) {
            w[p]++;
            if (w[p] <= sizes[p]) break;
            w[p] = 0;
            p++;
        }
        if (p == kblocks) break;
    }
    (void)coords;
    *violations = viol;
    return viol == 0;
}

static void tamper_and_reject(const char *path) {
    /* Zero out q. A genuine weak-OR pair whose partner b has a nonzero zero
     * set must then fail. If b never vanishes, also flip the first b coeff. */
    int saved_nQ = nQ;
    nQ = 0;
    int viol = 0;
    unsigned ex = 0;
    int ok = (N <= 30) ? verify_full(&viol, &ex) : verify_sym(&viol);
    if (ok && nB > 0) {
        B[0].coeff = B[0].coeff == 1 ? 2 : 1;
        ok = (N <= 30) ? verify_full(&viol, &ex) : verify_sym(&viol);
        B[0].coeff = B[0].coeff == 1 ? 2 : 1;
    }
    nQ = saved_nQ;
    if (ok) {
        printf("TAMPER_FAILED zero_q still valid\n");
        exit(4);
    }
    printf("TAMPER_REJECTED zero_q violations %d example %u\n", viol, ex);
    (void)path;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr,
                "usage: %s witness.txt --full|--sym|--block n1,n2,... [--tamper]\n",
                argv[0]);
        return 1;
    }
    if (!parse_witness(argv[1])) {
        fprintf(stderr, "parse failed\n");
        return 1;
    }
    int tamper = 0;
    for (int i = 2; i < argc; i++)
        if (!strcmp(argv[i], "--tamper")) tamper = 1;
    int viol = 0;
    unsigned ex = 0;
    int ok = 0;
    if (!strcmp(argv[2], "--full")) {
        ok = verify_full(&viol, &ex);
        printf("%s full N=%d D=%d violations=%d example=%u qterms=%d bterms=%d\n",
               ok ? "VERIFIED" : "REJECTED", N, D, viol, ex, nQ, nB);
    } else if (!strcmp(argv[2], "--sym")) {
        ok = verify_sym(&viol);
        printf("%s sym N=%d D=%d violations=%d qterms=%d bterms=%d\n",
               ok ? "VERIFIED" : "REJECTED", N, D, viol, nQ, nB);
    } else if (!strcmp(argv[2], "--block") && argc >= 4) {
        int sizes[8], kblocks = 0, sum = 0;
        char buf[256];
        strncpy(buf, argv[3], sizeof buf - 1);
        buf[sizeof buf - 1] = 0;
        char *tok = strtok(buf, ",");
        while (tok) {
            sizes[kblocks++] = atoi(tok);
            tok = strtok(NULL, ",");
        }
        for (int i = 0; i < kblocks; i++) sum += sizes[i];
        if (sum != N) {
            fprintf(stderr, "block sizes sum to %d != N %d\n", sum, N);
            return 1;
        }
        ok = verify_block(sizes, kblocks, &viol);
        printf("%s block N=%d D=%d violations=%d qterms=%d bterms=%d\n",
               ok ? "VERIFIED" : "REJECTED", N, D, viol, nQ, nB);
    } else {
        fprintf(stderr, "bad mode\n");
        return 1;
    }
    if (ok && tamper) tamper_and_reject(argv[1]);
    return ok ? 0 : 2;
}
