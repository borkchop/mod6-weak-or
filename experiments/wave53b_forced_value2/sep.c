/* Exact linear and Boolean F_3 separator engine.
 *
 * Convention (repository origin-separator convention):
 *   q : {0,1}^N -> F_2 has q(0) = 0 and degree <= d.
 *   Z(q) = {x : q(x) = 0}.
 *   A separator of degree <= K is a multilinear Q over F_3 with
 *   Q(0) = 1 and Q(x) = 0 for every x in Z(q) \ {0}.
 *   A Boolean separator additionally satisfies Q(x) in {0,1} for every
 *   Boolean x.  Equivalently, F = 1 - Q is a ternary partner of degree
 *   <= K covering Z(q) \ {0}.
 *
 * Build:
 *   gcc -O3 -march=native -o sep sep.c
 *
 * Modes:
 *   sep self
 *   sep linear N K ANF
 *   sep space  N K ANF          print dim, forced-2 points, and value tables
 *   sep anf2tt N ANF
 *
 * ANF is a comma-separated list of hex monomial masks, matching
 * experiments/wave52b_nullcert.  "-" means the zero polynomial.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

enum { MAXN = 16 };

static int N, L;

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(1); }

static int popc(uint32_t x) { return __builtin_popcount(x); }

static int binom(int n, int r) {
    if (r < 0 || r > n) return 0;
    long v = 1;
    for (int i = 1; i <= r; i++) v = v * (n - r + i) / i;
    return (int)v;
}

static int monomial_count(int n, int k) {
    int c = 0;
    for (int d = 0; d <= k; d++) c += binom(n, d);
    return c;
}

static void list_monomials(int n, int k, uint32_t *mons) {
    int c = 0;
    for (int d = 0; d <= k; d++)
        for (uint32_t s = 0; s < (1u << n); s++)
            if (popc(s) == d) mons[c++] = s;
}

static void parse_anf(const char *s, uint8_t *anf) {
    memset(anf, 0, (size_t)L);
    char *buf = strdup(s), *tok = strtok(buf, ",");
    while (tok) {
        if (strcmp(tok, "-") && strcmp(tok, "")) {
            uint32_t m = (uint32_t)strtoul(tok, NULL, 16);
            if (m >= (uint32_t)L) die("monomial out of range");
            anf[m] ^= 1;
        }
        tok = strtok(NULL, ",");
    }
    free(buf);
}

static void tt_of_f2(const uint8_t *anf, uint8_t *tt) {
    memcpy(tt, anf, (size_t)L);
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < (uint32_t)L; m++)
            if (m & bit) tt[m] ^= tt[m ^ bit];
    }
}

/* F_3 zeta: coeff[m] -> value[x] = sum_{m subset x} coeff[m]. */
static void zeta3(uint8_t *a) {
    for (int i = 0; i < N; i++) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < (uint32_t)L; m++)
            if (m & bit) a[m] = (uint8_t)((a[m] + a[m ^ bit]) % 3);
    }
}

/* ---------- incremental F_3 row basis on monomials of degree <= K ---------- */

typedef struct {
    int C, rank;
    uint32_t *mons;
    uint8_t *rows;     /* rank rows, each length C, already in echelon */
    int *piv;          /* pivot column of each stored row */
    uint8_t *rhs;      /* right-hand side of each stored row */
    uint8_t *work;
} Basis;

static Basis *basis_new(int K) {
    Basis *B = calloc(1, sizeof(Basis));
    B->C = monomial_count(N, K);
    B->mons = malloc((size_t)B->C * sizeof(uint32_t));
    list_monomials(N, K, B->mons);
    B->rows = calloc((size_t)B->C * B->C, 1);
    B->piv = malloc((size_t)B->C * sizeof(int));
    B->rhs = calloc((size_t)B->C, 1);
    B->work = malloc((size_t)B->C);
    return B;
}

static void basis_free(Basis *B) {
    free(B->mons); free(B->rows); free(B->piv); free(B->rhs); free(B->work); free(B);
}

static void row_of(const Basis *B, uint32_t x, uint8_t *row) {
    for (int j = 0; j < B->C; j++)
        row[j] = ((x & B->mons[j]) == B->mons[j]) ? 1 : 0;
}

/* Reduce row/rhs against the current basis. Returns pivot column or -1. */
static int reduce(Basis *B, uint8_t *row, uint8_t *rhs) {
    for (int r = 0; r < B->rank; r++) {
        int p = B->piv[r];
        uint8_t f = row[p];
        if (!f) continue;
        const uint8_t *src = B->rows + (size_t)r * B->C;
        for (int j = 0; j < B->C; j++)
            row[j] = (uint8_t)((row[j] + (3 - f) * src[j]) % 3);
        *rhs = (uint8_t)((*rhs + (3 - f) * B->rhs[r]) % 3);
    }
    for (int j = 0; j < B->C; j++) if (row[j]) return j;
    return -1;
}

/* Insert a constraint row = rhs. Returns 0 if consistent, -1 if contradiction. */
static int insert_constraint(Basis *B, uint8_t *row, uint8_t rhs) {
    int p = reduce(B, row, &rhs);
    if (p < 0) return rhs ? -1 : 0;
    /* normalize pivot to 1 */
    if (row[p] == 2) {
        for (int j = 0; j < B->C; j++) row[j] = (uint8_t)((2 * row[j]) % 3);
        rhs = (uint8_t)((2 * rhs) % 3);
    }
    /* eliminate this pivot from earlier rows */
    for (int r = 0; r < B->rank; r++) {
        uint8_t f = B->rows[(size_t)r * B->C + p];
        if (!f) continue;
        uint8_t *dst = B->rows + (size_t)r * B->C;
        for (int j = 0; j < B->C; j++)
            dst[j] = (uint8_t)((dst[j] + (3 - f) * row[j]) % 3);
        B->rhs[r] = (uint8_t)((B->rhs[r] + (3 - f) * rhs) % 3);
    }
    memcpy(B->rows + (size_t)B->rank * B->C, row, (size_t)B->C);
    B->piv[B->rank] = p;
    B->rhs[B->rank] = rhs;
    B->rank++;
    return 0;
}

typedef struct {
    int ok;          /* 1 if a linear separator exists */
    int C, dim;
    int *free_col;
    uint8_t *part;   /* particular coefficient vector, length C */
    uint8_t *kern;   /* dim rows, each length C */
    uint32_t *mons;
} Space;

static void space_free(Space *S) {
    if (!S) return;
    free(S->free_col); free(S->part); free(S->kern); free(S->mons); free(S);
}

static Space *separator_space(const uint8_t *tt, int K) {
    Basis *B = basis_new(K);
    uint8_t *row = malloc((size_t)B->C);
    /* nonzero zeros */
    for (uint32_t x = 1; x < (uint32_t)L; x++) if (!tt[x]) {
        row_of(B, x, row);
        if (insert_constraint(B, row, 0) < 0) {
            free(row); basis_free(B); return NULL;
        }
    }
    row_of(B, 0, row);
    if (insert_constraint(B, row, 1) < 0) {
        free(row); basis_free(B);
        Space *S = calloc(1, sizeof(Space));
        S->ok = 0;
        return S;
    }
    Space *S = calloc(1, sizeof(Space));
    S->ok = 1;
    S->C = B->C;
    S->mons = malloc((size_t)B->C * sizeof(uint32_t));
    memcpy(S->mons, B->mons, (size_t)B->C * sizeof(uint32_t));
    int *is_piv = calloc((size_t)B->C, sizeof(int));
    for (int r = 0; r < B->rank; r++) is_piv[B->piv[r]] = 1;
    S->dim = B->C - B->rank;
    S->free_col = malloc((size_t)(S->dim ? S->dim : 1) * sizeof(int));
    int nf = 0;
    for (int j = 0; j < B->C; j++) if (!is_piv[j]) S->free_col[nf++] = j;
    S->part = calloc((size_t)B->C, 1);
    for (int r = 0; r < B->rank; r++) S->part[B->piv[r]] = B->rhs[r];
    S->kern = calloc((size_t)(S->dim ? S->dim : 1) * B->C, 1);
    for (int f = 0; f < S->dim; f++) {
        uint8_t *v = S->kern + (size_t)f * B->C;
        int fc = S->free_col[f];
        v[fc] = 1;
        for (int r = 0; r < B->rank; r++) {
            uint8_t a = B->rows[(size_t)r * B->C + fc];
            v[B->piv[r]] = (uint8_t)((3 - a) % 3); /* pivot + a*free = 0 */
        }
    }
    free(is_piv); free(row); basis_free(B);
    return S;
}

static void eval_coeffs(const Space *S, const uint8_t *coeff, uint8_t *vals) {
    memset(vals, 0, (size_t)L);
    for (int j = 0; j < S->C; j++) if (coeff[j]) vals[S->mons[j]] = coeff[j];
    zeta3(vals);
}

static void emit_anf_hex(const uint8_t *anf) {
    int first = 1;
    for (int m = 0; m < L; m++) if (anf[m]) {
        if (!first) putchar(',');
        printf("%x", m);
        first = 0;
    }
    if (first) putchar('-');
}

static int anf_degree_f2(const uint8_t *anf) {
    int d = 0;
    for (int m = 0; m < L; m++) if (anf[m] && popc((uint32_t)m) > d) d = popc((uint32_t)m);
    return d;
}

/* exhaustive self-test for N <= 4: compare linear decision with brute force */
static int brute_linear(const uint8_t *tt, int K) {
    int C = monomial_count(N, K);
    uint32_t *mons = malloc((size_t)C * sizeof(uint32_t));
    list_monomials(N, K, mons);
    long total = 1;
    for (int i = 0; i < C; i++) {
        total *= 3;
        if (total > 20000000L) { free(mons); return -1; }
    }
    uint8_t *coeff = calloc((size_t)C, 1);
    uint8_t *vals = malloc((size_t)L);
    int found = 0;
    for (long code = 0; code < total && !found; code++) {
        long t = code;
        for (int j = 0; j < C; j++) { coeff[j] = (uint8_t)(t % 3); t /= 3; }
        memset(vals, 0, (size_t)L);
        for (int j = 0; j < C; j++) if (coeff[j]) vals[mons[j]] = coeff[j];
        zeta3(vals);
        if (vals[0] != 1) continue;
        int good = 1;
        for (int x = 1; x < L; x++) if (!tt[x] && vals[x]) { good = 0; break; }
        if (good) found = 1;
    }
    free(mons); free(coeff); free(vals);
    return found;
}

static void self_test(void) {
    int checked = 0, mismatch = 0;
    for (N = 1; N <= 4; N++) {
        L = 1 << N;
        uint8_t *anf = calloc((size_t)L, 1);
        uint8_t *tt = calloc((size_t)L, 1);
        /* all q with q(0)=0 and degree <= 2, plus a few higher masks via enumeration of ANF bits for N<=3 */
        int bits = 0;
        uint32_t masks[32];
        for (uint32_t m = 1; m < (uint32_t)L; m++) if (popc(m) <= (N <= 3 ? N : 2)) masks[bits++] = m;
        int total = 1 << bits;
        for (int code = 0; code < total; code++) {
            memset(anf, 0, (size_t)L);
            for (int b = 0; b < bits; b++) if ((code >> b) & 1) anf[masks[b]] = 1;
            tt_of_f2(anf, tt);
            if (tt[0]) continue;
            for (int K = 0; K <= N; K++) {
                Space *S = separator_space(tt, K);
                int eng = S && S->ok;
                int bru = brute_linear(tt, K);
                checked++;
                if (bru >= 0 && eng != bru) {
                    mismatch++;
                    fprintf(stderr, "mismatch N=%d K=%d code=%d eng=%d bru=%d\n", N, K, code, eng, bru);
                }
                space_free(S);
            }
        }
        free(anf); free(tt);
    }
    printf("SELF checked=%d mismatch=%d\n", checked, mismatch);
    if (mismatch) exit(1);
}

static void usage(void) {
    die("usage: sep self | linear N K ANF | space N K ANF | decide N K ANF | degree N ANF");
}

/* Complete search for coefficients in F_3^dim such that
 * base + sum c_f K_f takes no value 2.  Returns 1 and writes the witness
 * values if found, 0 if the affine space is exhausted. */
static int search_boolean(int dim, const uint8_t *base, const uint8_t *kvals,
                          uint8_t *out_vals, uint8_t *out_coeff, long *nodes) {
    uint8_t *vals = malloc((size_t)L);
    uint8_t *coeff = calloc((size_t)(dim ? dim : 1), 1);
    memcpy(vals, base, (size_t)L);
    int found = 0;
    /* iterative depth-first enumeration, last free variable changes fastest */
    int depth = 0;
    if (dim == 0) {
        int bad = 0;
        for (int x = 0; x < L; x++) if (vals[x] == 2) { bad = 1; break; }
        if (!bad) { found = 1; memcpy(out_vals, vals, (size_t)L); }
        *nodes = 1;
        free(vals); free(coeff);
        return found;
    }
    /* stack frames: current assignment of coeff[0..dim) */
    for (;;) {
        (*nodes)++;
        if (*nodes > 3000000L) { free(vals); free(coeff); return -1; }
        /* prune if some coordinate is 2 and no remaining variable can change it */
        int blocked = 0;
        for (int x = 0; x < L && !blocked; x++) if (vals[x] == 2) {
            int movable = 0;
            for (int f = depth; f < dim; f++)
                if (kvals[(size_t)f * L + x]) { movable = 1; break; }
            if (!movable) blocked = 1;
        }
        if (!blocked && depth == dim) {
            found = 1;
            memcpy(out_vals, vals, (size_t)L);
            memcpy(out_coeff, coeff, (size_t)dim);
            break;
        }
        if (!blocked && depth < dim) {
            depth++;
            continue;
        }
        /* backtrack and advance the deepest variable that can still increase */
        while (depth > 0) {
            depth--;
            const uint8_t *kv = kvals + (size_t)depth * L;
            /* undo current coeff */
            if (coeff[depth]) {
                uint8_t sub = coeff[depth];
                for (int x = 0; x < L; x++)
                    vals[x] = (uint8_t)((vals[x] + (3 - sub) * kv[x]) % 3);
            }
            if (coeff[depth] < 2) {
                coeff[depth]++;
                for (int x = 0; x < L; x++)
                    vals[x] = (uint8_t)((vals[x] + kv[x]) % 3);
                depth++;
                goto next_node;
            }
            coeff[depth] = 0;
        }
        break;
        next_node: ;
    }
    free(vals); free(coeff);
    return found;
}

int main(int argc, char **argv) {
    if (argc < 2) usage();
    if (!strcmp(argv[1], "self")) { self_test(); return 0; }
    if (argc < 4) usage();
    N = atoi(argv[2]);
    if (N < 1 || N > MAXN) die("N out of range");
    L = 1 << N;
    uint8_t *anf = calloc((size_t)L, 1);
    uint8_t *tt = calloc((size_t)L, 1);
    if (!strcmp(argv[1], "degree")) {
        parse_anf(argv[3], anf);
        tt_of_f2(anf, tt);
        printf("DEGREE %d ZERO %d\n", anf_degree_f2(anf), tt[0]);
        return 0;
    }
    if (argc < 5) usage();
    int K = atoi(argv[3]);
    parse_anf(argv[4], anf);
    tt_of_f2(anf, tt);
    if (tt[0]) die("q(0) != 0");
    if (!strcmp(argv[1], "linear")) {
        Space *S = separator_space(tt, K);
        int nz = 0;
        for (int x = 0; x < L; x++) if (!tt[x]) nz++;
        if (!S || !S->ok) printf("LINEAR 0 NZ %d\n", nz);
        else printf("LINEAR 1 DIM %d NZ %d DEGQ %d\n", S->dim, nz, anf_degree_f2(anf));
        space_free(S);
        return 0;
    }
    if (!strcmp(argv[1], "space")) {
        Space *S = separator_space(tt, K);
        int nz = 0;
        for (int x = 0; x < L; x++) if (!tt[x]) nz++;
        if (!S || !S->ok) {
            printf("SPACE LINEAR 0 NZ %d DEGQ %d\n", nz, anf_degree_f2(anf));
            space_free(S);
            return 0;
        }
        uint8_t *base = malloc((size_t)L);
        eval_coeffs(S, S->part, base);
        uint8_t *kvals = malloc((size_t)(S->dim ? S->dim : 1) * L);
        for (int f = 0; f < S->dim; f++)
            eval_coeffs(S, S->kern + (size_t)f * S->C, kvals + (size_t)f * L);
        int forced2 = 0, forced_any = 0;
        uint32_t first_forced2 = 0xffffffffu;
        for (int x = 0; x < L; x++) {
            int fixed = 1;
            for (int f = 0; f < S->dim; f++) if (kvals[(size_t)f * L + x]) { fixed = 0; break; }
            if (!fixed) continue;
            forced_any++;
            if (base[x] == 2) {
                if (!forced2) first_forced2 = (uint32_t)x;
                forced2++;
            }
        }
        printf("SPACE LINEAR 1 DIM %d NZ %d DEGQ %d FORCED %d FORCED2 %d FIRST2 %d\n",
               S->dim, nz, anf_degree_f2(anf), forced_any, forced2, forced2 ? (int)first_forced2 : -1);
        printf("BASE");
        for (int x = 0; x < L; x++) printf(" %d", base[x]);
        printf("\n");
        for (int f = 0; f < S->dim; f++) {
            printf("KERN");
            for (int x = 0; x < L; x++) printf(" %d", kvals[(size_t)f * L + x]);
            printf("\n");
        }
        /* one explicit linear separator, as F_3 ANF coefficients on monomial masks */
        printf("PART");
        for (int j = 0; j < S->C; j++) if (S->part[j]) printf(" %x:%d", S->mons[j], S->part[j]);
        printf("\n");
        free(base); free(kvals); space_free(S);
        return 0;
    }
    if (!strcmp(argv[1], "decide")) {
        Space *S = separator_space(tt, K);
        int nz = 0;
        for (int x = 0; x < L; x++) if (!tt[x]) nz++;
        if (!S || !S->ok) {
            printf("DECIDE LINEAR 0 BOOLEAN 0 NZ %d DEGQ %d\n", nz, anf_degree_f2(anf));
            space_free(S);
            return 0;
        }
        uint8_t *base = malloc((size_t)L);
        eval_coeffs(S, S->part, base);
        uint8_t *kvals = malloc((size_t)(S->dim ? S->dim : 1) * L);
        for (int f = 0; f < S->dim; f++)
            eval_coeffs(S, S->kern + (size_t)f * S->C, kvals + (size_t)f * L);
        int forced2 = 0, first2 = -1;
        for (int x = 0; x < L; x++) {
            int fixed = 1;
            for (int f = 0; f < S->dim; f++) if (kvals[(size_t)f * L + x]) { fixed = 0; break; }
            if (fixed && base[x] == 2) {
                if (first2 < 0) first2 = x;
                forced2++;
            }
        }
        int boolean = 0;
        long nodes = 0;
        uint8_t *wit = malloc((size_t)L);
        uint8_t *coeff = calloc((size_t)(S->dim ? S->dim : 1), 1);
        if (!forced2)
            boolean = search_boolean(S->dim, base, kvals, wit, coeff, &nodes);
        printf("DECIDE LINEAR 1 DIM %d NZ %d DEGQ %d FORCED2 %d FIRST2 %d BOOLEAN %d NODES %ld\n",
               S->dim, nz, anf_degree_f2(anf), forced2, first2, boolean, nodes);
        if (boolean) {
            /* Mobius inversion over F_3 recovers the multilinear coefficients. */
            uint8_t *cf = malloc((size_t)L);
            memcpy(cf, wit, (size_t)L);
            for (int i = 0; i < N; i++) {
                uint32_t bit = 1u << i;
                for (uint32_t m = 0; m < (uint32_t)L; m++) if (m & bit)
                    cf[m] = (uint8_t)((cf[m] + 3 - cf[m ^ bit]) % 3);
            }
            int deg = 0;
            for (int m = 0; m < L; m++) if (cf[m] && popc((uint32_t)m) > deg) deg = popc((uint32_t)m);
            printf("WITDEG %d ANF", deg);
            for (int m = 0; m < L; m++) if (cf[m]) printf(" %x:%d", m, cf[m]);
            printf("\n");
            free(cf);
        }
        free(base); free(kvals); free(wit); free(coeff); space_free(S);
        return 0;
    }
    usage();
    return 0;
}
