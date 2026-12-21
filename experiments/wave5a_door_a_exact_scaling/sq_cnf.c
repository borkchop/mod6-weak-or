/* Emit a DIMACS CNF for a degree-<=D square-form partner, coefficient encoding.
 * Usage: sq_cnf parity|e123|dell N D [drop] > out.cnf
 * Variables: for each monomial mask m of weight 1..D, three one-hot vars.
 * Compile: gcc -O3 -std=c11 -o sq_cnf sq_cnf.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int N, M, D;
static uint8_t *q;
static int *cof; /* mask -> first var of triple, or 0 */
static int nextv = 1;
static int nclause = 0;

static int wt(int x) { return __builtin_popcount((unsigned)x); }

static void fill(const char *fam, int drop) {
    q = calloc(M, 1);
    if (!strcmp(fam, "parity")) {
        for (int x = 0; x < M; x++) q[x] = (uint8_t)(wt(x) & 1);
    } else if (!strcmp(fam, "e123")) {
        for (int x = 0; x < M; x++) q[x] = (uint8_t)((wt(x) % 4) != 0);
    } else if (!strcmp(fam, "dell")) {
        int r = N / 2;
        for (int x = 0; x < M; x++) {
            int s = 0;
            for (int i = 0; i < r - 1; i++)
                s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1);
            int a = (x >> (2 * r - 2)) & 1, b = (x >> (2 * r - 1)) & 1;
            s ^= a ^ b ^ (a & b);
            q[x] = (uint8_t)s;
        }
    } else exit(1);
    if (drop) q[M - 1] = 1;
}

/* We generate clauses to stdout after counting. Two-pass: first build value
 * expressions into arrays of clause lists is heavy, so emit directly and
 * patch the header. */
static int *clauses;
static int ccap, clen;

static void emit(int a) {
    if (clen + 2 >= ccap) {
        ccap = ccap ? ccap * 2 : 1 << 20;
        clauses = realloc(clauses, sizeof(int) * ccap);
    }
    clauses[clen++] = a;
}
static void endc(void) { emit(0); nclause++; }

static int new_trip(void) {
    int v = nextv;
    nextv += 3;
    emit(v); emit(v + 1); emit(v + 2); endc();
    emit(-v); emit(-(v + 1)); endc();
    emit(-v); emit(-(v + 2)); endc();
    emit(-(v + 1)); emit(-(v + 2)); endc();
    return v;
}

static int add_trip(int a, int b) {
    int s = new_trip();
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) {
            emit(-(a + i)); emit(-(b + j)); emit(s + (i + j) % 3); endc();
        }
    return s;
}

int main(int argc, char **argv) {
    if (argc < 4) return 1;
    const char *fam = argv[1];
    N = atoi(argv[2]); D = atoi(argv[3]);
    int drop = argc > 4 ? atoi(argv[4]) : 0;
    M = 1 << N;
    fill(fam, drop);
    cof = calloc(M, sizeof(int));
    for (int m = 1; m < M; m++) if (wt(m) <= D) cof[m] = new_trip();

    int *val = malloc(sizeof(int) * M);
    /* b(0)=0 represented by a dedicated zero triple fixed to 0 */
    int zero = new_trip();
    emit(zero); endc();
    val[0] = zero;

    int first_zero = -1;
    for (int x = 1; x < M; x++) {
        int hb = 1 << (31 - __builtin_clz((unsigned)x));
        int y = x ^ hb;
        int acc = val[y];
        int sub = y;
        int t = sub;
        while (1) {
            int m = t | hb;
            if (wt(m) <= D) acc = add_trip(acc, cof[m]);
            if (t == 0) break;
            t = (t - 1) & sub;
        }
        val[x] = acc;
        if (!q[x]) {
            emit(-(acc + 0)); endc(); /* nonzero */
            if (first_zero < 0) first_zero = acc;
        }
    }
    if (first_zero >= 0) { emit(first_zero + 1); endc(); } /* sign break b=1 */

    printf("p cnf %d %d\n", nextv - 1, nclause);
    for (int i = 0; i < clen; i++) {
        if (clauses[i] == 0) printf("0\n");
        else printf("%d ", clauses[i]);
    }
    return 0;
}
