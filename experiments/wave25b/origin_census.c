/* F3 origin-separator degree of Z(q) for structured binary q, N<=16.
 * Compile: gcc -O3 -march=native -o origin_census origin_census.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define MAXN 16
#define MAXZ (1 << MAXN)
#define MAXCOL 5000

static int N;
static uint8_t qcoeff[1 << MAXN];

static int popcnt(uint32_t x) { return __builtin_popcount(x); }

static uint8_t eval2(uint32_t x) {
    uint8_t s = 0;
    uint32_t m = x;
    while (1) {
        s ^= qcoeff[m];
        if (m == 0) break;
        m = (m - 1) & x;
    }
    return s;
}

/* columns: all masks of weight <= k, including 0 */
static uint32_t cols[MAXCOL];
static int build_cols(int k) {
    int c = 0;
    for (uint32_t m = 0; m < (1u << N); m++) {
        if (popcnt(m) <= k) {
            if (c >= MAXCOL) return -1;
            cols[c++] = m;
        }
    }
    return c;
}

/* Gaussian elimination over F3: rows packed as uint8_t values 0,1,2.
 * Returns 1 if target is in the column span. */
static int in_span(uint32_t *zeros, int nz, int k) {
    int C = build_cols(k);
    if (C < 0) return -1;
    /* Use dense matrix of size (C+1) rows of basis, incremental */
    static uint8_t basis[MAXCOL][MAXCOL + 1];
    static int pivot_row_of[MAXCOL];
    for (int i = 0; i < C; i++) pivot_row_of[i] = -1;
    int rank = 0;
    uint8_t row[MAXCOL + 1];
    for (int zi = 0; zi < nz; zi++) {
        uint32_t x = zeros[zi];
        for (int j = 0; j < C; j++) row[j] = ((cols[j] & ~x) == 0) ? 1 : 0;
        row[C] = (x == 0) ? 1 : 0;
        /* reduce */
        for (int j = 0; j < C; j++) {
            if (!row[j] || pivot_row_of[j] < 0) continue;
            int pr = pivot_row_of[j];
            uint8_t f = row[j];
            for (int t = j; t <= C; t++) {
                int v = row[t] - f * basis[pr][t];
                v %= 3; if (v < 0) v += 3;
                row[t] = (uint8_t)v;
            }
        }
        int piv = -1;
        for (int j = 0; j < C; j++) if (row[j]) { piv = j; break; }
        if (piv < 0) {
            if (row[C]) return 0; /* inconsistent */
            continue;
        }
        /* normalize */
        if (row[piv] == 2) {
            for (int t = piv; t <= C; t++) row[t] = (uint8_t)((row[t] * 2) % 3);
        }
        memcpy(basis[rank], row, C + 1);
        /* eliminate this pivot from previous basis rows */
        for (int r = 0; r < rank; r++) {
            if (!basis[r][piv]) continue;
            uint8_t f = basis[r][piv];
            for (int t = piv; t <= C; t++) {
                int v = basis[r][t] - f * row[t];
                v %= 3; if (v < 0) v += 3;
                basis[r][t] = (uint8_t)v;
            }
        }
        pivot_row_of[piv] = rank;
        rank++;
    }
    return 1;
}

static int origin_degree(uint32_t *zeros, int nz, int kmax) {
    for (int k = 0; k <= kmax; k++) {
        int r = in_span(zeros, nz, k);
        if (r < 0) return -2; /* too many columns */
        if (r == 1) return k;
    }
    return kmax + 1;
}

static void clear_q(void) { memset(qcoeff, 0, sizeof qcoeff); }

static void add_q(uint32_t m) { qcoeff[m] ^= 1; }

static void set_bent(void) {
    clear_q();
    for (int i = 0; i + 1 < N; i += 2) add_q((1u << i) | (1u << (i + 1)));
}
static void set_complete(void) {
    clear_q();
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) add_q((1u << i) | (1u << j));
}
static void set_cycle(void) {
    clear_q();
    for (int i = 0; i < N; i++) add_q((1u << i) | (1u << ((i + 1) % N)));
}
static void set_path(void) {
    clear_q();
    for (int i = 0; i + 1 < N; i++) add_q((1u << i) | (1u << (i + 1)));
}
static void set_simplex(void) {
    clear_q();
    add_q(1);
    for (int j = 1; j < N; j++) add_q(1u | (1u << j));
}
static void set_mm(void) { set_bent(); }
static void set_matching_lift(void) {
    /* matching-style quadratic: linear + pair products */
    clear_q();
    for (int i = 0; i < N; i++) add_q(1u << i);
    for (int i = 0; i + 1 < N; i += 2) add_q((1u << i) | (1u << (i + 1)));
}
static void set_and_r(int r) {
    clear_q();
    add_q((1u << r) - 1);
}
static void set_sym_e2(void) {
    clear_q();
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) add_q((1u << i) | (1u << j));
}
static void set_triangles_k(int v) {
    /* N must be C(v,2) */
    clear_q();
    int edges[64][2], ne = 0;
    for (int i = 0; i < v; i++)
        for (int j = i + 1; j < v; j++) {
            edges[ne][0] = i; edges[ne][1] = j; ne++;
        }
    for (int a = 0; a < v; a++)
        for (int b = a + 1; b < v; b++)
            for (int c = b + 1; c < v; c++) {
                int e1 = -1, e2 = -1, e3 = -1;
                for (int e = 0; e < ne; e++) {
                    int x = edges[e][0], y = edges[e][1];
                    if ((x == a && y == b) || (x == b && y == a)) e1 = e;
                    if ((x == a && y == c) || (x == c && y == a)) e2 = e;
                    if ((x == b && y == c) || (x == c && y == b)) e3 = e;
                }
                add_q((1u << e1) | (1u << e2) | (1u << e3));
            }
}

static void census_one(const char *name) {
    static uint32_t zeros[MAXZ];
    int nz = 0;
    int deg = 0;
    for (uint32_t m = 1; m < (1u << N); m++) if (qcoeff[m] && popcnt(m) > deg) deg = popcnt(m);
    zeros[nz++] = 0;
    for (uint32_t x = 1; x < (1u << N); x++) if (eval2(x) == 0) zeros[nz++] = x;
    int od = origin_degree(zeros, nz, N);
    int dF_lb = (od + 1) / 2;
    int d_lb = deg > dF_lb ? deg : dF_lb;
    printf("FAMILY %s N=%d degQ=%d zeros=%d originDeg=%d dF_lb=%d pair_lb=%d N_gt_lb2=%d\n",
           name, N, deg, nz, od, dF_lb, d_lb, N > d_lb * d_lb);
}

int main(void) {
    const char *names_skip;
    (void)names_skip;
    for (N = 6; N <= 14; N++) {
        set_bent(); census_one("bent_matching");
        set_complete(); census_one("complete_quad");
        set_cycle(); census_one("cycle_quad");
        set_path(); census_one("path_quad");
        set_simplex(); census_one("rm_simplex");
        set_matching_lift(); census_one("matching_lift");
        set_and_r(2); census_one("rm_and2");
        set_and_r(3); census_one("rm_and3");
        if (N >= 4) { set_and_r(4); census_one("rm_and4"); }
    }
    /* triangle parity on K_v, N=C(v,2) <= 14 => v<=5, C(5,2)=10; v=6 => 15 */
    for (int v = 4; v <= 5; v++) {
        N = v * (v - 1) / 2;
        set_triangles_k(v);
        census_one("triangle_parity");
    }
    return 0;
}
