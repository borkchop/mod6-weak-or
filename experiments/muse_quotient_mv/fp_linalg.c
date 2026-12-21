/*
 * fp_linalg.c -- dense Gaussian elimination over F_2 or F_3 (stdin -> stdout).
 *
 * Input (binary, little endian): int32 p, int32 mode, int32 rows, int32 cols,
 *        then rows*cols uint8 entries (row major, values already reduced mod p).
 * mode 0: print "rank r" and the r pivot column indices.
 * mode 1: additionally write the r x cols reduced row echelon form (uint8, row major)
 *         after the text header line "rref r cols\n" and the pivot line.
 *
 * F_2 rows are bit packed (XOR on uint64 words); F_3 rows are uint8 with a
 * branch-free add-and-reduce loop the compiler vectorises.  Row updates below the
 * pivot are parallelised with OpenMP.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int rd(void *b, size_t sz, size_t n) { return fread(b, sz, n, stdin) == n; }

int main(void) {
    int32_t hdr[4];
    if (!rd(hdr, 4, 4)) { fprintf(stderr, "bad header\n"); return 1; }
    int p = hdr[0], mode = hdr[1];
    long R = hdr[2], C = hdr[3];
    uint8_t *raw = malloc((size_t)R * C);
    if (!rd(raw, 1, (size_t)R * C)) { fprintf(stderr, "short input\n"); return 1; }
    int *piv = malloc(sizeof(int) * (R < C ? R : C));
    long r = 0;
    if (p == 2) {
        long W = (C + 63) / 64;
        uint64_t *M = calloc((size_t)R * W, 8);
        for (long i = 0; i < R; i++)
            for (long j = 0; j < C; j++)
                if (raw[i * C + j] & 1) M[i * W + j / 64] |= 1ULL << (j % 64);
        for (long c = 0; c < C && r < R; c++) {
            long w = c / 64; uint64_t bit = 1ULL << (c % 64);
            long sel = -1;
            for (long i = r; i < R; i++) if (M[i * W + w] & bit) { sel = i; break; }
            if (sel < 0) continue;
            if (sel != r) for (long k = 0; k < W; k++) { uint64_t t = M[r * W + k]; M[r * W + k] = M[sel * W + k]; M[sel * W + k] = t; }
            uint64_t *pr = M + r * W;
            long lo = mode ? 0 : r + 1;
            #pragma omp parallel for schedule(static)
            for (long i = lo; i < R; i++) {
                if (i == r) continue;
                uint64_t *ri = M + i * W;
                if (ri[w] & bit) for (long k = w; k < W; k++) ri[k] ^= pr[k];
            }
            piv[r++] = (int)c;
        }
        printf("rank %ld\n", r);
        for (long i = 0; i < r; i++) printf("%d%c", piv[i], i + 1 < r ? ' ' : '\n');
        if (r == 0) printf("\n");
        if (mode) {
            printf("rref %ld %ld\n", r, C); fflush(stdout);
            uint8_t *row = malloc(C);
            for (long i = 0; i < r; i++) {
                for (long j = 0; j < C; j++) row[j] = (M[i * W + j / 64] >> (j % 64)) & 1;
                fwrite(row, 1, C, stdout);
            }
        }
    } else if (p == 3) {
        uint8_t *M = raw;
        uint8_t *tmp = malloc(C);
        for (long c = 0; c < C && r < R; c++) {
            long sel = -1;
            for (long i = r; i < R; i++) if (M[i * C + c]) { sel = i; break; }
            if (sel < 0) continue;
            if (sel != r) { memcpy(tmp, M + r * C, C); memcpy(M + r * C, M + sel * C, C); memcpy(M + sel * C, tmp, C); }
            uint8_t *pr = M + r * C;
            if (pr[c] == 2) for (long k = c; k < C; k++) pr[k] = (uint8_t)((2 * pr[k]) % 3); /* normalise pivot to 1 */
            long lo = mode ? 0 : r + 1;
            #pragma omp parallel for schedule(static)
            for (long i = lo; i < R; i++) {
                if (i == r) continue;
                uint8_t *ri = M + i * C;
                uint8_t f = ri[c];
                if (!f) continue;
                uint8_t m = (uint8_t)(3 - f);       /* ri <- ri + m*pr, kills column c */
                for (long k = c; k < C; k++) {
                    uint8_t t = (uint8_t)(ri[k] + m * pr[k]);   /* <= 2 + 2*2 = 6 */
                    t = (uint8_t)(t >= 3 ? t - 3 : t);
                    t = (uint8_t)(t >= 3 ? t - 3 : t);
                    ri[k] = t;
                }
            }
            piv[r++] = (int)c;
        }
        printf("rank %ld\n", r);
        for (long i = 0; i < r; i++) printf("%d%c", piv[i], i + 1 < r ? ' ' : '\n');
        if (r == 0) printf("\n");
        if (mode) {
            printf("rref %ld %ld\n", r, C); fflush(stdout);
            fwrite(M, 1, (size_t)r * C, stdout);
        }
    } else { fprintf(stderr, "p must be 2 or 3\n"); return 1; }
    fflush(stdout);
    return 0;
}
