/* Exact AGL(1,N)-invariant weak-OR scan for prime N.
 *
 * Monomials of degree <= d fall into few AGL orbits. An invariant pair is
 * constant on those orbits, so the search space is 2^{#orbits} * 3^{#orbits}.
 * Evaluation uses orbit-containment counts modulo 2 and 3.
 *
 * Build: gcc -O3 -march=native -o agl_invariant_scan agl_invariant_scan.c
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { MAXN = 31, MAXORB = 16, MAXMON = 5000 };

static int N, D, NORB;
static uint32_t mon[MAXMON];
static int mon_orb[MAXMON];
static int nmon;
static int bit_mons[MAXN][MAXMON];
static int bit_cnt[MAXN];
static int orb_of_key[1 << 0]; /* unused */

static int popc(uint32_t x) { return __builtin_popcount(x); }

static uint32_t apply_agl(uint32_t mask, int a, int b) {
    uint32_t out = 0;
    for (int x = 0; x < N; x++) if ((mask >> x) & 1u)
        out |= 1u << ((a * x + b) % N);
    return out;
}

static void build_orbits(void) {
    nmon = 0;
    for (uint32_t m = 1; m < (1u << N); m++) {
        int d = popc(m);
        if (d >= 1 && d <= D) mon[nmon++] = m;
    }
    for (int i = 0; i < nmon; i++) mon_orb[i] = -1;
    NORB = 0;
    for (int i = 0; i < nmon; i++) {
        if (mon_orb[i] >= 0) continue;
        /* mark whole orbit */
        for (int a = 1; a < N; a++)
            for (int b = 0; b < N; b++) {
                uint32_t img = apply_agl(mon[i], a, b);
                for (int j = 0; j < nmon; j++)
                    if (mon[j] == img) { mon_orb[j] = NORB; break; }
            }
        NORB++;
    }
    memset(bit_cnt, 0, sizeof bit_cnt);
    for (int i = 0; i < nmon; i++)
        for (int b = 0; b < N; b++)
            if ((mon[i] >> b) & 1u)
                bit_mons[b][bit_cnt[b]++] = i;
}

/* counts[o] = number of orbit-o monomials contained in mask, then reduced */
static void orbit_counts(uint32_t mask, int *c2, int *c3) {
    int cnt[MAXORB];
    memset(cnt, 0, sizeof cnt);
    for (int i = 0; i < nmon; i++)
        if ((mask & mon[i]) == mon[i]) cnt[mon_orb[i]]++;
    for (int o = 0; o < NORB; o++) {
        c2[o] = cnt[o] & 1;
        c3[o] = cnt[o] % 3;
    }
}

static int eval_q(const int *c2, const int *q) {
    int s = 0;
    for (int o = 0; o < NORB; o++) if (q[o] && c2[o]) s ^= 1;
    return s;
}
static int eval_f(const int *c3, const int *f) {
    int s = 0;
    for (int o = 0; o < NORB; o++) s += f[o] * c3[o];
    return s % 3;
}

int main(int argc, char **argv) {
    N = argc > 1 ? atoi(argv[1]) : 31;
    D = argc > 2 ? atoi(argv[2]) : 3;
    clock_t t0 = clock();
    build_orbits();
    printf("AGL N=%d d=%d monomials=%d orbits=%d\n", N, D, nmon, NORB);
    fflush(stdout);

    int nq = 1 << NORB;
    int nf = 1;
    for (int i = 0; i < NORB; i++) nf *= 3;

    /* For each q, collect distinct F-signatures of zero masks. */
    /* signatures packed: each orbit count mod 3 in 2 bits, NORB<=8 -> 16 bits */
    uint8_t *seen = calloc((size_t)nq * 6561, 1);
    if (!seen) { fprintf(stderr, "oom\n"); return 1; }

    uint32_t limit = 1u << N;
    uint32_t mask = 0, prev = 0;
    int cnt[MAXORB];
    memset(cnt, 0, sizeof cnt);
    /* mask 0: all counts 0 */

    for (uint32_t x = 1; x < limit; x++) {
        uint32_t g = x ^ (x >> 1);
        uint32_t diff = g ^ prev;
        int bit = __builtin_ctz(diff);
        int turning_on = (g >> bit) & 1u;
        /* update counts: monomials containing bit whose other bits are in mask */
        uint32_t base = g ^ (1u << bit); /* bits already on, excluding `bit` if turning on? */
        /* After flip, new mask = g. Monomials containing `bit` change status. */
        for (int t = 0; t < bit_cnt[bit]; t++) {
            int i = bit_mons[bit][t];
            uint32_t rest = mon[i] ^ (1u << bit);
            if ((rest & base) == rest) {
                if (turning_on) cnt[mon_orb[i]]++;
                else cnt[mon_orb[i]]--;
            }
        }
        int c2[MAXORB], c3[MAXORB];
        int sig = 0;
        for (int o = 0; o < NORB; o++) {
            c2[o] = cnt[o] & 1;
            c3[o] = cnt[o] % 3;
            sig = sig * 3 + c3[o];
        }
        for (int qi = 1; qi < nq; qi++) {
            int q[MAXORB];
            int qq = qi;
            for (int o = 0; o < NORB; o++) { q[o] = qq & 1; qq >>= 1; }
            if (eval_q(c2, q) == 0)
                seen[(size_t)qi * 6561 + sig] = 1;
        }
        prev = g;
        mask = g;
        (void)mask;
        if ((x & 0x3ffffff) == 0) {
            printf("progress %.1f%% time=%.1fs\n", 100.0 * x / limit,
                   (double)(clock() - t0) / CLOCKS_PER_SEC);
            fflush(stdout);
        }
    }

    int hits = 0;
    for (int qi = 1; qi < nq; qi++) {
        int q[MAXORB];
        int qq = qi;
        for (int o = 0; o < NORB; o++) { q[o] = qq & 1; qq >>= 1; }
        for (int fi = 1; fi < nf; fi++) {
            int f[MAXORB];
            int ff = fi;
            for (int o = 0; o < NORB; o++) { f[o] = ff % 3; ff /= 3; }
            int ok = 1;
            for (int sig = 0; sig < 6561 && ok; sig++) {
                if (!seen[(size_t)qi * 6561 + sig]) continue;
                int c3[MAXORB], s = sig;
                for (int o = NORB - 1; o >= 0; o--) { c3[o] = s % 3; s /= 3; }
                if (eval_f(c3, f) == 0) ok = 0;
            }
            if (ok) {
                printf("HIT q=");
                for (int o = 0; o < NORB; o++) printf("%d", q[o]);
                printf(" F=");
                for (int o = 0; o < NORB; o++) printf("%d", f[o]);
                printf("\n");
                hits++;
                goto done;
            }
        }
    }
done:
    printf("SUMMARY hits=%d time=%.2fs\n", hits, (double)(clock() - t0) / CLOCKS_PER_SEC);
    free(seen);
    return hits ? 0 : 1;
}
