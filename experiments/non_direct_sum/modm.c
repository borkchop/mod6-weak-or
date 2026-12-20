/* Fast kernels for binary linear codes avoiding nonzero weights 0 mod M.
 *
 * Modes:
 *   verify M N          read length, then N rows as hex (low bit = coord 0)
 *   walksat M N t iters seed
 *   lift M N0 N1 extra_per_step iters seed
 *   randcols M N t tries seed
 *   plotkin             (demo handled from Python)
 *
 * Systematic generator is [I_N | T] with T columns in F_2^N stored as uint32.
 * N <= 24 so that 2^N fits in memory for exact checks.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

static uint64_t rs;
static inline uint64_t rnd(void) {
  rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs;
}

static int pop32(uint32_t x) { return __builtin_popcount(x); }
static int par32(uint32_t x) { return __builtin_parity(x); }

/* Gray-code exact check: columns c[0..s). Returns number of nonzero messages
 * with weight 0 mod M. Optionally fills min/max nonzero weight. */
static long check_cols(int M, int N, int s, const uint32_t *cols,
                       int *wmin, int *wmax, int *hist) {
  uint32_t X = 1u << N;
  uint32_t *cnt_dummy = NULL;
  (void)cnt_dummy;
  /* generator rows: row r bit j is bit r of cols[j] */
  uint32_t *row = calloc((size_t)N, sizeof(uint32_t));
  /* For s > 32 we store codewords as arrays of words. */
  int words = (s + 31) / 32;
  uint32_t *R = calloc((size_t)N * (size_t)words, sizeof(uint32_t));
  for (int j = 0; j < s; j++) {
    uint32_t c = cols[j];
    for (int r = 0; r < N; r++) if ((c >> r) & 1u)
      R[r * words + (j >> 5)] |= 1u << (j & 31);
  }
  uint32_t *cw = calloc((size_t)words, sizeof(uint32_t));
  long bad = 0;
  int mn = s + 1, mx = 0;
  if (hist) memset(hist, 0, (size_t)(s + 1) * sizeof(int));
  for (uint32_t g = 1; g < X; g++) {
    int b = __builtin_ctz(g);
    for (int w = 0; w < words; w++) cw[w] ^= R[b * words + w];
    int wt = 0;
    for (int w = 0; w < words; w++) wt += __builtin_popcount(cw[w]);
    if (hist) hist[wt]++;
    if (wt < mn) mn = wt;
    if (wt > mx) mx = wt;
    if (wt % M == 0) bad++;
  }
  if (wmin) *wmin = mn;
  if (wmax) *wmax = mx;
  free(row); free(R); free(cw);
  return bad;
}

static void print_hist(int s, const int *hist) {
  printf("weights");
  for (int w = 0; w <= s; w++) if (hist[w]) printf(" %d:%d", w, hist[w]);
  printf("\n");
}

static int mode_verify(int M, int N) {
  int s;
  if (scanf("%d", &s) != 1) return 1;
  uint32_t *cols = calloc((size_t)s, sizeof(uint32_t));
  /* read N rows, each as a hex string of ceil(s/4) digits, MSB = last column? 
   * Simpler: read s column integers. */
  /* We actually read columns as decimal/hex tokens after length. */
  for (int j = 0; j < s; j++) {
    unsigned x;
    if (scanf("%x", &x) != 1) { fprintf(stderr, "bad column %d\n", j); return 1; }
    cols[j] = x;
  }
  int *hist = calloc((size_t)s + 1, sizeof(int));
  int wmin, wmax;
  long bad = check_cols(M, N, s, cols, &wmin, &wmax, hist);
  printf("M=%d N=%d s=%d bad=%ld wmin=%d wmax=%d\n", M, N, s, bad, wmin, wmax);
  print_hist(s, hist);
  free(cols); free(hist);
  return bad ? 2 : 0;
}

/* Incremental WalkSAT on systematic [I_N | T]. */
static int mode_walksat(int M, int N, int t, long iters, int seed) {
  rs = 0x9E3779B97F4A7C15ULL * (uint64_t)(seed + 1);
  uint32_t X = 1u << N;
  uint32_t mask = X - 1;
  uint8_t *base = malloc(X);          /* wt(x) */
  uint16_t *cnt = calloc(X, sizeof(uint16_t)); /* extra weight */
  uint32_t *T = malloc((size_t)t * sizeof(uint32_t));
  uint32_t *badlist = malloc(X * sizeof(uint32_t));
  int *inbad = calloc(X, sizeof(int));
  int nbad = 0;
  for (uint32_t x = 0; x < X; x++) base[x] = (uint8_t)pop32(x);
  for (int i = 0; i < t; i++) {
    T[i] = (uint32_t)rnd() & mask;
    if (!T[i]) T[i] = 1;
    for (uint32_t x = 0; x < X; x++) cnt[x] += par32(T[i] & x);
  }
  for (uint32_t x = 1; x < X; x++) {
    if (((base[x] + cnt[x]) % M) == 0) {
      badlist[nbad++] = x; inbad[x] = 1;
    }
  }
  long best = nbad;
  uint32_t *bestT = malloc((size_t)t * sizeof(uint32_t));
  memcpy(bestT, T, (size_t)t * sizeof(uint32_t));

  for (long it = 0; it < iters && nbad > 0; it++) {
    uint32_t x = badlist[rnd() % (uint32_t)nbad];
    /* pick a T-column that currently contributes to x, or a random one */
    int i = (int)(rnd() % (uint32_t)t);
    if (rnd() % 2) {
      for (int k = 0; k < t; k++) {
        int ii = (i + k) % t;
        if (par32(T[ii] & x)) { i = ii; break; }
      }
    }
    uint32_t old = T[i];
    uint32_t nw;
    int move = (int)(rnd() % 5);
    if (move == 0) nw = (uint32_t)rnd() & mask;
    else if (move == 1) nw = old ^ (1u << (rnd() % (uint32_t)N));
    else if (move == 2) nw = old ^ x;          /* flip coordinates of the bad message */
    else if (move == 3) nw = old ^ (x & (1u << (rnd() % (uint32_t)N)));
    else nw = (old + 1u + (uint32_t)(rnd() % 7)) & mask;
    if (!nw) nw = 1;
    if (nw == old) continue;

    /* apply and score delta by scanning; N<=16 is cheap, N<=20 acceptable */
    int dnbad = 0;
    for (uint32_t y = 1; y < X; y++) {
      int a = par32(old & y), b = par32(nw & y);
      if (a == b) continue;
      int w = base[y] + cnt[y];
      int was = (w % M) == 0;
      int now = ((w - a + b) % M) == 0;
      dnbad += now - was;
    }
    /* accept if improves, or with small noise */
    if (dnbad < 0 || (dnbad == 0 && (rnd() % 3) == 0) || (rnd() % 1000) == 0) {
      for (uint32_t y = 1; y < X; y++) {
        int a = par32(old & y), b = par32(nw & y);
        if (a == b) continue;
        int w = base[y] + cnt[y];
        cnt[y] = (uint16_t)(w - base[y] - a + b);
        int now = ((base[y] + cnt[y]) % M) == 0;
        if (now && !inbad[y]) { inbad[y] = 1; badlist[nbad++] = y; }
        else if (!now && inbad[y]) {
          inbad[y] = 0;
          /* lazy: rebuild occasionally */
        }
      }
      T[i] = nw;
      /* rebuild bad list to keep it accurate */
      nbad = 0;
      memset(inbad, 0, X * sizeof(int));
      for (uint32_t y = 1; y < X; y++) if (((base[y] + cnt[y]) % M) == 0) {
        badlist[nbad++] = y; inbad[y] = 1;
      }
      if (nbad < best) {
        best = nbad;
        memcpy(bestT, T, (size_t)t * sizeof(uint32_t));
      }
    }
    if ((it & 0xfffff) == 0)
      fprintf(stderr, "it=%ld nbad=%d best=%ld\n", it, nbad, best);
  }
  printf("WALKSAT M=%d N=%d t=%d s=%d nbad=%d best=%ld\n", M, N, t, N + t, nbad, best);
  if (best == 0) {
    printf("COLS");
    for (int r = 0; r < N; r++) printf(" %x", 1u << r);
    for (int i = 0; i < t; i++) printf(" %x", bestT[i]);
    printf("\n");
  }
  free(base); free(cnt); free(T); free(badlist); free(inbad); free(bestT);
  return best == 0 ? 0 : 2;
}

/* Random extra-column trials: keep I_N, sample t random columns. */
static int mode_randcols(int M, int N, int t, long tries, int seed) {
  rs = 0xD1B54A32D192ED03ULL * (uint64_t)(seed + 3);
  uint32_t mask = (1u << N) - 1;
  int s = N + t;
  uint32_t *cols = malloc((size_t)s * sizeof(uint32_t));
  for (int r = 0; r < N; r++) cols[r] = 1u << r;
  long best = 1L << 60;
  for (long tr = 0; tr < tries; tr++) {
    for (int i = 0; i < t; i++) {
      uint32_t c = (uint32_t)rnd() & mask;
      cols[N + i] = c ? c : 1;
    }
    int wmin, wmax;
    long bad = check_cols(M, N, s, cols, &wmin, &wmax, NULL);
    if (bad < best) {
      best = bad;
      fprintf(stderr, "try %ld bad=%ld\n", tr, bad);
    }
    if (bad == 0) {
      printf("RAND M=%d N=%d s=%d FOUND\nCOLS", M, N, s);
      for (int j = 0; j < s; j++) printf(" %x", cols[j]);
      printf("\n");
      free(cols);
      return 0;
    }
  }
  printf("RAND M=%d N=%d s=%d bestbad=%ld\n", M, N, s, best);
  free(cols);
  return 2;
}

/* Exhaustive search for t extra columns, t small, N small.
 * Columns restricted to 1..(2^N-1), nondecreasing to break symmetry. */
static int rec_exh(int M, int N, int t, int idx, int minc, uint32_t *T,
                   uint8_t *base, uint16_t *cnt, uint32_t X) {
  if (idx == t) {
    for (uint32_t x = 1; x < X; x++) if (((base[x] + cnt[x]) % M) == 0) return 0;
    return 1;
  }
  uint32_t maxc = X - 1;
  for (int c = minc; c <= (int)maxc; c++) {
    T[idx] = (uint32_t)c;
    for (uint32_t x = 0; x < X; x++) cnt[x] += par32(((uint32_t)c) & x);
    /* prune: if some x already has too much weight? skip, M small */
    if (rec_exh(M, N, t, idx + 1, c, T, base, cnt, X)) return 1;
    for (uint32_t x = 0; x < X; x++) cnt[x] -= par32(((uint32_t)c) & x);
  }
  return 0;
}

static int mode_exh(int M, int N, int t) {
  uint32_t X = 1u << N;
  uint8_t *base = malloc(X);
  uint16_t *cnt = calloc(X, sizeof(uint16_t));
  uint32_t *T = malloc((size_t)t * sizeof(uint32_t));
  for (uint32_t x = 0; x < X; x++) base[x] = (uint8_t)pop32(x);
  int ok = rec_exh(M, N, t, 0, 1, T, base, cnt, X);
  printf("EXH M=%d N=%d t=%d s=%d %s\n", M, N, t, N + t, ok ? "SAT" : "UNSAT");
  if (ok) {
    printf("COLS");
    for (int r = 0; r < N; r++) printf(" %x", 1u << r);
    for (int i = 0; i < t; i++) printf(" %x", T[i]);
    printf("\n");
  }
  free(base); free(cnt); free(T);
  return ok ? 0 : 2;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: modm verify|walksat|randcols|exh ...\n");
    return 1;
  }
  if (!strcmp(argv[1], "verify")) {
    int M = atoi(argv[2]), N = atoi(argv[3]);
    return mode_verify(M, N);
  }
  if (!strcmp(argv[1], "walksat")) {
    return mode_walksat(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                        atol(argv[5]), atoi(argv[6]));
  }
  if (!strcmp(argv[1], "randcols")) {
    return mode_randcols(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]),
                         atol(argv[5]), atoi(argv[6]));
  }
  if (!strcmp(argv[1], "exh")) {
    return mode_exh(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]));
  }
  fprintf(stderr, "unknown mode\n");
  return 1;
}
