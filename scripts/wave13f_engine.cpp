/* Wave 13F engine: binary linear codes avoiding nonzero weights 0 mod M.
 * Columns are uint64_t with bit r = generator row r. N <= 24 for Gray checks.
 *
 * Modes:
 *   verify M N                 stdin: s, then s hex columns
 *   cyclic M N nmin nmax       odd n cyclic search, may shorten
 *   ls M N s iters seed        local search systematic [I_N | T]
 *   wlocal M w N trials seed   asymmetric w-local column search
 *   puncture_ls M N            stdin code; try extra punctures / replacements
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <string>
#include <vector>

using u64 = uint64_t;
using u32 = uint32_t;

static u64 rng_state = 88172645463325252ULL;
static inline u64 rnd() {
  rng_state ^= rng_state << 13;
  rng_state ^= rng_state >> 7;
  rng_state ^= rng_state << 17;
  return rng_state;
}

static int pop64(u64 x) { return __builtin_popcountll(x); }
static int parity64(u64 x) { return __builtin_parityll(x); }

struct CheckResult {
  long bad = 0;
  int wmin = 0, wmax = 0, rank = 0;
  std::vector<int> hist;
};

static int rank_cols(int N, const std::vector<u64> &cols) {
  std::vector<u64> rows(N, 0);
  int s = (int)cols.size();
  /* For s > 64 use Gaussian on columns as N-bit vectors. */
  std::vector<u64> basis(N, 0);
  int rnk = 0;
  for (u64 c : cols) {
    u64 x = c & ((N == 64) ? ~0ULL : ((1ULL << N) - 1));
    for (int i = 0; i < rnk; i++) {
      int p = 63 - __builtin_clzll(basis[i]);
      if ((x >> p) & 1ULL) x ^= basis[i];
    }
    if (x) {
      basis[rnk++] = x;
      /* keep basis reduced-ish: insert by pivot */
      for (int i = rnk - 1; i > 0; i--) {
        int pi = 63 - __builtin_clzll(basis[i]);
        int pj = 63 - __builtin_clzll(basis[i - 1]);
        if (pi > pj) std::swap(basis[i], basis[i - 1]);
        else break;
      }
      for (int i = 0; i < rnk; i++) {
        int p = 63 - __builtin_clzll(basis[i]);
        for (int j = 0; j < rnk; j++) if (i != j && ((basis[j] >> p) & 1ULL))
          basis[j] ^= basis[i];
      }
    }
    if (rnk == N) break;
  }
  (void)rows; (void)s;
  return rnk;
}

static CheckResult gray_check(int M, int N, const std::vector<u64> &cols) {
  CheckResult R;
  int s = (int)cols.size();
  R.hist.assign(s + 1, 0);
  R.rank = rank_cols(N, cols);
  int words = (s + 63) / 64;
  std::vector<u64> grow((size_t)N * (size_t)words, 0);
  for (int j = 0; j < s; j++) {
    u64 c = cols[j];
    for (int r = 0; r < N; r++) if ((c >> r) & 1ULL)
      grow[r * words + (j >> 6)] |= 1ULL << (j & 63);
  }
  std::vector<u64> cw(words, 0);
  int mn = s + 1, mx = 0;
  u64 X = 1ULL << N;
  long bad = 0;
  for (u64 g = 1; g < X; g++) {
    int b = __builtin_ctzll(g);
    for (int w = 0; w < words; w++) cw[w] ^= grow[b * words + w];
    int wt = 0;
    for (int w = 0; w < words; w++) wt += __builtin_popcountll(cw[w]);
    R.hist[wt]++;
    if (wt < mn) mn = wt;
    if (wt > mx) mx = wt;
    if (wt % M == 0) bad++;
  }
  R.bad = bad;
  R.wmin = (mn == s + 1) ? 0 : mn;
  R.wmax = mx;
  return R;
}

static void print_hist(const CheckResult &R) {
  printf("weights");
  for (int w = 0; w < (int)R.hist.size(); w++) if (R.hist[w]) printf(" %d:%d", w, R.hist[w]);
  printf("\n");
}

static int mode_verify(int M, int N) {
  int s;
  if (scanf("%d", &s) != 1) return 1;
  std::vector<u64> cols(s);
  for (int j = 0; j < s; j++) {
    unsigned long long x;
    if (scanf("%llx", &x) != 1) return 1;
    cols[j] = x;
  }
  auto R = gray_check(M, N, cols);
  printf("M=%d N=%d s=%d rank=%d bad=%ld wmin=%d wmax=%d\n",
         M, N, s, R.rank, R.bad, R.wmin, R.wmax);
  print_hist(R);
  return (R.rank == N && R.bad == 0) ? 0 : 2;
}

/* ---------- polynomial arithmetic over F2, bits = coeffs ---------- */
static int degp(u64 a) { return a ? 63 - __builtin_clzll(a) : -1; }
static u64 pmul(u64 a, u64 b) {
  u64 r = 0;
  while (b) {
    if (b & 1) r ^= a;
    a <<= 1;
    b >>= 1;
  }
  return r;
}
static u64 pmod(u64 a, u64 m) {
  int dm = degp(m);
  while (a && degp(a) >= dm) a ^= m << (degp(a) - dm);
  return a;
}
static void pdiv(u64 a, u64 m, u64 &q, u64 &r) {
  q = 0; r = a;
  int dm = degp(m);
  while (r && degp(r) >= dm) {
    int s = degp(r) - dm;
    q ^= 1ULL << s;
    r ^= m << s;
  }
}
static u64 pgcd(u64 a, u64 b) {
  while (b) { u64 t = pmod(a, b); a = b; b = t; }
  return a;
}
static u64 ppowmod(u64 a, u64 e, u64 m) {
  u64 r = 1; a = pmod(a, m);
  while (e) {
    if (e & 1) r = pmod(pmul(r, a), m);
    a = pmod(pmul(a, a), m);
    e >>= 1;
  }
  return r;
}
static bool irreducible(u64 f) {
  int d = degp(f);
  if (d <= 0) return false;
  if (ppowmod(2, 1ULL << d, f) != 2) return false;
  for (int p = 2; p <= d; p++) if (d % p == 0) {
    bool prime = true;
    for (int q = 2; q * q <= p; q++) if (p % q == 0) prime = false;
    if (!prime) continue;
    if (pgcd(ppowmod(2, 1ULL << (d / p), f) ^ 2, f) != 1) return false;
  }
  return true;
}

static std::vector<u64> factor_xn1_odd(int n) {
  std::vector<u64> facs;
  if (n == 1) { facs.push_back(3); return facs; }
  int m = 1;
  while (true) {
    u64 v = 1;
    for (int i = 0; i < m; i++) v = (v * 2) % n;
    if (v == 1) break;
    m++;
    if (m > 30) break;
  }
  rng_state = 0x9e3779b97f4a7c15ULL ^ (u64)n;
  u64 f = 0;
  for (int tries = 0; tries < 100000; tries++) {
    f = (1ULL << m) | (rnd() & ((1ULL << m) - 1)) | 1ULL;
    if (irreducible(f)) break;
  }
  u64 e = ((1ULL << m) - 1) / (u64)n;
  std::vector<int> primes;
  for (int p = 2; p <= n; p++) {
    if (n % p == 0) {
      bool pr = true;
      for (int q = 2; q * q <= p; q++) if (p % q == 0) pr = false;
      if (pr) primes.push_back(p);
    }
  }
  u64 b = 0;
  for (int tries = 0; tries < 100000; tries++) {
    u64 g = (rnd() % ((1ULL << m) - 1)) + 1;
    b = ppowmod(g, e, f);
    bool ok = true;
    for (int p : primes) if (ppowmod(b, (u64)n / p, f) == 1) ok = false;
    if (ok) break;
  }
  std::vector<char> seen(n, 0);
  for (int c = 0; c < n; c++) {
    if (seen[c]) continue;
    std::vector<int> cos;
    int j = c;
    while (!seen[j]) { seen[j] = 1; cos.push_back(j); j = (2 * j) % n; }
    /* poly in F_{2^m}[X], coeffs as field elems */
    std::vector<u64> poly(1, 1);
    for (int jj : cos) {
      u64 root = ppowmod(b, (u64)jj, f);
      std::vector<u64> np(poly.size() + 1, 0);
      for (size_t i = 0; i < poly.size(); i++) {
        np[i + 1] ^= poly[i];
        np[i] ^= pmod(pmul(poly[i], root), f);
      }
      poly.swap(np);
    }
    u64 bits = 0;
    for (size_t i = 0; i < poly.size(); i++) {
      if (poly[i] > 1) {
        fprintf(stderr, "factor coeff not in F2\n");
        exit(1);
      }
      if (poly[i]) bits |= 1ULL << i;
    }
    facs.push_back(bits);
  }
  u64 prod = 1;
  for (u64 q : facs) prod = pmul(prod, q);
  if (prod != ((n == 63) ? ~0ULL : ((1ULL << (n + 1)) - 1) /* wrong */)) {
    /* x^n + 1 = (1<<n) | 1 */
  }
  u64 xn1 = (1ULL << n) | 1ULL;
  if (prod != xn1) {
    fprintf(stderr, "factorization failed n=%d prod=%llx xn1=%llx\n",
            n, (unsigned long long)prod, (unsigned long long)xn1);
    exit(1);
  }
  return facs;
}

static std::vector<u64> cyclic_cols(int n, u64 g) {
  int k = n - degp(g);
  std::vector<u64> rows(k);
  for (int i = 0; i < k; i++) rows[i] = g << i;
  std::vector<u64> cols(n, 0);
  for (int j = 0; j < n; j++) {
    u64 c = 0;
    for (int i = 0; i < k; i++) if ((rows[i] >> j) & 1ULL) c |= 1ULL << i;
    cols[j] = c;
  }
  return cols;
}

static bool shorten_to(int M, int Ntarget, std::vector<u64> cols, int &outN,
                       std::vector<u64> &outCols) {
  int N = 0;
  for (u64 c : cols) if (c) N = std::max(N, 64 - __builtin_clzll(c));
  /* recompute N as max bit length */
  N = 0;
  for (u64 c : cols) {
    if (!c) continue;
    int b = 64 - __builtin_clzll(c);
    if (b > N) N = b;
  }
  while (N > Ntarget) {
    /* shorten at coordinate 0: keep messages with coord 0 = 0, drop col 0.
       Implement by finding a column with a pivot and eliminating. */
    int piv = -1;
    for (int j = 0; j < (int)cols.size(); j++) if (cols[j] & 1ULL) { piv = j; break; }
    if (piv < 0) {
      /* first row is zero: drop unused message bit 0 */
      for (u64 &c : cols) c >>= 1;
      N--;
      continue;
    }
    u64 pc = cols[piv];
    std::vector<u64> ncols;
    for (int j = 0; j < (int)cols.size(); j++) if (j != piv) {
      u64 c = cols[j];
      if (c & 1ULL) c ^= pc;
      c >>= 1;
      ncols.push_back(c);
    }
    cols.swap(ncols);
    N--;
  }
  if (N < Ntarget) return false;
  if (rank_cols(N, cols) != N) return false;
  auto R = gray_check(M, N, cols);
  if (R.bad == 0 && R.rank == N) {
    outN = N; outCols = cols; return true;
  }
  return false;
}

static int mode_cyclic(int M, int N, int nmin, int nmax) {
  int best_s = 1 << 30;
  u64 best_g = 0; int best_n = 0, best_dim = 0;
  std::vector<u64> best_cols;
  int bestN = 0;
  for (int n = nmin; n <= nmax; n++) {
    if (n % 2 == 0) continue; /* odd lengths only in this mode */
    if (n < N) continue;
    auto facs = factor_xn1_odd(n);
    int nf = (int)facs.size();
    std::vector<int> degs(nf);
    for (int i = 0; i < nf; i++) degs[i] = degp(facs[i]);
    int target = n - N; /* generator degree for dim >= N: deg g <= n-N */
    int tried = 0, good = 0;
    std::vector<u64> found_g;
    /* enumerate products of distinct irreducibles: each factor 0/1 since n odd => squarefree */
    int lim = 1 << nf;
    if (nf > 20) {
      printf("n=%d skip nf=%d\n", n, nf);
      continue;
    }
    for (int mask = 0; mask < lim; mask++) {
      u64 g = 1;
      int d = 0;
      for (int i = 0; i < nf; i++) if (mask & (1 << i)) {
        d += degs[i];
        if (d > target) { g = 0; break; }
        g = pmul(g, facs[i]);
      }
      if (!g) continue;
      int dim = n - degp(g);
      if (dim < N) continue;
      tried++;
      auto cols = cyclic_cols(n, g);
      if (dim > 24) continue;
      auto R = gray_check(M, dim, cols);
      if (R.bad == 0 && R.rank == dim) {
        good++;
        found_g.push_back(g);
        /* try shorten to N */
        int sN; std::vector<u64> sc;
        if (shorten_to(M, N, cols, sN, sc) && sN == N) {
          int s = (int)sc.size();
          if (s < best_s) {
            best_s = s; best_g = g; best_n = n; best_dim = dim;
            best_cols = sc; bestN = sN;
            printf("NEW M=%d N=%d s=%d from cyclic n=%d dim=%d g=0x%llx\n",
                   M, N, s, n, dim, (unsigned long long)g);
            fflush(stdout);
          }
        } else if (dim == N) {
          int s = (int)cols.size();
          if (s < best_s) {
            best_s = s; best_g = g; best_n = n; best_dim = dim;
            best_cols = cols; bestN = dim;
            printf("NEW M=%d N=%d s=%d cyclic n=%d g=0x%llx\n",
                   M, N, s, n, (unsigned long long)g);
            fflush(stdout);
          }
        }
      }
    }
    printf("n=%d tried=%d good=%d best_s=%d\n", n, tried, good,
           best_s == (1 << 30) ? -1 : best_s);
    fflush(stdout);
  }
  if (best_s < (1 << 30)) {
    printf("BEST M=%d N=%d s=%d n=%d dim=%d g=0x%llx\n",
           M, bestN, best_s, best_n, best_dim, (unsigned long long)best_g);
    printf("COLS");
    for (u64 c : best_cols) printf(" %llx", (unsigned long long)c);
    printf("\n");
  } else {
    printf("BEST none\n");
  }
  return 0;
}

static long bad_count_fast(int M, int N, const std::vector<u64> &cols) {
  return gray_check(M, N, cols).bad;
}

static int mode_ls(int M, int N, int s, int iters, u64 seed) {
  rng_state = seed ? seed : 1;
  if (s < N) s = N;
  std::vector<u64> cols(s);
  for (int i = 0; i < N; i++) cols[i] = 1ULL << i;
  u64 mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
  for (int i = N; i < s; i++) cols[i] = (rnd() & mask) | 1ULL; /* nonzero */
  auto R = gray_check(M, N, cols);
  long best_bad = R.bad;
  auto best_cols = cols;
  printf("start bad=%ld rank=%d\n", R.bad, R.rank);
  for (int it = 0; it < iters; it++) {
    int j = N + (int)(rnd() % (u64)(s - N > 0 ? s - N : 1));
    if (s == N) j = (int)(rnd() % (u64)N);
    int bit = (int)(rnd() % (u64)N);
    u64 old = cols[j];
    cols[j] ^= 1ULL << bit;
    if (cols[j] == 0) { cols[j] = old; continue; }
    auto Rc = gray_check(M, N, cols);
    if (Rc.rank < N) { cols[j] = old; continue; }
    if (Rc.bad <= R.bad || (rnd() % 1000) < 3) {
      R = Rc;
      if (Rc.bad < best_bad) {
        best_bad = Rc.bad;
        best_cols = cols;
        printf("it=%d bad=%ld\n", it, best_bad);
        fflush(stdout);
        if (best_bad == 0) break;
      }
    } else {
      cols[j] = old;
    }
  }
  printf("LS M=%d N=%d s=%d best_bad=%ld\n", M, N, s, best_bad);
  if (best_bad == 0) {
    printf("COLS");
    for (u64 c : best_cols) printf(" %llx", (unsigned long long)c);
    printf("\n");
  }
  return best_bad == 0 ? 0 : 3;
}

/* w-local: columns of weight <= w. Search by adding random low-weight columns. */
static u64 random_wcol(int N, int w) {
  int ww = 1 + (int)(rnd() % (u64)w);
  u64 c = 0;
  for (int t = 0; t < ww; t++) {
    int b = (int)(rnd() % (u64)N);
    c |= 1ULL << b;
  }
  return c ? c : 1ULL;
}

static int mode_wlocal(int M, int w, int N, int trials, u64 seed) {
  rng_state = seed ? seed : 1;
  if (N > 24) {
    fprintf(stderr, "N>24 not supported in wlocal gray mode\n");
    return 1;
  }
  int bestN = 0;
  std::vector<u64> best;
  /* start from identity (weight 1) then add weight-2..w columns */
  for (int tr = 0; tr < trials; tr++) {
    std::vector<u64> cols;
    for (int i = 0; i < N; i++) cols.push_back(1ULL << i);
    auto R = gray_check(M, N, cols);
    int added = 0;
    int max_add = N * w * 4;
    while (R.bad > 0 && added < max_add) {
      u64 c = random_wcol(N, w);
      cols.push_back(c);
      auto Rc = gray_check(M, N, cols);
      if (Rc.bad < R.bad || (Rc.bad == R.bad && (rnd() & 7) == 0)) {
        R = Rc;
        added++;
      } else {
        cols.pop_back();
        added++;
      }
    }
    /* try to drop redundant columns */
    if (R.bad == 0) {
      for (int j = (int)cols.size() - 1; j >= N; j--) {
        auto tmp = cols;
        tmp.erase(tmp.begin() + j);
        auto Rc = gray_check(M, N, tmp);
        if (Rc.bad == 0 && Rc.rank == N) cols.swap(tmp);
      }
      printf("FOUND wlocal M=%d w=%d N=%d s=%d trial=%d\n", M, w, N, (int)cols.size(), tr);
      fflush(stdout);
      if (N > bestN) { bestN = N; best = cols; }
      break;
    }
  }
  if (bestN) {
    printf("BEST wlocal N=%d s=%d COLS", bestN, (int)best.size());
    for (u64 c : best) printf(" %llx", (unsigned long long)c);
    printf("\n");
    return 0;
  }
  printf("wlocal M=%d w=%d N=%d none\n", M, w, N);
  return 3;
}

static int mode_rand(int M, int N, int s, int tries, u64 seed) {
  rng_state = seed ? seed : 1;
  u64 mask = (1ULL << N) - 1;
  for (int t = 0; t < tries; t++) {
    std::vector<u64> cols(s);
    for (int i = 0; i < N; i++) cols[i] = 1ULL << i;
    for (int i = N; i < s; i++) cols[i] = rnd() & mask;
    auto R = gray_check(M, N, cols);
    if (R.rank == N && R.bad == 0) {
      printf("RAND FOUND M=%d N=%d s=%d try=%d\nCOLS", M, N, s, t);
      for (u64 c : cols) printf(" %llx", (unsigned long long)c);
      printf("\n");
      return 0;
    }
  }
  printf("RAND none M=%d N=%d s=%d tries=%d\n", M, N, s, tries);
  return 3;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: engine mode ...\n");
    return 1;
  }
  std::string mode = argv[1];
  if (mode == "verify" && argc >= 4) return mode_verify(atoi(argv[2]), atoi(argv[3]));
  if (mode == "cyclic" && argc >= 6)
    return mode_cyclic(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]));
  if (mode == "ls" && argc >= 7)
    return mode_ls(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
                   strtoull(argv[6], nullptr, 10));
  if (mode == "wlocal" && argc >= 7)
    return mode_wlocal(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
                       strtoull(argv[6], nullptr, 10));
  if (mode == "rand" && argc >= 7)
    return mode_rand(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), atoi(argv[5]),
                     strtoull(argv[6], nullptr, 10));
  fprintf(stderr, "bad args\n");
  return 1;
}
