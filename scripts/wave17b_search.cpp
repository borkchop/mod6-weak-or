/* Wave 17B search: cyclic / RM codes avoiding weights 0 mod M,
 * multi-punctures of the Wave 13F M=18 parents, and a full
 * degree-<=4 search for a weak-OR partner of symmetric F at N=15,16.
 *
 * Columns / codewords of length <= 64 live in uint64. Polynomials over
 * F2 of degree <= 63 live in unsigned __int128 (bit i = coeff of x^i).
 */
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;
using namespace std;
using clock_type = chrono::steady_clock;

static clock_type::time_point T0;
static double secs() {
  return chrono::duration<double>(clock_type::now() - T0).count();
}

static int degp(u128 a) {
  if (!a) return -1;
  u64 hi = (u64)(a >> 64), lo = (u64)a;
  if (hi) return 64 + 63 - __builtin_clzll(hi);
  return 63 - __builtin_clzll(lo);
}
static u128 pmul(u128 a, u128 b) {
  u128 r = 0;
  while (b) {
    if (b & 1) r ^= a;
    a <<= 1;
    b >>= 1;
  }
  return r;
}
static u128 pmod(u128 a, u128 m) {
  int dm = degp(m);
  while (a && degp(a) >= dm) a ^= m << (degp(a) - dm);
  return a;
}
static u128 pgcd(u128 a, u128 b) {
  while (b) {
    u128 t = pmod(a, b);
    a = b;
    b = t;
  }
  return a;
}
static u128 ppowmod(u128 a, u64 e, u128 m) {
  u128 r = 1;
  a = pmod(a, m);
  while (e) {
    if (e & 1) r = pmod(pmul(r, a), m);
    a = pmod(pmul(a, a), m);
    e >>= 1;
  }
  return r;
}
static bool irreducible(u128 f) {
  int d = degp(f);
  if (d <= 0) return false;
  if (ppowmod(2, 1ULL << d, f) != 2) return false;
  for (int p = 2; p <= d; ++p)
    if (d % p == 0) {
      bool prime = true;
      for (int q = 2; q * q <= p; ++q)
        if (p % q == 0) prime = false;
      if (!prime) continue;
      if (pgcd(ppowmod(2, 1ULL << (d / p), f) ^ 2, f) != 1) return false;
    }
  return true;
}

static u64 rng = 0x9e3779b97f4a7c15ULL;
static u64 rnd() {
  rng ^= rng << 13;
  rng ^= rng >> 7;
  rng ^= rng << 17;
  return rng;
}

static vector<u128> factor_odd(int n) {
  vector<u128> facs;
  if (n == 1) {
    facs.push_back(3);
    return facs;
  }
  int m = 1;
  while (true) {
    u64 v = 1;
    for (int i = 0; i < m; i++) v = (v * 2) % n;
    if (v == 1) break;
    if (++m > 40) return {};
  }
  rng = 0x9e3779b97f4a7c15ULL ^ (u64)n * 0x100000001b3ULL;
  u128 f = 0;
  bool got = false;
  for (int tries = 0; tries < 200000; tries++) {
    u64 mask = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
    f = ((u128)1 << m) | (rnd() & mask) | 1;
    if (irreducible(f)) {
      got = true;
      break;
    }
  }
  if (!got) return {};
  u64 e = (((u64)1 << m) - 1) / (u64)n;
  vector<int> primes;
  for (int p = 2; p <= n; p++)
    if (n % p == 0) {
      bool pr = true;
      for (int q = 2; q * q <= p; q++)
        if (p % q == 0) pr = false;
      if (pr) primes.push_back(p);
    }
  u128 b = 0;
  got = false;
  for (int tries = 0; tries < 200000; tries++) {
    u64 g = (rnd() % (((u64)1 << m) - 1)) + 1;
    b = ppowmod(g, e, f);
    bool ok = b != 1;
    for (int p : primes)
      if (ppowmod(b, (u64)n / p, f) == 1) ok = false;
    if (ok) {
      got = true;
      break;
    }
  }
  if (!got) return {};
  vector<char> seen(n, 0);
  for (int c = 0; c < n; c++) {
    if (seen[c]) continue;
    vector<int> cos;
    int j = c;
    while (!seen[j]) {
      seen[j] = 1;
      cos.push_back(j);
      j = (2 * j) % n;
    }
    vector<u128> poly(1, 1);
    for (int jj : cos) {
      u128 root = ppowmod(b, (u64)jj, f);
      vector<u128> np(poly.size() + 1, 0);
      for (size_t i = 0; i < poly.size(); i++) {
        np[i + 1] ^= poly[i];
        np[i] ^= pmod(pmul(poly[i], root), f);
      }
      poly.swap(np);
    }
    u128 bits = 0;
    for (size_t i = 0; i < poly.size(); i++) {
      if (poly[i] > 1) return {};
      if (poly[i]) bits |= (u128)1 << i;
    }
    facs.push_back(bits);
  }
  u128 prod = 1;
  for (u128 q : facs) prod = pmul(prod, q);
  u128 xn1 = ((u128)1 << n) | 1;
  if (prod != xn1) return {};
  return facs;
}

static u128 psqr(u128 a) { return pmul(a, a); }
static u128 ppow(u128 a, int e) {
  u128 r = 1;
  while (e) {
    if (e & 1) r = pmul(r, a);
    a = psqr(a);
    e >>= 1;
  }
  return r;
}

struct Code {
  int n = 0, k = 0, r = 0;
  u128 g = 0;
  vector<u64> rows; /* k generator rows, n bits */
};

static Code code_from_g(int n, u128 g) {
  Code C;
  C.n = n;
  C.g = g;
  C.r = degp(g);
  C.k = n - C.r;
  if (C.k <= 0 || C.r < 0 || n > 63) return C;
  C.rows.resize(C.k);
  for (int i = 0; i < C.k; i++) C.rows[i] = (u64)(g << i);
  return C;
}

static int wt_u(u64 x) { return __builtin_popcountll(x); }

struct Scan {
  bool good18 = false, good36 = false;
  int wmin = 0, wmax = 0;
  int res18 = 0; /* bit r set if residue r occurs (nonzero words) */
  int res36_lo = 0;
  u64 res36_hi = 0;
  long bad18 = 0, bad36 = 0;
};

static void mark_res(Scan& S, int wt, int Mcap) {
  if (wt < S.wmin) S.wmin = wt;
  if (wt > S.wmax) S.wmax = wt;
  int r18 = wt % 18;
  S.res18 |= 1 << r18;
  if (r18 == 0) {
    S.bad18++;
    S.good18 = false;
  }
  int r36 = wt % 36;
  if (r36 < 32) S.res36_lo |= 1 << r36;
  else S.res36_hi |= 1ULL << (r36 - 32);
  if (r36 == 0) {
    S.bad36++;
    S.good36 = false;
  }
  (void)Mcap;
}

/* Enumerate nonzero codewords of a generator-row span. Early-abort once
 * both moduli have failed, unless `full` is set. */
static Scan enum_rows(const vector<u64>& rows, bool full) {
  Scan S;
  S.good18 = S.good36 = true;
  S.wmin = 1 << 30;
  int k = (int)rows.size();
  if (k > 26 || k <= 0) {
    S.good18 = S.good36 = false;
    return S;
  }
  u64 cw = 0, prev = 0;
  u64 lim = 1ULL << k;
  for (u64 i = 1; i < lim; i++) {
    u64 g = i ^ (i >> 1);
    int b = __builtin_ctzll(g ^ prev);
    cw ^= rows[b];
    prev = g;
    int wt = wt_u(cw);
    mark_res(S, wt, 36);
    if (!full && !S.good18 && !S.good36) break;
  }
  if (S.wmin == (1 << 30)) S.wmin = 0;
  return S;
}

static vector<u64> parity_checks(const vector<u64>& G, int n) {
  int k = (int)G.size();
  vector<u64> rows = G;
  vector<int> piv;
  int rr = 0;
  for (int c = 0; c < n; c++) {
    int p = -1;
    for (int i = rr; i < k; i++)
      if ((rows[i] >> c) & 1ULL) {
        p = i;
        break;
      }
    if (p < 0) continue;
    swap(rows[rr], rows[p]);
    for (int i = 0; i < k; i++)
      if (i != rr && ((rows[i] >> c) & 1ULL)) rows[i] ^= rows[rr];
    piv.push_back(c);
    if (++rr == k) break;
  }
  vector<char> is_piv(n, 0);
  for (int c : piv) is_piv[c] = 1;
  vector<u64> H;
  for (int f = 0; f < n; f++)
    if (!is_piv[f]) {
      u64 h = 1ULL << f;
      for (int i = 0; i < rr; i++)
        if ((rows[i] >> f) & 1ULL) h |= 1ULL << piv[i];
      H.push_back(h);
    }
  return H;
}

static int best_s[2][41]; /* M index 0=18, 1=36 */
static int best_dim_at[2][41];

static int midx(int M) { return M == 36 ? 1 : 0; }

static void note_code(int M, int dim, int len, const char* how) {
  if (dim <= 0 || len < dim) return;
  int r = len - dim;
  int mi = midx(M);
  bool improved = false;
  for (int N = 1; N <= dim && N <= 40; N++) {
    int s = N + r;
    if (s < best_s[mi][N]) {
      best_s[mi][N] = s;
      best_dim_at[mi][N] = dim;
      improved = true;
    }
  }
  if (improved) {
    printf("FRONTIER M=%d dim=%d len=%d r=%d via %s\n", M, dim, len, r, how);
    fflush(stdout);
  }
}

/* Identity extension: largest a < M such that every w+j, j=0..a, avoids 0 mod M. */
static int max_a(const Scan& S, int M) {
  if (M == 18 && !S.good18) return -1;
  if (M == 36 && !S.good36) return -1;
  int forb = M;
  if (M == 18) {
    for (int r = 1; r < 18; r++)
      if (S.res18 & (1 << r)) forb = min(forb, (18 - r) % 18);
  } else {
    for (int r = 1; r < 36; r++) {
      bool on = (r < 32) ? (S.res36_lo & (1 << r)) : (S.res36_hi & (1ULL << (r - 32)));
      if (on) forb = min(forb, (36 - r) % 36);
    }
  }
  if (forb == 0) return -1;
  if (forb == M) return M - 1;
  return forb - 1;
}

static void adopt(const char* name, int n, int k, const Scan& S) {
  if (k <= 0) return;
  if (S.good18) {
    note_code(18, k, n, name);
    int a = max_a(S, 18);
    if (a > 0) note_code(18, k + a, n + a, name);
  }
  if (S.good36) {
    note_code(36, k, n, name);
    int a = max_a(S, 36);
    if (a > 0) note_code(36, k + a, n + a, name);
  }
}

static Scan scan_code(const Code& C, bool full = false) {
  Scan S;
  S.good18 = S.good36 = false;
  if (C.k <= 0 || C.n > 63) return S;
  if (C.k <= 24) return enum_rows(C.rows, full || C.k <= 22);
  /* high dimension: dual MacWilliams if redundancy <= 22 */
  if (C.r > 22 || C.r <= 0) return S;
  auto H = parity_checks(C.rows, C.n);
  if ((int)H.size() != C.r) return S;
  vector<long> B(C.n + 1, 0);
  int rd = (int)H.size();
  u64 cw = 0, prev = 0;
  B[0] = 1;
  u64 lim = 1ULL << rd;
  for (u64 i = 1; i < lim; i++) {
    u64 g = i ^ (i >> 1);
    int b = __builtin_ctzll(g ^ prev);
    cw ^= H[b];
    prev = g;
    B[wt_u(cw)]++;
  }
  /* Krawtchouk via small DP on the needed weights only: multiples of 18.
   * A_k = 2^{-r} sum_j B_j P_k(j). Compute with __int128. */
  static int binom_ready = 0;
  static u128 Cbin[65][65];
  if (!binom_ready) {
    for (int i = 0; i <= 64; i++) {
      Cbin[i][0] = 1;
      for (int j = 1; j <= i; j++) Cbin[i][j] = Cbin[i - 1][j - 1] + Cbin[i - 1][j];
    }
    binom_ready = 1;
  }
  auto kraw = [&](int n, int k, int j) -> __int128 {
    __int128 s = 0;
    int tlim = min(k, j);
    for (int t = 0; t <= tlim; t++) {
      int rest = k - t;
      if (rest > n - j || rest < 0) continue;
      __int128 term = (__int128)Cbin[j][t] * (__int128)Cbin[n - j][rest];
      if (t & 1) s -= term;
      else s += term;
    }
    return s;
  };
  u64 scale = 1ULL << rd;
  S.good18 = S.good36 = true;
  S.wmin = 1 << 30;
  for (int w = 0; w <= C.n; w++) {
    __int128 acc = 0;
    for (int j = 0; j <= C.n; j++)
      if (B[j]) acc += (__int128)B[j] * kraw(C.n, w, j);
    if (acc % (__int128)scale != 0) {
      S.good18 = S.good36 = false;
      return S;
    }
    __int128 Ak = acc / (__int128)scale;
    if (w == 0) {
      if (Ak != 1) {
        S.good18 = S.good36 = false;
        return S;
      }
      continue;
    }
    if (Ak < 0) {
      S.good18 = S.good36 = false;
      return S;
    }
    if (Ak == 0) continue;
    if (w < S.wmin) S.wmin = w;
    if (w > S.wmax) S.wmax = w;
    /* residue bits: a positive count means the residue occurs. We do not
     * need multiplicity. */
    int r18 = w % 18;
    S.res18 |= 1 << r18;
    if (r18 == 0) S.good18 = false;
    int r36 = w % 36;
    if (r36 < 32) S.res36_lo |= 1 << r36;
    else S.res36_hi |= 1ULL << (r36 - 32);
    if (r36 == 0) S.good36 = false;
  }
  if (S.wmin == (1 << 30)) S.wmin = 0;
  return S;
}

static u64 drop_bit(u64 r, int coord) {
  u64 low = r & ((coord == 64) ? ~0ULL : ((1ULL << coord) - 1));
  u64 high = r >> (coord + 1);
  return low | (high << coord);
}

static vector<u64> puncture_rows(const vector<u64>& rows, int n, int coord) {
  vector<u64> out;
  out.reserve(rows.size());
  for (u64 r : rows) out.push_back(drop_bit(r, coord));
  (void)n;
  return out;
}

static vector<u64> rref_basis(const vector<u64>& rows) {
  vector<u64> b;
  for (u64 x0 : rows) {
    u64 x = x0;
    for (u64 v : b) {
      int p = 63 - __builtin_clzll(v);
      if ((x >> p) & 1ULL) x ^= v;
    }
    if (!x) continue;
    int p = 63 - __builtin_clzll(x);
    for (u64& v : b)
      if ((v >> p) & 1ULL) v ^= x;
    b.push_back(x);
    sort(b.begin(), b.end(), [](u64 a, u64 c) { return a > c; });
  }
  return b;
}

static void puncture_search(const char* tag, int n, u128 g, int max_punc, double budget) {
  Code C = code_from_g(n, g);
  auto base = enum_rows(C.rows, true);
  printf("PARENT %s n=%d k=%d good18=%d good36=%d wmin=%d wmax=%d res18=0x%x\n", tag, n,
         C.k, base.good18, base.good36, base.wmin, base.wmax, base.res18);
  adopt(tag, n, C.k, base);
  double tlim = secs() + budget;
  int found = 0, tried = 0;
  vector<int> coord(max_punc);
  function_stub:
  /* iterative combinations of size 1..max_punc */
  for (int p = 1; p <= max_punc; p++) {
    vector<int> idx(p);
    for (int i = 0; i < p; i++) idx[i] = i;
    while (true) {
      if (secs() > tlim) {
        printf("PUNCTURE %s stop p=%d tried=%d good=%d\n", tag, p, tried, found);
        return;
      }
      vector<u64> rows = C.rows;
      int nn = n;
      for (int t = p - 1; t >= 0; t--) {
        rows = puncture_rows(rows, nn, idx[t]);
        nn--;
      }
      auto basis = rref_basis(rows);
      tried++;
      if ((int)basis.size() >= 16 && (int)basis.size() <= 24) {
        Scan S = enum_rows(basis, false);
        if (S.good18 || S.good36) {
          found++;
          char buf[128];
          snprintf(buf, sizeof(buf), "%s-punc%d", tag, p);
          adopt(buf, nn, (int)basis.size(), S);
        }
      }
      /* next combination */
      int i = p - 1;
      while (i >= 0 && idx[i] == n - p + i) i--;
      if (i < 0) break;
      idx[i]++;
      for (int j = i + 1; j < p; j++) idx[j] = idx[j - 1] + 1;
    }
  }
  printf("PUNCTURE %s done tried=%d good=%d\n", tag, tried, found);
}

static void rm_search() {
  for (int m = 3; m <= 6; m++) {
    int N = 1 << m;
    for (int r = 1; r <= m; r++) {
      vector<u64> rows;
      for (int mono = 0; mono < N; mono++) {
        if (__builtin_popcount(mono) > r) continue;
        u64 v = 0;
        for (int x = 0; x < N; x++)
          if ((x & mono) == mono) v |= 1ULL << x;
        rows.push_back(v);
      }
      int k = (int)rows.size();
      if (k > 24 && (N - k) > 22) continue;
      Scan S;
      if (k <= 24) S = enum_rows(rows, true);
      else {
        Code C;
        C.n = N;
        C.k = k;
        C.r = N - k;
        C.rows = rows;
        S = scan_code(C, true);
      }
      char buf[64];
      snprintf(buf, sizeof(buf), "RM(%d,%d)", r, m);
      printf("RM r=%d m=%d k=%d n=%d good18=%d good36=%d wmin=%d wmax=%d\n", r, m, k, N,
             S.good18, S.good36, S.wmin, S.wmax);
      if (S.good18 || S.good36) adopt(buf, N, k, S);
      fflush(stdout);
    }
  }
}

static void cyclic_search(double budget) {
  double tlim = secs() + budget;
  int checked = 0, good = 0;
  for (int n = 7; n <= 63 && secs() < tlim; n++) {
    int m = n, v = 0;
    while (m % 2 == 0) {
      m /= 2;
      v++;
    }
    auto base = factor_odd(m);
    if (base.empty()) {
      printf("FACTOR fail n=%d\n", n);
      continue;
    }
    int nf = (int)base.size();
    int mult = 1 << v;
    /* Enumerate exponent vectors with product of (mult+1) small enough,
     * otherwise square-free (exponents 0/1) only. */
    double choices = 1;
    for (int i = 0; i < nf; i++) choices *= (mult + 1);
    bool sqfree_only = choices > 20000;
    vector<int> degs(nf);
    for (int i = 0; i < nf; i++) degs[i] = degp(base[i]);
    struct Item {
      int idx;
      u128 g;
      int deg;
    };
    vector<Item> stack;
    stack.push_back({0, 1, 0});
    int local_checks = 0;
    while (!stack.empty() && secs() < tlim && local_checks < 8000) {
      Item it = stack.back();
      stack.pop_back();
      if (it.idx == nf) {
        int deg = it.deg;
        int k = n - deg;
        if (deg <= 0 || deg >= n || k < 8) continue;
        if (k > 26 && deg > 22) continue;
        Code C = code_from_g(n, it.g);
        Scan S = scan_code(C, false);
        checked++;
        local_checks++;
        if (S.good18 || S.good36) {
          good++;
          char buf[96];
          snprintf(buf, sizeof(buf), "cyc-n%d-k%d", n, k);
          adopt(buf, n, k, S);
          printf("CYCLIC n=%d k=%d r=%d good18=%d good36=%d wmin=%d wmax=%d\n", n, k, deg,
                 (int)S.good18, (int)S.good36, S.wmin, S.wmax);
          fflush(stdout);
        }
        continue;
      }
      int maxe = sqfree_only ? 1 : mult;
      for (int e = maxe; e >= 0; e--) {
        int nd = it.deg + e * degs[it.idx];
        if (nd >= n) continue;
        /* If deg already > 22 and even taking nothing more leaves k>26, and
         * taking more only increases deg, the leaf is uncheckable. */
        if (it.deg > 22 && (n - it.deg) > 26) continue;
        u128 ng = (e == 0) ? it.g : pmul(it.g, ppow(base[it.idx], e));
        stack.push_back({it.idx + 1, ng, nd});
      }
    }
    printf("n=%d nf=%d mult=%d sqfree=%d leaves_cap local=%d t=%.1f\n", n, nf, mult,
           (int)sqfree_only, local_checks, secs());
    fflush(stdout);
  }
  printf("CYCLIC checked=%d good=%d t=%.1f\n", checked, good, secs());
}

/* The first recursive attempt referenced this; keep a dummy so the
 * unfinished lambda is not compiled. We never call it. */
static bool k_would_exceed(int n, int nd) { return (n - nd) > 26; }

/* ---------- full degree-d search, symmetric F ---------- */
static int binom2(int w, int j) {
  if (j < 0 || j > w) return 0;
  return ((w & j) == j) ? 1 : 0;
}
static int binom3(int w, int j) {
  static const int C[3][3] = {{1, 0, 0}, {1, 1, 0}, {1, 2, 1}};
  int r = 1;
  while (j) {
    int w3 = w % 3, j3 = j % 3;
    if (j3 > w3) return 0;
    r = r * C[w3][j3] % 3;
    w /= 3;
    j /= 3;
  }
  return r;
}
static int evalF(const int* c, int K, int w) {
  int s = 0;
  for (int j = 1; j <= K; j++)
    if (c[j]) s = (s + c[j] * binom3(w, j)) % 3;
  return s;
}

static void full_ge(int N, int d, const int* Fc, int K) {
  vector<int> monos;
  for (int m = 1; m < (1 << N); m++)
    if (__builtin_popcount(m) <= d) monos.push_back(m);
  int nv = (int)monos.size();
  int words = (nv + 63) / 64;
  printf("GE start N=%d d=%d nv=%d K=%d F=", N, d, nv, K);
  for (int j = 1; j <= K; j++) printf("%d%s", Fc[j], j == K ? "" : ",");
  printf("\n");
  fflush(stdout);
  vector<vector<u64>> piv(nv);
  vector<char> has(nv, 0);
  vector<char> rhs_p(nv, 0);
  auto bit = [&](const vector<u64>& row, int v) -> int {
    return (row[v >> 6] >> (v & 63)) & 1ULL;
  };
  auto setb = [&](vector<u64>& row, int v) { row[v >> 6] |= 1ULL << (v & 63); };
  bool ok = true;
  long cons = 0;
  for (int mask = 1; mask < (1 << N) && ok; mask++) {
    int wt = __builtin_popcount(mask);
    if (evalF(Fc, K, wt) != 0) continue;
    vector<u64> row(words, 0);
    int rhs = 1;
    for (int i = 0; i < nv; i++)
      if ((mask & monos[i]) == monos[i]) setb(row, i);
    for (int v = 0; v < nv; v++)
      if (bit(row, v) && has[v]) {
        for (int w = 0; w < words; w++) row[w] ^= piv[v][w];
        rhs ^= rhs_p[v];
      }
    int pv = -1;
    for (int v = 0; v < nv; v++)
      if (bit(row, v)) {
        pv = v;
        break;
      }
    cons++;
    if (pv < 0) {
      if (rhs) {
        ok = false;
        break;
      }
      continue;
    }
    has[pv] = 1;
    piv[pv] = row;
    rhs_p[pv] = (char)rhs;
  }
  printf("GE N=%d d=%d cons=%ld status=%s\n", N, d, cons, ok ? "SAT" : "UNSAT");
  if (!ok) return;
  /* RREF-ish back-sub: set free vars 0 by eliminating higher pivot bits.
   * Because we only forward-eliminated, solve from the top. */
  vector<char> sol(nv, 0);
  for (int v = nv - 1; v >= 0; v--)
    if (has[v]) {
      int rhs = rhs_p[v];
      for (int u = v + 1; u < nv; u++)
        if (bit(piv[v], u) && sol[u]) rhs ^= 1;
      sol[v] = (char)rhs;
    }
  /* brute-force confirm */
  vector<int> terms;
  for (int i = 0; i < nv; i++)
    if (sol[i]) terms.push_back(monos[i]);
  for (int mask = 1; mask < (1 << N); mask++) {
    int q = 0;
    for (int t : terms)
      if ((mask & t) == t) q ^= 1;
    int wt = __builtin_popcount(mask);
    int f = evalF(Fc, K, wt);
    if (q == 0 && f == 0) {
      printf("GE CONFIRM FAIL mask=%d\n", mask);
      return;
    }
  }
  printf("GE CONFIRMED N=%d d=%d nterms=%d\n", N, d, (int)terms.size());
  printf("TERMS");
  for (int t : terms) printf(" %d", t);
  printf("\n");
  fflush(stdout);
}

static void self_test() {
  /* [7,4] Hamming cyclic g = x^3+x+1 = 0xb */
  Code C = code_from_g(7, 0xb);
  Scan S = enum_rows(C.rows, true);
  printf("TEST ham7 k=%d good18=%d wmin=%d wmax=%d (expect w 3..4)\n", C.k, S.good18, S.wmin,
         S.wmax);
  Code C42 = code_from_g(42, 0x7776c7);
  Scan S42 = enum_rows(C42.rows, true);
  printf("TEST c42 k=%d good18=%d good36=%d wmin=%d wmax=%d res18=0x%x\n", C42.k, S42.good18,
         S42.good36, S42.wmin, S42.wmax, S42.res18);
  /* cross-check MacWilliams path by forcing dual: build checks and compare bad count */
  auto H = parity_checks(C42.rows, 42);
  int orth = 0;
  for (u64 h : H)
    for (u64 g : C42.rows)
      if (__builtin_parityll(h & g)) orth++;
  printf("TEST dual checks r=%d orth_failures=%d\n", (int)H.size(), orth);
}

static void dump_n(int n) {
  int m = n, v = 0;
  while (m % 2 == 0) {
    m /= 2;
    v++;
  }
  auto base = factor_odd(m);
  printf("DUMP n=%d factors=%zu mult=%d\n", n, base.size(), 1 << v);
  if (base.empty()) return;
  int nf = (int)base.size();
  int mult = 1 << v;
  vector<int> degs(nf);
  for (int i = 0; i < nf; i++) degs[i] = degp(base[i]);
  struct Item {
    int idx;
    u128 g;
    int deg;
  };
  vector<Item> stack;
  stack.push_back({0, 1, 0});
  while (!stack.empty()) {
    Item it = stack.back();
    stack.pop_back();
    if (it.idx == nf) {
      int deg = it.deg, k = n - deg;
      if (deg <= 0 || deg >= n || k < 18) continue;
      if (k > 26 && deg > 22) continue;
      Code C = code_from_g(n, it.g);
      Scan S = scan_code(C, true);
      if (!(S.good18 || (S.good36 && k >= 30))) continue;
      char hex[80];
      u128 g = it.g;
      int hp = 0;
      if (!g) hex[hp++] = '0';
      char tmp[80];
      int tp = 0;
      while (g) {
        int nib = (int)(g & 0xF);
        tmp[tp++] = "0123456789abcdef"[nib];
        g >>= 4;
      }
      while (tp) hex[hp++] = tmp[--tp];
      hex[hp] = 0;
      printf("DUMP n=%d k=%d r=%d good18=%d good36=%d wmin=%d wmax=%d a18=%d a36=%d g=0x%s res36=",
             n, k, deg, (int)S.good18, (int)S.good36, S.wmin, S.wmax, max_a(S, 18),
             max_a(S, 36), hex);
      for (int rr = 0; rr < 36; rr++) {
        bool on = (rr < 32) ? (S.res36_lo & (1 << rr)) : (S.res36_hi & (1ULL << (rr - 32)));
        if (on) printf("%d,", rr);
      }
      printf("\n");
      fflush(stdout);
      continue;
    }
    for (int e = mult; e >= 0; e--) {
      int nd = it.deg + e * degs[it.idx];
      if (nd >= n) continue;
      u128 ng = (e == 0) ? it.g : pmul(it.g, ppow(base[it.idx], e));
      stack.push_back({it.idx + 1, ng, nd});
    }
  }
}

int main(int argc, char** argv) {
  T0 = clock_type::now();
  if (argc > 1 && strcmp(argv[1], "dump") == 0) {
    for (int i = 2; i < argc; i++) dump_n(atoi(argv[i]));
    return 0;
  }
  for (int i = 0; i < 2; i++)
    for (int n = 0; n <= 40; n++) best_s[i][n] = 1 << 29;
  /* known baselines so we only print real improvements */
  /* M=18 from Wave 13F */
  int base18[] = {0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 39, 40, 41, 44, 45};
  for (int N = 1; N <= 17; N++) best_s[0][N] = N;
  for (int N = 18; N <= 22; N++) best_s[0][N] = base18[N];
  for (int N = 23; N <= 40; N++) best_s[0][N] = 1000000;
  /* M=36: identity through 35, 538 at 36 */
  for (int N = 1; N <= 35; N++) best_s[1][N] = N;
  best_s[1][36] = 538;
  for (int N = 37; N <= 40; N++) best_s[1][N] = 1000000;

  self_test();
  printf("t=%.2f after self-test\n", secs());

  /* Degree-4 full search vs symmetric F of degree <= 2, N=15 and N=16. */
  int Flist[][5] = {
      {0, 1, 0, 0, 0}, {0, 2, 0, 0, 0}, {0, 0, 1, 0, 0}, {0, 0, 2, 0, 0},
      {0, 1, 1, 0, 0}, {0, 1, 2, 0, 0}, {0, 2, 1, 0, 0}, {0, 2, 2, 0, 0},
  };
  for (int N : {15, 16}) {
    for (auto& F : Flist) {
      if (secs() > 40) break;
      full_ge(N, 4, F, 2);
    }
  }
  printf("t=%.2f after GE\n", secs());

  rm_search();
  printf("t=%.2f after RM\n", secs());

  puncture_search("c42", 42, 0x7776c7, 2, 25);
  puncture_search("c46", 46, 0x1104155, 2, 25);
  printf("t=%.2f after puncture\n", secs());

  cyclic_search(max(5.0, 110.0 - secs()));

  printf("==== BEST ====\n");
  for (int mi = 0; mi < 2; mi++) {
    int M = mi == 0 ? 18 : 36;
    for (int N = (M == 18 ? 18 : 36); N <= 40; N++) {
      if (best_s[mi][N] < 1000000)
        printf("BEST M=%d N=%d s=%d\n", M, N, best_s[mi][N]);
    }
  }
  printf("DONE t=%.2f\n", secs());
  return 0;
}
