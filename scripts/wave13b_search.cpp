/* Wave 13B: Gray-code search for binary [s,N] codes avoiding weight 0 mod 12.
 *
 * Columns are uint32_t bitmasks (bit r = generator row r). N <= 20.
 * Modes:
 *   verify N          read s, then s column hex values; print rank/bad/weights
 *   anneal N s iters seed
 *   hunt12            search s=33..18 for N=12 from structured seeds
 *   staircase         constructive upper bounds for N=12..16
 */
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>

static int gN, gS, gWords;
static std::vector<std::vector<uint64_t>> gRows;  // generator rows as bitsets of coords

static inline int pop64(uint64_t x) { return __builtin_popcountll(x); }

static void build_rows(const std::vector<uint32_t> &cols) {
  gS = (int)cols.size();
  gWords = (gS + 63) / 64;
  gRows.assign(gN, std::vector<uint64_t>(gWords, 0));
  for (int j = 0; j < gS; j++) {
    uint32_t c = cols[j];
    for (int r = 0; r < gN; r++) if ((c >> r) & 1u)
      gRows[r][j >> 6] |= 1ull << (j & 63);
  }
}

static int rank_cols(const std::vector<uint32_t> &cols) {
  std::vector<uint32_t> a = cols;
  int rank = 0;
  for (int bit = gN - 1; bit >= 0; bit--) {
    int piv = -1;
    for (int i = rank; i < (int)a.size(); i++) if ((a[i] >> bit) & 1u) { piv = i; break; }
    if (piv < 0) continue;
    std::swap(a[rank], a[piv]);
    for (int i = 0; i < (int)a.size(); i++) if (i != rank && ((a[i] >> bit) & 1u)) a[i] ^= a[rank];
    rank++;
    if (rank == gN) break;
  }
  return rank;
}

struct Check {
  long bad;
  int wmin, wmax;
  int rank;
  std::vector<int> hist;
};

static Check check_cols(const std::vector<uint32_t> &cols, bool want_hist) {
  build_rows(cols);
  Check ck;
  ck.bad = 0;
  ck.wmin = gS + 1;
  ck.wmax = 0;
  ck.rank = rank_cols(cols);
  if (want_hist) ck.hist.assign(gS + 1, 0);
  std::vector<uint64_t> cw(gWords, 0);
  uint32_t X = 1u << gN;
  uint32_t prev = 0;
  for (uint32_t i = 1; i < X; i++) {
    uint32_t g = i ^ (i >> 1);
    uint32_t diff = g ^ prev;
    int b = __builtin_ctz(diff);
    int wt = 0;
    for (int w = 0; w < gWords; w++) {
      cw[w] ^= gRows[b][w];
      wt += pop64(cw[w]);
    }
    prev = g;
    if (want_hist) ck.hist[wt]++;
    if (wt < ck.wmin) ck.wmin = wt;
    if (wt > ck.wmax) ck.wmax = wt;
    if (wt % 12 == 0) ck.bad++;
  }
  return ck;
}

static long bad_only(const std::vector<uint32_t> &cols) {
  return check_cols(cols, false).bad;
}

static std::vector<uint32_t> identity(int n) {
  std::vector<uint32_t> c(n);
  for (int i = 0; i < n; i++) c[i] = 1u << i;
  return c;
}

static std::vector<uint32_t> simplex(int k, const std::vector<int> &drop) {
  std::vector<uint32_t> c;
  for (int v = 1; v < (1 << k); v++) {
    bool d = false;
    for (int x : drop) if (x == v) { d = true; break; }
    if (!d) c.push_back((uint32_t)v);
  }
  return c;
}

static std::vector<uint32_t> macdonald(int k, int u) {
  std::vector<int> drop;
  for (int v = 1; v < (1 << u); v++) drop.push_back(v);
  return simplex(k, drop);
}

static std::vector<uint32_t> direct_sum(const std::vector<std::pair<int, std::vector<uint32_t>>> &blocks,
                                       int *Nout) {
  std::vector<uint32_t> cols;
  int off = 0;
  for (auto &b : blocks) {
    for (uint32_t c : b.second) cols.push_back(c << off);
    off += b.first;
  }
  if (Nout) *Nout = off;
  return cols;
}

static void print_check(const char *name, int N, const std::vector<uint32_t> &cols) {
  gN = N;
  Check ck = check_cols(cols, true);
  std::printf("%s N=%d s=%d rank=%d bad=%ld wmin=%d wmax=%d weights",
              name, N, (int)cols.size(), ck.rank, ck.bad, ck.wmin, ck.wmax);
  for (int w = 0; w <= (int)cols.size(); w++) if (ck.hist[w]) std::printf(" %d:%d", w, ck.hist[w]);
  std::printf("\n");
}

static std::vector<uint32_t> baseline_34() {
  int N;
  return direct_sum({{7, identity(7)}, {5, simplex(5, {1, 2, 3, 8})}}, &N);
}

/* Local search: replace / xor-perturb columns, minimise bad count, keep rank N. */
static std::vector<uint32_t> anneal(int N, int s, std::vector<uint32_t> cols,
                                   long iters, uint64_t seed, long *best_bad_out) {
  gN = N;
  std::mt19937_64 rng(seed);
  if ((int)cols.size() > s) cols.resize(s);
  while ((int)cols.size() < s) cols.push_back((uint32_t)(rng() % ((1u << N) - 1)) + 1);
  // drop zero columns
  for (auto &c : cols) if (c == 0) c = 1;
  long cur = bad_only(cols);
  if (rank_cols(cols) < N) cur += 1000000;
  auto best = cols;
  long best_bad = cur;
  double T = 8.0;
  for (long it = 0; it < iters; it++) {
    int j = (int)(rng() % s);
    uint32_t old = cols[j];
    uint32_t neu;
    int kind = (int)(rng() % 5);
    if (kind == 0) neu = (uint32_t)(rng() % ((1u << N) - 1)) + 1;
    else if (kind == 1) neu = old ^ (1u << (rng() % N));
    else if (kind == 2) {
      int k = (int)(rng() % s);
      std::swap(cols[j], cols[k]);
      neu = cols[j];
      old = cols[j];  // swap already applied; handle below
      // evaluate swap
      long nb = bad_only(cols);
      if (rank_cols(cols) < N) nb += 1000000;
      long delta = nb - cur;
      if (delta <= 0 || (T > 1e-9 && std::generate_canonical<double, 53>(rng) < std::exp(-delta / T))) {
        cur = nb;
        if (nb < best_bad && rank_cols(cols) == N) { best_bad = nb; best = cols; }
      } else {
        std::swap(cols[j], cols[k]);
      }
      T *= 0.99995;
      if (best_bad == 0) break;
      continue;
    } else if (kind == 3) neu = old ^ cols[(int)(rng() % s)];
    else neu = (old + 1 + (uint32_t)(rng() % 7)) & ((1u << N) - 1);
    if (neu == 0) neu = 1;
    cols[j] = neu;
    long nb = bad_only(cols);
    if (rank_cols(cols) < N) nb += 1000000;
    long delta = nb - cur;
    if (delta <= 0 || (T > 1e-9 && std::generate_canonical<double, 53>(rng) < std::exp(-delta / T))) {
      cur = nb;
      if (nb < best_bad && rank_cols(cols) == N) { best_bad = nb; best = cols; }
    } else {
      cols[j] = old;
    }
    T *= 0.99995;
    if (best_bad == 0) break;
  }
  if (best_bad_out) *best_bad_out = best_bad;
  return best;
}

static void dump_cols_jsonish(const std::vector<uint32_t> &cols) {
  std::printf("COLS");
  for (uint32_t c : cols) std::printf(" %x", c);
  std::printf("\n");
}

static int mode_verify(int N) {
  gN = N;
  int s;
  if (std::scanf("%d", &s) != 1) return 1;
  std::vector<uint32_t> cols(s);
  for (int j = 0; j < s; j++) {
    unsigned x;
    if (std::scanf("%x", &x) != 1) return 1;
    cols[j] = x;
  }
  print_check("verify", N, cols);
  Check ck = check_cols(cols, false);
  return (ck.rank == N && ck.bad == 0) ? 0 : 2;
}

static std::vector<uint32_t> random_systematic(int N, int s, std::mt19937_64 &rng) {
  std::vector<uint32_t> cols = identity(N);
  while ((int)cols.size() < s) cols.push_back((uint32_t)(rng() % ((1u << N) - 1)) + 1);
  return cols;
}

static void hunt12() {
  gN = 12;
  auto base = baseline_34();
  print_check("baseline34", 12, base);

  std::mt19937_64 rng(0xC0FFEE12u);
  // Try puncturing the length-34 code.
  for (int drop = 0; drop < (int)base.size(); drop++) {
    std::vector<uint32_t> p;
    for (int j = 0; j < (int)base.size(); j++) if (j != drop) p.push_back(base[j]);
    Check ck = check_cols(p, false);
    if (ck.rank == 12 && ck.bad == 0) {
      std::printf("PUNCTURE_OK drop=%d s=%d\n", drop, (int)p.size());
      dump_cols_jsonish(p);
    }
  }

  int targets[] = {33, 32, 30, 28, 26, 24, 22, 20, 18};
  long best_found_s = 34;
  std::vector<uint32_t> best_found = base;

  for (int s : targets) {
    long best_bad = 1e18;
    std::vector<uint32_t> best_cols;
    // seed A: puncture/truncate baseline then pad/anneal
    {
      std::vector<uint32_t> seed = base;
      if ((int)seed.size() > s) seed.resize(s);
      long bb = 0;
      auto got = anneal(12, s, seed, 25000, 1000 + s, &bb);
      if (bb < best_bad) { best_bad = bb; best_cols = got; }
    }
    // seed B: identity plus random
    for (int t = 0; t < 6; t++) {
      auto seed = random_systematic(12, s, rng);
      long bb = 0;
      auto got = anneal(12, s, seed, 20000, 2000 + 17 * s + t, &bb);
      if (bb < best_bad) { best_bad = bb; best_cols = got; }
    }
    // seed C: random full-rank
    for (int t = 0; t < 4; t++) {
      std::vector<uint32_t> seed;
      for (int j = 0; j < s; j++) seed.push_back((uint32_t)(rng() % 4095) + 1);
      long bb = 0;
      auto got = anneal(12, s, seed, 15000, 3000 + 13 * s + t, &bb);
      if (bb < best_bad) { best_bad = bb; best_cols = got; }
    }
    // seed D: I_a + punctured simplex, then pad
    for (int a = 0; a <= 11; a++) {
      int k = 12 - a;
      if (k < 1 || k > 8) continue;
      auto simp = simplex(k, {});
      // puncture down if needed
      std::vector<uint32_t> block = simp;
      int Ntmp;
      auto ds = direct_sum({{a, identity(a)}, {k, block}}, &Ntmp);
      if (Ntmp != 12) continue;
      if ((int)ds.size() > s) ds.resize(s);
      long bb = 0;
      auto got = anneal(12, s, ds, 8000, 4000 + a * 50 + s, &bb);
      if (bb < best_bad) { best_bad = bb; best_cols = got; }
    }
    gN = 12;
    Check ck = check_cols(best_cols, true);
    std::printf("HUNT s=%d best_bad=%ld rank=%d wmin=%d wmax=%d\n",
                s, best_bad, ck.rank, ck.wmin, ck.wmax);
    dump_cols_jsonish(best_cols);
    if (best_bad == 0 && ck.rank == 12) {
      std::printf("FOUND s=%d\n", s);
      if (s < best_found_s) { best_found_s = s; best_found = best_cols; }
    }
    // Exhaustive 1-column repair when close.
    if (best_bad > 0 && best_bad <= 8 && ck.rank == 12) {
      auto trial = best_cols;
      long repaired = best_bad;
      std::vector<uint32_t> repaired_cols = best_cols;
      for (int j = 0; j < s && repaired > 0; j++) {
        uint32_t old = trial[j];
        for (uint32_t neu = 1; neu < (1u << 12); neu++) {
          if (neu == old) continue;
          trial[j] = neu;
          if (rank_cols(trial) < 12) continue;
          long bb = bad_only(trial);
          if (bb < repaired) {
            repaired = bb;
            repaired_cols = trial;
            if (repaired == 0) break;
          }
        }
        trial[j] = old;
        if (repaired == 0) break;
      }
      std::printf("REPAIR1 s=%d bad=%ld\n", s, repaired);
      dump_cols_jsonish(repaired_cols);
      if (repaired == 0) {
        std::printf("FOUND s=%d\n", s);
        if (s < best_found_s) { best_found_s = s; best_found = repaired_cols; }
      } else if (repaired < best_bad) {
        best_cols = repaired_cols;
        best_bad = repaired;
      }
    }
  }
  std::printf("HUNT12_BEST s=%ld\n", best_found_s);
  dump_cols_jsonish(best_found);
}

static std::vector<uint32_t> n13_macdonald() {
  int N;
  auto c = macdonald(5, 2);
  return direct_sum({{3, identity(3)}, {5, c}, {5, c}}, &N);
}

static void staircase() {
  // N=12 baseline
  {
    auto cols = baseline_34();
    print_check("N12_I7_punctS5", 12, cols);
  }
  // N=13 known
  {
    auto cols = n13_macdonald();
    print_check("N13_I3_MacD52x2", 13, cols);
  }
  // Try I_a + punctured S_k families for N=13..16
  for (int N = 13; N <= 16; N++) {
    long best_s = 1e9;
    std::vector<uint32_t> best;
    std::string best_name = "none";
    // identity ⊕ punctured simplex: N = a+k, s = a + (2^k-1-|P|)
    for (int k = 3; k <= 8; k++) {
      int a = N - k;
      if (a < 0) continue;
      // try dropping each prefix of a 3-dependent set and extra columns
      std::vector<std::vector<int>> drops = {
        {},
        {1},
        {1, 2},
        {1, 2, 3},
        {1, 2, 3, 4},
        {1, 2, 3, 8},
        {1, 2, 3, 4, 8},
      };
      if (k >= 6) {
        drops.push_back({1, 2, 3, 4, 5, 8, 16});
        drops.push_back({1, 2, 3, 4, 5, 6, 8, 16, 32});
      }
      for (auto &dr : drops) {
        bool okdrop = true;
        for (int d : dr) if (d <= 0 || d >= (1 << k)) okdrop = false;
        if (!okdrop) continue;
        int Ntmp;
        auto cols = direct_sum({{a, identity(a)}, {k, simplex(k, dr)}}, &Ntmp);
        if (Ntmp != N) continue;
        gN = N;
        Check ck = check_cols(cols, false);
        if (ck.rank == N && ck.bad == 0 && (long)cols.size() < best_s) {
          best_s = cols.size();
          best = cols;
          best_name = "I" + std::to_string(a) + "+punctS" + std::to_string(k);
        }
      }
      // MacDonald
      for (int u = 1; u < k; u++) {
        int Ntmp;
        auto cols = direct_sum({{a, identity(a)}, {k, macdonald(k, u)}}, &Ntmp);
        gN = N;
        Check ck = check_cols(cols, false);
        if (ck.rank == N && ck.bad == 0 && (long)cols.size() < best_s) {
          best_s = cols.size();
          best = cols;
          best_name = "I" + std::to_string(a) + "+MacD" + std::to_string(k) + "_" + std::to_string(u);
        }
      }
    }
    // two simplex / MacDonald blocks + identity
    for (int k1 = 3; k1 <= 6; k1++) {
      for (int k2 = k1; k2 <= 6; k2++) {
        int a = N - k1 - k2;
        if (a < 0) continue;
        for (int u1 = 0; u1 < k1; u1++) {
          for (int u2 = 0; u2 < k2; u2++) {
            auto b1 = (u1 == 0) ? simplex(k1, {}) : macdonald(k1, u1);
            auto b2 = (u2 == 0) ? simplex(k2, {}) : macdonald(k2, u2);
            int Ntmp;
            auto cols = direct_sum({{a, identity(a)}, {k1, b1}, {k2, b2}}, &Ntmp);
            gN = N;
            Check ck = check_cols(cols, false);
            if (ck.rank == N && ck.bad == 0 && (long)cols.size() < best_s) {
              best_s = cols.size();
              best = cols;
              best_name = "I" + std::to_string(a) + "+B" + std::to_string(k1) + "+" + std::to_string(k2);
            }
          }
        }
      }
    }
    // S_k punctured heavily: all nonzero weights of S_k are 2^{k-1}; puncturing
    // reduces some weights. Direct sum of two punctured simplexes.
    if (!best.empty()) {
      print_check(("STRUCT_N" + std::to_string(N) + "_" + best_name).c_str(), N, best);
      dump_cols_jsonish(best);
    } else {
      std::printf("STRUCT_N%d none\n", N);
    }

    // Local search to beat the structured length, trying s = best_s-1 down a bit,
    // and also moderate lengths.
    int start_s = best.empty() ? (N + 20) : (int)best.size();
    std::vector<int> try_s;
    for (int s = start_s - 1; s >= std::max(N + 4, start_s - 12); s--) try_s.push_back(s);
    // also try linear-ish lengths
    for (int s : {2 * N, 2 * N + 4, 3 * N, 3 * N + 2, 4 * N}) {
      if (s < start_s && s >= N) try_s.push_back(s);
    }
    std::sort(try_s.begin(), try_s.end());
    try_s.erase(std::unique(try_s.begin(), try_s.end()), try_s.end());
    std::mt19937_64 rng(9000 + N);
    for (int s : try_s) {
      long best_bad = 1e18;
      std::vector<uint32_t> best_cols;
      if (!best.empty()) {
        auto seed = best;
        if ((int)seed.size() > s) seed.resize(s);
        long bb = 0;
        auto got = anneal(N, s, seed, 12000, 50 + N * 100 + s, &bb);
        if (bb < best_bad) { best_bad = bb; best_cols = got; }
      }
      for (int t = 0; t < 3; t++) {
        auto seed = random_systematic(N, s, rng);
        long bb = 0;
        auto got = anneal(N, s, seed, 10000, 80 + t + 10 * s, &bb);
        if (bb < best_bad) { best_bad = bb; best_cols = got; }
      }
      gN = N;
      Check ck = check_cols(best_cols, false);
      std::printf("STAIR N=%d s=%d best_bad=%ld rank=%d\n", N, s, best_bad, ck.rank);
      if (best_bad == 0 && ck.rank == N && s < start_s) {
        print_check(("LS_N" + std::to_string(N)).c_str(), N, best_cols);
        dump_cols_jsonish(best_cols);
        best = best_cols;
        start_s = s;
      }
    }
    std::printf("STAIR_BEST N=%d s=%d\n", N, start_s);
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    std::fprintf(stderr, "usage: wave13b_search verify|anneal|hunt12|staircase ...\n");
    return 1;
  }
  std::string mode = argv[1];
  if (mode == "verify") {
    int N = std::atoi(argv[2]);
    return mode_verify(N);
  }
  if (mode == "anneal") {
    int N = std::atoi(argv[2]);
    int s = std::atoi(argv[3]);
    long iters = std::atol(argv[4]);
    uint64_t seed = std::strtoull(argv[5], nullptr, 10);
    gN = N;
    std::mt19937_64 rng(seed);
    auto cols = random_systematic(N, s, rng);
    long bb = 0;
    auto got = anneal(N, s, cols, iters, seed, &bb);
    print_check("anneal", N, got);
    dump_cols_jsonish(got);
    return bb == 0 ? 0 : 2;
  }
  if (mode == "hunt12") {
    hunt12();
    return 0;
  }
  if (mode == "staircase") {
    staircase();
    return 0;
  }
  if (mode == "baseline") {
    auto cols = baseline_34();
    print_check("baseline34", 12, cols);
    dump_cols_jsonish(cols);
    auto c13 = n13_macdonald();
    print_check("n13", 13, c13);
    dump_cols_jsonish(c13);
    return 0;
  }
  return 1;
}
