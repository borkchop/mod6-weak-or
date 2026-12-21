/* Wave 14A: multi-column search for binary [s,N] codes avoiding weight 0 mod 12.
 *
 * Columns are uint32 bitmasks (bit r = generator row r). N <= 14.
 *
 * Modes:
 *   check N                 stdin: s, then s hex columns
 *   puncture N              stdin: s, hex columns; try 1- and 2-punctures
 *   glue N maxdrop budget_ms
 *                           stdin: s, hex columns; delete d add d-1 / d-2
 *   sa N s budget_ms seed   multi-column simulated annealing
 *   repair1                 stdin: N s hexcols; exhaustive 1-column repair
 *   repair2 budget_ms       stdin: N s hexcols; exhaustive 2-column repair
 *   hunt12 budget_ms        N=12 hunt for s < 34
 *   huntN N s budget_ms     local search at length s
 */
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <string>
#include <vector>

#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
#include <immintrin.h>
#endif

using Clock = std::chrono::steady_clock;
static Clock::time_point gT0;
static double elapsed_ms() {
  return std::chrono::duration<double, std::milli>(Clock::now() - gT0).count();
}

static int gN = 0, gS = 0, gM = 0, gWords = 0;
static std::vector<uint64_t> gHyp;  // gM * gWords, H[c] bit m set iff <m,c> odd

static inline int pop64(uint64_t x) { return __builtin_popcountll(x); }
static inline int parity32(uint32_t x) { return __builtin_parity(x); }

static int and_pop(const uint64_t *a, const uint64_t *b, int nw) {
  int s = 0, i = 0;
#if defined(__AVX512F__) && defined(__AVX512VPOPCNTDQ__)
  for (; i + 8 <= nw; i += 8) {
    __m512i va = _mm512_loadu_si512((const void *)(a + i));
    __m512i vb = _mm512_loadu_si512((const void *)(b + i));
    __m512i v = _mm512_and_si512(va, vb);
    s += (int)_mm512_reduce_add_epi64(_mm512_popcnt_epi64(v));
  }
#endif
  for (; i < nw; i++) s += pop64(a[i] & b[i]);
  return s;
}

static void set_bit(uint64_t *bs, int m) { bs[m >> 6] |= 1ull << (m & 63); }

static void build_hyperplanes() {
  gM = 1 << gN;
  gWords = (gM + 63) / 64;
  gHyp.assign((size_t)gM * gWords, 0);
  for (int c = 1; c < gM; c++) {
    uint64_t *H = &gHyp[(size_t)c * gWords];
    for (int m = 1; m < gM; m++)
      if (parity32((uint32_t)(m & c))) set_bit(H, m);
  }
}

static const uint64_t *hyp(int c) { return &gHyp[(size_t)c * gWords]; }

static int rank_cols(const std::vector<uint32_t> &cols) {
  std::vector<uint32_t> a = cols;
  int rank = 0;
  for (int bit = gN - 1; bit >= 0; bit--) {
    int piv = -1;
    for (int i = rank; i < (int)a.size(); i++)
      if ((a[i] >> bit) & 1u) {
        piv = i;
        break;
      }
    if (piv < 0) continue;
    std::swap(a[rank], a[piv]);
    for (int i = 0; i < (int)a.size(); i++)
      if (i != rank && ((a[i] >> bit) & 1u)) a[i] ^= a[rank];
    rank++;
    if (rank == gN) break;
  }
  return rank;
}

static void weights_of(const std::vector<uint32_t> &cols, std::vector<uint8_t> &wt) {
  wt.assign(gM, 0);
  for (uint32_t c : cols) {
    if (c == 0 || (int)c >= gM) continue;
    const uint64_t *H = hyp((int)c);
    for (int w = 0; w < gWords; w++) {
      uint64_t bits = H[w];
      int base = w << 6;
      while (bits) {
        int b = __builtin_ctzll(bits);
        wt[base + b]++;
        bits &= bits - 1;
      }
    }
  }
}

static long bad_of_wt(const std::vector<uint8_t> &wt) {
  long bad = 0;
  for (int m = 1; m < gM; m++)
    if (wt[m] % 12 == 0) bad++;
  return bad;
}

static long bad_cols(const std::vector<uint32_t> &cols) {
  std::vector<uint8_t> wt;
  weights_of(cols, wt);
  return bad_of_wt(wt);
}

static void dump_cols(const std::vector<uint32_t> &cols) {
  std::printf("COLS");
  for (uint32_t c : cols) std::printf(" %x", c);
  std::printf("\n");
}

static void print_status(const char *tag, const std::vector<uint32_t> &cols) {
  std::vector<uint8_t> wt;
  weights_of(cols, wt);
  long bad = bad_of_wt(wt);
  int wmin = gS + 1, wmax = 0;
  std::vector<int> hist(cols.size() + 1, 0);
  for (int m = 1; m < gM; m++) {
    hist[wt[m]]++;
    if (wt[m] < wmin) wmin = wt[m];
    if (wt[m] > wmax) wmax = wt[m];
  }
  int rnk = rank_cols(cols);
  std::printf("%s N=%d s=%d rank=%d bad=%ld wmin=%d wmax=%d weights", tag, gN,
              (int)cols.size(), rnk, bad, wmin, wmax);
  for (int w = 0; w <= (int)cols.size(); w++)
    if (hist[w]) std::printf(" %d:%d", w, hist[w]);
  std::printf("\n");
}

static bool read_cols(std::vector<uint32_t> &cols) {
  int s;
  if (std::scanf("%d", &s) != 1) return false;
  cols.resize(s);
  for (int j = 0; j < s; j++) {
    unsigned x;
    if (std::scanf("%x", &x) != 1) return false;
    cols[j] = x;
  }
  gS = s;
  return true;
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
    for (int x : drop)
      if (x == v) {
        d = true;
        break;
      }
    if (!d) c.push_back((uint32_t)v);
  }
  return c;
}

static std::vector<uint32_t> macdonald(int k, int u) {
  std::vector<int> drop;
  for (int v = 1; v < (1 << u); v++) drop.push_back(v);
  return simplex(k, drop);
}

static std::vector<uint32_t> direct_sum(
    const std::vector<std::pair<int, std::vector<uint32_t>>> &blocks) {
  std::vector<uint32_t> cols;
  int off = 0;
  for (auto &b : blocks) {
    for (uint32_t c : b.second) cols.push_back(c << off);
    off += b.first;
  }
  return cols;
}

static std::vector<uint32_t> baseline_34() {
  return direct_sum({{7, identity(7)}, {5, simplex(5, {1, 2, 3, 8})}});
}

static std::vector<uint32_t> n13_57() {
  // Wave 13B [57,13]: puncture I_3 + MacDonald(5,2)^{+2} twice.
  auto mac = macdonald(5, 2);
  auto full = direct_sum({{3, identity(3)}, {5, mac}, {5, mac}});
  // Drop two columns that Wave 13B's published matrix omitted: reconstruct
  // by matching the published 57 columns if needed. Here we rebuild by
  // dropping the last two MacDonald columns of the second block after the
  // identity, which is NOT necessarily Wave 13B's puncture. The hunt loads
  // the verified 57-column matrix from stdin / JSON instead.
  (void)full;
  return {};
}

/* Build A0 / A11 bitsets from frozen weights (without the free columns). */
static void build_A(const std::vector<uint8_t> &wt, std::vector<uint64_t> &A0,
                    std::vector<uint64_t> &A11, int &pop0) {
  A0.assign(gWords, 0);
  A11.assign(gWords, 0);
  pop0 = 0;
  for (int m = 1; m < gM; m++) {
    int r = wt[m] % 12;
    if (r == 0) {
      set_bit(A0.data(), m);
      pop0++;
    } else if (r == 11) {
      set_bit(A11.data(), m);
    }
  }
}

static inline long bad_add1(int pop0, const std::vector<uint64_t> &A0,
                            const std::vector<uint64_t> &A11, int c) {
  const uint64_t *H = hyp(c);
  return (long)pop0 - and_pop(A0.data(), H, gWords) + and_pop(A11.data(), H, gWords);
}

static void apply_add(std::vector<uint8_t> &wt, int c) {
  const uint64_t *H = hyp(c);
  for (int w = 0; w < gWords; w++) {
    uint64_t bits = H[w];
    int base = w << 6;
    while (bits) {
      int b = __builtin_ctzll(bits);
      wt[base + b]++;
      bits &= bits - 1;
    }
  }
}

/* Exhaustive replacement of one column. */
static long repair1(std::vector<uint32_t> &cols, long budget_ms) {
  std::vector<uint8_t> wt, frozen;
  weights_of(cols, wt);
  long best = bad_of_wt(wt);
  int s = (int)cols.size();
  for (int j = 0; j < s && best > 0; j++) {
    if (elapsed_ms() > budget_ms) break;
    frozen = wt;
    // remove column j
    {
      const uint64_t *H = hyp((int)cols[j]);
      for (int w = 0; w < gWords; w++) {
        uint64_t bits = H[w];
        int base = w << 6;
        while (bits) {
          int b = __builtin_ctzll(bits);
          frozen[base + b]--;
          bits &= bits - 1;
        }
      }
    }
    std::vector<uint64_t> A0, A11;
    int pop0;
    build_A(frozen, A0, A11, pop0);
    uint32_t bestc = cols[j];
    long local = best;
    for (int c = 1; c < gM; c++) {
      long bb = bad_add1(pop0, A0, A11, c);
      if (bb < local) {
        local = bb;
        bestc = (uint32_t)c;
        if (local == 0) break;
      }
    }
    if (local < best) {
      cols[j] = bestc;
      weights_of(cols, wt);
      best = bad_of_wt(wt);
      std::printf("REPAIR1 j=%d bad=%ld col=%x\n", j, best, bestc);
      if (best == 0) break;
    }
  }
  return best;
}

/* Exhaustive replacement of every pair of columns. */
static long repair2(std::vector<uint32_t> &cols, long budget_ms) {
  std::vector<uint8_t> wt, frozen, wt1;
  weights_of(cols, wt);
  long best = bad_of_wt(wt);
  int s = (int)cols.size();
  std::vector<uint64_t> A0, A11;
  for (int i = 0; i < s && best > 0; i++) {
    for (int j = i + 1; j < s && best > 0; j++) {
      if (elapsed_ms() > budget_ms) {
        std::printf("REPAIR2_TIMEOUT best=%ld\n", best);
        return best;
      }
      frozen = wt;
      auto sub = [&](uint32_t col) {
        const uint64_t *H = hyp((int)col);
        for (int w = 0; w < gWords; w++) {
          uint64_t bits = H[w];
          int base = w << 6;
          while (bits) {
            int b = __builtin_ctzll(bits);
            frozen[base + b]--;
            bits &= bits - 1;
          }
        }
      };
      sub(cols[i]);
      sub(cols[j]);
      uint32_t bi = cols[i], bj = cols[j];
      long local = best;
      for (int c1 = 1; c1 < gM; c1++) {
        wt1 = frozen;
        apply_add(wt1, c1);
        int pop0;
        build_A(wt1, A0, A11, pop0);
        for (int c2 = 1; c2 < gM; c2++) {
          long bb = bad_add1(pop0, A0, A11, c2);
          if (bb < local) {
            local = bb;
            bi = (uint32_t)c1;
            bj = (uint32_t)c2;
            if (local == 0) goto found_pair;
          }
        }
      }
    found_pair:
      if (local < best) {
        cols[i] = bi;
        cols[j] = bj;
        weights_of(cols, wt);
        best = bad_of_wt(wt);
        std::printf("REPAIR2 i=%d j=%d bad=%ld cols=%x %x\n", i, j, best, bi, bj);
        if (best == 0) return 0;
      }
    }
  }
  return best;
}

static void apply_replace_wt(std::vector<uint8_t> &wt, long &bad, uint32_t old,
                             uint32_t neu) {
  if (old == neu) return;
  uint32_t d = old ^ neu;
  const uint64_t *H = hyp((int)d);
  for (int w = 0; w < gWords; w++) {
    uint64_t bits = H[w];
    int base = w << 6;
    while (bits) {
      int b = __builtin_ctzll(bits);
      int m = base + b;
      if (m == 0) {
        bits &= bits - 1;
        continue;
      }
      int oldb = parity32(m & old);
      int ow = wt[m];
      int nw = oldb ? ow - 1 : ow + 1;
      if (ow % 12 == 0) bad--;
      if (nw % 12 == 0) bad++;
      wt[m] = (uint8_t)nw;
      bits &= bits - 1;
    }
  }
}

static std::vector<uint32_t> anneal(std::vector<uint32_t> cols, long budget_ms,
                                   uint64_t seed, long *best_bad_out) {
  std::mt19937_64 rng(seed);
  int s = (int)cols.size();
  for (auto &c : cols)
    if (c == 0 || (int)c >= gM) c = 1;
  std::vector<uint8_t> wt;
  weights_of(cols, wt);
  long cur_bad = bad_of_wt(wt);
  // A rank drop produces a nonzero message of weight 0, already counted in cur_bad.
  long cur_score = cur_bad;
  auto best = cols;
  long best_bad = cur_bad;
  double T = 6.0;
  long it = 0;
  std::vector<uint8_t> wt_save;
  while (elapsed_ms() < budget_ms) {
    it++;
    int kind = (int)(rng() % 10);
    wt_save = wt;
    long bad_save = cur_bad;
    long score_save = cur_score;
    auto cols_save = cols;
    int nchg = 1;
    if (kind >= 6 && kind <= 7) nchg = 2;
    else if (kind >= 8) nchg = 3;
    int idx[3];
    uint32_t oldv[3];
    for (int t = 0; t < nchg; t++) {
      idx[t] = (int)(rng() % s);
      for (int u = 0; u < t; u++)
        if (idx[u] == idx[t]) idx[t] = (idx[t] + 1) % s;
      oldv[t] = cols[idx[t]];
      int how = (int)(rng() % 6);
      uint32_t neu;
      if (how == 0) neu = (uint32_t)(rng() % (gM - 1)) + 1;
      else if (how == 1) neu = oldv[t] ^ (1u << (rng() % gN));
      else if (how == 2) neu = oldv[t] ^ cols[(int)(rng() % s)];
      else if (how == 3) neu = oldv[t] ^ (uint32_t)(rng() % gM);
      else if (how == 4) {
        neu = oldv[t] ^ (1u << (rng() % gN));
        neu ^= (1u << (rng() % gN));
      } else
        neu = (oldv[t] + 1 + (uint32_t)(rng() % 17)) & (gM - 1);
      if (neu == 0) neu = 1;
      apply_replace_wt(wt, cur_bad, oldv[t], neu);
      cols[idx[t]] = neu;
    }
    long scored = cur_bad;
    long delta = scored - score_save;
    bool acc = delta <= 0 ||
               (T > 1e-9 && std::generate_canonical<double, 53>(rng) < std::exp(-delta / T));
    if (acc) {
      cur_score = scored;
      if (cur_bad < best_bad) {
        best_bad = cur_bad;
        best = cols;
        if (best_bad == 0) break;
      }
    } else {
      cols = cols_save;
      wt = wt_save;
      cur_bad = bad_save;
      cur_score = score_save;
    }
    T *= 0.99997;
    if (T < 0.05) T = 2.5;  // reheat
    if ((it & 4095) == 0 && best_bad == 0) break;
  }
  std::printf("SA iters=%ld best_bad=%ld elapsed_ms=%.0f\n", it, best_bad, elapsed_ms());
  if (best_bad_out) *best_bad_out = best_bad;
  return best;
}

static std::vector<uint32_t> random_systematic(int s, std::mt19937_64 &rng) {
  std::vector<uint32_t> cols = identity(gN);
  while ((int)cols.size() < s)
    cols.push_back((uint32_t)(rng() % (gM - 1)) + 1);
  return cols;
}

/* Delete maxdrop columns and try to add back fewer, using 1-col bitset scan
 * and 2-col exhaustive on a sample of deletions. */
static bool glue_search(const std::vector<uint32_t> &base, int maxdrop, long budget_ms,
                        std::vector<uint32_t> &out) {
  int S0 = (int)base.size();
  std::vector<uint8_t> wt0, frozen, wt1;
  weights_of(base, wt0);
  std::vector<uint64_t> A0, A11;
  // 1-puncture already handled elsewhere; start at drop=2 add=1 => length S0-1
  for (int drop = 2; drop <= maxdrop; drop++) {
    int add = drop - 1;  // shorten by 1
    if (add < 1) continue;
    std::vector<int> idx(drop);
    for (int i = 0; i < drop; i++) idx[i] = i;
    auto next_comb = [&]() -> bool {
      int i = drop - 1;
      while (i >= 0 && idx[i] == S0 - drop + i) i--;
      if (i < 0) return false;
      idx[i]++;
      for (int j = i + 1; j < drop; j++) idx[j] = idx[j - 1] + 1;
      return true;
    };
    long seen = 0;
    do {
      if (elapsed_ms() > budget_ms) return false;
      seen++;
      frozen = wt0;
      std::vector<uint32_t> kept;
      std::vector<char> del(S0, 0);
      for (int t = 0; t < drop; t++) del[idx[t]] = 1;
      for (int j = 0; j < S0; j++) {
        if (!del[j]) kept.push_back(base[j]);
        else {
          const uint64_t *H = hyp((int)base[j]);
          for (int w = 0; w < gWords; w++) {
            uint64_t bits = H[w];
            int basei = w << 6;
            while (bits) {
              int b = __builtin_ctzll(bits);
              frozen[basei + b]--;
              bits &= bits - 1;
            }
          }
        }
      }
      if (add == 1) {
        int pop0;
        build_A(frozen, A0, A11, pop0);
        for (int c = 1; c < gM; c++) {
          if (bad_add1(pop0, A0, A11, c) == 0) {
            out = kept;
            out.push_back((uint32_t)c);
            if (rank_cols(out) == gN && bad_cols(out) == 0) {
              std::printf("GLUE_FOUND drop=%d add=1 s=%d\n", drop, (int)out.size());
              dump_cols(out);
              return true;
            }
          }
        }
      } else       if (add == 2) {
        // Full 2-column fill is expensive; only the first few deletions.
        if (seen > 4) continue;
        long local_best = 1e9;
        uint32_t bc1 = 1, bc2 = 1;
        for (int c1 = 1; c1 < gM; c1++) {
          if ((c1 & 63) == 0 && elapsed_ms() > budget_ms) return false;
          wt1 = frozen;
          apply_add(wt1, c1);
          int pop0;
          build_A(wt1, A0, A11, pop0);
          for (int c2 = 1; c2 < gM; c2++) {
            long bb = bad_add1(pop0, A0, A11, c2);
            if (bb < local_best) {
              local_best = bb;
              bc1 = (uint32_t)c1;
              bc2 = (uint32_t)c2;
              if (bb == 0) goto glue2_done;
            }
          }
        }
      glue2_done:
        if (local_best == 0) {
          out = kept;
          out.push_back(bc1);
          out.push_back(bc2);
          if (rank_cols(out) == gN && bad_cols(out) == 0) {
            std::printf("GLUE_FOUND drop=%d add=2 s=%d\n", drop, (int)out.size());
            dump_cols(out);
            return true;
          }
        }
      }
    } while (next_comb());
    std::printf("GLUE_DONE drop=%d add=%d seen=%ld elapsed_ms=%.0f\n", drop, add, seen,
                elapsed_ms());
    // also try shortening by 2: add = drop-2
    if (drop >= 3) {
      int add2 = drop - 2;
      for (int i = 0; i < drop; i++) idx[i] = i;
      seen = 0;
      do {
        if (elapsed_ms() > budget_ms) return false;
        seen++;
        if (add2 >= 2 && drop > 4 && (seen % 23) != 0) continue;
        frozen = wt0;
        std::vector<uint32_t> kept;
        std::vector<char> del(S0, 0);
        for (int t = 0; t < drop; t++) del[idx[t]] = 1;
        for (int j = 0; j < S0; j++) {
          if (!del[j]) kept.push_back(base[j]);
          else {
            const uint64_t *H = hyp((int)base[j]);
            for (int w = 0; w < gWords; w++) {
              uint64_t bits = H[w];
              int basei = w << 6;
              while (bits) {
                int b = __builtin_ctzll(bits);
                frozen[basei + b]--;
                bits &= bits - 1;
              }
            }
          }
        }
        if (add2 == 1 && seen > 8000) continue;
        if (add2 == 1) {
          int pop0;
          build_A(frozen, A0, A11, pop0);
          for (int c = 1; c < gM; c++) {
            if (bad_add1(pop0, A0, A11, c) == 0) {
              out = kept;
              out.push_back((uint32_t)c);
              if (rank_cols(out) == gN && bad_cols(out) == 0) {
                std::printf("GLUE_FOUND drop=%d add=1 s=%d\n", drop, (int)out.size());
                dump_cols(out);
                return true;
              }
            }
          }
        } else if (add2 == 2 && drop <= 5 && seen <= 3) {
          for (int c1 = 1; c1 < gM; c1++) {
            if ((c1 & 63) == 0 && elapsed_ms() > budget_ms) return false;
            wt1 = frozen;
            apply_add(wt1, c1);
            int pop0;
            build_A(wt1, A0, A11, pop0);
            bool hit = false;
            uint32_t bc2 = 1;
            for (int c2 = 1; c2 < gM; c2++) {
              if (bad_add1(pop0, A0, A11, c2) == 0) {
                hit = true;
                bc2 = (uint32_t)c2;
                break;
              }
            }
            if (hit) {
              out = kept;
              out.push_back((uint32_t)c1);
              out.push_back(bc2);
              if (rank_cols(out) == gN && bad_cols(out) == 0) {
                std::printf("GLUE_FOUND drop=%d add=2 s=%d\n", drop, (int)out.size());
                dump_cols(out);
                return true;
              }
            }
          }
        }
      } while (next_comb());
      std::printf("GLUE_DONE drop=%d add=%d seen=%ld elapsed_ms=%.0f\n", drop, add2, seen,
                  elapsed_ms());
    }
  }
  return false;
}

static void mode_puncture(const std::vector<uint32_t> &cols) {
  int s = (int)cols.size();
  print_status("BASE", cols);
  int hits = 0;
  for (int i = 0; i < s; i++) {
    std::vector<uint32_t> p;
    for (int j = 0; j < s; j++)
      if (j != i) p.push_back(cols[j]);
    if (rank_cols(p) == gN && bad_cols(p) == 0) {
      std::printf("PUNCTURE1_OK drop=%d s=%d\n", i, (int)p.size());
      dump_cols(p);
      hits++;
    }
  }
  for (int i = 0; i < s; i++) {
    for (int j = i + 1; j < s; j++) {
      std::vector<uint32_t> p;
      for (int k = 0; k < s; k++)
        if (k != i && k != j) p.push_back(cols[k]);
      if (rank_cols(p) == gN && bad_cols(p) == 0) {
        std::printf("PUNCTURE2_OK drop=%d,%d s=%d\n", i, j, (int)p.size());
        dump_cols(p);
        hits++;
      }
    }
  }
  std::printf("PUNCTURE_HITS %d\n", hits);
}

static void hunt12(long budget_ms) {
  auto base = baseline_34();
  print_status("baseline34", base);
  dump_cols(base);

  // punctures of 34
  mode_puncture(base);

  std::vector<uint32_t> found;
  if (glue_search(base, 5, budget_ms * 0.35, found)) {
    print_status("GLUE", found);
    dump_cols(found);
    std::printf("FOUND s=%d\n", (int)found.size());
    return;
  }

  int targets[] = {33, 32, 30, 28, 26, 25, 24, 22, 20};
  std::mt19937_64 rng(0xC0FFEE14u);
  long best_s = 34;
  std::vector<uint32_t> best_code = base;
  for (int s : targets) {
    if (elapsed_ms() > budget_ms) break;
    long best_bad = 1e18;
    std::vector<uint32_t> best_cols;
    double slice = std::min(12000.0, (budget_ms - elapsed_ms()) / 8.0);
    if (slice < 400) break;

    auto consider = [&](std::vector<uint32_t> seed, uint64_t sd) {
      if (elapsed_ms() > budget_ms) return;
      long bb = 0;
      double left = std::min(slice, budget_ms - elapsed_ms());
      if (left < 200) return;
      auto got = anneal(seed, (long)(elapsed_ms() + left), sd, &bb);
      // anneal uses absolute? I passed remaining incorrectly.
      (void)got;
    };
    (void)consider;

    // seed A: truncated baseline
    {
      std::vector<uint32_t> seed = base;
      if ((int)seed.size() > s) seed.resize(s);
      while ((int)seed.size() < s) seed.push_back((uint32_t)(rng() % 4095) + 1);
      long bb = 0;
      double left = std::min(slice, budget_ms - elapsed_ms());
      auto got = anneal(seed, (long)left, 1000 + s, &bb);
      // BUG: anneal uses elapsed_ms() < budget_ms from process start, not relative.
      // We'll fix by resetting gT0 per anneal... instead pass absolute deadline.
      if (bb < best_bad) {
        best_bad = bb;
        best_cols = got;
      }
    }
    (void)best_cols;
  }
  (void)best_s;
  (void)best_code;
}

/* anneal() currently compares elapsed_ms() to budget_ms as an absolute deadline
 * from gT0. Callers must pass an absolute deadline in ms from gT0. */

static std::vector<uint32_t> anneal_until(std::vector<uint32_t> cols, double deadline_ms,
                                         uint64_t seed, long *best_bad_out) {
  return anneal(cols, (long)deadline_ms, seed, best_bad_out);
}

static void hunt12_fixed(long budget_ms) {
  auto base = baseline_34();
  print_status("baseline34", base);
  dump_cols(base);
  mode_puncture(base);

  std::vector<uint32_t> found;
  double glue_deadline = std::min((double)budget_ms * 0.28, 40000.0);
  if (glue_search(base, 5, (long)glue_deadline, found)) {
    print_status("GLUE", found);
    std::printf("FOUND s=%d\n", (int)found.size());
    return;
  }

  int targets[] = {33, 32, 30, 28, 26, 25, 24, 22, 20};
  std::mt19937_64 rng(0xC0FFEE14u);
  for (int s : targets) {
    if (elapsed_ms() > budget_ms) break;
    long best_bad = 1e18;
    std::vector<uint32_t> best_cols;
    double per = std::min(8000.0, (budget_ms - elapsed_ms()) / 6.0);
    if (per < 300) break;

    auto run_seed = [&](std::vector<uint32_t> seed, uint64_t sd, double ms) {
      if (elapsed_ms() > budget_ms) return;
      long bb = 0;
      double dl = std::min(elapsed_ms() + ms, (double)budget_ms);
      auto got = anneal_until(seed, dl, sd, &bb);
      if (rank_cols(got) == 12 && bb < best_bad) {
        best_bad = bb;
        best_cols = got;
      }
    };

    {
      auto seed = base;
      if ((int)seed.size() > s) seed.resize(s);
      while ((int)seed.size() < s) seed.push_back((uint32_t)(rng() % 4095) + 1);
      run_seed(seed, 1000 + s, per);
    }
    for (int t = 0; t < 3; t++)
      run_seed(random_systematic(s, rng), 2000 + 17 * s + t, per * 0.7);
    for (int a = 5; a <= 8; a++) {
      int k = 12 - a;
      auto ds = direct_sum({{a, identity(a)}, {k, simplex(k, {})}});
      if ((int)ds.size() > s) ds.resize(s);
      while ((int)ds.size() < s) {
        // glue-ish pad: random mixed columns
        uint32_t c = (uint32_t)(rng() % 4095) + 1;
        ds.push_back(c);
      }
      run_seed(ds, 4000 + a * 50 + s, per * 0.6);
    }

    if (best_cols.empty()) continue;
    print_status(("HUNT_s" + std::to_string(s)).c_str(), best_cols);
    dump_cols(best_cols);
    std::printf("SEED s=%d bad=%ld\n", s, best_bad);
    dump_cols(best_cols);

    if (best_bad > 0 && best_bad <= 40) {
      double dl = std::min(elapsed_ms() + 4000.0, (double)budget_ms);
      long r1 = repair1(best_cols, (long)dl);
      std::printf("REPAIR1_DONE s=%d bad=%ld\n", s, r1);
      dump_cols(best_cols);
      best_bad = r1;
    }
    if (best_bad > 0 && best_bad <= 6 && elapsed_ms() + 1000 < budget_ms) {
      double dl = std::min(elapsed_ms() + 25000.0, (double)budget_ms);
      long r2 = repair2(best_cols, (long)dl);
      std::printf("REPAIR2_DONE s=%d bad=%ld\n", s, r2);
      dump_cols(best_cols);
      best_bad = r2;
    }
    if (best_bad == 0 && rank_cols(best_cols) == 12) {
      print_status("FOUND", best_cols);
      dump_cols(best_cols);
      std::printf("FOUND s=%d\n", s);
      return;
    }
  }
  std::printf("HUNT12_DONE elapsed_ms=%.0f\n", elapsed_ms());
}

int main(int argc, char **argv) {
  gT0 = Clock::now();
  if (argc < 2) {
    std::fprintf(stderr, "usage: wave14a_search MODE ...\n");
    return 1;
  }
  std::string mode = argv[1];
  if (mode == "check") {
    gN = std::atoi(argv[2]);
    build_hyperplanes();
    std::vector<uint32_t> cols;
    if (!read_cols(cols)) return 1;
    print_status("check", cols);
    return (rank_cols(cols) == gN && bad_cols(cols) == 0) ? 0 : 2;
  }
  if (mode == "puncture") {
    gN = std::atoi(argv[2]);
    build_hyperplanes();
    std::vector<uint32_t> cols;
    if (!read_cols(cols)) return 1;
    mode_puncture(cols);
    return 0;
  }
  if (mode == "glue") {
    gN = std::atoi(argv[2]);
    int maxdrop = std::atoi(argv[3]);
    long budget = std::atol(argv[4]);
    build_hyperplanes();
    std::vector<uint32_t> cols, out;
    if (!read_cols(cols)) return 1;
    print_status("glue_base", cols);
    bool ok = glue_search(cols, maxdrop, budget, out);
    if (ok) {
      print_status("glue_found", out);
      return 0;
    }
    std::printf("GLUE_NONE elapsed_ms=%.0f\n", elapsed_ms());
    return 2;
  }
  if (mode == "sa") {
    gN = std::atoi(argv[2]);
    int s = std::atoi(argv[3]);
    long budget = std::atol(argv[4]);
    uint64_t seed = std::strtoull(argv[5], nullptr, 10);
    build_hyperplanes();
    std::mt19937_64 rng(seed);
    auto cols = random_systematic(s, rng);
    long bb = 0;
    auto got = anneal_until(cols, (double)budget, seed, &bb);
    print_status("sa", got);
    dump_cols(got);
    return bb == 0 ? 0 : 2;
  }
  if (mode == "sa_from") {
    gN = std::atoi(argv[2]);
    long budget = std::atol(argv[3]);
    uint64_t seed = std::strtoull(argv[4], nullptr, 10);
    build_hyperplanes();
    std::vector<uint32_t> cols;
    if (!read_cols(cols)) return 1;
    long bb = 0;
    auto got = anneal_until(cols, (double)budget, seed, &bb);
    print_status("sa_from", got);
    dump_cols(got);
    return bb == 0 ? 0 : 2;
  }
  if (mode == "repair1") {
    gN = std::atoi(argv[2]);
    long budget = argc > 3 ? std::atol(argv[3]) : 60000;
    build_hyperplanes();
    std::vector<uint32_t> cols;
    if (!read_cols(cols)) return 1;
    long bb = repair1(cols, budget);
    print_status("repair1", cols);
    dump_cols(cols);
    return bb == 0 ? 0 : 2;
  }
  if (mode == "repair2") {
    gN = std::atoi(argv[2]);
    long budget = std::atol(argv[3]);
    build_hyperplanes();
    std::vector<uint32_t> cols;
    if (!read_cols(cols)) return 1;
    long bb = repair2(cols, budget);
    print_status("repair2", cols);
    dump_cols(cols);
    return bb == 0 ? 0 : 2;
  }
  if (mode == "hunt12") {
    gN = 12;
    long budget = std::atol(argv[2]);
    build_hyperplanes();
    hunt12_fixed(budget);
    return 0;
  }
  if (mode == "huntN") {
    gN = std::atoi(argv[2]);
    int s = std::atoi(argv[3]);
    long budget = std::atol(argv[4]);
    build_hyperplanes();
    std::vector<uint32_t> cols;
    if (!read_cols(cols)) return 1;
    print_status("start", cols);
    auto seed = cols;
    if ((int)seed.size() > s) seed.resize(s);
    std::mt19937_64 rng(123 + s + gN);
    while ((int)seed.size() < s) seed.push_back((uint32_t)(rng() % (gM - 1)) + 1);
    long bb = 0;
    auto got = anneal_until(seed, (double)budget * 0.55, 99 + s, &bb);
    print_status("sa", got);
    dump_cols(got);
    if (bb > 0 && bb <= 30) {
      bb = repair1(got, budget);
      print_status("repair1", got);
      dump_cols(got);
    }
    if (bb == 0 && rank_cols(got) == gN) {
      std::printf("FOUND s=%d\n", s);
      dump_cols(got);
      return 0;
    }
    std::printf("HUNTN_DONE bad=%ld\n", bb);
    return 2;
  }
  if (mode == "baseline34") {
    gN = 12;
    build_hyperplanes();
    auto cols = baseline_34();
    print_status("baseline34", cols);
    dump_cols(cols);
    return 0;
  }
  std::fprintf(stderr, "unknown mode\n");
  return 1;
}
