// Wave 33D: conversion-degree search, non-symmetric / norm-trace gadgets,
// Z/6 non-Boolean substitution, super-quadratic N vs d scans.
#include "engine.hpp"

#include <chrono>
#include <cstdio>
#include <random>
#include <set>
#include <string>
#include <unordered_set>

static int g_ok = 0, g_fail = 0;
static void check(bool c, const char* m) {
  if (c) {
    std::printf("OK  %s\n", m);
    ++g_ok;
  } else {
    std::printf("FAIL %s\n", m);
    ++g_fail;
  }
}

static double now_sec(std::chrono::steady_clock::time_point t0) {
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}

struct DegInfo {
  int dq2, dF3, dF2_F2, dq_F3, dflag2, dflag3, dconv;
};

static DegInfo degrees_of(const PairTables& t) {
  DegInfo d{};
  d.dq2 = degree_of(t.q, t.N, 2);
  d.dF3 = degree_of(t.F, t.N, 3);
  auto F2s = square_F(t.F);
  d.dF2_F2 = degree_of(F2s, t.N, 2);
  d.dq_F3 = degree_of(t.q, t.N, 3);
  std::vector<int> z(1u << t.N);
  for (uint32_t x = 0; x < (1u << t.N); ++x)
    z[x] = ((t.q[x] % 2) || (t.F[x] % 3)) ? 1 : 0;
  d.dflag2 = degree_of(z, t.N, 2);
  d.dflag3 = degree_of(z, t.N, 3);
  // Domain-preserving conversion degree: represent the Boolean flag in BOTH fields,
  // or represent F^2 over F2 and q over F3 so both outer halves can read a joint bit.
  d.dconv = std::max({d.dF2_F2, d.dq_F3, d.dflag2, d.dflag3});
  return d;
}

static PairTables bbr_ab(int N, int A, int B) {
  PairTables t;
  t.N = N;
  t.q.assign(1u << N, 0);
  t.F.assign(1u << N, 0);
  for (uint32_t x = 0; x < (1u << N); ++x) {
    int w = popcnt(x);
    t.q[x] = (w % A == 0) ? 0 : 1;
    t.F[x] = (w % B == 0) ? 0 : 1;
  }
  return t;
}

static void scan_bbr_conversion() {
  std::printf("== BBR conversion degrees ==\n");
  int best_ratio_num = 0, best_ratio_den = 1;
  for (int a = 1; a <= 3; ++a) {
    for (int b = 1; b <= 2; ++b) {
      int A = 1 << a, B = 1;
      for (int i = 0; i < b; ++i) B *= 3;
      int N = A * B - 1;
      if (N > 16) continue;
      auto t = bbr_ab(N, A, B);
      if (!weak_or(t)) {
        std::printf("  BBR N=%d A=%d B=%d NOT weak-OR\n", N, A, B);
        continue;
      }
      auto d = degrees_of(t);
      int deg = std::max(d.dq2, d.dF3);
      std::printf("  BBR N=%d A=%d B=%d deg=(%d,%d) conv F2(F^2)=%d F3(q)=%d flag=(%d,%d) "
                  "Dconv=%d N>D^2=%s N>deg^2=%s\n",
                  N, A, B, d.dq2, d.dF3, d.dF2_F2, d.dq_F3, d.dflag2, d.dflag3, d.dconv,
                  N > d.dconv * d.dconv ? "YES" : "no", N > deg * deg ? "YES" : "no");
      if (d.dconv > 0 && N * best_ratio_den > best_ratio_num * d.dconv * d.dconv) {
        best_ratio_num = N;
        best_ratio_den = d.dconv * d.dconv;
      }
    }
  }
  check(best_ratio_den > 0, "BBR conversion scan ran");
}

// Circulant / quadratic graph gadgets and random low-degree pairs, N<=12.
static int random_weak_or_conversion(int N, int trials, uint32_t seed) {
  std::mt19937 rng(seed);
  int best_N_over = 0;  // count of gadgets with N > dconv^2
  int found = 0;
  int best_dconv = N + 1;
  int best_deg = N + 1;
  std::uniform_int_distribution<int> bit(0, 1), trit(0, 2);
  const uint32_t nmask = 1u << N;
  for (int trial = 0; trial < trials; ++trial) {
    // Random degree-2 q and degree-2 F via random ANF, plus occasional cubics.
    int degcap = (trial % 5 == 0) ? 3 : 2;
    std::vector<int> qc(nmask, 0), Fc(nmask, 0);
    for (uint32_t m = 1; m < nmask; ++m) {
      int w = popcnt(m);
      if (w <= degcap) {
        qc[m] = bit(rng);
        Fc[m] = trit(rng);
      }
    }
    PairTables t;
    t.N = N;
    t.q.assign(nmask, 0);
    t.F.assign(nmask, 0);
    for (uint32_t x = 0; x < nmask; ++x) {
      t.q[x] = eval_anf(qc, x, 2);
      t.F[x] = eval_anf(Fc, x, 3);
    }
    if (!weak_or(t)) continue;
    ++found;
    auto d = degrees_of(t);
    int deg = std::max(d.dq2, d.dF3);
    if (d.dconv < best_dconv) best_dconv = d.dconv;
    if (deg < best_deg) best_deg = deg;
    if (N > d.dconv * d.dconv) {
      ++best_N_over;
      std::printf("  HIT conversion-superquadratic N=%d deg=%d Dconv=%d trial=%d\n", N, deg,
                  d.dconv, trial);
    }
  }
  std::printf("  random N=%d trials=%d weakOR=%d best_deg=%d best_Dconv=%d super_conv=%d\n", N,
              trials, found, best_deg, best_dconv, best_N_over);
  return best_N_over;
}

// Graph quadratic q = sum_{edges} x_i x_j + sum lin, F from weight / cuts.
static void graph_and_cut_scan() {
  std::printf("== graph / cut / two-block scan N<=12 ==\n");
  int hits = 0, super = 0;
  for (int N = 5; N <= 12; ++N) {
    // Cycle, complete, matching, star.
    std::vector<std::pair<int, int>> edges;
    auto try_qF = [&](const std::vector<int>& qv, const std::vector<int>& Fv, const char* tag) {
      PairTables t;
      t.N = N;
      t.q = qv;
      t.F = Fv;
      if (!weak_or(t)) return;
      ++hits;
      auto d = degrees_of(t);
      int deg = std::max(d.dq2, d.dF3);
      bool s = N > d.dconv * d.dconv;
      if (s) ++super;
      if (N >= 10 || s) {
        std::printf("  %s N=%d deg=%d Dconv=%d N/d^2=%.2f superconv=%s\n", tag, N, deg, d.dconv,
                    deg ? (double)N / (deg * deg) : 0.0, s ? "YES" : "no");
      }
    };
    // matching
    {
      std::vector<int> q(1u << N), F(1u << N);
      for (uint32_t x = 0; x < (1u << N); ++x) {
        int pr = 0, wt = popcnt(x);
        for (int i = 0; i + 1 < N; i += 2) pr += ((x >> i) & 1) & ((x >> (i + 1)) & 1);
        q[x] = modp(wt + pr, 2);
        F[x] = modp(wt + 2 * pr, 3);
      }
      try_qF(q, F, "matching-like");
    }
    // cycle quadratic + e1 over F3
    {
      std::vector<int> q(1u << N), F(1u << N);
      for (uint32_t x = 0; x < (1u << N); ++x) {
        int cyc = 0;
        for (int i = 0; i < N; ++i) cyc += ((x >> i) & 1) & ((x >> ((i + 1) % N)) & 1);
        q[x] = modp(cyc, 2);
        F[x] = modp(popcnt(x), 3);
      }
      try_qF(q, F, "cycle-q e1-F");
    }
    // two-block: split N = a+b, q = e1_A + e2_B, F = e1_B + 2 e2_A
    for (int a = 1; a < N; ++a) {
      int b = N - a;
      std::vector<int> q(1u << N), F(1u << N);
      for (uint32_t x = 0; x < (1u << N); ++x) {
        int wa = popcnt(x & ((1u << a) - 1u));
        int wb = popcnt(x >> a);
        q[x] = modp(elem_sym(wa, 1, 2) + elem_sym(wb, 2, 2), 2);
        F[x] = modp(elem_sym(wb, 1, 3) + 2 * elem_sym(wa, 2, 3), 3);
      }
      char tag[64];
      std::snprintf(tag, sizeof(tag), "twoblock-%d-%d", a, b);
      try_qF(q, F, tag);
    }
  }
  std::printf("  structured weak-OR hits=%d conversion-super=%d\n", hits, super);
  check(super == 0, "no structured conversion-superquadratic gadget in this scan");
}

// Finite-field norm/trace twists on N = m*k bits.
static int gf2_mul(int a, int b, int m, int poly) {
  int r = 0;
  while (b) {
    if (b & 1) r ^= a;
    b >>= 1;
    a <<= 1;
    if (a & (1 << m)) a ^= poly;
  }
  return r & ((1 << m) - 1);
}

static void norm_trace_scan() {
  std::printf("== norm-trace / field twists ==\n");
  int hits = 0, super = 0, bestN = 0, bestD = 1;
  // F_8 with poly x^3+x+1 = 0b1011, m=3. Pack t copies.
  struct Field {
    int m, poly;
  } fields[] = {{3, 0b1011}, {4, 0b10011}, {2, 0b111}};
  for (auto f : fields) {
    for (int copies = 1; copies <= 4; ++copies) {
      int N = f.m * copies;
      if (N > 16) continue;
      // Interpret each block as a field element.
      auto block = [&](uint32_t x, int c) { return (int)((x >> (c * f.m)) & ((1u << f.m) - 1u)); };
      // Trace F_{2^m} -> F2: Tr(a) = a + a^2 + ... + a^{2^{m-1}}
      auto trace = [&](int a) {
        int t = 0, p = a;
        for (int i = 0; i < f.m; ++i) {
          t ^= p;
          p = gf2_mul(p, p, f.m, f.poly);
        }
        return t & 1;
      };
      auto norm_like = [&](int a) {
        // a^{(2^m-1)/ (2-1)} wait field multiplicative order 2^m-1; norm to F2 is a^{(2^m-1)/1}?
        // Absolute norm F_{2^m}/F_2 is a^{(2^m-1)/(2-1)} = a^{2^m-1} = 1 for a!=0.
        if (a == 0) return 0;
        return 1;
      };
      (void)norm_like;
      // Several (q,F) ansätze.
      for (int ansatz = 0; ansatz < 6; ++ansatz) {
        PairTables t;
        t.N = N;
        t.q.assign(1u << N, 0);
        t.F.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) {
          int q = 0, F = 0;
          int prod = 1, sumtr = 0, sumel = 0;
          for (int c = 0; c < copies; ++c) {
            int a = block(x, c);
            sumtr ^= trace(a);
            sumel ^= a;
            prod = gf2_mul(prod, a ? a : 1, f.m, f.poly);
            int bits = popcnt((uint32_t)a);
            if (ansatz == 0) {
              q ^= trace(a);
              F = modp(F + bits, 3);
            } else if (ansatz == 1) {
              q ^= trace(gf2_mul(a, a, f.m, f.poly));  // Tr(a^2)=Tr(a)
              F = modp(F + bits * bits, 3);
            } else if (ansatz == 2) {
              q ^= (a & 1);
              F = modp(F + (a % 3), 3);
            } else if (ansatz == 3) {
              // quadratic: Tr(a * a_rot)
              int b = block(x, (c + 1) % copies);
              q ^= trace(gf2_mul(a, b, f.m, f.poly));
              F = modp(F + bits * popcnt((uint32_t)b), 3);
            } else if (ansatz == 4) {
              q ^= trace(a) ^ (popcnt((uint32_t)a) >= 2);
              F = modp(F + (a == 0 ? 0 : 1), 3);
            } else {
              q ^= popcnt((uint32_t)a) & 1;
              F = modp(F + trace(a) + bits, 3);
            }
          }
          if (ansatz == 4) {
            // already filled incrementally; mix a global term
            q ^= (sumel == 0 ? 0 : 0);
          }
          t.q[x] = q & 1;
          t.F[x] = modp(F, 3);
        }
        // force zero constant: subtract value at 0
        int q0 = t.q[0], F0 = t.F[0];
        for (uint32_t x = 0; x < (1u << N); ++x) {
          t.q[x] = modp(t.q[x] - q0, 2);
          t.F[x] = modp(t.F[x] - F0, 3);
        }
        if (!weak_or(t)) continue;
        ++hits;
        auto d = degrees_of(t);
        int deg = std::max(d.dq2, d.dF3);
        if (deg > 0 && N * bestD * bestD > bestN * deg * deg) {
          bestN = N;
          bestD = deg;
        }
        bool sconv = N > d.dconv * d.dconv;
        if (sconv) ++super;
        std::printf("  field m=%d copies=%d ansatz=%d N=%d deg=%d Dconv=%d N>d^2=%s superconv=%s\n",
                    f.m, copies, ansatz, N, deg, d.dconv, N > deg * deg ? "YES" : "no",
                    sconv ? "YES" : "no");
      }
    }
  }
  std::printf("  norm-trace hits=%d superconv=%d best N/d^2 ~ %d/%d\n", hits, super, bestN,
              bestD * bestD);
  check(super == 0, "no norm-trace conversion-superquadratic gadget");
}

// Reed-Muller / projective incidence: points of PG(k,2), q = parity of lines through? 
static void rm_projective_scan() {
  std::printf("== projective / RM incidence ==\n");
  int super = 0, hits = 0;
  for (int m = 3; m <= 4; ++m) {
    int N = (1 << m) - 1;  // nonzero vectors as points
    // Identify coordinates 1..N with nonzero vectors of F2^m.
    auto vec = [&](int i) { return i + 1; };
    PairTables t;
    t.N = N;
    t.q.assign(1u << N, 0);
    t.F.assign(1u << N, 0);
    for (uint32_t x = 0; x < (1u << N); ++x) {
      // q = sum of products over triples that are F2-lines? Simpler: q = sum_{i} x_i * (wt)
      int wt = popcnt(x);
      int q = 0;
      // incidence: for each pair of distinct points, the third line point
      for (int i = 0; i < N; ++i) {
        if (((x >> i) & 1) == 0) continue;
        for (int j = i + 1; j < N; ++j) {
          if (((x >> j) & 1) == 0) continue;
          int kvec = vec(i) ^ vec(j);
          if (kvec == 0) continue;
          int k = kvec - 1;
          if (k > j && ((x >> k) & 1)) q ^= 1;  // triangle / line indicator, counted once if k>j
        }
      }
      t.q[x] = q;
      t.F[x] = modp(wt, 3);
    }
    int q0 = t.q[0], F0 = t.F[0];
    for (uint32_t i = 0; i < (1u << N); ++i) {
      t.q[i] = modp(t.q[i] - q0, 2);
      t.F[i] = modp(t.F[i] - F0, 3);
    }
    bool w = weak_or(t);
    std::printf("  PG(%d,2) line-triple q + e1 F: N=%d weakOR=%s\n", m, N, w ? "yes" : "no");
    if (w) {
      ++hits;
      auto d = degrees_of(t);
      int deg = std::max(d.dq2, d.dF3);
      std::printf("    deg=%d Dconv=%d\n", deg, d.dconv);
      if (N > d.dconv * d.dconv) ++super;
    }
    // Also q = RM(2,m) evaluation-style: quadratic form of the m bits of a single vector? N bits.
    PairTables t2;
    t2.N = N;
    t2.q.assign(1u << N, 0);
    t2.F.assign(1u << N, 0);
    for (uint32_t x = 0; x < (1u << N); ++x) {
      int syn = 0;
      for (int i = 0; i < N; ++i)
        if ((x >> i) & 1) syn ^= vec(i);
      t2.q[x] = syn ? 1 : 0;  // nonzero syndrome; degree 1 actually (linear)
      // F: product of (1 - chi) style: use wt mod 3 and syn popcount
      t2.F[x] = modp(popcnt(x) + popcnt((uint32_t)syn), 3);
    }
    int a0 = t2.q[0], b0 = t2.F[0];
    for (uint32_t i = 0; i < (1u << N); ++i) {
      t2.q[i] = modp(t2.q[i] - a0, 2);
      t2.F[i] = modp(t2.F[i] - b0, 3);
    }
    bool w2 = weak_or(t2);
    std::printf("  Hamming syndrome N=%d weakOR=%s\n", N, w2 ? "yes" : "no");
    if (w2) {
      ++hits;
      auto d = degrees_of(t2);
      std::printf("    deg=(%d,%d) Dconv=%d\n", d.dq2, d.dF3, d.dconv);
      if (N > d.dconv * d.dconv) ++super;
    }
  }
  std::printf("  projective hits=%d superconv=%d\n", hits, super);
}

// Z/6 substitution without Boolean conversion: P = 3q+2F, compose P_outer(P_inner).
static int z6_of(int q, int F) {
  // CRT: unique r mod 6 with r≡q (mod 2), r≡F (mod 3).
  q = modp(q, 2);
  F = modp(F, 3);
  for (int r = 0; r < 6; ++r)
    if (r % 2 == q && r % 3 == F) return r;
  return 0;
}

static void z6_nonboolean_substitution() {
  std::printf("== Z/6 non-Boolean substitution ==\n");
  // Inner BBR5, outer BBR2: 10 bits. P_outer evaluated on residues via multilinear
  // expansion over Z/6? Weak-OR polynomials over Z/6 are not multilinear in the same
  // way if we leave {0,1}. Use the pair form: outer expects bits. Instead evaluate
  // outer q on q-bits of (P_inner mod 2) which is CRT-coupled again.
  // Direct: treat outer BBR polynomials as functions of weights of residue vector —
  // ill-defined. Use multilinear Z/6 ANF of P on Boolean inputs, then plug residues.
  PairTables inner = bbr_symmetric(5, 1, 1);
  PairTables outer = bbr_symmetric(2, 1, 1);
  const int Ni = 5, No = 2, N = 10;
  // Build P tables
  std::vector<int> Pin(1u << Ni), Pout(1u << No);
  for (uint32_t x = 0; x < (1u << Ni); ++x) Pin[x] = z6_of(inner.q[x], inner.F[x]);
  for (uint32_t x = 0; x < (1u << No); ++x) Pout[x] = z6_of(outer.q[x], outer.F[x]);
  std::vector<int> coeff = Pout;
  // Möbius over Z/6
  for (int i = 0; i < No; ++i) {
    uint32_t bit = 1u << i;
    for (uint32_t m = 0; m < (1u << No); ++m) {
      if (m & bit) coeff[m] = modp(coeff[m] - coeff[m ^ bit], 6);
    }
  }
  auto evalP = [&](const std::vector<int>& y) {
    int s = 0;
    for (uint32_t m = 0; m < (1u << No); ++m) {
      if (!coeff[m]) continue;
      int prod = coeff[m];
      for (int i = 0; i < No; ++i)
        if (m & (1u << i)) prod = modp(prod * y[i], 6);
      s += prod;
    }
    return modp(s, 6);
  };
  uint32_t common = 0, example = 0, checked = 0;
  for (uint32_t x = 1; x < (1u << N); ++x) {
    std::vector<int> y(No);
    for (int b = 0; b < No; ++b) {
      uint32_t blk = 0;
      for (int i = 0; i < Ni; ++i)
        if ((x >> (b * Ni + i)) & 1) blk |= 1u << i;
      y[b] = Pin[blk];
    }
    int Pn = evalP(y);
    ++checked;
    if (Pn == 0) {
      ++common;
      if (!example) example = x;
    }
  }
  std::printf("  Z/6 compose BBR5 into BBR2: checked=%u zeros=%u example=%u\n", checked, common,
              example);
  check(common > 0, "Z/6 non-Boolean substitution is not weak-OR");
}

// Super-quadratic growth of constructions: N(kd) vs k^2 N(d) for BBR and two-block records.
static void growth_scan() {
  std::printf("== N(d) growth vs quadratic ==\n");
  // Symmetric BBR envelope: max N with deg <= d
  auto bbr_N = [](int d) {
    int best = 0;
    for (int a = 0; a <= 8; ++a)
      for (int b = 0; b <= 6; ++b) {
        if (a == 0 && b == 0) continue;
        int d2 = a ? ((1 << a) - 1) : 0;
        int B = 1;
        for (int i = 0; i < b; ++i) B *= 3;
        int d3 = b ? (B - 1) : 0;
        if (std::max(d2, d3) <= d) {
          int N = (1 << a) * B - 1;
          if (a == 0) N = B - 1;
          if (b == 0) N = (1 << a) - 1;
          best = std::max(best, N);
        }
      }
    return best;
  };
  bool super = false;
  for (int d = 2; d <= 12; ++d) {
    int Nd = bbr_N(d);
    int N2 = bbr_N(2 * d);
    std::printf("  BBR d=%d N=%d  d=%d N=%d  N(2d)/(4 N(d))=%.3f\n", d, Nd, 2 * d, N2,
                Nd ? (double)N2 / (4.0 * Nd) : 0.0);
    if (Nd && N2 > 4 * Nd) super = true;
  }
  // Known finite records from the repo scoreboard / Lean
  int recN[] = {0, 0, 10, 27, 36, 53, 66, 77, 84};
  for (int d = 2; d <= 4; ++d) {
    int Nd = recN[d], N2 = recN[2 * d];
    std::printf("  records d=%d N=%d  2d N=%d  N(2d) ? 4N(d): %d vs %d\n", d, Nd, 2 * d, N2,
                4 * Nd);
    if (N2 > 4 * Nd) super = true;
  }
  check(!super, "neither BBR nor listed records satisfy N(2d) > 4 N(d)");
}

// Search: among N<=8, is there ANY weak-OR pair with conversion degree D and N>D^2?
static void exhaustive_small_conversion() {
  std::printf("== exhaustive-ish conversion search N<=7 degree<=2 ==\n");
  int super = 0, found = 0;
  for (int N = 3; N <= 6; ++N) {
    // Enumerate quadratic ANF for q (including linear): 2^{N + C(N,2)}
    int nmon = 0;
    std::vector<uint32_t> mons;
    for (uint32_t m = 1; m < (1u << N); ++m)
      if (popcnt(m) <= 2) mons.push_back(m);
    nmon = (int)mons.size();
    if (nmon > 16) {
      std::printf("  N=%d monomials=%d skip exhaustive\n", N, nmon);
      continue;
    }
    const uint32_t qlim = 1u << nmon;
    std::mt19937 rng(123 + N);
    // For F, sample many degree-2 ANFs rather than 3^{nmon}.
    int Fsamples = (N <= 5) ? 400 : 250;
    int local_found = 0, local_super = 0, bestD = 99;
    for (uint32_t qm = 1; qm < qlim; ++qm) {
      std::vector<int> qc(1u << N, 0);
      for (int i = 0; i < nmon; ++i)
        if (qm & (1u << i)) qc[mons[i]] = 1;
      std::vector<int> qv(1u << N);
      for (uint32_t x = 0; x < (1u << N); ++x) qv[x] = eval_anf(qc, x, 2);
      for (int s = 0; s < Fsamples; ++s) {
        std::vector<int> Fc(1u << N, 0);
        bool any = false;
        for (int i = 0; i < nmon; ++i) {
          int c = (int)(rng() % 3);
          Fc[mons[i]] = c;
          if (c) any = true;
        }
        if (!any) continue;
        PairTables t;
        t.N = N;
        t.q = qv;
        t.F.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) t.F[x] = eval_anf(Fc, x, 3);
        if (!weak_or(t)) continue;
        ++local_found;
        ++found;
        auto d = degrees_of(t);
        if (d.dconv < bestD) bestD = d.dconv;
        if (N > d.dconv * d.dconv) {
          ++local_super;
          ++super;
          std::printf("  SUPER N=%d Dconv=%d deg=(%d,%d)\n", N, d.dconv, d.dq2, d.dF3);
        }
      }
    }
    std::printf("  N=%d found=%d best_Dconv=%d super=%d\n", N, local_found, bestD, local_super);
  }
  std::printf("  total found=%d super=%d\n", found, super);
}

int main() {
  auto t0 = std::chrono::steady_clock::now();
  std::printf("Wave 33D search\n");
  scan_bbr_conversion();
  graph_and_cut_scan();
  norm_trace_scan();
  rm_projective_scan();
  z6_nonboolean_substitution();
  growth_scan();
  exhaustive_small_conversion();
  for (int N = 8; N <= 12; ++N) {
    if (now_sec(t0) > 150) break;
    random_weak_or_conversion(N, N <= 10 ? 4000 : 1500, 1000 + N);
  }
  std::printf("SUMMARY OK %d FAIL %d TIME %.3fs\n", g_ok, g_fail, now_sec(t0));
  return g_fail ? 1 : 0;
}
