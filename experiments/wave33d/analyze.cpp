// Wave 33D: composition obstruction, conversion degrees, signed/CRT schemes.
#include "engine.hpp"

#include <chrono>
#include <cstdio>
#include <map>
#include <set>
#include <string>

static int g_fail = 0;
static int g_ok = 0;

static void check(bool cond, const char* msg) {
  if (cond) {
    std::printf("OK  %s\n", msg);
    ++g_ok;
  } else {
    std::printf("FAIL %s\n", msg);
    ++g_fail;
  }
}

static std::set<int> value_set(const std::vector<int>& v, int p) {
  std::set<int> s;
  for (int x : v) s.insert(modp(x, p));
  return s;
}

static void print_set(const char* name, const std::set<int>& s) {
  std::printf("  %s = {", name);
  bool first = true;
  for (int x : s) {
    if (!first) std::printf(",");
    std::printf("%d", x);
    first = false;
  }
  std::printf("}\n");
}

// Find nonzero x with F(x)=0 (hence q(x)=1 on a weak-OR pair).
static bool find_F_zero(const PairTables& t, uint32_t* out) {
  for (uint32_t x = 1; x < (1u << t.N); ++x) {
    if (t.F[x] % 3 == 0) {
      *out = x;
      return true;
    }
  }
  return false;
}

static bool find_q_zero(const PairTables& t, uint32_t* out) {
  for (uint32_t x = 1; x < (1u << t.N); ++x) {
    if (t.q[x] % 2 == 0) {
      *out = x;
      return true;
    }
  }
  return false;
}

// CRT-coupled composition of an inner pair with itself:
// N1 = N2 = N, outer = inner.
// Global bits: N blocks of N bits. Too big for N=27 (729 bits).
// Use a SMALL outer: we only need outer N_out such that we can realise a
// q-zero pattern. For the obstruction it is enough to compose inner N=5 BBR
// with outer N=5 BBR: 25 bits.
static void crt_coupled_counterexample(const PairTables& inner, const PairTables& outer,
                                      const char* tag) {
  uint32_t xstar = 0, u = 0;
  bool hasF0 = find_F_zero(inner, &xstar);
  bool hasQ0 = find_q_zero(outer, &u);
  std::printf("CRT-coupled %s: inner F-zero witness=%u q=%d F=%d; outer q-zero witness=%u q=%d F=%d\n",
              tag, xstar, hasF0 ? inner.q[xstar] : -1, hasF0 ? inner.F[xstar] : -1, u,
              hasQ0 ? outer.q[u] : -1, hasQ0 ? outer.F[u] : -1);
  check(hasF0, "inner gadget attains (q,F)=(1,0) off origin");
  check(hasQ0, "outer q vanishes on a nonzero Boolean vector");
  if (!hasF0 || !hasQ0) return;
  check(inner.q[xstar] % 2 == 1, "inner F-zero forces q=1");

  const int Ni = inner.N, No = outer.N;
  // Build global input with No blocks of Ni bits.
  // Block i gets xstar if bit i of u is 1, else 0.
  // Evaluate composed q = outer.q( q_inner(block_i) ), F = outer.F( F_inner(block_i) ).
  std::vector<int> qbits(No, 0), Fbits(No, 0);
  uint32_t qmask = 0, Fmask_as_trits_nonzero = 0;
  int F_eval_direct = 0;  // we'll evaluate outer F from the F-value vector via ANF
  (void)F_eval_direct;
  for (int i = 0; i < No; ++i) {
    if ((u >> i) & 1) {
      qbits[i] = inner.q[xstar] % 2;
      Fbits[i] = inner.F[xstar] % 3;
    }
  }
  for (int i = 0; i < No; ++i) {
    if (qbits[i]) qmask |= 1u << i;
    if (Fbits[i]) Fmask_as_trits_nonzero |= 1u << i;
  }
  int q_new = outer.q[qmask];
  // F bits are all 0 in this construction, so F-vector is the zero mask if F in {0,1}.
  // In general Fbits may be 2; build evaluation by treating Boolean only if all in {0,1}.
  bool F_boolean = true;
  uint32_t Fmask = 0;
  for (int i = 0; i < No; ++i) {
    if (Fbits[i] == 2) F_boolean = false;
    if (Fbits[i] == 1) Fmask |= 1u << i;
  }
  int F_new = 0;
  if (F_boolean) {
    F_new = outer.F[Fmask];
  } else {
    std::printf("  (inner F took value 2; Boolean outer table does not apply)\n");
  }
  std::printf("  composed qmask=%u Fmask=%u q_new=%d F_new=%d booleanF=%d\n", qmask, Fmask,
              q_new, F_new, (int)F_boolean);
  bool common = (q_new % 2 == 0) && F_boolean && (F_new % 3 == 0) && (qmask != 0 || Fmask != 0);
  // global input nonzero because u nonzero and xstar nonzero
  check(common, "CRT-coupled composition has a nonempty common zero");
}

static int conversion_degree_flag(const PairTables& t) {
  // Boolean flag z = 1 iff (q,F) != (0,0). z(0)=0, z=1 elsewhere on a weak-OR pair
  // that is actually a strong detector of nonzero — on a weak-OR pair z is exactly OR.
  std::vector<int> z(1u << t.N);
  for (uint32_t x = 0; x < (1u << t.N); ++x) {
    z[x] = ((t.q[x] % 2) || (t.F[x] % 3)) ? 1 : 0;
  }
  int d2 = degree_of(z, t.N, 2);
  int d3 = degree_of(z, t.N, 3);
  std::printf("  flag OR-degree: F2=%d F3=%d (N=%d)\n", d2, d3, t.N);
  return std::max(d2, d3);
}

static void analyze_pair(const char* name, const PairTables& t, bool full_degree) {
  std::printf("== %s N=%d ==\n", name, t.N);
  uint32_t wit = 0;
  bool wor = weak_or(t, &wit);
  check(wor, name);
  if (!wor) std::printf("  common zero witness %u q=%d F=%d\n", wit, t.q[wit], t.F[wit]);
  print_set("F values", value_set(t.F, 3));
  print_set("q values", value_set(t.q, 2));
  auto F2s = square_F(t.F);
  print_set("F^2 values", value_set(F2s, 3));

  bool F_boolean = true, F_signed01 = true;
  for (int v : t.F) {
    int a = modp(v, 3);
    if (a == 2) F_boolean = false;
    if (!(a == 0 || a == 1 || a == 2)) F_signed01 = false;
  }
  std::printf("  F {0,1}-valued: %s; F {0,1,-1}-valued: %s\n", F_boolean ? "yes" : "no",
              F_signed01 ? "yes" : "no");

  if (full_degree && t.N <= 16) {
    int dq = degree_of(t.q, t.N, 2);
    int dF = degree_of(t.F, t.N, 3);
    int dF2_F3 = degree_of(F2s, t.N, 3);
    // F^2 as F2-function (values already 0/1)
    int dF2_F2 = degree_of(F2s, t.N, 2);
    int dq_F3 = degree_of(t.q, t.N, 3);
    std::printf("  deg_F2(q)=%d deg_F3(F)=%d deg_F3(F^2)=%d deg_F2(F^2)=%d deg_F3(q)=%d\n", dq,
                dF, dF2_F3, dF2_F2, dq_F3);
    conversion_degree_flag(t);
    int D_conv = std::max({dq, dF2_F2, dF2_F3, dq_F3});
    std::printf("  conversion budget max=%d  N ? D^2: N=%d D^2=%d super=%s\n", D_conv, t.N,
                D_conv * D_conv, t.N > D_conv * D_conv ? "YES" : "no");
    std::printf("  unsquared N ? d^2: d=%d d^2=%d  N>d^2 %s\n", std::max(dq, dF),
                std::max(dq, dF) * std::max(dq, dF),
                t.N > std::max(dq, dF) * std::max(dq, dF) ? "YES" : "no");
  } else if (t.N == 27) {
    // Symmetric: degree from weight profile, cheaper.
    std::vector<int> qw(28), Fw(28), F2w(28), zw(28), qF3(28);
    for (int w = 0; w <= 27; ++w) {
      // pick mask with weight w
      uint32_t x = (w == 0) ? 0 : ((1u << w) - 1u);
      qw[w] = t.q[x];
      Fw[w] = t.F[x];
      F2w[w] = modp(t.F[x] * t.F[x], 3);
      zw[w] = ((t.q[x] % 2) || (t.F[x] % 3)) ? 1 : 0;
      qF3[w] = t.q[x];
    }
    auto prof_deg = [](std::vector<int> vals, int p) {
      int d = 0;
      int n = (int)vals.size() - 1;
      // finite differences / binomial basis
      for (int k = 0; k <= n; ++k) {
        if (vals[0] % p) d = k;
        for (int i = 0; i < n - k; ++i) vals[i] = modp(vals[i + 1] - vals[i], p);
      }
      return d;
    };
    int dq = prof_deg(qw, 2);
    int dF = prof_deg(Fw, 3);
    int dF2_F3 = prof_deg(F2w, 3);
    int dF2_F2 = prof_deg(F2w, 2);
    int dq_F3 = prof_deg(qF3, 3);
    int z2 = prof_deg(zw, 2);
    int z3 = prof_deg(zw, 3);
    std::printf("  symmetric degrees: deg_F2(q)=%d deg_F3(F)=%d deg_F3(F^2)=%d deg_F2(F^2)=%d "
                "deg_F3(q)=%d flag F2=%d F3=%d\n",
                dq, dF, dF2_F3, dF2_F2, dq_F3, z2, z3);
    int D_conv = std::max({dq, dF2_F2, dF2_F3, dq_F3, z2, z3});
    std::printf("  conversion budget max=%d  N=%d D^2=%d super=%s\n", D_conv, t.N, D_conv * D_conv,
                t.N > D_conv * D_conv ? "YES" : "no");
  }
}

// Evaluate outer F on a non-Boolean F3 vector by expanding the multilinear ANF.
static int eval_F_on_trits(const std::vector<int>& Fvals, int N, const std::vector<int>& y) {
  std::vector<int> coeff = Fvals;
  mobius(coeff, N, 3);
  int s = 0;
  const uint32_t n = 1u << N;
  for (uint32_t m = 0; m < n; ++m) {
    if (!coeff[m]) continue;
    int prod = coeff[m];
    for (int i = 0; i < N; ++i)
      if (m & (1u << i)) prod = modp(prod * y[i], 3);
    s += prod;
  }
  return modp(s, 3);
}

static void signed_substitution_probe(const PairTables& inner, const PairTables& outer,
                                     const char* tag) {
  // For every outer assignment of INNER blocks that is small enough:
  // Use N_outer * N_inner bits. Limit to 5 x 5 = 25.
  const int Ni = inner.N, No = outer.N;
  if (Ni * No > 20) {
    std::printf("signed probe %s skipped (N=%d)\n", tag, Ni * No);
    return;
  }
  const int N = Ni * No;
  uint32_t common = 0;
  uint32_t checked = 0;
  uint32_t example = 0;
  for (uint32_t x = 1; x < (1u << N); ++x) {
    std::vector<int> qv(No), Fv(No);
    for (int b = 0; b < No; ++b) {
      uint32_t blk = 0;
      for (int i = 0; i < Ni; ++i) {
        int bit = (x >> (b * Ni + i)) & 1;
        if (bit) blk |= 1u << i;
      }
      qv[b] = inner.q[blk] % 2;
      Fv[b] = inner.F[blk] % 3;
    }
    uint32_t qmask = 0;
    for (int b = 0; b < No; ++b)
      if (qv[b]) qmask |= 1u << b;
    int qn = outer.q[qmask];
    int Fn = eval_F_on_trits(outer.F, No, Fv);
    ++checked;
    if (qn % 2 == 0 && Fn % 3 == 0) {
      ++common;
      if (!example) example = x;
    }
  }
  std::printf("signed/CRT substitution %s: checked=%u common_zeros=%u example=%u\n", tag, checked,
              common, example);
  check(common > 0, "signed/CRT substitution fails to be weak-OR");
}

// Squared-flag composition: z_i = 1 - (1-q_i)(1-F_i^2) over integers 0/1,
// then outer pair on z. Degree multiplies by conversion degree.
static void squared_flag_composition(const PairTables& inner, const PairTables& outer,
                                    const char* tag) {
  const int Ni = inner.N, No = outer.N;
  if (Ni * No > 20) {
    std::printf("flag composition %s skipped\n", tag);
    return;
  }
  const int N = Ni * No;
  uint32_t common = 0, example = 0;
  for (uint32_t x = 1; x < (1u << N); ++x) {
    uint32_t zmask = 0;
    for (int b = 0; b < No; ++b) {
      uint32_t blk = 0;
      for (int i = 0; i < Ni; ++i)
        if ((x >> (b * Ni + i)) & 1) blk |= 1u << i;
      int q = inner.q[blk] % 2;
      int F2 = modp(inner.F[blk] * inner.F[blk], 3);
      int z = (q || F2) ? 1 : 0;
      if (z) zmask |= 1u << b;
    }
    int qn = outer.q[zmask];
    int Fn = outer.F[zmask];
    if (qn % 2 == 0 && Fn % 3 == 0) {
      ++common;
      if (!example) example = x;
    }
  }
  std::printf("squared-flag composition %s: common_zeros=%u example=%u (should be 0 if flags work)\n",
              tag, common, example);
  check(common == 0, "squared-flag composition IS weak-OR (degree blowup remains)");
}

// Z/6 conversion: is there a univariate polynomial mapping 0->0 and 1..5 -> 1?
static void z6_conversion() {
  // Polynomial functions Z/6 -> Z/6: evaluate all coefficient tuples of degree < 6,
  // reduced by the identities of functions on Z/6. Brute: all maps from evaluating
  // sum_{k=0}^{5} c_k x^k, c_k in 0..5. 6^6 = 46656.
  int hits_to_01 = 0;
  int hits_nonzero_detect = 0;
  for (int c0 = 0; c0 < 6; ++c0)
    for (int c1 = 0; c1 < 6; ++c1)
      for (int c2 = 0; c2 < 6; ++c2)
        for (int c3 = 0; c3 < 6; ++c3)
          for (int c4 = 0; c4 < 6; ++c4)
            for (int c5 = 0; c5 < 6; ++c5) {
              int img[6];
              for (int x = 0; x < 6; ++x) {
                int pwr = 1, s = 0;
                int cs[6] = {c0, c1, c2, c3, c4, c5};
                for (int k = 0; k < 6; ++k) {
                  s = modp(s + cs[k] * pwr, 6);
                  pwr = modp(pwr * x, 6);
                }
                img[x] = s;
              }
              if (img[0] != 0) continue;
              bool all01 = true, detect = true;
              for (int x = 1; x < 6; ++x) {
                if (img[x] != 0 && img[x] != 1) all01 = false;
                if (img[x] == 0) detect = false;
              }
              if (all01 && img[1] == 1 && img[2] == 1 && img[3] == 1 && img[4] == 1 && img[5] == 1)
                ++hits_to_01;
              if (detect) ++hits_nonzero_detect;
            }
  std::printf("Z/6 univariate: Boolean 0/1 conversion hits=%d; nonzero-detecting hits=%d\n",
              hits_to_01, hits_nonzero_detect);
  check(hits_to_01 == 0, "no univariate Z/6 polynomial converts nonzero residues to 1");
}

static void cross_robust_linear_scan() {
  // d=1, N<=6: q linear F2, F linear F3. Cross-robust on Boolean u and trit v.
  int found = 0;
  for (int N = 1; N <= 6; ++N) {
    int qlim = 1 << N;
    int Flim = 1;
    for (int i = 0; i < N; ++i) Flim *= 3;
    for (int qm = 1; qm < qlim; ++qm) {  // nonzero linear form
      for (int fm = 1; fm < Flim; ++fm) {
        int b[8];
        int tmp = fm;
        for (int i = 0; i < N; ++i) {
          b[i] = tmp % 3;
          tmp /= 3;
        }
        auto qeval = [&](uint32_t u) {
          int s = 0;
          for (int i = 0; i < N; ++i)
            if ((u >> i) & 1) s ^= (qm >> i) & 1;
          return s;
        };
        auto Feval_trits = [&](const std::vector<int>& v) {
          int s = 0;
          for (int i = 0; i < N; ++i) s += b[i] * v[i];
          return modp(s, 3);
        };
        // First, ordinary weak-OR on diagonal Boolean.
        PairTables t;
        t.N = N;
        t.q.assign(1u << N, 0);
        t.F.assign(1u << N, 0);
        for (uint32_t x = 0; x < (1u << N); ++x) {
          t.q[x] = qeval(x);
          std::vector<int> v(N);
          for (int i = 0; i < N; ++i) v[i] = (x >> i) & 1;
          t.F[x] = Feval_trits(v);
        }
        if (!weak_or(t)) continue;
        // Cross-robust: all u Boolean, v in {0,1,2}^N, active if some i has u_i=1 or v_i!=0
        bool ok = true;
        int vlim = 1;
        for (int i = 0; i < N; ++i) vlim *= 3;
        for (uint32_t u = 0; u < (1u << N) && ok; ++u) {
          for (int vm = 0; vm < vlim && ok; ++vm) {
            std::vector<int> v(N);
            int tmpv = vm;
            bool active = false;
            for (int i = 0; i < N; ++i) {
              v[i] = tmpv % 3;
              tmpv /= 3;
              if (((u >> i) & 1) || v[i]) active = true;
            }
            if (!active) continue;
            if (qeval(u) == 0 && Feval_trits(v) == 0) ok = false;
          }
        }
        if (ok) {
          ++found;
          std::printf("  cross-robust linear N=%d qmask=%d Fcode=%d\n", N, qm, fm);
        }
      }
    }
  }
  std::printf("cross-robust linear pairs found: %d\n", found);
  check(found == 1, "only N=1 linear pair is cross-robust (or count printed)");
}

int main() {
  auto t0 = std::chrono::steady_clock::now();
  std::printf("Wave 33D analysis\n");

  z6_conversion();

  PairTables bbr5 = bbr_symmetric(5, 1, 1);  // 2*3=6>5, q = wt mod 2, F = wt mod 3, degrees 1 and 2
  PairTables match10 = matching_d2(5);
  PairTables e14 = e1e4_n14();
  PairTables n27 = deg3_n27();

  analyze_pair("BBR5", bbr5, true);
  analyze_pair("TB-pairing-10", match10, true);
  analyze_pair("e1+e4 N=14 F=e1", e14, true);
  analyze_pair("deg3 N=27", n27, true);

  crt_coupled_counterexample(bbr5, bbr5, "BBR5 x BBR5");
  crt_coupled_counterexample(match10, bbr5, "match10 inner, BBR5 outer");
  crt_coupled_counterexample(e14, bbr5, "e14 inner, BBR5 outer");

  signed_substitution_probe(bbr5, bbr5, "BBR5");
  // 2-bit inner BBR N=5 would be 10 bits if outer N=2; use BBR N=2? 2*3>2, N=2, a=1,b=1 degrees.
  PairTables bbr2 = bbr_symmetric(2, 1, 1);
  analyze_pair("BBR2", bbr2, true);
  signed_substitution_probe(bbr2, bbr2, "BBR2");
  squared_flag_composition(bbr2, bbr2, "BBR2");
  squared_flag_composition(bbr5, bbr2, "BBR5 inner BBR2 outer");  // 10 bits

  cross_robust_linear_scan();

  auto t1 = std::chrono::steady_clock::now();
  double sec = std::chrono::duration<double>(t1 - t0).count();
  std::printf("SUMMARY OK %d FAIL %d TIME %.3fs\n", g_ok, g_fail, sec);
  return g_fail ? 1 : 0;
}
