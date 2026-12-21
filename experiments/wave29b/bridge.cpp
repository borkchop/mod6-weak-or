// Wave 29B: MV / S-decoding / CRT maps into mod-6 weak-OR pairs.
// Self-limits to 170 seconds. Exact two-block search where the F3
// coefficient space is enumerable; structured maps otherwise.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static const auto T0 = chrono::steady_clock::now();
static double elapsed() {
  return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}
static bool timeout(double cap = 170.0) { return elapsed() >= cap; }

static int C2[90][90];
static int C3[90][90];
static void init_binom() {
  for (int n = 0; n < 90; ++n) {
    C2[n][0] = 1;
    C3[n][0] = 1;
    for (int k = 1; k <= n; ++k) {
      int v2 = 0, v3 = 0;
      if (k < n) {
        v2 = C2[n - 1][k - 1] + C2[n - 1][k];
        v3 = C3[n - 1][k - 1] + C3[n - 1][k];
      } else {
        v2 = C2[n - 1][k - 1];
        v3 = C3[n - 1][k - 1];
      }
      C2[n][k] = v2 & 1;
      C3[n][k] = v3 % 3;
    }
  }
}

static int binom_mod(int n, int k, int p) {
  if (k < 0 || n < 0 || k > n) return 0;
  return p == 2 ? C2[n][k] : C3[n][k];
}

struct Term2 {
  int i, j, c; // two-block; for symmetric j unused
};
struct PairWitness {
  string name;
  string kind; // symmetric, twoblock
  int N = 0, d2 = 0, d3 = 0;
  int a = 0, b = 0;
  vector<int> c2, c3;
  vector<array<int, 3>> q_terms, f_terms;
};

static vector<PairWitness> g_cals;
static vector<PairWitness> g_caps;
static int g_maps_tried = 0;
static int g_maps_fail = 0;

static int eval_sym(const vector<int>& c, int w, int p) {
  int s = 0;
  for (int k = 1; k <= (int)c.size(); ++k) {
    if (k <= w) s += c[k - 1] * binom_mod(w, k, p);
  }
  return s % p;
}

static bool check_sym(const vector<int>& c2, const vector<int>& c3, int N, int& bad_w) {
  if (eval_sym(c2, 0, 2) != 0 || eval_sym(c3, 0, 3) != 0) {
    bad_w = 0;
    return false;
  }
  for (int w = 1; w <= N; ++w) {
    int q = eval_sym(c2, w, 2);
    int f = eval_sym(c3, w, 3);
    if (q == 0 && f == 0) {
      bad_w = w;
      return false;
    }
  }
  return true;
}

static int eval_two(const vector<array<int, 3>>& terms, int wa, int wb, int p) {
  int s = 0;
  for (auto t : terms) {
    int i = t[0], j = t[1], c = t[2];
    s += c * binom_mod(wa, i, p) * binom_mod(wb, j, p);
  }
  return s % p;
}

static bool check_two(const PairWitness& W, int& bad_a, int& bad_b) {
  if (eval_two(W.q_terms, 0, 0, 2) != 0 || eval_two(W.f_terms, 0, 0, 3) != 0) {
    bad_a = bad_b = 0;
    return false;
  }
  for (int wa = 0; wa <= W.a; ++wa) {
    for (int wb = 0; wb <= W.b; ++wb) {
      if (wa == 0 && wb == 0) continue;
      int q = eval_two(W.q_terms, wa, wb, 2);
      int f = eval_two(W.f_terms, wa, wb, 3);
      if (q == 0 && f == 0) {
        bad_a = wa;
        bad_b = wb;
        return false;
      }
    }
  }
  return true;
}

static int deg_sym(const vector<int>& c) {
  int d = 0;
  for (int i = 0; i < (int)c.size(); ++i)
    if (c[i] % 6) d = i + 1;
  return d;
}
static int deg_two(const vector<array<int, 3>>& terms) {
  int d = 0;
  for (auto t : terms)
    if (t[2] != 0) d = max(d, t[0] + t[1]);
  return d;
}

static void write_witness(const string& path, const PairWitness& W) {
  ofstream out(path);
  out << "{\n";
  out << "  \"name\": \"" << W.name << "\",\n";
  out << "  \"kind\": \"" << W.kind << "\",\n";
  out << "  \"N\": " << W.N << ",\n";
  out << "  \"d2\": " << W.d2 << ",\n";
  out << "  \"d3\": " << W.d3 << ",\n";
  if (W.kind == "symmetric") {
    out << "  \"c2\": [";
    for (int i = 0; i < (int)W.c2.size(); ++i) out << (i ? "," : "") << W.c2[i];
    out << "],\n  \"c3\": [";
    for (int i = 0; i < (int)W.c3.size(); ++i) out << (i ? "," : "") << W.c3[i];
    out << "]\n";
  } else {
    out << "  \"blocks\": [" << W.a << "," << W.b << "],\n";
    out << "  \"q_terms\": [";
    for (int i = 0; i < (int)W.q_terms.size(); ++i) {
      auto t = W.q_terms[i];
      out << (i ? "," : "") << "[" << t[0] << "," << t[1] << "," << t[2] << "]";
    }
    out << "],\n  \"f_terms\": [";
    for (int i = 0; i < (int)W.f_terms.size(); ++i) {
      auto t = W.f_terms[i];
      out << (i ? "," : "") << "[" << t[0] << "," << t[1] << "," << t[2] << "]";
    }
    out << "]\n";
  }
  out << "}\n";
}

// ---------- matching vectors ----------
struct MV {
  int m = 0, M = 0;
  vector<vector<int>> u, v;
};

static bool load_mv(const string& path, MV& mv) {
  ifstream in(path);
  if (!in) return false;
  in >> mv.m >> mv.M;
  mv.u.assign(mv.M, vector<int>(mv.m));
  mv.v.assign(mv.M, vector<int>(mv.m));
  for (int i = 0; i < mv.M; ++i)
    for (int k = 0; k < mv.m; ++k) in >> mv.u[i][k];
  for (int i = 0; i < mv.M; ++i)
    for (int k = 0; k < mv.m; ++k) in >> mv.v[i][k];
  return true;
}

static bool check_mv(const MV& mv) {
  for (int i = 0; i < mv.M; ++i) {
    int diag = 0;
    for (int k = 0; k < mv.m; ++k) diag += mv.u[i][k] * mv.v[i][k];
    if (diag % 6 != 0) return false;
    for (int j = 0; j < mv.M; ++j) {
      if (i == j) continue;
      int ip = 0;
      for (int k = 0; k < mv.m; ++k) ip += mv.u[i][k] * mv.v[j][k];
      if (ip % 6 == 0) return false;
    }
  }
  return true;
}

// Full-cube check of an ANF pair. qcoeff/fcoeff indexed by bit masks of size N.
static bool check_anf_cube(int N, const vector<int>& qcoeff, const vector<int>& fcoeff,
                           int d2, int d3, int& bad_mask) {
  int U = 1 << N;
  if ((int)qcoeff.size() != U || (int)fcoeff.size() != U) return false;
  if (qcoeff[0] != 0 || fcoeff[0] != 0) {
    bad_mask = 0;
    return false;
  }
  for (int m = 0; m < U; ++m) {
    int wt = __builtin_popcount((unsigned)m);
    if (wt > d2 && qcoeff[m] % 2) return false;
    if (wt > d3 && fcoeff[m] % 3) return false;
  }
  for (int x = 1; x < U; ++x) {
    int q = 0, f = 0;
    for (int s = x; s; s = (s - 1) & x) {
      q ^= qcoeff[s] & 1;
      f += fcoeff[s];
    }
    // also the empty submask is coeff 0
    f %= 3;
    if (f < 0) f += 3;
    if (q == 0 && f == 0) {
      bad_mask = x;
      return false;
    }
  }
  return true;
}

static vector<int> anf_from_eval_f2(int N, const vector<int>& ev) {
  int U = 1 << N;
  vector<int> a = ev;
  for (int i = 0; i < N; ++i)
    for (int m = 0; m < U; ++m)
      if (m & (1 << i)) a[m] ^= a[m ^ (1 << i)];
  for (int m = 0; m < U; ++m) a[m] &= 1;
  return a;
}
static vector<int> anf_from_eval_f3(int N, const vector<int>& ev) {
  int U = 1 << N;
  vector<int> a = ev;
  for (int i = 0; i < N; ++i) {
    for (int m = 0; m < U; ++m) {
      if (m & (1 << i)) {
        int v = a[m] - a[m ^ (1 << i)];
        v %= 3;
        if (v < 0) v += 3;
        a[m] = v;
      }
    }
  }
  return a;
}

static int anf_deg(const vector<int>& a, int p) {
  int d = 0;
  for (int m = 1; m < (int)a.size(); ++m)
    if (a[m] % p) d = max(d, __builtin_popcount((unsigned)m));
  return d;
}

// ---------- two-block exact / heuristic search ----------
struct Mono {
  int i, j;
};

static vector<Mono> monomials_two(int a, int b, int d) {
  vector<Mono> ms;
  for (int i = 0; i <= min(a, d); ++i)
    for (int j = 0; j <= min(b, d - i); ++j)
      if (i + j >= 1) ms.push_back({i, j});
  return ms;
}

static bool f2_span_all_ones(const vector<uint32_t>& rows, int M) {
  // Solve exists x in F2^M with parity(x & rows[r]) = 1 for every r.
  // Gaussian elimination on packed rows of length M+1 (aug bit at M).
  int R = (int)rows.size();
  if (R == 0) return true; // F never vanishes off origin: q can be 0, but then F
                           // would weakly represent OR over F3, impossible at these N.
  vector<uint32_t> A(R);
  for (int r = 0; r < R; ++r) A[r] = rows[r] | (1u << M);
  int rank = 0;
  vector<int> where(M, -1);
  for (int col = 0; col < M; ++col) {
    int sel = -1;
    for (int r = rank; r < R; ++r)
      if ((A[r] >> col) & 1u) {
        sel = r;
        break;
      }
    if (sel < 0) continue;
    swap(A[sel], A[rank]);
    where[col] = rank;
    for (int r = 0; r < R; ++r)
      if (r != rank && ((A[r] >> col) & 1u)) A[r] ^= A[rank];
    ++rank;
  }
  for (int r = 0; r < R; ++r) {
    uint32_t row = A[r];
    if ((row & ((1u << M) - 1u)) == 0 && ((row >> M) & 1u)) return false;
  }
  return true;
}

static bool exact_twoblock_d(int a, int b, int d, PairWitness& out, double cap) {
  auto mons = monomials_two(a, b, d);
  int M = (int)mons.size();
  if (M <= 0 || M > 14) return false;
  int P = (a + 1) * (b + 1);
  // Precompute F2 and F3 evaluations of each monomial on each count vector.
  vector<uint32_t> qmask(P, 0);
  vector<vector<int>> feval(P, vector<int>(M, 0));
  for (int wa = 0, idx = 0; wa <= a; ++wa) {
    for (int wb = 0; wb <= b; ++wb, ++idx) {
      for (int t = 0; t < M; ++t) {
        int v2 = binom_mod(wa, mons[t].i, 2) * binom_mod(wb, mons[t].j, 2);
        if (v2 & 1) qmask[idx] |= (1u << t);
        feval[idx][t] = (binom_mod(wa, mons[t].i, 3) * binom_mod(wb, mons[t].j, 3)) % 3;
      }
    }
  }
  // Enumerate F coefficients in base 3 with incremental evaluation updates.
  int total = 1;
  for (int i = 0; i < M; ++i) total *= 3;
  vector<int> coeff(M, 0);
  vector<int> evalF(P, 0);
  for (int it = 0; it < total; ++it) {
    if ((it & 4095) == 0 && timeout(cap)) return false;
    if (it > 0) {
      int t = 0;
      while (t < M && coeff[t] == 2) {
        coeff[t] = 0;
        for (int idx = 0; idx < P; ++idx) {
          evalF[idx] += feval[idx][t]; // -2 ≡ +1 (mod 3)
          if (evalF[idx] >= 3) evalF[idx] -= 3;
        }
        ++t;
      }
      if (t < M) {
        coeff[t] += 1;
        for (int idx = 0; idx < P; ++idx) {
          evalF[idx] += feval[idx][t];
          if (evalF[idx] >= 3) evalF[idx] -= 3;
        }
      }
    }
    if (evalF[0] != 0) continue;
    vector<uint32_t> rows;
    rows.reserve(P);
    bool skip = false;
    for (int idx = 1; idx < P; ++idx) {
      if (evalF[idx] == 0) {
        if (qmask[idx] == 0) {
          skip = true;
          break;
        }
        rows.push_back(qmask[idx]);
      }
    }
    if (skip) continue;
    if (!f2_span_all_ones(rows, M)) continue;
    // Recover one q by solving again and reading free vars as 0.
    vector<uint32_t> A = rows;
    int R = (int)A.size();
    for (int r = 0; r < R; ++r) A[r] |= (1u << M);
    int rank = 0;
    vector<int> where(M, -1);
    for (int col = 0; col < M; ++col) {
      int sel = -1;
      for (int r = rank; r < R; ++r)
        if ((A[r] >> col) & 1u) {
          sel = r;
          break;
        }
      if (sel < 0) continue;
      swap(A[sel], A[rank]);
      where[col] = rank;
      for (int r = 0; r < R; ++r)
        if (r != rank && ((A[r] >> col) & 1u)) A[r] ^= A[rank];
      ++rank;
    }
    uint32_t qbits = 0;
    for (int col = 0; col < M; ++col)
      if (where[col] >= 0 && ((A[where[col]] >> M) & 1u)) qbits |= (1u << col);
    out = PairWitness{};
    out.kind = "twoblock";
    out.a = a;
    out.b = b;
    out.N = a + b;
    out.d2 = d;
    out.d3 = d;
    for (int t = 0; t < M; ++t) {
      if ((qbits >> t) & 1u) out.q_terms.push_back({mons[t].i, mons[t].j, 1});
      if (coeff[t]) out.f_terms.push_back({mons[t].i, mons[t].j, coeff[t]});
    }
    out.d2 = deg_two(out.q_terms);
    out.d3 = deg_two(out.f_terms);
    int ba, bb;
    if (!check_two(out, ba, bb)) continue;
    return true;
  }
  return false;
}

static bool random_twoblock(int a, int b, int d, int trials, PairWitness& out, mt19937& rng,
                            double cap) {
  auto mons = monomials_two(a, b, d);
  int M = (int)mons.size();
  if (M <= 0 || M > 24) return false;
  int P = (a + 1) * (b + 1);
  vector<uint32_t> qmask(P, 0);
  vector<vector<int>> feval(P, vector<int>(M, 0));
  for (int wa = 0, idx = 0; wa <= a; ++wa) {
    for (int wb = 0; wb <= b; ++wb, ++idx) {
      for (int t = 0; t < M; ++t) {
        int v2 = binom_mod(wa, mons[t].i, 2) * binom_mod(wb, mons[t].j, 2);
        if (v2 & 1) qmask[idx] |= (1u << t);
        feval[idx][t] = (binom_mod(wa, mons[t].i, 3) * binom_mod(wb, mons[t].j, 3)) % 3;
      }
    }
  }
  uniform_int_distribution<int> fq(0, 1), ff(0, 2);
  for (int tr = 0; tr < trials; ++tr) {
    if (timeout(cap)) return false;
    vector<int> qc(M), fc(M);
    for (int t = 0; t < M; ++t) {
      qc[t] = fq(rng);
      fc[t] = ff(rng);
    }
    bool ok = true;
    for (int wa = 0, idx = 0; wa <= a && ok; ++wa) {
      for (int wb = 0; wb <= b; ++wb, ++idx) {
        if (wa == 0 && wb == 0) continue;
        int q = 0, f = 0;
        for (int t = 0; t < M; ++t) {
          q ^= qc[t] & (int)((qmask[idx] >> t) & 1u);
          f += fc[t] * feval[idx][t];
        }
        f %= 3;
        if (q == 0 && f == 0) ok = false;
      }
    }
    if (!ok) continue;
    out = PairWitness{};
    out.kind = "twoblock";
    out.a = a;
    out.b = b;
    out.N = a + b;
    for (int t = 0; t < M; ++t) {
      if (qc[t]) out.q_terms.push_back({mons[t].i, mons[t].j, 1});
      if (fc[t]) out.f_terms.push_back({mons[t].i, mons[t].j, fc[t]});
    }
    out.d2 = deg_two(out.q_terms);
    out.d3 = deg_two(out.f_terms);
    if (out.d2 <= d && out.d3 <= d) return true;
  }
  return false;
}

// Hill-climb from a seed two-block pair after enlarging a block by 1.
static bool climb_twoblock(PairWitness seed, int targetN, int d, int steps, mt19937& rng,
                           PairWitness& out, double cap) {
  if (seed.kind != "twoblock") return false;
  // Place extra variables on the larger block.
  if (seed.a + seed.b >= targetN) return false;
  seed.b += (targetN - seed.a - seed.b);
  seed.N = seed.a + seed.b;
  auto mons = monomials_two(seed.a, seed.b, d);
  int M = (int)mons.size();
  vector<int> qc(M, 0), fc(M, 0);
  auto key = [](int i, int j) { return (i << 8) | j; };
  unordered_map<int, int> qi, fi;
  // The seed terms remain valid on the enlarged block: extra points have
  // higher weights, binomials change, so this is only a starting assignment.
  for (auto t : seed.q_terms) qi[key(t[0], t[1])] = t[2];
  for (auto t : seed.f_terms) fi[key(t[0], t[1])] = t[2];
  for (int t = 0; t < M; ++t) {
    qc[t] = qi[key(mons[t].i, mons[t].j)] & 1;
    fc[t] = fi[key(mons[t].i, mons[t].j)] % 3;
  }
  auto score = [&](const vector<int>& q, const vector<int>& f) {
    int bad = 0;
    for (int wa = 0; wa <= seed.a; ++wa)
      for (int wb = 0; wb <= seed.b; ++wb) {
        if (!wa && !wb) continue;
        int qv = 0, fv = 0;
        for (int t = 0; t < M; ++t) {
          int v2 = binom_mod(wa, mons[t].i, 2) * binom_mod(wb, mons[t].j, 2);
          int v3 = binom_mod(wa, mons[t].i, 3) * binom_mod(wb, mons[t].j, 3);
          qv ^= q[t] & v2;
          fv += f[t] * v3;
        }
        if (qv == 0 && (fv % 3) == 0) ++bad;
      }
    return bad;
  };
  int best = score(qc, fc);
  uniform_int_distribution<int> pick(0, M - 1);
  for (int s = 0; s < steps && best > 0; ++s) {
    if (timeout(cap)) break;
    int t = pick(rng);
    int oq = qc[t], of = fc[t];
    if (rng() & 1) qc[t] ^= 1;
    else fc[t] = (fc[t] + 1 + (rng() % 2)) % 3;
    int sc = score(qc, fc);
    if (sc <= best) best = sc;
    else {
      qc[t] = oq;
      fc[t] = of;
    }
  }
  if (best != 0) return false;
  out = PairWitness{};
  out.kind = "twoblock";
  out.a = seed.a;
  out.b = seed.b;
  out.N = seed.N;
  for (int t = 0; t < M; ++t) {
    if (qc[t]) out.q_terms.push_back({mons[t].i, mons[t].j, 1});
    if (fc[t]) out.f_terms.push_back({mons[t].i, mons[t].j, fc[t]});
  }
  out.d2 = deg_two(out.q_terms);
  out.d3 = deg_two(out.f_terms);
  int ba, bb;
  return out.d2 <= d && out.d3 <= d && check_two(out, ba, bb);
}

// ---------- three-block random / exact-small ----------
static bool random_threeblock(int a, int b, int c, int d, int trials, mt19937& rng, double cap) {
  struct M3 {
    int i, j, k;
  };
  vector<M3> mons;
  for (int i = 0; i <= min(a, d); ++i)
    for (int j = 0; j <= min(b, d - i); ++j)
      for (int k = 0; k <= min(c, d - i - j); ++k)
        if (i + j + k >= 1) mons.push_back({i, j, k});
  int M = (int)mons.size();
  if (M == 0 || M > 22) return false;
  uniform_int_distribution<int> fq(0, 1), ff(0, 2);
  for (int tr = 0; tr < trials; ++tr) {
    if (timeout(cap)) return false;
    vector<int> qc(M), fc(M);
    for (int t = 0; t < M; ++t) {
      qc[t] = fq(rng);
      fc[t] = ff(rng);
    }
    bool ok = true;
    for (int wa = 0; wa <= a && ok; ++wa)
      for (int wb = 0; wb <= b && ok; ++wb)
        for (int wc = 0; wc <= c; ++wc) {
          if (!wa && !wb && !wc) continue;
          int q = 0, f = 0;
          for (int t = 0; t < M; ++t) {
            int v2 = binom_mod(wa, mons[t].i, 2) * binom_mod(wb, mons[t].j, 2) *
                     binom_mod(wc, mons[t].k, 2);
            int v3 = binom_mod(wa, mons[t].i, 3) * binom_mod(wb, mons[t].j, 3) *
                     binom_mod(wc, mons[t].k, 3);
            q ^= qc[t] & v2;
            f += fc[t] * v3;
          }
          if (q == 0 && (f % 3) == 0) ok = false;
        }
    if (ok) return true;
  }
  return false;
}

// ---------- MV maps ----------
static void try_map_cube(const string& name, int N, int d, const vector<int>& qev,
                         const vector<int>& fev) {
  ++g_maps_tried;
  auto qa = anf_from_eval_f2(N, qev);
  auto fa = anf_from_eval_f3(N, fev);
  int dq = anf_deg(qa, 2), df = anf_deg(fa, 3);
  int bad = -1;
  bool ok = (dq <= d && df <= d && check_anf_cube(N, qa, fa, d, d, bad));
  if (!ok) ++g_maps_fail;
  cout << "MAP " << name << " N=" << N << " d_target=" << d << " degq=" << dq
       << " degF=" << df << " ok=" << (ok ? 1 : 0);
  if (!ok && bad >= 0) cout << " bad_mask=" << bad;
  cout << "\n";
}

static void mv_maps(const MV& mv, int d_target) {
  int m = mv.m;
  if (m > 16) return;
  int U = 1 << m;
  // Map L: for each of a sample of pairs, linear forms from CRT halves.
  int samples = min(mv.M, 24);
  for (int s = 0; s < samples; ++s) {
    vector<int> qev(U, 0), fev(U, 0);
    for (int x = 0; x < U; ++x) {
      int q = 0, f = 0;
      for (int k = 0; k < m; ++k)
        if ((x >> k) & 1) {
          q ^= mv.u[s][k] & 1;
          f += mv.v[s][k] % 3;
        }
      qev[x] = q & 1;
      fev[x] = f % 3;
    }
    try_map_cube("linear-crt-pair-" + to_string(mv.m) + "-" + to_string(s), m, 1, qev, fev);
  }
  // Map Q: quadratic from bilinear pairing of two Boolean halves? Use N=m,
  // q(x) = sum_{k<l} (u_k mod 2) x_k x_l over a matching of coordinates,
  // F similarly. Degree 2.
  {
    vector<int> qev(U, 0), fev(U, 0);
    for (int x = 0; x < U; ++x) {
      int q = 0, f = 0;
      for (int k = 0; k + 1 < m; k += 2) {
        int x0 = (x >> k) & 1, x1 = (x >> (k + 1)) & 1;
        q ^= (mv.u[0][k] & 1) & x0 & x1;
        f += (mv.v[0][k] % 3) * x0 * x1;
      }
      qev[x] = q & 1;
      fev[x] = ((f % 3) + 3) % 3;
    }
    try_map_cube("matching-quadratic-" + to_string(m), m, 2, qev, fev);
  }
  // Map Sdec: S-decoding over F7 cannot lower degree; record the composed
  // degree of gamma^{linear} expanded on the cube for one MV vector.
  {
    // gamma = 3 in F7, 3^6=1. Expand prod (1 + x_k (gamma^{u_k}-1)).
    // Degree equals number of coordinates with u_k ≢ 0 mod 6.
    int support = 0;
    for (int k = 0; k < m; ++k)
      if (mv.u[0][k] % 6) ++support;
    cout << "MAP s-decoding-expand m=" << m << " support=" << support
         << " composed_degree=" << support << " (equals support, not o(sqrt N))\n";
    ++g_maps_tried;
    ++g_maps_fail;
  }
  // Map W: weighted elementary via CRT. Treat F2 projection of u[0] as a
  // subset S; q = parity of weight on S, F = weight of complement mod 3.
  {
    vector<int> qev(U, 0), fev(U, 0);
    for (int x = 0; x < U; ++x) {
      int q = 0, f = 0;
      for (int k = 0; k < m; ++k)
        if ((x >> k) & 1) {
          if (mv.u[0][k] & 1) q ^= 1;
          f += 1;
        }
      qev[x] = q;
      fev[x] = f % 3;
    }
    try_map_cube("weighted-parity-weight-" + to_string(m), m, d_target, qev, fev);
  }
  // Map G: Grolmusz inverse diagnostic. Family size is not a power of two,
  // so indices are not a Boolean cube.
  int pow2 = 1, nlog = 0;
  while (pow2 < mv.M) {
    pow2 <<= 1;
    ++nlog;
  }
  cout << "MAP grolmusz-inverse m=" << m << " M=" << mv.M
       << " power_of_two=" << (pow2 == mv.M ? 1 : 0)
       << " implied_n_if_size_2n~" << nlog << "\n";
}

static void grolmusz_dimension_obstruction() {
  // Degree-4 weak-OR on 37 vars has monomial dimension sum_{k=1}^4 C(37,k).
  long long dim = 0, C = 1;
  for (int k = 1; k <= 4; ++k) {
    C = C * (37 - k + 1) / k;
    dim += C;
  }
  cout << "DIAG grolmusz_dim_d4_N37 " << dim
       << " vs record MV dims 6 and 16 (cannot invert)\n";
  dim = 0;
  C = 1;
  for (int k = 1; k <= 5; ++k) {
    C = C * (54 - k + 1) / k;
    dim += C;
  }
  cout << "DIAG grolmusz_dim_d5_N54 " << dim << "\n";
}

static void s_decoding_univariate() {
  // Canonical nonzero set for m=6 is {1,3,4}; full nonzero is {1,2,3,4,5}.
  // Univariate S-decoding lives in one variable; weak-OR needs N variables.
  const int gamma = 3; // primitive 6th root in F7
  auto mod7 = [](int x) {
    x %= 7;
    if (x < 0) x += 7;
    return x;
  };
  vector<int> S = {1, 2, 3, 4, 5};
  // P(z) proportional to prod (z - gamma^s)
  cout << "DIAG s-decoding F7 roots:";
  for (int s : S) {
    int g = 1;
    for (int i = 0; i < s; ++i) g = mod7(g * gamma);
    cout << " " << g;
  }
  cout << " P(1)=";
  int p1 = 1, den = 1;
  for (int s : S) {
    int g = 1;
    for (int i = 0; i < s; ++i) g = mod7(g * gamma);
    p1 = mod7(p1 * mod7(1 - g));
    den = mod7(den * mod7(1 - g));
  }
  cout << p1 << " denom=" << den << " (selector, not a Boolean weak-OR)\n";
}

int main() {
  init_binom();
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  mt19937 rng(20261221);

  cout << "WAVE29B_START\n";

  // Calibration symmetric records.
  struct Sym {
    const char* name;
    int N, d;
    vector<int> c2, c3;
  };
  vector<Sym> syms = {
      {"sym-d3-N27", 27, 3, {1, 1, 1}, {0, 1, 2}},
      {"sym-d4-N36", 36, 4, {1, 1, 1, 1}, {0, 1, 1, 1}},
      {"sym-d5-N53", 53, 5, {1, 1, 1, 1, 1}, {1, 0, 1, 2, 1}},
      {"sym-d6-N62", 62, 6, {1, 1, 1, 1, 1, 1}, {1, 0, 1, 2, 1, 0}},
      {"sym-d7-N71", 71, 7, {1, 1, 1, 1, 1, 1, 1}, {1, 0, 1, 0, 1, 0, 1}},
  };
  int bbr_ok = 1;
  for (auto& s : syms) {
    int bad = -1;
    bool ok = check_sym(s.c2, s.c3, s.N, bad);
    cout << "CAL " << s.name << " ok=" << ok << " deg2=" << deg_sym(s.c2)
         << " deg3=" << deg_sym(s.c3) << "\n";
    if (!ok) bbr_ok = 0;
    PairWitness W;
    W.name = s.name;
    W.kind = "symmetric";
    W.N = s.N;
    W.d2 = s.d;
    W.d3 = s.d;
    W.c2 = s.c2;
    W.c3 = s.c3;
    g_cals.push_back(W);
    write_witness(string("experiments/wave29b/witnesses/") + s.name + ".json", W);
    // next weight must fail, showing sharpness of the symmetric seed
    int bad2 = -1;
    bool still = check_sym(s.c2, s.c3, s.N + 1, bad2);
    cout << "CAL " << s.name << " N+1_still=" << still << " bad=" << bad2 << "\n";
  }

  // Two-block Lean records as calibration.
  PairWitness tb6;
  tb6.name = "twoblock-d6-N66";
  tb6.kind = "twoblock";
  tb6.N = 66;
  tb6.d2 = tb6.d3 = 6;
  tb6.a = 4;
  tb6.b = 62;
  tb6.q_terms = {{0, 1, 1}, {0, 2, 1}, {0, 3, 1}, {0, 4, 1}, {0, 5, 1}, {0, 6, 1},
                 {1, 0, 1}, {1, 1, 1}, {1, 2, 1}, {1, 4, 1}, {2, 0, 1}, {2, 2, 1},
                 {3, 0, 1}, {3, 2, 1}, {4, 0, 1}, {4, 1, 1}, {4, 2, 1}};
  tb6.f_terms = {{0, 1, 1}, {0, 3, 1}, {0, 5, 2}, {0, 6, 2}, {1, 0, 1}, {1, 2, 2},
                 {1, 4, 2}, {1, 5, 1}, {2, 0, 2}, {3, 0, 2}, {3, 1, 2}, {3, 3, 2},
                 {4, 0, 2}};
  PairWitness tb7;
  tb7.name = "twoblock-d7-N77";
  tb7.kind = "twoblock";
  tb7.N = 77;
  tb7.d2 = tb7.d3 = 7;
  tb7.a = 6;
  tb7.b = 71;
  tb7.q_terms = {{0, 1, 1}, {0, 2, 1}, {0, 3, 1}, {0, 4, 1}, {0, 5, 1}, {0, 6, 1}, {0, 7, 1},
                 {1, 1, 1}, {1, 2, 1}, {1, 3, 1}, {1, 4, 1}, {1, 6, 1}, {2, 0, 1}, {2, 2, 1},
                 {2, 4, 1}, {3, 2, 1}, {3, 4, 1}, {4, 0, 1}, {5, 0, 1}, {5, 1, 1}, {6, 0, 1}};
  tb7.f_terms = {{0, 1, 2}, {0, 3, 1}, {0, 4, 2}, {0, 5, 2}, {0, 6, 2}, {0, 7, 1}, {1, 0, 1},
                 {1, 1, 2}, {1, 2, 2}, {1, 5, 1}, {2, 1, 2}, {2, 3, 1}, {2, 4, 2}, {2, 5, 1},
                 {3, 0, 1}, {3, 1, 1}, {4, 0, 2}, {4, 1, 2}, {5, 0, 1}, {5, 1, 1}, {6, 0, 2},
                 {6, 1, 2}};
  for (auto* W : {&tb6, &tb7}) {
    int ba, bb;
    bool ok = check_two(*W, ba, bb);
    cout << "CAL " << W->name << " ok=" << ok << " deg2=" << deg_two(W->q_terms)
         << " deg3=" << deg_two(W->f_terms) << "\n";
    if (!ok) bbr_ok = 0;
    g_cals.push_back(*W);
    write_witness(string("experiments/wave29b/witnesses/") + W->name + ".json", *W);
  }
  cout << (bbr_ok ? "BBR_SANITY_OK" : "BBR_SANITY_FAIL") << "\n";

  MV mv6, mv16;
  bool loaded6 = load_mv("experiments/wave29b/mv_m6.txt", mv6);
  bool loaded16 = load_mv("experiments/wave29b/mv_m16.txt", mv16);
  cout << "MV_LOAD m6=" << loaded6 << " m16=" << loaded16 << "\n";
  if (loaded6) cout << "MV_CHECK m6 " << (check_mv(mv6) ? "OK" : "FAIL") << " M=" << mv6.M << "\n";
  if (loaded16) cout << "MV_CHECK m16 " << (check_mv(mv16) ? "OK" : "FAIL") << " M=" << mv16.M << "\n";

  grolmusz_dimension_obstruction();
  s_decoding_univariate();
  if (loaded6) mv_maps(mv6, 4);
  if (loaded16 && !timeout(40)) mv_maps(mv16, 4);

  // Symmetric exhaustive at the target N (already known sharp, reconfirmed).
  auto scan_sym_target = [&](int d, int N) {
    // Only scan a tiny coefficient cube: all c_k in 0..p-1, but 2^d * 3^d grows.
    // For d=4: 16 * 81 = 1296, fine. d=5: 32*243=7776. d=6: 64*729=46656. d=7: 128*2187=279936.
    int tot2 = 1, tot3 = 1;
    for (int i = 0; i < d; ++i) {
      tot2 *= 2;
      tot3 *= 3;
    }
    int hits = 0;
    for (int a = 0; a < tot2; ++a) {
      vector<int> c2(d);
      int x = a;
      for (int i = 0; i < d; ++i) {
        c2[i] = x & 1;
        x >>= 1;
      }
      for (int b = 0; b < tot3; ++b) {
        if (timeout(80)) {
          cout << "SYM_SCAN_TIMEOUT d=" << d << " N=" << N << " hits=" << hits << "\n";
          return hits;
        }
        vector<int> c3(d);
        int y = b;
        for (int i = 0; i < d; ++i) {
          c3[i] = y % 3;
          y /= 3;
        }
        int bad;
        if (check_sym(c2, c3, N, bad)) ++hits;
      }
    }
    cout << "SYM_SCAN d=" << d << " N=" << N << " hits=" << hits << "\n";
    return hits;
  };
  scan_sym_target(4, 37);
  if (!timeout(90)) scan_sym_target(5, 54);

  int captures = 0;
  auto consider = [&](const PairWitness& W, int d, int needN) {
    if (W.N >= needN && max(W.d2, W.d3) <= d) {
      cout << "CANDIDATE " << W.name << " N=" << W.N << " d2=" << W.d2 << " d3=" << W.d3 << "\n";
      g_caps.push_back(W);
      write_witness("experiments/wave29b/witnesses/CAPTURE_" + W.name + ".json", W);
      ++captures;
    }
  };

  // Exact two-block at d=4, N=37 for every partition with M<=14.
  cout << "SEARCH exact two-block d=4 N=37\n";
  for (int a = 1; a <= 18 && !timeout(120); ++a) {
    int b = 37 - a;
    auto mons = monomials_two(a, b, 4);
    cout << "  partition (" << a << "," << b << ") M=" << mons.size() << " t=" << elapsed()
         << "\n";
    if ((int)mons.size() <= 14) {
      PairWitness W;
      if (exact_twoblock_d(a, b, 4, W, 120)) {
        W.name = "exact-d4-" + to_string(a) + "-" + to_string(b);
        consider(W, 4, 37);
      }
    } else {
      PairWitness W;
      if (random_twoblock(a, b, 4, 4000, W, rng, 120)) {
        W.name = "rand-d4-" + to_string(a) + "-" + to_string(b);
        consider(W, 4, 37);
      }
    }
  }

  // Recover the known d=4 N=36 symmetric pair as a one-block, then climb to 37.
  {
    PairWitness seed;
    seed.kind = "twoblock";
    seed.a = 1;
    seed.b = 35;
    seed.N = 36;
    // Use symmetric coefficients rewritten? Skip; climb from a dummy using random.
  }

  // d=5 N=54 two-block: exact for small first block, random otherwise.
  cout << "SEARCH two-block d=5 N=54 t=" << elapsed() << "\n";
  for (int a = 1; a <= 12 && !timeout(140); ++a) {
    int b = 54 - a;
    auto mons = monomials_two(a, b, 5);
    cout << "  partition (" << a << "," << b << ") M=" << mons.size() << "\n";
    PairWitness W;
    bool hit = false;
    if ((int)mons.size() <= 14) hit = exact_twoblock_d(a, b, 5, W, 140);
    else hit = random_twoblock(a, b, 5, 2500, W, rng, 140);
    if (hit) {
      W.name = "d5-" + to_string(a) + "-" + to_string(b);
      consider(W, 5, 54);
    }
  }

  // d=6 N=67 and d=7 N=78: climb from Lean records and search small first blocks.
  cout << "SEARCH two-block d=6 N=67 / d=7 N=78 t=" << elapsed() << "\n";
  {
    PairWitness W;
    if (climb_twoblock(tb6, 67, 6, 20000, rng, W, 155)) {
      W.name = "climb-d6-N67";
      consider(W, 6, 67);
    } else cout << "CLIMB d6 N67 fail\n";
    if (climb_twoblock(tb7, 78, 7, 20000, rng, W, 160)) {
      W.name = "climb-d7-N78";
      consider(W, 7, 78);
    } else cout << "CLIMB d7 N78 fail\n";
  }
  for (int a = 1; a <= 6 && !timeout(160); ++a) {
    PairWitness W;
    int b = 67 - a;
    auto mons = monomials_two(a, b, 6);
    bool hit = ((int)mons.size() <= 14) ? exact_twoblock_d(a, b, 6, W, 160)
                                        : random_twoblock(a, b, 6, 1500, W, rng, 160);
    if (hit) {
      W.name = "d6-" + to_string(a) + "-" + to_string(b);
      consider(W, 6, 67);
    }
  }
  for (int a = 1; a <= 6 && !timeout(165); ++a) {
    PairWitness W;
    int b = 78 - a;
    auto mons = monomials_two(a, b, 7);
    bool hit = ((int)mons.size() <= 14) ? exact_twoblock_d(a, b, 7, W, 165)
                                        : random_twoblock(a, b, 7, 1500, W, rng, 165);
    if (hit) {
      W.name = "d7-" + to_string(a) + "-" + to_string(b);
      consider(W, 7, 78);
    }
  }

  // Three-block probes with two small blocks, MV-inspired sizes 6 and 16.
  cout << "SEARCH three-block probes t=" << elapsed() << "\n";
  vector<array<int, 4>> probes = {
      {4, 1, 6, 30}, {4, 2, 5, 30}, {4, 6, 6, 25}, {4, 1, 16, 20},
      {5, 1, 6, 47}, {5, 6, 8, 40}, {6, 1, 4, 62}, {6, 6, 6, 55},
      {7, 1, 6, 71}, {7, 6, 6, 66},
  };
  for (auto pr : probes) {
    if (timeout(168)) break;
    int d = pr[0], a = pr[1], b = pr[2], c = pr[3];
    bool hit = random_threeblock(a, b, c, d, 800, rng, 168);
    cout << "THREE d=" << d << " blocks=(" << a << "," << b << "," << c << ") hit=" << hit
         << "\n";
    if (hit) {
      cout << "THREE_HIT_NEEDS_WITNESS_DUMP\n";
      // Random hit is not stored unless we reconstruct terms; treat as unverified.
    }
  }

  // Bilinear lift: N=2m from m=6, quadratic, cannot beat d=4 ceiling; still test N=12 d=4.
  if (loaded6) {
    int m = 6, N = 12, U = 1 << N;
    vector<int> qev(U, 0), fev(U, 0);
    for (int x = 0; x < U; ++x) {
      int q = 0, f = 0;
      for (int k = 0; k < m; ++k) {
        int x0 = (x >> k) & 1;
        int x1 = (x >> (k + m)) & 1;
        q ^= (mv6.u[0][k] & 1) & x0 & x1;
        f += (mv6.v[0][k] % 3) * ((x0 + x1) % 3);
      }
      // also linear terms so origin is zero automatically
      qev[x] = q & 1;
      fev[x] = ((f % 3) + 3) % 3;
    }
    try_map_cube("bilinear-lift-m6", N, 4, qev, fev);
  }

  cout << "MAPS_TRIED " << g_maps_tried << " MAPS_FAIL " << g_maps_fail << "\n";
  cout << "CAPTURES " << captures << "\n";
  cout << "ELAPSED " << elapsed() << "\n";
  if (captures == 0) cout << "NO_CAPTURE\n";
  else cout << "CAPTURE_PENDING_INDEPENDENT_CHECK\n";
  return captures == 0 ? 0 : 0;
}
