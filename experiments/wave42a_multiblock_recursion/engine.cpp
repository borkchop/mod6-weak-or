// Wave 42A: k-block covering-pair engine.
// Compile: g++ -O3 -march=native -fopenmp -std=c++17 engine.cpp -o engine
#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <unistd.h>
#include <unordered_map>
#include <utility>
#include <vector>
#include <array>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static int C2[768][16];
static int C3[768][16];

static void init_binom() {
  for (int n = 0; n < 768; n++) {
    C2[n][0] = C3[n][0] = 1;
    for (int k = 1; k <= 12; k++) {
      long long c = 1;
      for (int t = 1; t <= k; t++) c = c * (n - k + t) / t;
      C2[n][k] = (int)(c & 1LL);
      C3[n][k] = (int)(c % 3);
    }
  }
}

static int period2(int d) {
  int p = 1;
  while (p <= d) p *= 2;
  return p;
}
static int period3(int d) {
  int p = 1;
  while (p <= d) p *= 3;
  return p;
}

struct Inst {
  int d = 0;
  vector<int> blocks;
  vector<vector<int>> mon;          // exponents
  vector<int> w;                    // flattened weights, P * k
  int P = 0, M = 0, K = 0;
  vector<uint8_t> V2, V3;           // P * M
  vector<int> qhit, fhit;           // unused placeholders
};

static void gen_mon(const vector<int>& blocks, int d, int i, int left,
                    vector<int>& cur, vector<vector<int>>& out) {
  if (i == (int)blocks.size()) {
    int s = 0;
    for (int e : cur) s += e;
    if (s >= 1) out.push_back(cur);
    return;
  }
  int mx = min(left, blocks[i]);
  for (int e = 0; e <= mx; e++) {
    cur[i] = e;
    gen_mon(blocks, d, i + 1, left - e, cur, out);
  }
}

static Inst make_inst(int d, const vector<int>& blocks) {
  Inst I;
  I.d = d;
  I.blocks = blocks;
  I.K = (int)blocks.size();
  vector<int> cur(I.K, 0);
  gen_mon(blocks, d, 0, d, cur, I.mon);
  I.M = (int)I.mon.size();
  I.P = 1;
  for (int b : blocks) I.P *= (b + 1);
  I.w.assign(I.P * I.K, 0);
  I.V2.assign(I.P * I.M, 0);
  I.V3.assign(I.P * I.M, 0);
  vector<int> wt(I.K, 0);
  for (int p = 0; p < I.P; p++) {
    int x = p;
    for (int b = I.K - 1; b >= 0; b--) {
      wt[b] = x % (blocks[b] + 1);
      x /= (blocks[b] + 1);
    }
    for (int b = 0; b < I.K; b++) I.w[p * I.K + b] = wt[b];
    for (int m = 0; m < I.M; m++) {
      int v2 = 1, v3 = 1;
      for (int b = 0; b < I.K; b++) {
        v2 &= C2[wt[b]][I.mon[m][b]];
        v3 = (v3 * C3[wt[b]][I.mon[m][b]]) % 3;
      }
      I.V2[p * I.M + m] = (uint8_t)v2;
      I.V3[p * I.M + m] = (uint8_t)v3;
    }
  }
  return I;
}

static bool origin_point(const Inst& I, int p) {
  for (int b = 0; b < I.K; b++)
    if (I.w[p * I.K + b]) return false;
  return true;
}

static int eval_bad(const Inst& I, const vector<uint8_t>& q,
                    const vector<uint8_t>& f) {
  int bad = 0;
  for (int p = 0; p < I.P; p++) {
    if (origin_point(I, p)) continue;
    int qv = 0, fv = 0;
    const uint8_t* v2 = &I.V2[p * I.M];
    const uint8_t* v3 = &I.V3[p * I.M];
    for (int m = 0; m < I.M; m++) {
      qv ^= q[m] & v2[m];
      fv += f[m] * v3[m];
    }
    if (qv == 0 && fv % 3 == 0) bad++;
  }
  return bad;
}

static int cover_len_sym(const vector<int>& q, const vector<int>& f, int d) {
  int W = 0;
  for (int s = 1; s < 700; s++) {
    int qv = 0, fv = 0;
    for (int k = 1; k <= d; k++) {
      qv ^= q[k] & C2[s][k];
      fv += f[k] * C3[s][k];
    }
    if (qv == 0 && fv % 3 == 0) break;
    W = s;
  }
  return W;
}

static void cmd_sym(int dmax) {
  for (int d = 1; d <= dmax; d++) {
    int best = 0;
    vector<int> bq(d + 1), bf(d + 1);
    int ftot = 1;
    for (int i = 0; i < d; i++) ftot *= 3;
    atomic<int> gbest{0};
    mutex mu;
#pragma omp parallel
    {
      vector<int> lq(d + 1), lf(d + 1);
      int lbest = 0;
#pragma omp for schedule(dynamic)
      for (int qm = 0; qm < (1 << d); qm++) {
        vector<int> q(d + 1, 0);
        for (int k = 1; k <= d; k++) q[k] = (qm >> (k - 1)) & 1;
        for (int fc = 0; fc < ftot; fc++) {
          vector<int> f(d + 1, 0);
          int x = fc;
          for (int k = 1; k <= d; k++) {
            f[k] = x % 3;
            x /= 3;
          }
          int W = cover_len_sym(q, f, d);
          if (W > lbest) {
            lbest = W;
            lq = q;
            lf = f;
          }
        }
      }
      lock_guard<mutex> g(mu);
      if (lbest > best) {
        best = lbest;
        bq = lq;
        bf = lf;
      }
    }
    printf("SYM d=%d W=%d N/d2=%.4f q=", d, best, best / double(d * d));
    for (int k = 1; k <= d; k++) printf("%d", bq[k]);
    printf(" F=");
    for (int k = 1; k <= d; k++) printf("%d", bf[k]);
    printf("\n");
    fflush(stdout);
  }
}

struct SearchOut {
  int best_bad = 0;
  int found = 0;
  vector<uint8_t> q, f;
};

static SearchOut local_search(const Inst& I, int starts, int iters, uint32_t seed,
                              const vector<pair<vector<int>, vector<int>>>* seeds) {
  SearchOut out;
  out.best_bad = I.P;
  atomic<int> gbest{I.P};
  atomic<int> found{0};
  mutex mu;
  vector<uint8_t> bestq, bestf;

#pragma omp parallel
  {
    mt19937 rng(seed + 10007u * (uint32_t)
#ifdef _OPENMP
                                       omp_get_thread_num()
#else
                                       0
#endif
    );
    vector<uint8_t> q(I.M), f(I.M), bq(I.M), bf(I.M);
    vector<uint8_t> qv(I.P), fv(I.P);
    auto rebuild = [&]() {
      for (int p = 0; p < I.P; p++) {
        int qq = 0, ff = 0;
        for (int m = 0; m < I.M; m++) {
          qq ^= q[m] & I.V2[p * I.M + m];
          ff += f[m] * I.V3[p * I.M + m];
        }
        qv[p] = (uint8_t)qq;
        fv[p] = (uint8_t)(ff % 3);
      }
    };
    auto count_bad = [&]() {
      int bad = 0;
      for (int p = 0; p < I.P; p++) {
        if (origin_point(I, p)) continue;
        if (qv[p] == 0 && fv[p] == 0) bad++;
      }
      return bad;
    };
    auto apply_q = [&](int m, uint8_t nq) {
      uint8_t oq = q[m];
      if (oq == nq) return;
      q[m] = nq;
      for (int p = 0; p < I.P; p++)
        if (I.V2[p * I.M + m]) qv[p] ^= 1;
    };
    auto apply_f = [&](int m, uint8_t nf) {
      uint8_t of = f[m];
      if (of == nf) return;
      int delta = (int)nf - (int)of;
      f[m] = nf;
      for (int p = 0; p < I.P; p++) {
        int v = I.V3[p * I.M + m];
        if (!v) continue;
        int nv = (int)fv[p] + delta * v;
        nv %= 3;
        if (nv < 0) nv += 3;
        fv[p] = (uint8_t)nv;
      }
    };

#pragma omp for schedule(dynamic)
    for (int s = 0; s < starts; s++) {
      if (found.load()) continue;
      fill(q.begin(), q.end(), 0);
      fill(f.begin(), f.end(), 0);
      if (seeds && !seeds->empty() && I.K >= 1) {
        auto& sd = (*seeds)[s % seeds->size()];
        int last = I.K - 1;
        for (int m = 0; m < I.M; m++) {
          bool pure = true;
          for (int b = 0; b < last; b++)
            if (I.mon[m][b]) pure = false;
          if (pure) {
            int j = I.mon[m][last];
            if (j >= 1 && j < (int)sd.first.size()) {
              q[m] = (uint8_t)sd.first[j];
              f[m] = (uint8_t)sd.second[j];
            }
          } else if ((rng() % 3) == 0) {
            q[m] = rng() & 1;
            f[m] = rng() % 3;
          }
        }
      } else {
        for (int m = 0; m < I.M; m++) {
          q[m] = rng() & 1;
          f[m] = rng() % 3;
        }
      }
      rebuild();
      int bad = count_bad();
      int best = bad;
      bq = q;
      bf = f;
      for (int it = 0; it < iters && best; it++) {
        // pick an uncovered point
        int pick = -1, seen = 0;
        for (int p = 0; p < I.P; p++) {
          if (origin_point(I, p)) continue;
          if (qv[p] == 0 && fv[p] == 0) {
            seen++;
            if ((int)(rng() % seen) == 0) pick = p;
          }
        }
        if (pick < 0) {
          best = 0;
          bq = q;
          bf = f;
          break;
        }
        vector<int> cand;
        for (int m = 0; m < I.M; m++)
          if (I.V2[pick * I.M + m] || I.V3[pick * I.M + m]) cand.push_back(m);
        int m = cand.empty() ? (int)(rng() % I.M) : cand[rng() % cand.size()];
        uint8_t oq = q[m], of = f[m];
        if (rng() & 1)
          apply_q(m, oq ^ 1);
        else
          apply_f(m, (uint8_t)((of + 1 + (rng() & 1)) % 3));
        int nb = count_bad();
        if (nb <= bad || (rng() % 40) == 0)
          bad = nb;
        else {
          apply_q(m, oq);
          apply_f(m, of);
        }
        if (bad < best) {
          best = bad;
          bq = q;
          bf = f;
        }
        if (it % 2000 == 1999) {
          q = bq;
          f = bf;
          rebuild();
          bad = best;
        }
      }
      if (best < gbest.load()) {
        lock_guard<mutex> g(mu);
        if (best < gbest.load()) {
          gbest.store(best);
          bestq = bq;
          bestf = bf;
        }
      }
      if (best == 0) found.store(1);
    }
  }
  out.best_bad = gbest.load();
  out.found = found.load();
  out.q = bestq;
  out.f = bestf;
  return out;
}

static vector<pair<vector<int>, vector<int>>> symmetric_seeds(int d, int minW) {
  int bestW = 0;
  vector<pair<vector<int>, vector<int>>> seeds, bests;
  int ftot = 1;
  for (int i = 0; i < d; i++) ftot *= 3;
  for (int qm = 0; qm < (1 << d); qm++) {
    vector<int> q(d + 1, 0);
    for (int k = 1; k <= d; k++) q[k] = (qm >> (k - 1)) & 1;
    for (int fc = 0; fc < ftot; fc++) {
      vector<int> f(d + 1, 0);
      int x = fc;
      for (int k = 1; k <= d; k++) {
        f[k] = x % 3;
        x /= 3;
      }
      int W = cover_len_sym(q, f, d);
      if (W > bestW) {
        bestW = W;
        bests.clear();
      }
      if (W == bestW) bests.push_back({q, f});
      if (W >= minW) seeds.push_back({q, f});
    }
  }
  if (seeds.empty()) return bests;
  return seeds;
}

static void write_witness(const string& path, const Inst& I, const vector<uint8_t>& q,
                          const vector<uint8_t>& f, const string& source) {
  ofstream out(path);
  int N = 0;
  for (int b : I.blocks) N += b;
  out << "{\n  \"degree\": " << I.d << ",\n  \"blocks\": [";
  for (int i = 0; i < I.K; i++) {
    if (i) out << ", ";
    out << I.blocks[i];
  }
  out << "],\n  \"N\": " << N << ",\n  \"kind\": \"" << (I.K == 1 ? "symmetric" : (I.K == 2 ? "two-block" : "k-block"))
      << "\",\n  \"source\": \"" << source << "\",\n  \"monomials\": [\n";
  for (int m = 0; m < I.M; m++) {
    out << "    [";
    for (int b = 0; b < I.K; b++) {
      if (b) out << ", ";
      out << I.mon[m][b];
    }
    out << "]" << (m + 1 == I.M ? "\n" : ",\n");
  }
  out << "  ],\n  \"q\": [";
  for (int m = 0; m < I.M; m++) {
    if (m) out << ", ";
    out << int(q[m]);
  }
  out << "],\n  \"F\": [";
  for (int m = 0; m < I.M; m++) {
    if (m) out << ", ";
    out << int(f[m]);
  }
  out << "]\n}\n";
}

// -------------------- SAT --------------------
struct CNF {
  int nvars = 0;
  vector<vector<int>> cls;
  int new_var() { return ++nvars; }
  void add(vector<int> c) { cls.push_back(move(c)); }
  void add2(int a, int b) { add({a, b}); }
  void add3(int a, int b, int c) { add({a, b, c}); }
};

static int xor2(CNF& cnf, int a, int b) {
  // returns var t <=> a XOR b; a,b are signed lits or vars? use vars, positive means true
  int t = cnf.new_var();
  // t = a xor b
  cnf.add({-a, -b, -t});
  cnf.add({a, b, -t});
  cnf.add({a, -b, t});
  cnf.add({-a, b, t});
  return t;
}

static int xor_chain(CNF& cnf, const vector<int>& vars) {
  if (vars.empty()) {
    int z = cnf.new_var();
    cnf.add({-z});  // constant 0
    return z;
  }
  int acc = vars[0];
  for (size_t i = 1; i < vars.size(); i++) acc = xor2(cnf, acc, vars[i]);
  return acc;
}

// one-hot mod-3 adder of a coefficient (one-hot c0,c1,c2) scaled by v in {1,2}
static void add_scaled(CNF& cnf, int s0, int s1, int s2, int c0, int c1, int c2, int v,
                       int& n0, int& n1, int& n2) {
  n0 = cnf.new_var();
  n1 = cnf.new_var();
  n2 = cnf.new_var();
  // n is one-hot
  cnf.add({n0, n1, n2});
  cnf.add({-n0, -n1});
  cnf.add({-n0, -n2});
  cnf.add({-n1, -n2});
  // enumerate 3x3 possibilities
  int S[3] = {s0, s1, s2};
  int C[3] = {c0, c1, c2};
  int N[3] = {n0, n1, n2};
  for (int s = 0; s < 3; s++) {
    for (int c = 0; c < 3; c++) {
      int ns = (s + v * c) % 3;
      // S[s] & C[c] -> N[ns]
      cnf.add({-S[s], -C[c], N[ns]});
    }
  }
}

static bool write_cnf(const string& path, const CNF& cnf) {
  ofstream out(path);
  if (!out) return false;
  out << "p cnf " << cnf.nvars << " " << cnf.cls.size() << "\n";
  for (auto& c : cnf.cls) {
    for (int l : c) out << l << " ";
    out << "0\n";
  }
  return true;
}

struct SatResult {
  string status;  // SAT UNSAT UNKNOWN
  vector<int> model;  // 1-based, model[v] = 0/1
};

static SatResult run_solver(const string& cnf_path, int timeout_s) {
  SatResult r;
  r.status = "UNKNOWN";
  string out_path = cnf_path + ".out";
  string cmd = "timeout " + to_string(timeout_s) + " cadical -q " + cnf_path + " > " +
               out_path + " 2>/dev/null";
  int rc = system(cmd.c_str());
  (void)rc;
  ifstream in(out_path);
  string tok;
  vector<int> lits;
  bool sat = false, unsat = false;
  while (in >> tok) {
    if (tok == "s") {
      string st;
      in >> st;
      if (st == "SATISFIABLE") sat = true;
      if (st == "UNSATISFIABLE") unsat = true;
    } else if (tok == "v") {
      continue;
    } else {
      int x = atoi(tok.c_str());
      if (x != 0) lits.push_back(x);
    }
  }
  if (unsat) r.status = "UNSAT";
  if (sat) {
    r.status = "SAT";
    int mx = 0;
    for (int x : lits) mx = max(mx, abs(x));
    r.model.assign(mx + 1, 0);
    for (int x : lits)
      if (x > 0) r.model[x] = 1;
  }
  return r;
}

static SatResult sat_solve(const Inst& I, int timeout_s, const string& tag) {
  CNF cnf;
  vector<int> Q(I.M);
  vector<array<int, 3>> FC(I.M);
  for (int m = 0; m < I.M; m++) {
    Q[m] = cnf.new_var();
    FC[m][0] = cnf.new_var();
    FC[m][1] = cnf.new_var();
    FC[m][2] = cnf.new_var();
    cnf.add({FC[m][0], FC[m][1], FC[m][2]});
    cnf.add({-FC[m][0], -FC[m][1]});
    cnf.add({-FC[m][0], -FC[m][2]});
    cnf.add({-FC[m][1], -FC[m][2]});
  }

  int P2 = period2(I.d), P3 = period3(I.d);
  // Map residue vectors.
  auto key_of = [&](int p, int period) {
    uint64_t k = 0;
    for (int b = 0; b < I.K; b++) {
      k = k * 64ull + (uint64_t)(I.w[p * I.K + b] % period);
    }
    return k;
  };

  unordered_map<uint64_t, int> qvar, f0, f1, f2;
  // Build Q for each realized mod-P2 vector
  for (int p = 0; p < I.P; p++) {
    uint64_t k2 = key_of(p, P2);
    if (!qvar.count(k2)) {
      vector<int> act;
      // evaluate using residues: C(w mod P2, e) mod 2 == C(w,e) mod 2 for e<=d
      vector<int> res(I.K);
      for (int b = 0; b < I.K; b++) res[b] = I.w[p * I.K + b] % P2;
      for (int m = 0; m < I.M; m++) {
        int v2 = 1;
        for (int b = 0; b < I.K; b++) v2 &= C2[res[b]][I.mon[m][b]];
        if (v2) act.push_back(Q[m]);
      }
      qvar[k2] = xor_chain(cnf, act);
    }
    uint64_t k3 = key_of(p, P3);
    if (!f0.count(k3)) {
      vector<int> res(I.K);
      for (int b = 0; b < I.K; b++) res[b] = I.w[p * I.K + b] % P3;
      int s0 = cnf.new_var(), s1 = cnf.new_var(), s2 = cnf.new_var();
      cnf.add({s0});
      cnf.add({-s1});
      cnf.add({-s2});
      for (int m = 0; m < I.M; m++) {
        int v3 = 1;
        for (int b = 0; b < I.K; b++) v3 = (v3 * C3[res[b]][I.mon[m][b]]) % 3;
        if (!v3) continue;
        int n0, n1, n2;
        add_scaled(cnf, s0, s1, s2, FC[m][0], FC[m][1], FC[m][2], v3, n0, n1, n2);
        s0 = n0;
        s1 = n1;
        s2 = n2;
      }
      f0[k3] = s0;
      f1[k3] = s1;
      f2[k3] = s2;
    }
  }

  for (int p = 0; p < I.P; p++) {
    if (origin_point(I, p)) continue;
    int qv = qvar[key_of(p, P2)];
    int z = f0[key_of(p, P3)];
    // q=1 OR F!=0  <=>  qv OR NOT z
    cnf.add2(qv, -z);
  }

  string cnf_path = "/tmp/wave42a_" + tag + ".cnf";
  write_cnf(cnf_path, cnf);
  fprintf(stderr, "SAT encode tag=%s vars=%d clauses=%zu P=%d M=%d\n", tag.c_str(),
          cnf.nvars, cnf.cls.size(), I.P, I.M);
  SatResult sr = run_solver(cnf_path, timeout_s);
  if (sr.status == "SAT") {
    // decode later by caller using Q/FC maps? We didn't persist maps.
    // Re-encode is wasteful; instead decode by replaying the same var order.
  }
  // Persist maps via a side channel: rebuild decode by repeating allocation order.
  // Easier: store Q and FC ids by reconstructing nvars order identically.
  sr.model.resize(max((int)sr.model.size(), cnf.nvars + 1), 0);
  // Attach coefficient extraction through a second pass identical to encoding.
  // We'll decode here and stash into model using negative convention? 
  // Simpler: write a decode file.
  if (sr.status == "SAT") {
    ofstream dec("/tmp/wave42a_" + tag + ".sol");
    for (int m = 0; m < I.M; m++) dec << (sr.model[Q[m]] ? 1 : 0) << " ";
    dec << "\n";
    for (int m = 0; m < I.M; m++) {
      int v = sr.model[FC[m][1]] ? 1 : (sr.model[FC[m][2]] ? 2 : 0);
      dec << v << " ";
    }
    dec << "\n";
  }
  return sr;
}

static bool load_sat_sol(const string& tag, int M, vector<uint8_t>& q, vector<uint8_t>& f) {
  ifstream in("/tmp/wave42a_" + tag + ".sol");
  if (!in) return false;
  q.assign(M, 0);
  f.assign(M, 0);
  for (int m = 0; m < M; m++) {
    int x;
    in >> x;
    q[m] = (uint8_t)x;
  }
  for (int m = 0; m < M; m++) {
    int x;
    in >> x;
    f[m] = (uint8_t)x;
  }
  return true;
}

static void usage() {
  fprintf(stderr,
          "usage:\n"
          "  engine sym DMAX\n"
          "  engine search D STARTS ITERS n1 [n2 ...]\n"
          "  engine sat D TIMEOUT n1 [n2 ...]\n"
          "  engine scan2 D N TIMEOUT\n"
          "  engine pad D MAXM STARTS ITERS\n");
}

int main(int argc, char** argv) {
  init_binom();
  if (argc < 2) {
    usage();
    return 2;
  }
  string cmd = argv[1];
  if (cmd == "sym") {
    int dmax = argc > 2 ? atoi(argv[2]) : 10;
    cmd_sym(dmax);
    return 0;
  }
  if (cmd == "search") {
    if (argc < 6) {
      usage();
      return 2;
    }
    int d = atoi(argv[2]), starts = atoi(argv[3]), iters = atoi(argv[4]);
    vector<int> blocks;
    for (int i = 5; i < argc; i++) blocks.push_back(atoi(argv[i]));
    int N = 0;
    for (int b : blocks) N += b;
    Inst I = make_inst(d, blocks);
    fprintf(stderr, "search d=%d blocks=", d);
    for (int b : blocks) fprintf(stderr, "%d ", b);
    fprintf(stderr, "N=%d P=%d M=%d\n", N, I.P, I.M);
    vector<pair<vector<int>, vector<int>>> seeds;
    const vector<pair<vector<int>, vector<int>>>* sp = nullptr;
    if (!blocks.empty() && d <= 10) {
      seeds = symmetric_seeds(d, blocks.back());
      sp = &seeds;
      fprintf(stderr, "seeds=%zu\n", seeds.size());
    }
    SearchOut so = local_search(I, starts, iters, 42 + d + N, sp);
    printf("SEARCH d=%d N=%d best_bad=%d found=%d M=%d P=%d\n", d, N, so.best_bad,
           so.found, I.M, I.P);
    if (so.found) {
      int bad = eval_bad(I, so.q, so.f);
      printf("RECHECK bad=%d\n", bad);
      string path = "witness_found.json";
      write_witness(path, I, so.q, so.f, "engine local search");
      printf("WROTE %s\n", path.c_str());
    }
    return so.found ? 0 : 1;
  }
  if (cmd == "sat") {
    if (argc < 5) {
      usage();
      return 2;
    }
    int d = atoi(argv[2]), timeout = atoi(argv[3]);
    vector<int> blocks;
    for (int i = 4; i < argc; i++) blocks.push_back(atoi(argv[i]));
    int N = 0;
    for (int b : blocks) N += b;
    // Period obstruction: a block of size >= lcm(P2,P3) repeats the origin.
    int P2 = period2(d), P3 = period3(d);
    int L = P2 / std::gcd(P2, P3) * P3;
    for (int b : blocks) {
      if (b >= L) {
        printf("SAT d=%d N=%d status=UNSAT reason=period_obstruction L=%d block=%d\n", d,
               N, L, b);
        return 0;
      }
    }
    Inst I = make_inst(d, blocks);
    string tag = "d" + to_string(d) + "_N" + to_string(N) + "_k" + to_string((int)blocks.size());
    for (int b : blocks) tag += "_" + to_string(b);
    SatResult sr = sat_solve(I, timeout, tag);
    printf("SAT d=%d N=%d status=%s M=%d P=%d\n", d, N, sr.status.c_str(), I.M, I.P);
    if (sr.status == "SAT") {
      vector<uint8_t> q, f;
      if (!load_sat_sol(tag, I.M, q, f)) {
        fprintf(stderr, "missing solution file\n");
        return 2;
      }
      int bad = eval_bad(I, q, f);
      printf("RECHECK bad=%d\n", bad);
      write_witness("witness_found.json", I, q, f, "engine cadical");
      return bad == 0 ? 0 : 2;
    }
    return sr.status == "UNSAT" ? 0 : 3;
  }
  if (cmd == "scan2") {
    if (argc < 5) {
      usage();
      return 2;
    }
    int d = atoi(argv[2]), N = atoi(argv[3]), timeout = atoi(argv[4]);
    int sat = 0, unsat = 0, unk = 0;
    for (int n1 = 1; n1 <= N / 2; n1++) {
      int n2 = N - n1;
      Inst I = make_inst(d, {n1, n2});
      string tag = "scan_d" + to_string(d) + "_" + to_string(n1) + "_" + to_string(n2);
      SatResult sr = sat_solve(I, timeout, tag);
      printf("SCAN2 d=%d split=(%d,%d) status=%s\n", d, n1, n2, sr.status.c_str());
      fflush(stdout);
      if (sr.status == "SAT") {
        sat++;
        vector<uint8_t> q, f;
        load_sat_sol(tag, I.M, q, f);
        write_witness("witness_found.json", I, q, f, "engine scan2");
      } else if (sr.status == "UNSAT")
        unsat++;
      else
        unk++;
    }
    printf("SCAN2_SUMMARY d=%d N=%d sat=%d unsat=%d unknown=%d\n", d, N, sat, unsat, unk);
    return 0;
  }
  if (cmd == "pad") {
    if (argc < 6) {
      usage();
      return 2;
    }
    int d = atoi(argv[2]), maxm = atoi(argv[3]), starts = atoi(argv[4]),
        iters = atoi(argv[5]);
    // symmetric length
    int W = 0;
    {
      // reuse exhaustive quickly for d<=10
      int ftot = 1;
      for (int i = 0; i < d; i++) ftot *= 3;
      for (int qm = 0; qm < (1 << d); qm++) {
        vector<int> q(d + 1, 0);
        for (int k = 1; k <= d; k++) q[k] = (qm >> (k - 1)) & 1;
        for (int fc = 0; fc < ftot; fc++) {
          vector<int> f(d + 1, 0);
          int x = fc;
          for (int k = 1; k <= d; k++) {
            f[k] = x % 3;
            x /= 3;
          }
          W = max(W, cover_len_sym(q, f, d));
        }
      }
    }
    printf("PAD d=%d Wsym=%d\n", d, W);
    int bestN = W;
    for (int m = 1; m <= maxm; m++) {
      Inst I = make_inst(d, {m, W});
      auto seeds = symmetric_seeds(d, W);
      SearchOut so = local_search(I, starts, iters, 7 + 13 * d + m, &seeds);
      printf("PAD d=%d m=%d N=%d best_bad=%d found=%d\n", d, m, m + W, so.best_bad,
             so.found);
      fflush(stdout);
      if (so.found) {
        bestN = m + W;
        write_witness("witness_found.json", I, so.q, so.f, "engine pad");
      }
    }
    printf("PAD_BEST d=%d N=%d\n", d, bestN);
    return 0;
  }
  usage();
  return 2;
}
