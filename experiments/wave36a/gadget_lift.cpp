// Extract residue-restricted subfamilies and apply the bilinear gadget
// g(a,b) = a + b + c*a*b. Dimension of one lift is m1+m2+m1*m2.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <random>
#include <string>
#include <vector>

using namespace std;

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

static bool load_family(const string &path, int &m, vector<vector<int>> &U,
                        vector<vector<int>> &V) {
  ifstream f(path);
  if (!f) return false;
  int M;
  string tag;
  if (!(f >> m >> M >> tag)) return false;
  U.assign(M, vector<int>(m));
  V.assign(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (!(f >> U[i][k])) return false;
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (!(f >> V[i][k])) return false;
  return true;
}

static void write_family(const string &path, int m, const vector<vector<int>> &U,
                         const vector<vector<int>> &V, const string &tag) {
  ofstream f(path);
  f << m << " " << U.size() << " " << tag << "\n";
  for (auto &u : U)
    for (int i = 0; i < m; ++i) f << u[i] << (i + 1 == m ? '\n' : ' ');
  for (auto &v : V)
    for (int i = 0; i < m; ++i) f << v[i] << (i + 1 == m ? '\n' : ' ');
}

static int ip(const vector<int> &u, const vector<int> &v) {
  int s = 0;
  for (size_t k = 0; k < u.size(); ++k) s += u[k] * v[k];
  return mod6(s);
}

static bool family_mv(const vector<vector<int>> &U, const vector<vector<int>> &V) {
  int M = (int)U.size();
  if (!M) return false;
  for (int i = 0; i < M; ++i) {
    if (ip(U[i], V[i]) != 0) return false;
    for (int j = 0; j < M; ++j) {
      if (i == j) continue;
      if (ip(U[i], V[j]) == 0) return false;
    }
  }
  return true;
}

static vector<int> greedy_subset(const vector<vector<int>> &U,
                                 const vector<vector<int>> &V, int mask) {
  int M = (int)U.size();
  vector<int> order(M);
  for (int i = 0; i < M; ++i) order[i] = i;
  // deterministic greedy, then a few random restarts recorded by caller
  vector<int> best;
  auto try_order = [&](const vector<int> &ord) {
    vector<int> take;
    for (int idx : ord) {
      bool ok = true;
      for (int j : take) {
        int r1 = ip(U[idx], V[j]);
        int r2 = ip(U[j], V[idx]);
        if (r1 == 0 || r2 == 0 || ((mask >> r1) & 1) == 0 ||
            ((mask >> r2) & 1) == 0) {
          ok = false;
          break;
        }
      }
      if (ok) take.push_back(idx);
    }
    if (take.size() > best.size()) best.swap(take);
  };
  try_order(order);
  mt19937 rng(123);
  for (int t = 0; t < 40; ++t) {
    shuffle(order.begin(), order.end(), rng);
    try_order(order);
  }
  return best;
}

static void gadget_lift(const vector<vector<int>> &U1, const vector<vector<int>> &V1,
                        const vector<vector<int>> &U2, const vector<vector<int>> &V2,
                        int c, vector<vector<int>> &U, vector<vector<int>> &V) {
  int m1 = (int)U1[0].size(), m2 = (int)U2[0].size();
  U.clear();
  V.clear();
  for (size_t i = 0; i < U1.size(); ++i) {
    for (size_t p = 0; p < U2.size(); ++p) {
      vector<int> u, v;
      u.insert(u.end(), U1[i].begin(), U1[i].end());
      v.insert(v.end(), V1[i].begin(), V1[i].end());
      u.insert(u.end(), U2[p].begin(), U2[p].end());
      v.insert(v.end(), V2[p].begin(), V2[p].end());
      for (int a = 0; a < m1; ++a)
        for (int b = 0; b < m2; ++b) {
          u.push_back(mod6(U1[i][a] * U2[p][b]));
          v.push_back(mod6(c * V1[i][a] * V2[p][b]));
        }
      U.push_back(move(u));
      V.push_back(move(v));
    }
  }
}

static void report_residues(const vector<vector<int>> &U,
                            const vector<vector<int>> &V) {
  int mask = 0;
  for (size_t i = 0; i < U.size(); ++i)
    for (size_t j = 0; j < U.size(); ++j)
      if (i != j) mask |= 1 << ip(U[i], V[j]);
  printf(" residues");
  for (int r = 1; r < 6; ++r)
    if (mask & (1 << r)) printf(" %d", r);
  printf("\n");
}

int main(int argc, char **argv) {
  string seed = argc > 1 ? argv[1] : "experiments/wave36a/out/seed_m6_M124.txt";
  string outdir = argc > 2 ? argv[2] : "experiments/wave36a/out";
  int m;
  vector<vector<int>> U, V;
  if (!load_family(seed, m, U, V) || !family_mv(U, V)) {
    printf("SEED_FAIL\n");
    return 1;
  }
  printf("SEED m=%d M=%zu", m, U.size());
  report_residues(U, V);

  struct Cand {
    int c, mask;
    const char *name;
  } cands[] = {{1, 46, "S1235_c1"}, {3, 58, "S1345_c3"}, {0, 6, "S12_concat"}};

  for (auto cand : cands) {
    auto idx = greedy_subset(U, V, cand.mask);
    vector<vector<int>> SU, SV;
    for (int i : idx) {
      SU.push_back(U[i]);
      SV.push_back(V[i]);
    }
    bool mv = family_mv(SU, SV);
    printf("SUBSET %s M=%zu mv=%d", cand.name, SU.size(), mv ? 1 : 0);
    if (mv) report_residues(SU, SV);
    else printf("\n");
    if (!mv || SU.size() < 2) continue;
    write_family(outdir + "/subset_" + cand.name + ".txt", m, SU, SV, cand.name);

    vector<vector<int>> LU, LV;
    if (cand.c == 0 && cand.mask == 6) {
      // concatenation tensor, valid for S={1,2}
      for (size_t i = 0; i < SU.size(); ++i)
        for (size_t p = 0; p < SU.size(); ++p) {
          auto u = SU[i], v = SV[i];
          u.insert(u.end(), SU[p].begin(), SU[p].end());
          v.insert(v.end(), SV[p].begin(), SV[p].end());
          LU.push_back(move(u));
          LV.push_back(move(v));
        }
    } else {
      gadget_lift(SU, SV, SU, SV, cand.c, LU, LV);
    }
    bool lok = family_mv(LU, LV);
    int lm = LU.empty() ? 0 : (int)LU[0].size();
    printf("LIFT %s M=%zu m=%d mv=%d\n", cand.name, LU.size(), lm, lok ? 1 : 0);
    if (lok)
      write_family(outdir + "/lift_" + cand.name + ".txt", lm, LU, LV, cand.name);
  }
  printf("GADGET_LIFT_DONE\n");
  return 0;
}
