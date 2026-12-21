// Focused insertion / ruin search around a seed family at small dimension.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>
using namespace std;

static int mod6(int x) {
  x %= 6;
  if (x < 0) x += 6;
  return x;
}
static int ip(const vector<int> &u, const vector<int> &v) {
  int s = 0;
  for (size_t i = 0; i < u.size(); ++i) s += u[i] * v[i];
  return mod6(s);
}
static bool load(const string &path, int &m, vector<vector<int>> &U,
                 vector<vector<int>> &V) {
  ifstream in(path);
  int M;
  if (!(in >> m >> M)) return false;
  U.assign(M, vector<int>(m));
  V.assign(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) in >> U[i][k];
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) in >> V[i][k];
  return true;
}
static void save(const string &path, int m, const vector<vector<int>> &U,
                 const vector<vector<int>> &V) {
  ofstream out(path);
  out << m << " " << U.size() << "\n";
  for (auto &u : U) {
    for (int k = 0; k < m; ++k) out << u[k] << (k + 1 == m ? '\n' : ' ');
  }
  for (auto &v : V) {
    for (int k = 0; k < m; ++k) out << v[k] << (k + 1 == m ? '\n' : ' ');
  }
}
static bool can_add(const vector<vector<int>> &U, const vector<vector<int>> &V,
                    const vector<int> &u, const vector<int> &v) {
  if (ip(u, v) != 0) return false;
  for (size_t i = 0; i < U.size(); ++i) {
    if (ip(u, V[i]) == 0 || ip(U[i], v) == 0) return false;
  }
  return true;
}
static int Npow(int m) {
  int N = 1;
  for (int i = 0; i < m; ++i) N *= 6;
  return N;
}
static vector<int> decode(int x, int m) {
  vector<int> u(m);
  for (int i = 0; i < m; ++i) {
    u[i] = x % 6;
    x /= 6;
  }
  return u;
}

int main(int argc, char **argv) {
  string seed = argv[1];
  string outp = argv[2];
  int m;
  vector<vector<int>> U, V;
  if (!load(seed, m, U, V)) return 1;
  int N = Npow(m);
  mt19937 rng(20261221);
  int start = (int)U.size();
  cout << "seed M=" << start << " m=" << m << "\n";

  // exhaustive insertion of one extra pair: scan all u that survive partner test
  int added = 0;
  for (int ui = 0; ui < N; ++ui) {
    auto u = decode(ui, m);
    bool uok = true;
    for (auto &vj : V)
      if (ip(u, vj) == 0) {
        uok = false;
        break;
      }
    if (!uok) continue;
    for (int vi = 0; vi < N; ++vi) {
      auto v = decode(vi, m);
      if (can_add(U, V, u, v)) {
        U.push_back(u);
        V.push_back(v);
        ++added;
        cout << "inserted pair, M=" << U.size() << "\n";
        break;
      }
    }
  }
  cout << "after exhaustive insert M=" << U.size() << " added=" << added << "\n";

  // ruin and recreate
  vector<vector<int>> bestU = U, bestV = V;
  for (int r = 0; r < 80; ++r) {
    auto UU = bestU, VV = bestV;
    int kill = 1 + rng() % 8;
    for (int k = 0; k < kill && !UU.empty(); ++k) {
      int i = rng() % UU.size();
      UU.erase(UU.begin() + i);
      VV.erase(VV.begin() + i);
    }
    for (int t = 0; t < 20000; ++t) {
      auto u = decode(rng() % N, m);
      bool uok = true;
      for (auto &vj : VV)
        if (ip(u, vj) == 0) {
          uok = false;
          break;
        }
      if (!uok) continue;
      for (int s = 0; s < 80; ++s) {
        auto v = decode(rng() % N, m);
        if (can_add(UU, VV, u, v)) {
          UU.push_back(u);
          VV.push_back(v);
          break;
        }
      }
    }
    if (UU.size() > bestU.size()) {
      bestU.swap(UU);
      bestV.swap(VV);
      cout << "ruin improved M=" << bestU.size() << "\n";
    }
  }
  save(outp, m, bestU, bestV);
  cout << "FINAL m=" << m << " M=" << bestU.size() << "\n";
  return 0;
}
