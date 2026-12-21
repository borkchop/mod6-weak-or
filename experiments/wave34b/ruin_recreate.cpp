// Stabilizer-broken ruin-and-recreate on a stored matching-vector family.
// Compile: g++ -O3 -march=native -std=c++17 ruin_recreate.cpp -o ruin_recreate
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

static int ip(const vector<int> &u, const vector<int> &v) {
  int s = 0;
  for (size_t i = 0; i < u.size(); ++i) s += u[i] * v[i];
  return mod6(s);
}

static bool load_family(const string &path, int &m, vector<vector<int>> &U,
                        vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "r");
  if (!f) return false;
  int M;
  char tag[64];
  if (fscanf(f, "%d %d %63s", &m, &M, tag) != 3) {
    fclose(f);
    return false;
  }
  U.assign(M, vector<int>(m));
  V.assign(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &U[i][k]) != 1) {
        fclose(f);
        return false;
      }
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &V[i][k]) != 1) {
        fclose(f);
        return false;
      }
  fclose(f);
  return true;
}

static void write_family(const string &path, int m, const vector<vector<int>> &U,
                         const vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "w");
  fprintf(f, "%d %d ruin\n", m, (int)U.size());
  for (auto &u : U) {
    for (int i = 0; i < m; ++i) fprintf(f, "%d%c", u[i], i + 1 == m ? '\n' : ' ');
  }
  for (auto &v : V) {
    for (int i = 0; i < m; ++i) fprintf(f, "%d%c", v[i], i + 1 == m ? '\n' : ' ');
  }
  fclose(f);
}

static bool compatible(const vector<vector<int>> &U, const vector<vector<int>> &V,
                       const vector<int> &u, const vector<int> &v) {
  if (ip(u, v) != 0) return false;
  for (size_t i = 0; i < U.size(); ++i) {
    if (ip(u, V[i]) == 0 || ip(U[i], v) == 0) return false;
    if (U[i] == u || V[i] == v) return false;
  }
  return true;
}

static string enc(const vector<int> &a) {
  string s(a.size(), '0');
  for (size_t i = 0; i < a.size(); ++i) s[i] = char('0' + a[i]);
  return s;
}

// Candidate isotropic pairs: one- and two-coordinate perturbations of existing
// pairs, plus constant-background marks of support at most 2.
static void build_candidates(int m, const vector<vector<int>> &U,
                             const vector<vector<int>> &V,
                             vector<pair<vector<int>, vector<int>>> &C,
                             int cap) {
  unordered_set<string> seen;
  auto push = [&](vector<int> u, vector<int> v) {
    if ((int)C.size() >= cap) return;
    if (ip(u, v) != 0) return;
    string key = enc(u) + "|" + enc(v);
    if (!seen.insert(key).second) return;
    C.push_back({move(u), move(v)});
  };

  int M = (int)U.size();
  int step = max(1, M / 400);
  for (int i = 0; i < M && (int)C.size() < cap; i += step) {
    for (int p = 0; p < m; ++p)
      for (int du = 0; du < 6; ++du)
        for (int dv = 0; dv < 6; ++dv) {
          if (du == 0 && dv == 0) continue;
          auto u = U[i], v = V[i];
          u[p] = mod6(u[p] + du);
          v[p] = mod6(v[p] + dv);
          push(u, v);
        }
  }
  for (int a = 0; a < 6; ++a)
    for (int b = 0; b < 6; ++b)
      for (int p = 0; p < m; ++p)
        for (int x = 0; x < 6; ++x)
          for (int y = 0; y < 6; ++y) {
            vector<int> u(m, a), v(m, b);
            u[p] = x;
            v[p] = y;
            push(u, v);
          }
  for (int a = 0; a < 6 && (int)C.size() < cap; ++a)
    for (int b = 0; b < 6; ++b)
      for (int p = 0; p < m; ++p)
        for (int q = p + 1; q < m; ++q)
          for (int x1 = 1; x1 < 6; ++x1)
            for (int y1 = 1; y1 < 6; ++y1) {
              vector<int> u(m, a), v(m, b);
              u[p] = mod6(a + x1);
              v[p] = mod6(b + y1);
              u[q] = mod6(a + 1);
              v[q] = mod6(b + 1);
              push(u, v);
            }
}

static int greedy_insert(vector<vector<int>> &U, vector<vector<int>> &V,
                         const vector<pair<vector<int>, vector<int>>> &C) {
  int added = 0;
  for (const auto &c : C) {
    if (timed_out()) break;
    if (compatible(U, V, c.first, c.second)) {
      U.push_back(c.first);
      V.push_back(c.second);
      ++added;
    }
  }
  return added;
}

int main(int argc, char **argv) {
  string seed = argc > 1 ? argv[1] : "";
  string out = argc > 2 ? argv[2] : "ruin_out.txt";
  int time_ms = argc > 3 ? atoi(argv[3]) : 150000;
  int rounds = argc > 4 ? atoi(argv[4]) : 40;
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(time_ms);

  int m = 0;
  vector<vector<int>> U, V;
  if (!load_family(seed, m, U, V)) {
    fprintf(stderr, "failed to load %s\n", seed.c_str());
    return 1;
  }
  int startM = (int)U.size();
  vector<pair<vector<int>, vector<int>>> C;
  build_candidates(m, U, V, C, 250000);
  printf("SEED m=%d M=%d candidates=%zu\n", m, startM, C.size());

  int added0 = greedy_insert(U, V, C);
  printf("INSERT added=%d M=%zu\n", added0, U.size());

  mt19937 rng(34 + m);
  vector<vector<int>> bestU = U, bestV = V;
  for (int r = 0; r < rounds && !timed_out(); ++r) {
    auto Ur = bestU, Vr = bestV;
    int drop = 1 + (rng() % 8);
    for (int d = 0; d < drop && !Ur.empty(); ++d) {
      int i = rng() % Ur.size();
      Ur.erase(Ur.begin() + i);
      Vr.erase(Vr.begin() + i);
    }
    shuffle(C.begin(), C.end(), rng);
    greedy_insert(Ur, Vr, C);
    if (Ur.size() > bestU.size()) {
      bestU.swap(Ur);
      bestV.swap(Vr);
      printf("RUIN round=%d M=%zu\n", r, bestU.size());
    }
  }
  printf("BEST m=%d start=%d final=%zu gain=%d timeout=%d\n", m, startM,
         bestU.size(), (int)bestU.size() - startM, timed_out() ? 1 : 0);
  if ((int)bestU.size() > startM) write_family(out, m, bestU, bestV);
  return 0;
}
