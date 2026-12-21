// Profile insertion: binary left vectors and right vectors over {2,5},
// plus a few nearby asymmetric alphabets. Starts from a stored family.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <vector>
using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

static bool load_txt(const string &path, int &m, vector<vector<int>> &U,
                     vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "r");
  if (!f) return false;
  int M;
  if (fscanf(f, "%d %d", &m, &M) != 2) {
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

static void save_txt(const string &path, int m, const vector<vector<int>> &U,
                     const vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "w");
  fprintf(f, "%d %d\n", m, (int)U.size());
  for (auto &u : U) {
    for (int x : u) fprintf(f, "%d ", x);
    fprintf(f, "\n");
  }
  for (auto &v : V) {
    for (int x : v) fprintf(f, "%d ", x);
    fprintf(f, "\n");
  }
  fclose(f);
}

static int ip(const vector<int> &a, const vector<int> &b) {
  int s = 0;
  for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
  return mod6(s);
}

static bool insert_pair(vector<vector<int>> &U, vector<vector<int>> &V,
                        const vector<int> &u, const vector<int> &v) {
  if (ip(u, v) != 0) return false;
  for (size_t i = 0; i < U.size(); ++i) {
    if (ip(U[i], v) == 0 || ip(u, V[i]) == 0) return false;
    if (U[i] == u || V[i] == v) return false;
  }
  U.push_back(u);
  V.push_back(v);
  return true;
}

static void decode_alpha(uint32_t code, int m, const vector<int> &alph,
                         vector<int> &x) {
  int A = (int)alph.size();
  x.assign(m, 0);
  for (int i = m - 1; i >= 0; --i) {
    x[i] = alph[code % A];
    code /= A;
  }
}

static uint32_t powA(int A, int m) {
  uint32_t z = 1;
  for (int i = 0; i < m; ++i) z *= (uint32_t)A;
  return z;
}

static int scan_profile(int m, vector<vector<int>> &U, vector<vector<int>> &V,
                        const vector<int> &alphU, const vector<int> &alphV) {
  uint32_t NU = powA((int)alphU.size(), m);
  uint32_t NV = powA((int)alphV.size(), m);
  if (NU > 400000 || NV > 400000) {
    printf("SKIP profile too large NU=%u NV=%u\n", NU, NV);
    return 0;
  }
  // Candidate right vectors that miss every existing left vector.
  vector<vector<int>> candV;
  vector<int> v(m), u(m);
  for (uint32_t cv = 0; cv < NV && !timed_out(); ++cv) {
    decode_alpha(cv, m, alphV, v);
    bool ok = true;
    for (auto &uu : U)
      if (ip(uu, v) == 0) {
        ok = false;
        break;
      }
    if (ok) candV.push_back(v);
  }
  printf("CAND_V %zu of %u\n", candV.size(), NV);
  fflush(stdout);
  int added = 0;
  for (uint32_t cu = 0; cu < NU && !timed_out(); ++cu) {
    decode_alpha(cu, m, alphU, u);
    bool used = false;
    for (auto &uu : U)
      if (uu == u) {
        used = true;
        break;
      }
    if (used) continue;
    bool hits = false;
    for (auto &vv : V)
      if (ip(u, vv) == 0) {
        hits = true;
        break;
      }
    if (hits) continue;
    for (auto &vv : candV) {
      if (insert_pair(U, V, u, vv)) {
        ++added;
        printf("ADD M=%d\n", (int)U.size());
        fflush(stdout);
        // refresh candidate rights against the new left vector
        vector<vector<int>> nxt;
        for (auto &cv : candV)
          if (ip(u, cv) != 0) nxt.push_back(cv);
        candV.swap(nxt);
        break;
      }
    }
  }
  return added;
}

int main(int argc, char **argv) {
  int budget_ms = 150000;
  string in = "experiments/wave37a/seed_m17.txt.out";
  string out = "experiments/wave37a/best_m17.txt";
  if (argc > 1) in = argv[1];
  if (argc > 2) out = argv[2];
  if (argc > 3) budget_ms = atoi(argv[3]);
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(budget_ms);

  int m;
  vector<vector<int>> U, V;
  if (!load_txt(in, m, U, V)) {
    fprintf(stderr, "load failed\n");
    return 1;
  }
  printf("PROFILE_INSERT start m=%d M=%d\n", m, (int)U.size());

  vector<pair<vector<int>, vector<int>>> profiles = {
      {{0, 1}, {2, 5}}, {{0, 1}, {1, 5}}, {{0, 1}, {2, 4}},
      {{0, 1}, {1, 2}}, {{0, 1}, {0, 5}}, {{0, 1}, {4, 5}},
      {{0, 2}, {1, 5}}, {{1, 2}, {2, 5}}, {{0, 1}, {2, 3}},
  };
  int start = (int)U.size();
  for (auto &pr : profiles) {
    if (timed_out()) break;
    int added = scan_profile(m, U, V, pr.first, pr.second);
    printf("PROFILE added=%d M=%d\n", added, (int)U.size());
    fflush(stdout);
  }
  // One extra pass of the successful alphabet, in case new pairs unlock more.
  if (!timed_out()) {
    int added = scan_profile(m, U, V, {0, 1}, {2, 5});
    printf("PROFILE_REPEAT added=%d M=%d\n", added, (int)U.size());
  }
  save_txt(out, m, U, V);
  printf("PROFILE_INSERT done start=%d M=%d\n", start, (int)U.size());
  return 0;
}
