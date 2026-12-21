// Insertion search against a seed matching-vector family.
// For m <= 8 the left vectors are scanned exhaustively; larger m uses samples.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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

static int ip(const vector<int> &a, const vector<int> &b) {
  int s = 0;
  for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
  return mod6(s);
}

static bool left_ok(const vector<vector<int>> &V, const vector<int> &u) {
  for (const auto &v : V)
    if (ip(u, v) == 0) return false;
  return true;
}

static bool right_ok(const vector<vector<int>> &U, const vector<int> &v) {
  for (const auto &u : U)
    if (ip(u, v) == 0) return false;
  return true;
}

static bool used_left(const vector<vector<int>> &U, const vector<int> &u) {
  for (const auto &x : U)
    if (x == u) return true;
  return false;
}
static bool used_right(const vector<vector<int>> &V, const vector<int> &v) {
  for (const auto &x : V)
    if (x == v) return true;
  return false;
}

static void decode(int code, int m, vector<int> &x) {
  x.assign(m, 0);
  for (int i = m - 1; i >= 0; --i) {
    x[i] = code % 6;
    code /= 6;
  }
}

static void write_family(const string &path, int m, const vector<vector<int>> &U,
                         const vector<vector<int>> &V) {
  FILE *f = fopen(path.c_str(), "w");
  fprintf(f, "%d %d insert\n", m, (int)U.size());
  for (auto &row : U) {
    for (int i = 0; i < m; ++i)
      fprintf(f, "%d%c", row[i], i + 1 == m ? '\n' : ' ');
  }
  for (auto &row : V) {
    for (int i = 0; i < m; ++i)
      fprintf(f, "%d%c", row[i], i + 1 == m ? '\n' : ' ');
  }
  fclose(f);
}

int main(int argc, char **argv) {
  if (argc < 3) {
    fprintf(stderr, "usage: insert family.txt out.txt [samples]\n");
    return 2;
  }
  int m;
  vector<vector<int>> U, V;
  if (!load_family(argv[1], m, U, V)) {
    fprintf(stderr, "load failed\n");
    return 1;
  }
  int start = (int)U.size();
  int added = 0;
  int left_candidates = 0;
  if (m <= 8) {
    int N = 1;
    for (int i = 0; i < m; ++i) N *= 6;
    vector<int> u, v;
    for (int cu = 0; cu < N; ++cu) {
      decode(cu, m, u);
      if (used_left(U, u) || !left_ok(V, u)) continue;
      ++left_candidates;
      for (int cv = 0; cv < N; ++cv) {
        decode(cv, m, v);
        if (used_right(V, v)) continue;
        if (ip(u, v) != 0) continue;
        if (!right_ok(U, v)) continue;
        U.push_back(u);
        V.push_back(v);
        ++added;
        printf("INSERT m=%d newM=%zu\n", m, U.size());
        break;
      }
    }
  } else {
    mt19937 rng(99 + m);
    int trials = argc > 3 ? atoi(argv[3]) : 3000000;
    vector<int> u(m), v(m);
    for (int t = 0; t < trials; ++t) {
      for (int k = 0; k < m; ++k) u[k] = rng() % 6;
      if (used_left(U, u) || !left_ok(V, u)) continue;
      ++left_candidates;
      bool got = false;
      for (int s = 0; s < 4000 && !got; ++s) {
        for (int k = 0; k < m; ++k) v[k] = rng() % 6;
        // repair isotropy on coordinate 0 when possible
        int d = ip(u, v);
        if (d != 0) {
          bool fixed = false;
          for (int x = 0; x < 6; ++x) {
            v[0] = x;
            if (ip(u, v) == 0) {
              fixed = true;
              break;
            }
          }
          if (!fixed) continue;
        }
        if (used_right(V, v) || !right_ok(U, v)) continue;
        U.push_back(u);
        V.push_back(v);
        ++added;
        got = true;
        printf("INSERT m=%d newM=%zu\n", m, U.size());
      }
    }
  }
  printf("INSERT_DONE m=%d start=%d left_candidates=%d added=%d final=%zu\n", m,
         start, left_candidates, added, U.size());
  write_family(argv[2], m, U, V);
  return 0;
}
