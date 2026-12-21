// Standalone verifier. Reloads raw vectors and checks every ordered inner
// product modulo 6. Does not call the search program.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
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
  if (fscanf(f, "%d %d", &m, &M) != 2) {
    fclose(f);
    return false;
  }
  U.assign(M, vector<int>(m));
  V.assign(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &U[i][k]) != 1 || U[i][k] < 0 || U[i][k] > 5) {
        fclose(f);
        return false;
      }
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &V[i][k]) != 1 || V[i][k] < 0 || V[i][k] > 5) {
        fclose(f);
        return false;
      }
  fclose(f);
  return true;
}

static bool is_mv(int m, const vector<vector<int>> &U, const vector<vector<int>> &V) {
  int M = (int)U.size();
  for (int i = 0; i < M; ++i) {
    for (int j = 0; j < M; ++j) {
      int s = 0;
      for (int k = 0; k < m; ++k) s += U[i][k] * V[j][k];
      s = mod6(s);
      if (i == j) {
        if (s != 0) return false;
      } else if (s == 0) {
        return false;
      }
    }
  }
  return true;
}

static int standing(int m) {
  switch (m) {
    case 17:
      return 8244;
    case 18:
      return 9846;
    case 20:
      return 19114;
    case 24:
      return 45357;
    default:
      return -1;
  }
}

int main(int argc, char **argv) {
  if (argc < 2) {
    fprintf(stderr, "usage: verify family.txt...\n");
    return 1;
  }
  bool all_ok = true;
  bool capture = false;
  for (int a = 1; a < argc; ++a) {
    int m;
    vector<vector<int>> U, V;
    if (!load_family(argv[a], m, U, V)) {
      printf("LOAD_FAIL %s\n", argv[a]);
      all_ok = false;
      continue;
    }
    bool ok = is_mv(m, U, V);
    printf("%s m=%d M=%zu %s\n", argv[a], m, U.size(), ok ? "OK" : "FAIL");
    if (!ok) all_ok = false;
    int base = standing(m);
    if (base >= 0 && (int)U.size() > base) capture = true;

    // One-coordinate tamper of the first left vector.
    vector<vector<int>> TU = U, TV = V;
    TU[0][0] = (TU[0][0] + 1) % 6;
    bool tamper_still_mv = is_mv(m, TU, TV);
    if (tamper_still_mv) {
      printf("TAMPER_SURVIVED %s\n", argv[a]);
      all_ok = false;
    } else {
      printf("TAMPER_REJECTED %s\n", argv[a]);
    }
  }
  printf("%s\n", all_ok ? "VERIFIED" : "FAILED");
  if (all_ok) printf("TAMPER_REJECTED\n");
  printf("CAPTURE %s\n", capture ? "yes" : "no");
  return all_ok ? 0 : 1;
}
