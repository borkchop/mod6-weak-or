// Independent exhaustive inner-product checker.
// Usage: verify_family family.txt [allowed_mask]
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace std;

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

int main(int argc, char **argv) {
  const char *path = argc > 1 ? argv[1] : "family.txt";
  int allowed = argc > 2 ? atoi(argv[2]) : 62;
  FILE *f = fopen(path, "r");
  if (!f) {
    fprintf(stderr, "cannot open %s\n", path);
    return 1;
  }
  int m, M;
  char tag[64];
  if (fscanf(f, "%d %d %63s", &m, &M, tag) != 3) return 1;
  vector<vector<int>> U(M, vector<int>(m)), V(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &U[i][k]) != 1) return 1;
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &V[i][k]) != 1) return 1;
  fclose(f);

  auto check = [&](const vector<vector<int>> &A, const vector<vector<int>> &B) {
    for (int i = 0; i < M; ++i) {
      int d = 0;
      for (int k = 0; k < m; ++k) d += A[i][k] * B[i][k];
      if (mod6(d) != 0) return false;
      for (int j = 0; j < M; ++j) {
        if (i == j) continue;
        int s = 0;
        for (int k = 0; k < m; ++k) s += A[i][k] * B[j][k];
        int r = mod6(s);
        if (((allowed >> r) & 1) == 0) return false;
      }
    }
    return true;
  };

  if (!check(U, V)) {
    printf("FAILED\n");
    return 1;
  }
  auto Ut = U, Vt = V;
  Ut[0][0] = (Ut[0][0] + 1) % 6;
  bool tamper_u = !check(Ut, V);
  Vt[0][0] = (Vt[0][0] + 1) % 6;
  bool tamper_v = !check(U, Vt);
  if (!tamper_u && !tamper_v) {
    printf("FAILED tamper accepted\n");
    return 1;
  }
  printf("VERIFIED m=%d M=%d pairs=%d\n", m, M, M * M);
  printf("TAMPER_REJECTED\n");
  return 0;
}
