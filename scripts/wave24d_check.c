/* Exhaustive Wave 24D matching-vector checker. Reads a tiny custom format:
 * first line: m M
 * then M lines of u-coordinates, then M lines of v-coordinates.
 */
#include <stdio.h>
#include <stdlib.h>

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "usage: wave24d_check file.txt\n");
    return 2;
  }
  FILE *f = fopen(argv[1], "r");
  if (!f) {
    perror(argv[1]);
    return 2;
  }
  int m, M;
  if (fscanf(f, "%d %d", &m, &M) != 2 || m <= 0 || M <= 0 || m > 32 || M > 20000) {
    fprintf(stderr, "bad header\n");
    return 1;
  }
  int *U = calloc((size_t)M * m, sizeof(int));
  int *V = calloc((size_t)M * m, sizeof(int));
  if (!U || !V) return 2;
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &U[i * m + k]) != 1) return 1;
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (fscanf(f, "%d", &V[i * m + k]) != 1) return 1;
  fclose(f);
  for (int i = 0; i < M; ++i) {
    for (int j = 0; j < M; ++j) {
      int dot = 0;
      for (int k = 0; k < m; ++k) dot += U[i * m + k] * V[j * m + k];
      int r = dot % 6;
      if (i == j) {
        if (r != 0) {
          fprintf(stderr, "diagonal fail %d residue %d\n", i, r);
          return 1;
        }
      } else if (r == 0) {
        fprintf(stderr, "off-diagonal zero %d %d\n", i, j);
        return 1;
      }
    }
  }
  printf("C_VERIFIED m=%d M=%d pairs=%lld\n", m, M, (long long)M * M);
  free(U);
  free(V);
  return 0;
}
