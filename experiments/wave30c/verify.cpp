// Independent exhaustive Z/6Z matching-vector verifier.
// Reads: first line m M, then M rows of u, then M rows of v.
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static int mod6(int x) {
  x %= 6;
  if (x < 0) x += 6;
  return x;
}

static bool load_family(const string &path, int &m, int &M, vector<int> &U,
                        vector<int> &V) {
  ifstream in(path);
  if (!in) return false;
  if (!(in >> m >> M)) return false;
  if (m <= 0 || M <= 0 || m > 64 || M > 200000) return false;
  U.assign(M * m, 0);
  V.assign(M * m, 0);
  for (int i = 0; i < M * m; ++i)
    if (!(in >> U[i]) || U[i] < 0 || U[i] > 5) return false;
  for (int i = 0; i < M * m; ++i)
    if (!(in >> V[i]) || V[i] < 0 || V[i] > 5) return false;
  return true;
}

static bool check_all(int m, int M, const vector<int> &U, const vector<int> &V,
                      string &err) {
  long long pairs = 0;
  int bad_i = -1, bad_j = -1, bad_diag = -1;
#pragma omp parallel for reduction(+ : pairs) schedule(static)
  for (int i = 0; i < M; ++i) {
    int diag = 0;
    for (int k = 0; k < m; ++k) diag += U[i * m + k] * V[i * m + k];
    if (mod6(diag) != 0) {
#pragma omp critical
      { bad_diag = i; }
    }
    for (int j = 0; j < M; ++j) {
      int ip = 0;
      for (int k = 0; k < m; ++k) ip += U[i * m + k] * V[j * m + k];
      ++pairs;
      if (i != j && mod6(ip) == 0) {
#pragma omp critical
        {
          bad_i = i;
          bad_j = j;
        }
      }
    }
  }
  if (bad_diag >= 0) {
    err = "diagonal nonzero at " + to_string(bad_diag);
    return false;
  }
  if (bad_i >= 0) {
    err = "off-diagonal zero at (" + to_string(bad_i) + "," + to_string(bad_j) + ")";
    return false;
  }
  if (pairs != 1LL * M * M) {
    err = "pair count mismatch";
    return false;
  }
  return true;
}

int main(int argc, char **argv) {
  if (argc < 2) {
    cerr << "usage: verify family.txt [family2.txt ...]\n";
    return 2;
  }
  int verified = 0, tamper = 0, files = argc - 1;
  for (int a = 1; a < argc; ++a) {
    int m, M;
    vector<int> U, V;
    if (!load_family(argv[a], m, M, U, V)) {
      cerr << "LOAD_FAIL " << argv[a] << "\n";
      return 1;
    }
    string err;
    if (!check_all(m, M, U, V, err)) {
      cerr << "CHECK_FAIL " << argv[a] << " " << err << "\n";
      return 1;
    }
    cout << "OK " << argv[a] << " m=" << m << " M=" << M << " pairs=" << (1LL * M * M)
         << "\n";
    ++verified;
    // 1-entry tamper of u[0]
    vector<int> Ut = U;
    Ut[0] = (Ut[0] + 1) % 6;
    string terr;
    if (check_all(m, M, Ut, V, terr)) {
      // try v tamper
      vector<int> Vt = V;
      Vt[0] = (Vt[0] + 1) % 6;
      if (check_all(m, M, U, Vt, terr)) {
        cerr << "TAMPER_ACCEPTED " << argv[a] << "\n";
        return 1;
      }
    }
    ++tamper;
    cout << "TAMPER_REJECTED " << argv[a] << "\n";
  }
  cout << "VERIFIED " << verified << "/" << files << "\n";
  cout << "TAMPER_REJECTED " << tamper << "/" << files << "\n";
  return 0;
}
