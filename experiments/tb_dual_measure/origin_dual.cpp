// Exact F3 origin degree K*(Z(q)) and dual measures on Z(q) subset {0,1}^N.
//
// K*(Z) = least K such that some F3 multilinear p of degree <= K has
// p(0)=1 and p(z)=0 on Z\{0}.  By linear duality over F3, K*(Z) > K iff a
// dual measure mu : Z -> F3 exists with mu(0) != 0 and sum_z mu(z) z^S = 0
// for every |S| <= K.  A weak-OR pair (q,F) with deg F = b gives K* <= 2b
// through 1 - F^2.
//
// Method: bitsliced F3 vectors indexed by Z; incremental echelon basis of the
// monomial columns z -> [S subset z], ordered by degree; after each degree
// level test whether e_0 lies in the span.  We also report whether the
// unweighted punctured Gram system G c = e_empty (G_{S,T} = sum over Z\{0}
// of z^{S cup T}, |S|,|T| <= K) is solvable: a sufficient certificate.
//
// usage: origin_dual N maxK [alpha]  (alpha: 0 = 1, 1 = (-1)^|z|, 2 = |z| mod 3 + 1 if nonzero else 1,
//        3 = (-1)^|z| * (1 + #{i: z_i=1, i < N/2}))  then lines "m1 m2 ..." (monomial bitmasks of q).
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64;
struct V { vector<u64> p, m; };          // value = p - m (mod 3)
static int W;
static inline void addv(V& a, const V& b, bool neg) {   // a += (neg ? -b : b)
  const u64 *bp = neg ? b.m.data() : b.p.data(), *bm = neg ? b.p.data() : b.m.data();
  for (int i = 0; i < W; i++) {
    u64 A = a.p[i], B = a.m[i], C = bp[i], D = bm[i];
    u64 np = (B & D) | (A & ~(C | D)) | (C & ~(A | B));
    u64 nm = (A & C) | (B & ~(C | D)) | (D & ~(A | B));
    a.p[i] = np; a.m[i] = nm;
  }
}
static inline int getv(const V& a, int k) {
  if (a.p[k >> 6] >> (k & 63) & 1) return 1;
  if (a.m[k >> 6] >> (k & 63) & 1) return 2;
  return 0;
}
static inline bool isZero(const V& a) {
  for (int i = 0; i < W; i++) if (a.p[i] | a.m[i]) return false;
  return true;
}
static int firstNZ(const V& a) {
  for (int i = 0; i < W; i++) { u64 x = a.p[i] | a.m[i]; if (x) return i * 64 + __builtin_ctzll(x); }
  return -1;
}
struct Basis {
  vector<V> b; vector<int> piv;
  void reduce(V& v) const {
    for (size_t i = 0; i < b.size(); i++) {
      int c = getv(v, piv[i]);
      if (c) addv(v, b[i], c == 1);      // b normalized to 1 at pivot
    }
  }
  bool insert(V v) {
    reduce(v);
    int k = firstNZ(v); if (k < 0) return false;
    if (getv(v, k) == 2) swap(v.p, v.m);  // normalize
    b.push_back(std::move(v)); piv.push_back(k); return true;
  }
};
int main(int argc, char** argv) {
  int N = atoi(argv[1]), maxK = atoi(argv[2]); int amode = argc > 3 ? atoi(argv[3]) : 0;
  string line;
  while (getline(cin, line)) {
    if (line.empty() || line[0] == '#') continue;
    vector<u64> mon; { stringstream ss(line); string t; while (ss >> t) mon.push_back(stoull(t)); }
    // zero set, origin first
    vector<u64> Z;
    for (u64 z = 0; z < (1ull << N); z++) {
      int par = 0; for (u64 T : mon) if ((T & z) == T) par ^= 1;
      if (!par) Z.push_back(z);
    }
    int L = Z.size(); W = (L + 63) / 64;
    Basis B; int Kstar = -1;
    vector<int> rankAt;
    // e_0
    V e0; e0.p.assign(W, 0); e0.m.assign(W, 0); e0.p[0] = 1;
    // Gram-solvability bookkeeping: punctured moment vectors
    vector<u64> cols;   // monomials used so far
    string gram;
    for (int K = 0; K <= min(maxK, N); K++) {
      for (u64 S = 0; S < (1ull << N); S++) if (__builtin_popcountll(S) == K) {
        V v; v.p.assign(W, 0); v.m.assign(W, 0);
        for (int i = 0; i < L; i++) if ((Z[i] & S) == S) v.p[i >> 6] |= 1ull << (i & 63);
        B.insert(v); cols.push_back(S);
      }
      V t = e0; B.reduce(t);
      // Gram test (only for small column counts): G c = e_empty over Z\{0}
      int nc = cols.size(); char gs = '-';
      if (nc <= 600) {
        vector<vector<int>> G(nc, vector<int>(nc + 1, 0));
        // G_{S,T} = #{z in Z\{0} : S cup T subset z} mod 3
        for (int i = 0; i < nc; i++) for (int j = i; j < nc; j++) {
          u64 U = cols[i] | cols[j]; int c = 0;
          for (int k = 1; k < L; k++) if ((Z[k] & U) == U) {
            int w = __builtin_popcountll(Z[k]), a = 1;
            if (amode == 1) a = (w & 1) ? 2 : 1;
            else if (amode == 2) a = (w % 3) ? w % 3 : 1;
            else if (amode == 3) a = ((w & 1) ? 2 : 1) * (1 + __builtin_popcountll(Z[k] & ((1ull << (N / 2)) - 1))) % 3;
            c += a;
          }
          G[i][j] = G[j][i] = c % 3;
        }
        G[0][nc] = 1;  // cols[0] = empty set
        int r = 0; bool ok = true;
        for (int c = 0; c < nc && r < nc; c++) {
          int pv = -1; for (int i = r; i < nc; i++) if (G[i][c]) { pv = i; break; }
          if (pv < 0) continue; swap(G[pv], G[r]);
          int inv = G[r][c] == 1 ? 1 : 2;
          for (int j = c; j <= nc; j++) G[r][j] = G[r][j] * inv % 3;
          for (int i = 0; i < nc; i++) if (i != r && G[i][c]) { int f = G[i][c]; for (int j = c; j <= nc; j++) G[i][j] = ((G[i][j] - f * G[r][j]) % 3 + 3) % 3; }
          r++;
        }
        for (int i = r; i < nc; i++) if (G[i][nc]) ok = false;
        gs = ok ? 'S' : 'n';
      }
      gram += gs;
      if (!isZero(t)) { /* e0 not in span: K* > K */ }
      else { Kstar = K; break; }
    }
    printf("N=%d |Z|=%d Kstar=%s%d gram=%s\n", N, L, Kstar < 0 ? ">" : "", Kstar < 0 ? min(maxK, N) : Kstar, gram.c_str());
    fflush(stdout);
  }
}
