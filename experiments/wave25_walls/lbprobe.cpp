// Lower-bound probe: exact F3 origin-separator degree of binary zero sets.
//
// For a binary polynomial q (ANF over F2, q(0)=0, degree <= d) on N variables
// let Z = Z(q) and Z' = Z \ {0}.  The origin degree K*(q) is the least K such
// that some F3 polynomial P of degree <= K has P(0) != 0 and P = 0 on Z'.
// Then F = 1 - P/P(0) gives a weak-OR pair (q, F) of ternary degree K*, and
// every weak-OR partner F of q has degree >= K*/2 (since 1 - F^2 separates).
// So:  K* <= d  -> PAIR (certified, explicit F)
//      K* > 2d  -> EXCLUDED (no degree-d partner for this q)
//      else     -> UNKNOWN (the nonlinear partner problem is not decided here)
//
// Method at each K: characters chi_S(x) = (-1)^{|S & x|}, |S| <= K, span the
// same F3 space as monomials of degree <= K.  The punctured character Gram is
// G[S][T] = W(S xor T) mod 3 with W the integer Walsh transform of 1_{Z'}.
// ker E is contained in ker G.  For a basis c_1..c_k of ker G evaluate
// P_i = sum c_i,S chi_S on the cube (FWHT mod 3).  A separator exists iff the
// vector p0 = (P_i(0))_i is NOT in the span of the columns (P_i(z))_i, z in Z'.
// Gram threshold K_G(q) = least K with G singular (necessary: K_G <= K*).
//
// Modes:
//   lbprobe scan  d N family count seed Kmax threads out.tsv certdir
//   lbprobe climb d N iters   seed Kmax threads out.tsv certdir
// families: random homog junta disjoint sympert symmetric
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef uint32_t u32;

static size_t MCAP = 9000;            // max Gram size
static double KZCAP = 6e8;            // max kernel_dim * 2^N bytes

static inline uint8_t m3(int x) { x %= 3; return x < 0 ? x + 3 : x; }

struct Result {
  int Kstar = -1;       // exact if >=0 ; -1 unknown
  int Klower = 0;       // proven K* > Klower-? : no separator at degrees < Klower
  int KG = -1;          // Gram threshold (first singular K), -1 if none up to tested
  int defectAtKG = 0;
  bool capped = false;  // ran into a cap -> exact K* unknown beyond Klower
  vector<pair<u32, int>> sep;  // separator in character basis, P(0)=1
  ll zsize = 0;
};

static void truthTable(int N, const vector<u32>& q, vector<uint8_t>& tt) {
  size_t S = (size_t)1 << N;
  tt.assign(S, 0);
  for (u32 m : q) tt[m] ^= 1;
  for (int i = 0; i < N; i++) {
    size_t b = (size_t)1 << i;
    for (size_t x = 0; x < S; x++)
      if (x & b) tt[x] ^= tt[x ^ b];
  }
}

static void fwhtInt(vector<int>& a, int N) {
  size_t S = (size_t)1 << N;
  for (size_t h = 1; h < S; h <<= 1)
    for (size_t i = 0; i < S; i += h << 1)
      for (size_t j = i; j < i + h; j++) {
        int u = a[j], v = a[j + h];
        a[j] = u + v; a[j + h] = u - v;
      }
}

static void fwht3(uint8_t* a, int N) {
  size_t S = (size_t)1 << N;
  for (size_t h = 1; h < S; h <<= 1)
    for (size_t i = 0; i < S; i += h << 1)
      for (size_t j = i; j < i + h; j++) {
        uint8_t u = a[j], v = a[j + h];
        uint8_t s = u + v; if (s >= 3) s -= 3;
        uint8_t d = u + 3 - v; if (d >= 3) d -= 3;
        a[j] = s; a[j + h] = d;
      }
}

// RREF over F3 of r x c matrix (row-major uint8). returns pivot columns.
static vector<int> rref3(vector<uint8_t>& A, int r, int c) {
  vector<int> piv;
  int row = 0;
  for (int col = 0; col < c && row < r; col++) {
    int p = -1;
    for (int i = row; i < r; i++) if (A[(size_t)i * c + col]) { p = i; break; }
    if (p < 0) continue;
    if (p != row) for (int j = 0; j < c; j++) swap(A[(size_t)p * c + j], A[(size_t)row * c + j]);
    uint8_t* R = &A[(size_t)row * c];
    if (R[col] == 2) for (int j = 0; j < c; j++) R[j] = (R[j] * 2) % 3;
    for (int i = 0; i < r; i++) {
      if (i == row) continue;
      uint8_t* T = &A[(size_t)i * c];
      uint8_t f = T[col];
      if (!f) continue;
      uint8_t g = 3 - f;  // T -= f*R  <=> T += (3-f)*R
      for (int j = col; j < c; j++) { uint8_t x = T[j] + g * R[j]; x = x >= 3 ? x - 3 : x; x = x >= 3 ? x - 3 : x; T[j] = x; }
    }
    piv.push_back(col);
    row++;
  }
  return piv;
}

// incremental echelon basis in F3^k
struct Echelon {
  int k;
  vector<vector<uint8_t>> rows;
  vector<int> piv;
  Echelon(int k_) : k(k_) {}
  // reduce v in place; returns true if nonzero remains
  bool reduce(vector<uint8_t>& v) const {
    for (size_t r = 0; r < rows.size(); r++) {
      uint8_t f = v[piv[r]];
      if (!f) continue;
      uint8_t g = 3 - f;
      const auto& R = rows[r];
      for (int j = 0; j < k; j++) { uint8_t x = v[j] + g * R[j]; x = x >= 3 ? x - 3 : x; x = x >= 3 ? x - 3 : x; v[j] = x; }
    }
    for (int j = 0; j < k; j++) if (v[j]) return true;
    return false;
  }
  void add(vector<uint8_t> v) {  // v already reduced and nonzero
    int p = 0;
    while (!v[p]) p++;
    if (v[p] == 2) for (auto& x : v) x = (x * 2) % 3;
    // keep fully reduced: eliminate p from existing rows
    for (size_t r = 0; r < rows.size(); r++) {
      uint8_t f = rows[r][p];
      if (!f) continue;
      uint8_t g = 3 - f;
      for (int j = 0; j < k; j++) { uint8_t x = rows[r][j] + g * v[j]; x = x >= 3 ? x - 3 : x; x = x >= 3 ? x - 3 : x; rows[r][j] = x; }
    }
    rows.push_back(v);
    piv.push_back(p);
  }
};

static vector<u32> masksUpTo(int N, int K) {
  vector<u32> v;
  for (u32 x = 0; x < (1u << N); x++) if (__builtin_popcount(x) <= K) v.push_back(x);
  return v;
}

static ll binomSum(int N, int K) {
  ll s = 0, c = 1;
  for (int i = 0; i <= K && i <= N; i++) { s += c; c = c * (N - i) / (i + 1); }
  return s;
}

// Analyse q: tries K = 1 .. Kmax.  Stops at first separator.
static Result analyse(int N, const vector<u32>& q, int Kmax) {
  Result res;
  vector<uint8_t> tt;
  truthTable(N, q, tt);
  size_t S = (size_t)1 << N;
  vector<int> W(S);
  for (size_t x = 0; x < S; x++) W[x] = (x != 0 && tt[x] == 0) ? 1 : 0;
  for (size_t x = 1; x < S; x++) res.zsize += W[x];
  fwhtInt(W, N);
  vector<uint8_t> W3(S);
  for (size_t x = 0; x < S; x++) W3[x] = m3(W[x]);
  W.clear(); W.shrink_to_fit();
  res.Klower = 0;
  for (int K = 0; K <= Kmax; K++) {
    ll Mll = binomSum(N, K);
    if ((size_t)Mll > MCAP) { res.capped = true; return res; }
    vector<u32> ms = masksUpTo(N, K);
    int M = ms.size();
    vector<uint8_t> G((size_t)M * M);
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) G[(size_t)i * M + j] = W3[ms[i] ^ ms[j]];
    vector<int> piv = rref3(G, M, M);
    int rank = piv.size();
    int k = M - rank;
    if (k == 0) { res.Klower = K + 1; continue; }  // no separator at degree K
    if (res.KG < 0) { res.KG = K; res.defectAtKG = k; }
    if ((double)k * S > KZCAP) { res.capped = true; return res; }
    // kernel basis
    vector<char> isPiv(M, 0);
    for (int c : piv) isPiv[c] = 1;
    vector<vector<uint8_t>> ker;
    for (int f = 0; f < M; f++) {
      if (isPiv[f]) continue;
      vector<uint8_t> c(M, 0);
      c[f] = 1;
      for (int r = 0; r < rank; r++) c[piv[r]] = m3(-(int)G[(size_t)r * M + f]);
      ker.push_back(c);
    }
    // evaluate
    vector<uint8_t> P((size_t)k * S);
    for (int i = 0; i < k; i++) {
      uint8_t* a = &P[(size_t)i * S];
      for (int j = 0; j < M; j++) a[ms[j]] = ker[i][j];
      fwht3(a, N);
    }
    vector<uint8_t> p0(k);
    for (int i = 0; i < k; i++) p0[i] = P[(size_t)i * S];
    Echelon E(k);
    bool p0in = false;
    {
      vector<uint8_t> t = p0;
      if (!E.reduce(t)) p0in = true;  // p0 == 0
    }
    vector<uint8_t> col(k);
    for (size_t z = 1; z < S && !p0in; z++) {
      if (tt[z]) continue;
      for (int i = 0; i < k; i++) col[i] = P[(size_t)i * S + z];
      if (E.reduce(col)) {
        E.add(col);
        vector<uint8_t> t = p0;
        if (!E.reduce(t)) p0in = true;
        if ((int)E.rows.size() == k) p0in = true;
      }
    }
    if (p0in) { res.Klower = K + 1; continue; }
    // separator: lambda with lambda . b = 0 for all basis rows, lambda . p0 = 1
    int r = E.rows.size();
    vector<uint8_t> A((size_t)(r + 1) * (k + 1), 0);
    for (int i = 0; i < r; i++) for (int j = 0; j < k; j++) A[(size_t)i * (k + 1) + j] = E.rows[i][j];
    for (int j = 0; j < k; j++) A[(size_t)r * (k + 1) + j] = p0[j];
    A[(size_t)r * (k + 1) + k] = 1;
    vector<int> pv = rref3(A, r + 1, k + 1);
    if (!pv.empty() && pv.back() == k) { fprintf(stderr, "internal: inconsistent separator system\n"); exit(2); }
    vector<uint8_t> lam(k, 0);
    for (size_t i = 0; i < pv.size(); i++) lam[pv[i]] = A[(size_t)i * (k + 1) + k];
    vector<int> c(M, 0);
    for (int i = 0; i < k; i++) if (lam[i]) for (int j = 0; j < M; j++) c[j] += lam[i] * ker[i][j];
    for (int j = 0; j < M; j++) { int v = c[j] % 3; if (v) res.sep.push_back({ms[j], v}); }
    res.Kstar = K;
    return res;
  }
  return res;  // no separator up to Kmax: K* > Kmax (exact lower bound)
}

// ---------------- families ----------------
static vector<u32> allMasks(int N, int lo, int hi) {
  vector<u32> v;
  for (u32 x = 1; x < (1u << N); x++) { int w = __builtin_popcount(x); if (w >= lo && w <= hi) v.push_back(x); }
  return v;
}

static bool isSymmetric(int N, const vector<u32>& q) {
  // symmetric iff coefficient depends only on weight
  vector<int> cnt(N + 1, 0);
  for (u32 m : q) cnt[__builtin_popcount(m)]++;
  for (int w = 0; w <= N; w++) {
    ll tot = 1, c = 1;
    for (int i = 0; i < w; i++) c = c * (N - i) / (i + 1);
    tot = c;
    if (cnt[w] != 0 && cnt[w] != tot) return false;
  }
  return true;
}

static int degreeOf(const vector<u32>& q) { int d = 0; for (u32 m : q) d = max(d, __builtin_popcount(m)); return d; }

static vector<u32> symmetricPoly(int N, int a) {  // sum of e_i for bits i of a (i=1..)
  vector<u32> q;
  for (u32 x = 1; x < (1u << N); x++) if (a >> (__builtin_popcount(x) - 1) & 1) q.push_back(x);
  return q;
}

static vector<u32> makeQ(const string& fam, int d, int N, mt19937_64& rng, int idx) {
  vector<u32> q;
  if (fam == "random") {
    do { q.clear(); for (u32 m : allMasks(N, 1, d)) if (rng() & 1) q.push_back(m); } while (degreeOf(q) < d);
  } else if (fam == "homog") {
    do { q.clear(); for (u32 m : allMasks(N, d, d)) if (rng() & 1) q.push_back(m); } while (q.empty());
  } else if (fam == "junta") {
    int j = min(N, 2 * d + 1);
    vector<int> perm(N); iota(perm.begin(), perm.end(), 0); shuffle(perm.begin(), perm.end(), rng);
    do {
      q.clear();
      for (u32 m : allMasks(j, 1, d)) if (rng() & 1) { u32 mm = 0; for (int b = 0; b < j; b++) if (m >> b & 1) mm |= 1u << perm[b]; q.push_back(mm); }
    } while (degreeOf(q) < d);
  } else if (fam == "disjoint") {
    // Reed-Muller structured: sum of products over a random partition into blocks of size <= d,
    // plus random linear terms
    vector<int> perm(N); iota(perm.begin(), perm.end(), 0); shuffle(perm.begin(), perm.end(), rng);
    for (int i = 0; i < N; i += d) { u32 m = 0; for (int b = i; b < min(N, i + d); b++) m |= 1u << perm[b]; q.push_back(m); }
    for (int i = 0; i < N; i++) if (rng() % 4 == 0) q.push_back(1u << i);
    sort(q.begin(), q.end()); q.erase(unique(q.begin(), q.end()), q.end());
  } else if (fam == "sympert") {
    // symmetric degree-d polynomial plus 1..3 random monomial flips
    int a = 1 + idx % ((1 << d) - 1);
    q = symmetricPoly(N, a);
    set<u32> s(q.begin(), q.end());
    auto ms = allMasks(N, 1, d);
    int flips = 1 + rng() % 3;
    for (int f = 0; f < flips; f++) { u32 m = ms[rng() % ms.size()]; if (s.count(m)) s.erase(m); else s.insert(m); }
    q.assign(s.begin(), s.end());
  } else if (fam == "symmetric") {
    int a = 1 + idx % ((1 << d) - 1);
    q = symmetricPoly(N, a);
  }
  return q;
}

static void writeInst(FILE* f, const string& fam, int d, int N, int i, const vector<u32>& q, const Result& r) {
  int ns = r.Kstar >= 0 ? r.Kstar - 1 : r.Klower - 1;
  fprintf(f, "{\"fam\":\"%s\",\"d\":%d,\"N\":%d,\"i\":%d,\"Kstar\":%d,\"noSepAt\":%d,\"q\":[", fam.c_str(), d, N, i, r.Kstar, ns);
  for (size_t j = 0; j < q.size(); j++) fprintf(f, "%s%u", j ? "," : "", q[j]);
  fprintf(f, "]}\n");
}

static string label(const Result& r, int d) {
  if (r.Kstar >= 0) return r.Kstar <= d ? "PAIR" : (r.Kstar > 2 * d ? "EXCLUDED" : "UNKNOWN");
  if (r.Klower > 2 * d) return "EXCLUDED";
  return "UNKNOWN";
}

static string kstr(const Result& r) {
  if (r.Kstar >= 0) return to_string(r.Kstar);
  return ">" + to_string(r.Klower - 1) + (r.capped ? "(cap)" : "");
}

static void writeCert(const string& dir, const string& tag, int d, int N, const vector<u32>& q, const Result& r) {
  string path = dir + "/" + tag + ".json";
  FILE* f = fopen(path.c_str(), "w");
  fprintf(f, "{\"d\":%d,\"N\":%d,\"q\":[", d, N);
  for (size_t i = 0; i < q.size(); i++) fprintf(f, "%s%u", i ? "," : "", q[i]);
  fprintf(f, "],\"Kstar\":%d,\"Klower\":%d,\"sep_char_basis\":[", r.Kstar, r.Klower);
  for (size_t i = 0; i < r.sep.size(); i++) fprintf(f, "%s[%u,%d]", i ? "," : "", r.sep[i].first, r.sep[i].second);
  fprintf(f, "]}\n");
  fclose(f);
}

int main(int argc, char** argv) {
  if (argc < 11) { fprintf(stderr, "see header\n"); return 1; }
  string mode = argv[1];
  int d = atoi(argv[2]), N = atoi(argv[3]);
  string fam = argv[4];
  int count = atoi(argv[5]);
  unsigned seed = atoi(argv[6]);
  int Kmax = atoi(argv[7]);
  int threads = atoi(argv[8]);
  string out = argv[9], certdir = argv[10];
  if (getenv("MCAP")) MCAP = atol(getenv("MCAP"));
  FILE* fo = fopen(out.c_str(), "a");
  FILE* fi = fopen((certdir + "/instances.jsonl").c_str(), "a");
  mutex mu;
  if (mode == "scan") {
    atomic<int> next(0);
    vector<thread> th;
    for (int t = 0; t < threads; t++)
      th.emplace_back([&, t] {
        while (true) {
          int i = next++;
          if (i >= count) break;
          mt19937_64 rng(seed * 1000003ULL + i);
          vector<u32> q = makeQ(fam, d, N, rng, i);
          bool sym = isSymmetric(N, q);
          Result r = analyse(N, q, Kmax);
          lock_guard<mutex> g(mu);
          string lab = label(r, d);
          fprintf(fo, "%s\t%d\t%d\t%d\t%s\t%d\t%lld\t%s\t%d\t%d\t%s\n", fam.c_str(), d, N, i, sym ? "sym" : "nonsym",
                  degreeOf(q), r.zsize, kstr(r).c_str(), r.KG, r.defectAtKG, lab.c_str());
          fflush(fo);
          writeInst(fi, fam, d, N, i, q, r);
          fflush(fi);
          if (r.Kstar >= 0 && r.Kstar <= 2 * d) {
            char tag[256];
            snprintf(tag, sizeof tag, "%s_d%d_N%d_i%d_K%d", fam.c_str(), d, N, i, r.Kstar);
            writeCert(certdir, tag, d, N, q, r);
          }
        }
      });
    for (auto& x : th) x.join();
  } else if (mode == "climb") {
    // hill-climb on non-symmetric q from fam start, minimizing (K*, -defect at K*-1 proxy)
    vector<thread> th;
    for (int t = 0; t < threads; t++)
      th.emplace_back([&, t] {
        mt19937_64 rng(seed * 7919ULL + t);
        vector<u32> q = makeQ(fam, d, N, rng, t);
        auto ms = allMasks(N, 1, d);
        auto score = [&](const Result& r) {
          int K = r.Kstar >= 0 ? r.Kstar : r.Klower + 100;
          return (ll)K * 100000 - (ll)r.defectAtKG * (r.KG >= 0 ? 1 : 0) + (ll)r.KG * 0;
        };
        Result cur = analyse(N, q, Kmax);
        ll cs = score(cur);
        for (int it = 0; it < count; it++) {
          set<u32> s(q.begin(), q.end());
          int flips = 1 + rng() % 2;
          for (int f = 0; f < flips; f++) { u32 m = ms[rng() % ms.size()]; if (s.count(m)) s.erase(m); else s.insert(m); }
          vector<u32> q2(s.begin(), s.end());
          if (degreeOf(q2) > d || q2.empty() || isSymmetric(N, q2)) continue;
          Result r = analyse(N, q2, Kmax);
          ll sc = score(r);
          if (sc <= cs) { q = q2; cur = r; cs = sc; }
        }
        lock_guard<mutex> g(mu);
        string lab = label(cur, d);
        fprintf(fo, "climb-%s\t%d\t%d\t%d\t%s\t%d\t%lld\t%s\t%d\t%d\t%s\n", fam.c_str(), d, N, t, isSymmetric(N, q) ? "sym" : "nonsym",
                degreeOf(q), cur.zsize, kstr(cur).c_str(), cur.KG, cur.defectAtKG, lab.c_str());
        fflush(fo);
        writeInst(fi, "climb-" + fam, d, N, t, q, cur);
        fflush(fi);
        if (cur.Kstar >= 0) {
          char tag[256];
          snprintf(tag, sizeof tag, "climb_%s_d%d_N%d_t%d_K%d", fam.c_str(), d, N, t, cur.Kstar);
          writeCert(certdir, tag, d, N, q, cur);
        }
      });
    for (auto& x : th) x.join();
  }
  fclose(fo);
  fclose(fi);
  return 0;
}
