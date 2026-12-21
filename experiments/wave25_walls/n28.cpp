// Structured F-first streaming F2 elimination at d = 3, N = 28.
//
// For a ternary cubic F (F(0)=0) a binary cubic partner q (q(0)=0, 3682
// unknown coefficients q_S, 1 <= |S| <= 3) must satisfy q(x) = 1 for every
// x in Z(F)\{0}.  Each such x is the F2 row ([S subset x])_S = 1.  Zeros are
// streamed in weight order (Gosper enumeration of each weight class) into an
// incremental row echelon basis of 58-word bitsets.  Only independent rows are
// stored, so when a row reduces to 0 = 1 the rows in its combination form a
// circuit: an odd set T of zeros with every degree-<=3 monomial hit evenly,
// and every proper subset of T is linearly independent, hence consistent.
// T is a minimal dual certificate: no cubic q pairs with F.
// If the basis reaches full rank 3682 the unique candidate q is checked on
// every zero by its truth table: CAPTURE if it works, otherwise the first
// violated zero closes a circuit.  If the row cap is hit: UNKNOWN.
//
// usage: n28 family threads cap out.tsv certdir [samples seed]
// families: t8 ag3 unital twist4x7 twist7x4 cyclic dihedral normtrace
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u32;
typedef uint64_t u64;
const int N = 28, NM = 3682, W = 58;

static int monoIdx[N][N][N];  // i<j<k cubic; quad stored at [i][j][j]; lin at [i][i][i]
static u32 monoMask[NM];
static void initMonos() {
  int c = 0;
  for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) for (int k = j + 1; k < N; k++) { monoIdx[i][j][k] = c; monoMask[c++] = (1u << i) | (1u << j) | (1u << k); }
  for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { monoIdx[i][j][j] = c; monoMask[c++] = (1u << i) | (1u << j); }
  for (int i = 0; i < N; i++) { monoIdx[i][i][i] = c; monoMask[c++] = 1u << i; }
  assert(c == NM);
}

struct Cubic {  // ternary coefficients, values 0..2
  uint8_t lin[N] = {};
  uint8_t quad[N][N] = {};
  vector<uint8_t> cub = vector<uint8_t>(N * N * N, 0);
  void setQ(int i, int j, int v) { quad[i][j] = quad[j][i] = (uint8_t)((v % 3 + 3) % 3); }
  void setC(int i, int j, int k, int v) {
    uint8_t x = (uint8_t)((v % 3 + 3) % 3);
    int a[3] = {i, j, k};
    sort(a, a + 3);
    do cub[(a[0] * N + a[1]) * N + a[2]] = x; while (next_permutation(a, a + 3));
  }
  void addMono(vector<int> v, int c) {  // multilinear: x_i^2 = x_i
    sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
    c = ((c % 3) + 3) % 3;
    if (!c) return;
    if (v.size() == 1) lin[v[0]] = (lin[v[0]] + c) % 3;
    else if (v.size() == 2) setQ(v[0], v[1], quad[v[0]][v[1]] + c);
    else if (v.size() == 3) setC(v[0], v[1], v[2], cub[(v[0] * N + v[1]) * N + v[2]] + c);
  }
  int eval(u32 x) const {
    int b[N], w = 0;
    for (u32 y = x; y; y &= y - 1) b[w++] = __builtin_ctz(y);
    int s = 0;
    for (int i = 0; i < w; i++) {
      s += lin[b[i]];
      for (int j = i + 1; j < w; j++) {
        s += quad[b[i]][b[j]];
        const uint8_t* row = &cub[(b[i] * N + b[j]) * N];
        for (int k = j + 1; k < w; k++) s += row[b[k]];
      }
    }
    return s % 3;
  }
  bool symmetric() const {
    for (int i = 0; i < N; i++) if (lin[i] != lin[0]) return false;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) if (quad[i][j] != quad[0][1]) return false;
    for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) for (int k = j + 1; k < N; k++) if (cub[(i * N + j) * N + k] != cub[(0 * N + 1) * N + 2]) return false;
    return true;
  }
  bool zero() const {
    for (int i = 0; i < N; i++) if (lin[i]) return false;
    for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) if (quad[i][j]) return false;
    for (auto v : cub) if (v) return false;
    return true;
  }
};

static void rowOf(u32 x, u64* r) {
  memset(r, 0, W * 8);
  int b[N], w = 0;
  for (u32 y = x; y; y &= y - 1) b[w++] = __builtin_ctz(y);
  for (int i = 0; i < w; i++) {
    int c = monoIdx[b[i]][b[i]][b[i]]; r[c >> 6] |= 1ULL << (c & 63);
    for (int j = i + 1; j < w; j++) {
      c = monoIdx[b[i]][b[j]][b[j]]; r[c >> 6] |= 1ULL << (c & 63);
      for (int k = j + 1; k < w; k++) { c = monoIdx[b[i]][b[j]][b[k]]; r[c >> 6] |= 1ULL << (c & 63); }
    }
  }
}

struct Echelon {
  vector<u64> rows;      // NM x W
  vector<u64> prov;      // NM x W (provenance over stored-row ids, id < NM+1)
  vector<uint8_t> rhs;   // per stored row
  vector<int> pivRow;    // column -> stored row index
  vector<u32> pts;       // stored row id -> point
  int rank = 0;
  Echelon() : rows((size_t)NM * W), prov((size_t)(NM + 1) * W), rhs(NM + 1), pivRow(NM, -1) {}
  static int lowBit(const u64* r) { for (int w = 0; w < W; w++) if (r[w]) return w * 64 + __builtin_ctzll(r[w]); return -1; }
  // returns 0 consistent-dependent, 1 added, 2 contradiction (cert filled)
  int add(u32 x, vector<u32>& cert) {
    u64 r[W];
    rowOf(x, r);
    uint8_t b = 1;
    int c;
    while ((c = lowBit(r)) >= 0 && pivRow[c] >= 0) {
      const u64* p = &rows[(size_t)pivRow[c] * W];
      for (int w = 0; w < W; w++) r[w] ^= p[w];
      b ^= rhs[pivRow[c]];
    }
    if (c < 0 && b == 0) return 0;
    // redo with provenance
    u64 rr[W], pv[W];
    rowOf(x, rr);
    memset(pv, 0, sizeof pv);
    int id = rank;
    pv[id >> 6] |= 1ULL << (id & 63);
    uint8_t bb = 1;
    while ((c = lowBit(rr)) >= 0 && pivRow[c] >= 0) {
      int s = pivRow[c];
      const u64* p = &rows[(size_t)s * W];
      const u64* q = &prov[(size_t)s * W];
      for (int w = 0; w < W; w++) { rr[w] ^= p[w]; pv[w] ^= q[w]; }
      bb ^= rhs[s];
    }
    pts.push_back(x);
    if (c < 0) {  // 0 = 1
      cert.clear();
      for (int i = 0; i <= id; i++) if (pv[i >> 6] >> (i & 63) & 1) cert.push_back(pts[i]);
      return 2;
    }
    memcpy(&rows[(size_t)id * W], rr, W * 8);
    memcpy(&prov[(size_t)id * W], pv, W * 8);
    rhs[id] = bb;
    pivRow[c] = id;
    rank++;
    return 1;
  }
  // a particular solution (free columns = 0), back substitution from the highest column
  vector<uint8_t> solve() const {
    vector<uint8_t> q(NM, 0);
    for (int c = NM - 1; c >= 0; c--) {
      int s = pivRow[c];
      if (s < 0) continue;
      const u64* p = &rows[(size_t)s * W];
      uint8_t v = rhs[s];
      for (int j = c + 1; j < NM; j++) if (p[j >> 6] >> (j & 63) & 1) v ^= q[j];
      q[c] = v;
    }
    return q;
  }
};

static bool qEval(const vector<uint8_t>& q, u32 x) {
  int b[N], w = 0, s = 0;
  for (u32 y = x; y; y &= y - 1) b[w++] = __builtin_ctz(y);
  for (int i = 0; i < w; i++) {
    s ^= q[monoIdx[b[i]][b[i]][b[i]]];
    for (int j = i + 1; j < w; j++) {
      s ^= q[monoIdx[b[i]][b[j]][b[j]]];
      for (int k = j + 1; k < w; k++) s ^= q[monoIdx[b[i]][b[j]][b[k]]];
    }
  }
  return s;
}

struct Outcome { string status; long long streamed = 0; int rank = 0; vector<u32> cert; int lastWeight = 0; int passes = 0; vector<uint8_t> q; };

static inline u32 nextSameWeight(u32 x) { u32 c = x & -x, rr = x + c; return (((rr ^ x) >> 2) / c) | rr; }

// Phase 1: weight-ordered streaming into the echelon until 0 = 1, full rank, or `cap` rows.
// Phase 2 (exact, no cap): q0 = particular solution; scan every zero of F; a violated
// zero is independent (rank grows, re-solve) or closes a circuit.  A full pass with
// no violation means q0 is a verified partner: CAPTURE.
static chrono::steady_clock::time_point g_deadline;
static inline bool late() { return chrono::steady_clock::now() > g_deadline; }
static Outcome runF(const Cubic& F, long long cap) {
  Outcome o;
  long long tick = 0;
  Echelon E;
  bool phase2 = false;
  for (int w = 1; w <= N && !phase2; w++) {
    o.lastWeight = w;
    for (u32 x = (1u << w) - 1; !(x >> N); x = (w == N ? (1u << N) : nextSameWeight(x))) {
      if ((++tick & 0xFFFFF) == 0 && late()) { o.status = "UNKNOWN_TIMEOUT"; o.rank = E.rank; return o; }
      if (F.eval(x) == 0) {
        o.streamed++;
        int r = E.add(x, o.cert);
        if (r == 2) { o.status = "UNSAT_CERT"; o.rank = E.rank; return o; }
        if (E.rank == NM || o.streamed >= cap) { phase2 = true; break; }
      }
    }
  }
  int passes = 0;
  while (true) {
    passes++;
    auto q = E.solve();
    bool added = false;
    for (int w = N; w >= 1; w--)  // descending: low weights were already streamed in phase 1
      for (u32 x = (1u << w) - 1; !(x >> N); x = (w == N ? (1u << N) : nextSameWeight(x))) {
        if ((++tick & 0xFFFFF) == 0 && late()) { o.status = "UNKNOWN_TIMEOUT"; o.rank = E.rank; return o; }
        if (qEval(q, x) || F.eval(x) != 0) continue;
        int r = E.add(x, o.cert);
        if (r == 2) { o.status = "UNSAT_CERT_P2"; o.rank = E.rank; o.passes = passes; return o; }
        if (r == 0) { fprintf(stderr, "internal: violated zero in span\n"); exit(2); }
        added = true;
        q = E.solve();
      }
    if (!added) break;
  }
  o.status = "CAPTURE";
  o.rank = E.rank;
  o.passes = passes;
  o.q = E.solve();
  return o;
}

// ---------------- structured families ----------------
struct Named { string name; Cubic F; };

static vector<array<int, 8>> allParams(int k) {
  // all nonzero vectors in F3^k up to scaling by 2 (first nonzero coordinate = 1)
  vector<array<int, 8>> v;
  int tot = 1;
  for (int i = 0; i < k; i++) tot *= 3;
  for (int t = 1; t < tot; t++) {
    array<int, 8> a{};
    int x = t;
    for (int i = 0; i < k; i++) { a[i] = x % 3; x /= 3; }
    int f = 0;
    while (!a[f]) f++;
    if (a[f] != 1) continue;
    v.push_back(a);
  }
  return v;
}

static string pstr(const array<int, 8>& a, int k) { string s; for (int i = 0; i < k; i++) s += char('0' + a[i]); return s; }

static vector<Named> famT8() {
  vector<pair<int, int>> E;
  for (int i = 0; i < 8; i++) for (int j = i + 1; j < 8; j++) E.push_back({i, j});
  auto share = [&](int a, int b) { return E[a].first == E[b].first || E[a].first == E[b].second || E[a].second == E[b].first || E[a].second == E[b].second; };
  // triple type: by vertex degree multiset of the 3-edge graph
  auto ttype = [&](int a, int b, int c) {
    map<int, int> deg;
    for (int e : {a, b, c}) { deg[E[e].first]++; deg[E[e].second]++; }
    int nv = deg.size(), mx = 0;
    for (auto& [v, d] : deg) mx = max(mx, d);
    if (nv == 3) return 0;                // triangle
    if (nv == 4 && mx == 3) return 1;     // star K_{1,3}
    if (nv == 4) return 2;                // path P4
    if (nv == 5) return 3;                // P3 + K2
    return 4;                             // 3K2
  };
  vector<Named> out;
  for (auto& p : allParams(8)) {
    Named nf;
    nf.name = "t8:" + pstr(p, 8);
    for (int i = 0; i < 28; i++) nf.F.lin[i] = p[0];
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) nf.F.setQ(i, j, share(i, j) ? p[1] : p[2]);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) nf.F.setC(i, j, k, p[3 + ttype(i, j, k)]);
    out.push_back(nf);
  }
  return out;
}

static vector<Named> famAG3() {
  // points 0..26 = F3^3 (base-3 digits), 27 = infinity
  auto coll = [](int a, int b, int c) {
    for (int d = 0; d < 3; d++) { int s = (a % 3) + (b % 3) + (c % 3); if (s % 3) return false; a /= 3; b /= 3; c /= 3; }
    return true;  // three distinct points are collinear iff a+b+c = 0
  };
  vector<Named> out;
  for (auto& p : allParams(7)) {
    Named nf;
    nf.name = "ag3:" + pstr(p, 7);
    for (int i = 0; i < 27; i++) nf.F.lin[i] = p[0];
    nf.F.lin[27] = p[1];
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) nf.F.setQ(i, j, j == 27 ? p[3] : p[2]);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++)
      nf.F.setC(i, j, k, k == 27 ? p[6] : (coll(i, j, k) ? p[4] : p[5]));
    out.push_back(nf);
  }
  return out;
}

// F9 = F3[i]/(i^2+1): element a+bi encoded 3*b+a
static int f9add(int x, int y) { return ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3); }
static int f9mul(int x, int y) { int a = x % 3, b = x / 3, c = y % 3, d = y / 3; int re = ((a * c - b * d) % 3 + 3) % 3, im = (a * d + b * c) % 3; return re + 3 * im; }
static int f9pow(int x, int e) { int r = 1; while (e--) r = f9mul(r, x); return r; }

static vector<Named> famUnital() {
  // Hermitian curve X^4+Y^4+Z^4 = 0 in PG(2,9)
  vector<array<int, 3>> P;
  for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) for (int z = 0; z < 9; z++) {
    if (!x && !y && !z) continue;
    int f = (x ? x : (y ? y : z));
    if (f != 1) continue;  // normalize first nonzero to 1
    int v = f9add(f9add(f9pow(x, 4), f9pow(y, 4)), f9pow(z, 4));
    if (v == 0) P.push_back({x, y, z});
  }
  if (P.size() != 28) { fprintf(stderr, "unital size %zu\n", P.size()); exit(2); }
  auto det0 = [&](int a, int b, int c) {  // collinear iff det = 0
    auto& A = P[a]; auto& B = P[b]; auto& C = P[c];
    auto m = f9mul;
    // det = A0(B1C2 - B2C1) - A1(B0C2 - B2C0) + A2(B0C1 - B1C0)
    auto neg = [](int x) { return ((3 - x % 3) % 3) + 3 * ((3 - x / 3) % 3); };
    auto sub = [&](int x, int y) { return f9add(x, neg(y)); };
    int d = f9add(sub(m(A[0], sub(m(B[1], C[2]), m(B[2], C[1]))), m(A[1], sub(m(B[0], C[2]), m(B[2], C[0])))), m(A[2], sub(m(B[0], C[1]), m(B[1], C[0]))));
    return d == 0;
  };
  vector<Named> out;
  for (auto& p : allParams(4)) {
    Named nf;
    nf.name = "unital:" + pstr(p, 4);
    for (int i = 0; i < 28; i++) nf.F.lin[i] = p[0];
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) nf.F.setQ(i, j, p[1]);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) nf.F.setC(i, j, k, det0(i, j, k) ? p[2] : p[3]);
    out.push_back(nf);
  }
  return out;
}

static vector<Named> famTwist(int r, int s) {  // r blocks of size s, cyclic twist B_i -> B_{i+1}
  vector<Named> out;
  for (auto& p : allParams(6)) {
    Named nf;
    nf.name = "twist" + to_string(r) + "x" + to_string(s) + ":" + pstr(p, 6);
    auto blk = [&](int v) { return v / s; };
    for (int i = 0; i < 28; i++) nf.F.lin[i] = p[0];
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) {
      int v = 0;
      if (blk(i) == blk(j)) v = p[1];
      else if ((blk(i) + 1) % r == blk(j) || (blk(j) + 1) % r == blk(i)) v = p[3];  // e1(B_i) e1(B_{i+1})
      nf.F.setQ(i, j, v);
    }
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) {
      int a = blk(i), b = blk(j), c = blk(k), v = 0;
      if (a == b && b == c) v = p[2];
      else {
        // two in block X, one in block Y: e2(X) e1(Y) with Y = X+1 uses p4, Y = X-1 uses p5
        int X = -1, Y = -1;
        if (a == b && c != a) { X = a; Y = c; }
        else if (a == c && b != a) { X = a; Y = b; }
        else if (b == c && a != b) { X = b; Y = a; }
        if (X >= 0) {
          if ((X + 1) % r == Y && r > 2) v = p[4];
          else if ((Y + 1) % r == X && r > 2) v = p[5];
        }
      }
      nf.F.setC(i, j, k, v);
    }
    out.push_back(nf);
  }
  return out;
}

static vector<Named> famCyclic(bool dihedral, int samples, unsigned seed) {
  // orbits of pairs/triples under Z28 (or D28); sparse structured choice of orbits
  mt19937 rng(seed);
  auto canon = [&](vector<int> s) {
    vector<int> best;
    for (int sh = 0; sh < 28; sh++) for (int rf = 0; rf < (dihedral ? 2 : 1); rf++) {
      vector<int> t;
      for (int x : s) t.push_back(((rf ? 28 - x : x) + sh) % 28);
      sort(t.begin(), t.end());
      if (best.empty() || t < best) best = t;
    }
    return best;
  };
  map<vector<int>, int> pairOrb, tripOrb;
  vector<array<int, 2>> pairs; vector<array<int, 3>> trips;
  for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) { auto c = canon({i, j}); if (!pairOrb.count(c)) pairOrb[c] = pairOrb.size(); }
  for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) { auto c = canon({i, j, k}); if (!tripOrb.count(c)) tripOrb[c] = tripOrb.size(); }
  int np = pairOrb.size(), nt = tripOrb.size();
  fprintf(stderr, "%s: pair orbits %d triple orbits %d\n", dihedral ? "dihedral" : "cyclic", np, nt);
  vector<Named> out;
  for (int sI = 0; sI < samples; sI++) {
    vector<int> pc(np, 0), tc(nt, 0);
    int lin = rng() % 3;
    int kp = rng() % 3, kt = 1 + rng() % 4;
    for (int t = 0; t < kp; t++) pc[rng() % np] = 1 + rng() % 2;
    for (int t = 0; t < kt; t++) tc[rng() % nt] = 1 + rng() % 2;
    Named nf;
    nf.name = string(dihedral ? "dihedral" : "cyclic") + ":s" + to_string(sI) + ":l" + to_string(lin);
    for (int i = 0; i < np; i++) if (pc[i]) nf.name += ":p" + to_string(i) + "=" + to_string(pc[i]);
    for (int i = 0; i < nt; i++) if (tc[i]) nf.name += ":t" + to_string(i) + "=" + to_string(tc[i]);
    for (int i = 0; i < 28; i++) nf.F.lin[i] = lin;
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) nf.F.setQ(i, j, pc[pairOrb[canon({i, j})]]);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) nf.F.setC(i, j, k, tc[tripOrb[canon({i, j, k})]]);
    if (!nf.F.zero()) out.push_back(nf);
  }
  return out;
}

// F27 = F3[t]/(t^3 - t - 1), elements as base-3 digit triples
struct F27 { int c[3]; };
static int e27(const F27& a) { return a.c[0] + 3 * a.c[1] + 9 * a.c[2]; }
static F27 d27(int x) { F27 a; a.c[0] = x % 3; a.c[1] = x / 3 % 3; a.c[2] = x / 9; return a; }
static int add27(int x, int y) { F27 a = d27(x), b = d27(y), r; for (int i = 0; i < 3; i++) r.c[i] = (a.c[i] + b.c[i]) % 3; return e27(r); }
static int mul27(int x, int y) {
  F27 a = d27(x), b = d27(y);
  int p[5] = {0, 0, 0, 0, 0};
  for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) p[i + j] += a.c[i] * b.c[j];
  // t^3 = t + 1 ; t^4 = t^2 + t
  for (int k = 4; k >= 3; k--) { p[k - 2] += p[k]; p[k - 3] += p[k]; p[k] = 0; }
  F27 r; for (int i = 0; i < 3; i++) r.c[i] = p[i] % 3;
  return e27(r);
}
static int tr27(int x) { int x3 = mul27(x, mul27(x, x)); int x9 = mul27(x3, mul27(x3, x3)); return d27(add27(add27(x, x3), x9)).c[0]; }

static vector<Named> famNormTrace(int samples, unsigned seed) {
  // coordinates 0..26 = F27 elements, 27 = infinity.  Coefficients are traces of
  // random F27-linear combinations of the elementary symmetric functions of the
  // index elements (a Dickson/trace-form family; invariant only under small groups).
  mt19937 rng(seed);
  vector<Named> out;
  for (int sI = 0; sI < samples; sI++) {
    int L[10];
    for (int i = 0; i < 10; i++) L[i] = rng() % 27;
    Named nf;
    nf.name = "normtrace:s" + to_string(sI);
    for (int i = 0; i < 10; i++) nf.name += ":" + to_string(L[i]);
    for (int a = 0; a < 27; a++) nf.F.lin[a] = tr27(mul27(L[0], mul27(a, mul27(a, a))));  // Tr(l0 a^3) = Tr-twisted
    nf.F.lin[27] = L[9] % 3;
    for (int a = 0; a < 27; a++) for (int b = a + 1; b < 27; b++)
      nf.F.setQ(a, b, tr27(add27(mul27(L[1], mul27(a, b)), mul27(L[2], add27(a, b)))));
    for (int a = 0; a < 27; a++) nf.F.setQ(a, 27, tr27(mul27(L[3], mul27(a, mul27(a, a)))) + tr27(mul27(L[4], a)));
    for (int a = 0; a < 27; a++) for (int b = a + 1; b < 27; b++) for (int c = b + 1; c < 27; c++) {
      int s1 = add27(add27(a, b), c), s2 = add27(add27(mul27(a, b), mul27(b, c)), mul27(a, c)), s3 = mul27(mul27(a, b), c);
      nf.F.setC(a, b, c, tr27(add27(add27(mul27(L[5], s3), mul27(L[6], s2)), mul27(L[7], mul27(s1, mul27(s1, s1))))));
    }
    for (int a = 0; a < 27; a++) for (int b = a + 1; b < 27; b++) nf.F.setC(a, b, 27, tr27(mul27(L[8], mul27(a, b))));
    if (!nf.F.zero()) out.push_back(nf);
  }
  return out;
}

static void witness27(Cubic& F) {  // e2 + 2 e3 on coordinates 0..26 (standing N = 27 partner)
  for (int i = 0; i < 27; i++) for (int j = i + 1; j < 27; j++) {
    F.setQ(i, j, 1);
    for (int k = j + 1; k < 27; k++) F.setC(i, j, k, 2);
  }
}

static vector<Named> famPert27(int samples, unsigned seed) {
  mt19937 rng(seed);
  vector<Named> out;
  for (int sI = 0; sI < samples; sI++) {
    Named nf;
    witness27(nf.F);
    int k = 1 + sI % 6;
    nf.name = "pert27:s" + to_string(sI) + ":k" + to_string(k);
    for (int t = 0; t < k; t++) {
      int deg = 1 + rng() % 3, c = 1 + rng() % 2;
      vector<int> v;
      while ((int)v.size() < deg) { int x = rng() % 28; if (find(v.begin(), v.end(), x) == v.end()) v.push_back(x); }
      if (rng() % 2) v[0] = 27;  // bias perturbations toward the new coordinate
      sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
      nf.F.addMono(v, c);
      nf.name += ":";
      for (int x : v) nf.name += to_string(x) + ".";
      nf.name += "+" + to_string(c);
    }
    out.push_back(nf);
  }
  return out;
}

static vector<Named> famExt27() {  // witness + x27 * (alpha + beta e1 + gamma e2)
  vector<Named> out;
  for (int a = 0; a < 3; a++) for (int b = 0; b < 3; b++) for (int g = 0; g < 3; g++) {
    Named nf;
    witness27(nf.F);
    nf.name = "ext27:" + to_string(a) + to_string(b) + to_string(g);
    nf.F.lin[27] = a;
    for (int i = 0; i < 27; i++) { nf.F.setQ(i, 27, b); for (int j = i + 1; j < 27; j++) nf.F.setC(i, j, 27, g); }
    out.push_back(nf);
  }
  return out;
}

static vector<Named> famTwoBlock(int samples, unsigned seed) {
  mt19937 rng(seed);
  int splits[4] = {14, 16, 20, 24};
  vector<Named> out;
  for (int sI = 0; sI < samples; sI++) {
    int A = splits[sI % 4];
    int p[9];
    for (int i = 0; i < 9; i++) p[i] = rng() % 3;
    Named nf;
    nf.name = "twoblock:" + to_string(A) + "+" + to_string(28 - A) + ":";
    for (int i = 0; i < 9; i++) nf.name += char('0' + p[i]);
    auto blk = [&](int v) { return v < A ? 0 : 1; };
    for (int i = 0; i < 28; i++) nf.F.lin[i] = p[blk(i) * 3];
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) nf.F.setQ(i, j, blk(i) == blk(j) ? p[blk(i) * 3 + 1] : p[6]);
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) {
      int nb = blk(i) + blk(j) + blk(k), v;
      if (nb == 0) v = p[2]; else if (nb == 3) v = p[5]; else if (nb == 1) v = p[7]; else v = p[8];
      nf.F.setC(i, j, k, v);
    }
    if (!nf.F.zero() && !nf.F.symmetric()) out.push_back(nf);
  }
  return out;
}

static vector<Named> famLowRank(int samples, unsigned seed) {
  // F = l1 l2 l3 + l4 l5 + l6 (or l1 l2 l3 + l4 l5 l6), l_i random F3 linear forms
  // with zero constant term, of support size 4..28, multilinearized on the cube.
  mt19937 rng(seed);
  vector<Named> out;
  for (int sI = 0; sI < samples; sI++) {
    int L[6][28];
    for (int t = 0; t < 6; t++) {
      int sup = 4 + rng() % 25;
      for (int i = 0; i < 28; i++) L[t][i] = 0;
      for (int r = 0; r < sup; r++) L[t][rng() % 28] = 1 + rng() % 2;
    }
    bool twoCubes = sI % 2;
    Named nf;
    nf.name = string("lowrank:s") + to_string(sI) + (twoCubes ? ":3+3" : ":3+2+1");
    for (int i = 0; i < 28; i++) if (L[0][i]) for (int j = 0; j < 28; j++) if (L[1][j]) for (int k = 0; k < 28; k++) if (L[2][k])
      nf.F.addMono({i, j, k}, L[0][i] * L[1][j] * L[2][k]);
    if (twoCubes) {
      for (int i = 0; i < 28; i++) if (L[3][i]) for (int j = 0; j < 28; j++) if (L[4][j]) for (int k = 0; k < 28; k++) if (L[5][k])
        nf.F.addMono({i, j, k}, L[3][i] * L[4][j] * L[5][k]);
    } else {
      for (int i = 0; i < 28; i++) if (L[3][i]) for (int j = 0; j < 28; j++) if (L[4][j]) nf.F.addMono({i, j}, L[3][i] * L[4][j]);
      for (int i = 0; i < 28; i++) if (L[5][i]) nf.F.addMono({i}, L[5][i]);
    }
    if (!nf.F.zero()) out.push_back(nf);
  }
  return out;
}

// Orbit-invariant cubics for the stabiliser of infinity in PSL(2,27) acting on
// PG(1,27) = F27 u {inf}: z -> s^2 z + b (order 351).  (PSL(2,27) itself is
// 3-homogeneous on 28 points, so its invariant cubics are all symmetric.)
static vector<Named> famPSLstab(int samples, unsigned seed) {
  const int INF = 27;
  int g = -1;
  for (int c = 2; c < 27 && g < 0; c++) { int x = 1, ord = 0; do { x = mul27(x, c); ord++; } while (x != 1); if (ord == 26) g = c; }
  int g2 = mul27(g, g);
  auto gen = [&](int k, int z) -> int { if (z == INF) return INF; return k == 0 ? add27(z, 1) : mul27(g2, z); };
  auto orbits = [&](int r) {
    map<vector<int>, int> orb; int n = 0;
    vector<int> cur(r);
    function<void(int, int)> rec = [&](int pos, int start) {
      if (pos == r) {
        if (orb.count(cur)) return;
        vector<vector<int>> st = {cur}; orb[cur] = n;
        while (!st.empty()) {
          auto c = st.back(); st.pop_back();
          for (int gk = 0; gk < 2; gk++) {
            vector<int> d(r); for (int i = 0; i < r; i++) d[i] = gen(gk, c[i]);
            sort(d.begin(), d.end());
            if (!orb.count(d)) { orb[d] = n; st.push_back(d); }
          }
        }
        n++; return;
      }
      for (int x = start; x < 28; x++) { cur[pos] = x; rec(pos + 1, x + 1); }
    };
    rec(0, 0);
    return make_pair(orb, n);
  };
  auto [o1, n1] = orbits(1); auto [o2, n2] = orbits(2); auto [o3, n3] = orbits(3);
  fprintf(stderr, "PSL(2,27)_inf orbits: points %d pairs %d triples %d\n", n1, n2, n3);
  mt19937 rng(seed);
  vector<Named> out;
  for (int sI = 0; sI < samples; sI++) {
    vector<int> c1(n1), c2(n2), c3(n3);
    for (int& x : c1) x = rng() % 3;
    for (int& x : c2) x = rng() % 3;
    for (int& x : c3) x = rng() % 3;
    Named nf;
    nf.name = "pslstab:s" + to_string(sI) + ":";
    for (int x : c1) nf.name += char('0' + x);
    nf.name += "/"; for (int x : c2) nf.name += char('0' + x);
    nf.name += "/"; for (int x : c3) nf.name += char('0' + x);
    for (auto& [v, o] : o1) nf.F.lin[v[0]] = c1[o];
    for (auto& [v, o] : o2) nf.F.setQ(v[0], v[1], c2[o]);
    for (auto& [v, o] : o3) nf.F.setC(v[0], v[1], v[2], c3[o]);
    if (!nf.F.zero() && !nf.F.symmetric()) out.push_back(nf);
  }
  return out;
}

static vector<Named> famThreeBlock(int samples, unsigned seed, int A, int B) {
  // blocks [0,A), [A,A+B), [A+B,28); per-block e1,e2,e3 coefficients, one coefficient per
  // unordered block pair for cross quadratics, and per block-type for cross cubics.
  mt19937 rng(seed);
  vector<Named> out;
  auto blk = [&](int v) { return v < A ? 0 : (v < A + B ? 1 : 2); };
  for (int sI = 0; sI < samples; sI++) {
    int p[9], cq[3], cc[7];
    for (int& x : p) x = rng() % 3;
    for (int& x : cq) x = rng() % 3;
    for (int& x : cc) x = rng() % 3;
    Named nf;
    nf.name = "block3:" + to_string(A) + "+" + to_string(B) + "+" + to_string(28 - A - B) + ":";
    for (int x : p) nf.name += char('0' + x);
    nf.name += "/";
    for (int x : cq) nf.name += char('0' + x);
    nf.name += "/";
    for (int x : cc) nf.name += char('0' + x);
    for (int i = 0; i < 28; i++) nf.F.lin[i] = p[3 * blk(i)];
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) {
      int a = blk(i), b = blk(j);
      nf.F.setQ(i, j, a == b ? p[3 * a + 1] : cq[a + b - 1]);
    }
    for (int i = 0; i < 28; i++) for (int j = i + 1; j < 28; j++) for (int k = j + 1; k < 28; k++) {
      int a = blk(i), b = blk(j), c = blk(k), v;
      if (a == b && b == c) v = p[3 * a + 2];
      else if (a != b && b != c && a != c) v = cc[6];
      else { int X = (a == b) ? a : (a == c ? a : b); int Y = a + b + c - 2 * X; v = cc[X * 2 + (Y > X ? Y - 1 : Y)]; }
      nf.F.setC(i, j, k, v);
    }
    if (!nf.F.zero() && !nf.F.symmetric()) out.push_back(nf);
  }
  return out;
}

int main(int argc, char** argv) {
  if (argc < 6) { fprintf(stderr, "usage: n28 family threads cap out.tsv certdir [samples seed]\n"); return 1; }
  initMonos();
  string fam = argv[1];
  int threads = atoi(argv[2]);
  long long cap = atoll(argv[3]);
  string out = argv[4], certdir = argv[5];
  int samples = argc > 6 ? atoi(argv[6]) : 200;
  unsigned seed = argc > 7 ? atoi(argv[7]) : 1;
  double limit = argc > 8 ? atof(argv[8]) : 170;
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds((long long)(limit * 1000));
  vector<Named> Fs;
  if (fam == "t8") Fs = famT8();
  else if (fam == "ag3") Fs = famAG3();
  else if (fam == "unital") Fs = famUnital();
  else if (fam == "twist4x7") Fs = famTwist(4, 7);
  else if (fam == "twist7x4") Fs = famTwist(7, 4);
  else if (fam == "cyclic") Fs = famCyclic(false, samples, seed);
  else if (fam == "dihedral") Fs = famCyclic(true, samples, seed);
  else if (fam == "normtrace") Fs = famNormTrace(samples, seed);
  else if (fam == "pert27") Fs = famPert27(samples, seed);
  else if (fam == "ext27") Fs = famExt27();
  else if (fam == "pslstab") Fs = famPSLstab(samples, seed);
  else if (fam == "block3a") Fs = famThreeBlock(samples, seed, 9, 9);
  else if (fam == "block3b") Fs = famThreeBlock(samples, seed, 8, 10);
  else if (fam == "twoblock") Fs = famTwoBlock(samples, seed);
  else if (fam == "lowrank") Fs = famLowRank(samples, seed);
  else { fprintf(stderr, "unknown family\n"); return 1; }
  fprintf(stderr, "%s: %zu polynomials\n", fam.c_str(), Fs.size());
  FILE* fo = fopen(out.c_str(), "a");
  mutex mu;
  atomic<size_t> next(0);
  vector<thread> th;
  for (int t = 0; t < threads; t++)
    th.emplace_back([&] {
      while (true) {
        size_t i = next++;
        if (i >= Fs.size() || late()) break;
        const Named& nf = Fs[i];
        Outcome o = runF(nf.F, cap);
        // certificate statistics
        int wh[N + 1] = {};
        u32 supp = 0;
        for (u32 x : o.cert) { wh[__builtin_popcount(x)]++; supp |= x; }
        string hist;
        for (int w = 1; w <= N; w++) if (wh[w]) hist += to_string(w) + ":" + to_string(wh[w]) + " ";
        lock_guard<mutex> g(mu);
        fprintf(fo, "%s\t%s\t%s\t%s\t%lld\t%d\t%d\t%zu\t%d\t%s\n", fam.c_str(), nf.name.c_str(), nf.F.symmetric() ? "sym" : "nonsym", o.status.c_str(), o.streamed, o.rank,
                o.lastWeight, o.cert.size(), __builtin_popcount(supp), hist.c_str());
        fflush(fo);
        if (o.status != "UNSAT_CERT" || true) {
          string safe = nf.name;
          for (char& c : safe) if (!isalnum((unsigned char)c)) c = '_';
          if (safe.size() > 120) safe = safe.substr(0, 120);
          string path = certdir + "/" + safe + ".json";
          FILE* f = fopen(path.c_str(), "w");
          if (!f) { fprintf(stderr, "cannot write %s\n", path.c_str()); exit(3); }
          fprintf(f, "{\"name\":\"%s\",\"status\":\"%s\",\"lin\":[", nf.name.c_str(), o.status.c_str());
          for (int a = 0; a < N; a++) fprintf(f, "%s%d", a ? "," : "", nf.F.lin[a]);
          fprintf(f, "],\"quad\":[");
          bool first = true;
          for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) if (nf.F.quad[a][b]) { fprintf(f, "%s[%d,%d,%d]", first ? "" : ",", a, b, nf.F.quad[a][b]); first = false; }
          fprintf(f, "],\"cub\":[");
          first = true;
          for (int a = 0; a < N; a++) for (int b = a + 1; b < N; b++) for (int c = b + 1; c < N; c++) {
            int v = nf.F.cub[(a * N + b) * N + c];
            if (v) { fprintf(f, "%s[%d,%d,%d,%d]", first ? "" : ",", a, b, c, v); first = false; }
          }
          fprintf(f, "],\"q\":[");
          first = true;
          for (int c = 0; c < (int)o.q.size(); c++) if (o.q[c]) { fprintf(f, "%s%u", first ? "" : ",", monoMask[c]); first = false; }
          fprintf(f, "],\"cert\":[");
          for (size_t j = 0; j < o.cert.size(); j++) fprintf(f, "%s%u", j ? "," : "", o.cert[j]);
          fprintf(f, "]}\n");
          fclose(f);
        }
        fprintf(stderr, "%s %s streamed=%lld rank=%d |T|=%zu\n", nf.name.c_str(), o.status.c_str(), o.streamed, o.rank, o.cert.size());
      }
    });
  for (auto& x : th) x.join();
  fclose(fo);
  return 0;
}
