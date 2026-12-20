// hyperq.cpp -- sparse quartic hypergraph b over F3 + exact F2 q-feasibility (CEGAR) engine.
//
// Problem: find q over F2, b over F3, multilinear, deg <= D, q(0)=b(0)=0, such that for every
// nonzero x in {0,1}^N: q(x) != 0 (mod 2) or b(x) != 0 (mod 3).
//
// For a fixed b, the q side is the F2 linear system  sum_{S subset x, 1<=|S|<=D} q_S = 1
// for every x in Z(b)\{0}.  Columns are the monomial orbits of an odd-order permutation group G.
// If b is G-invariant this loses nothing: if q is valid, so is every g.q, and the sum of the
// |G| (odd) translates is a valid G-invariant q.  With G trivial the system is the full one.
//
// Pieces
//   * F2Sys      incremental bit-packed echelon basis, RHS bit, optional row-combination tracking
//                (gives an explicit dual certificate: an odd set of active points whose rows sum to 0).
//   * Subcube    evaluates q (F2) and b (F3, bit-sliced) on a whole 2^K subcube via restriction +
//                Mobius/zeta transform.  Used for random sampling, CEGAR counterexamples and the
//                exhaustive scan of all 2^N points (outer 2^(N-K) restrictions, multithreaded).
//   * anneal     multi-start annealing over sparse b (G-invariant orbit sums, or free monomials).
//
// Build: g++ -O3 -march=native -fopenmp -o hyperq hyperq.cpp
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint64_t u64;
typedef int64_t i64;

static double now_s() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
static double T0 = now_s();
static double DEADLINE = 1e18;
static bool timed_out() { return now_s() > DEADLINE; }

struct Rng { u64 s; Rng(u64 x) : s(x * 0x9E3779B97F4A7C15ULL + 12345) {}
  u64 next() { u64 z = (s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
  u64 below(u64 n) { return next() % n; }
  double unif() { return (next() >> 11) * (1.0 / 9007199254740992.0); } };

// ---------------------------------------------------------------- monomial indexing
static int N, D;
static u64 Cb[70][70];
static u64 OFF[10];
static int NMONO;
static vector<u64> MONO;   // rank -> mask
static inline int mrank(u64 m) { int k = __builtin_popcountll(m); u64 r = OFF[k]; int i = 1; while (m) { r += Cb[__builtin_ctzll(m)][i++]; m &= m - 1; } return (int)r; }
static void init_index() {
  for (int n = 0; n < 70; n++) { Cb[n][0] = 1; for (int k = 1; k < 70; k++) Cb[n][k] = n ? Cb[n-1][k-1] + Cb[n-1][k] : 0; }
  OFF[1] = 0; for (int k = 1; k <= D; k++) OFF[k+1] = OFF[k] + Cb[N][k];
  NMONO = (int)OFF[D+1]; MONO.assign(NMONO, 0);
  // enumerate all subsets of size 1..D
  for (int k = 1; k <= D; k++) {
    vector<int> c(k); for (int i = 0; i < k; i++) c[i] = i;
    while (true) { u64 m = 0; for (int i = 0; i < k; i++) m |= 1ULL << c[i]; MONO[mrank(m)] = m;
      int i = k - 1; while (i >= 0 && c[i] == N - k + i) i--; if (i < 0) break; c[i]++; for (int j = i + 1; j < k; j++) c[j] = c[j-1] + 1; }
  }
}

// ---------------------------------------------------------------- group
struct Group {
  string name; vector<vector<int>> el;   // all elements
  vector<int> orb;                        // mono rank -> orbit id
  vector<vector<int>> mem;                // orbit -> member ranks
  int norb = 0;
  static u64 app(const vector<int>& p, u64 m) { u64 r = 0; while (m) { r |= 1ULL << p[__builtin_ctzll(m)]; m &= m - 1; } return r; }
  u64 canon(u64 x) const { u64 b = x; for (auto& p : el) { u64 y = app(p, x); if (y < b) b = y; } return b; }
  void build(const string& g) {
    name = g; vector<vector<int>> gens;
    int m = (N % 2) ? N : N - 1;   // odd cycle length; fixes var N-1 when N even
    string gg = g;
    if (g.rfind("cycm", 0) == 0) { m = stoi(g.substr(4)); gg = "cyc"; if (m % 2 == 0 || m > N) { fprintf(stderr, "cycm needs odd m <= N\n"); exit(1); } }  // m-cycle on vars 0..m-1, rest fixed
    if (g != "none") {
      vector<int> s(N); for (int i = 0; i < N; i++) s[i] = i; for (int i = 0; i < m; i++) s[i] = (i + 1) % m; gens.push_back(s);
      if (gg == "cyc3" || gg == "cyc9") {
        int ord = gg == "cyc3" ? 3 : 9; int a = -1;
        for (int c = 2; c < m && a < 0; c++) { long long v = 1; int o = 0; do { v = v * c % m; o++; } while (v != 1 && o < m); if (o == ord) a = c; }
        if (a < 0) { fprintf(stderr, "no multiplier of order %d mod %d\n", ord, m); exit(1); }
        vector<int> t(N); for (int i = 0; i < N; i++) t[i] = i; for (int i = 0; i < m; i++) t[i] = (int)((long long)i * a % m); gens.push_back(t);
      } else if (gg != "cyc") { fprintf(stderr, "unknown group %s\n", g.c_str()); exit(1); }
    }
    vector<int> id(N); for (int i = 0; i < N; i++) id[i] = i; el = {id};
    set<vector<int>> seen = {id};
    for (size_t h = 0; h < el.size(); h++) for (auto& s : gens) { vector<int> c(N); for (int i = 0; i < N; i++) c[i] = s[el[h][i]]; if (!seen.count(c)) { seen.insert(c); el.push_back(c); } }
    if (el.size() % 2 == 0) { fprintf(stderr, "group order %zu is even: reduction not exact\n", el.size()); exit(1); }
    orb.assign(NMONO, -1); mem.clear();
    for (int r = 0; r < NMONO; r++) if (orb[r] < 0) {
      vector<int> M; set<int> S; for (auto& p : el) { int rr = mrank(app(p, MONO[r])); if (!S.count(rr)) { S.insert(rr); M.push_back(rr); } }
      for (int rr : M) orb[rr] = norb; mem.push_back(M); norb++;
    }
  }
};
static Group G;

// ---------------------------------------------------------------- polynomials
struct BPoly { vector<pair<u64,int>> mono; vector<int> sym; // sym: coefficients on e_k (k=0..D), if nonempty
  int eval(u64 x) const {
    if (!sym.empty()) { int w = __builtin_popcountll(x); long long s = 0; for (int k = 1; k <= D; k++) s += sym[k] * (long long)(Cb[w][k] % 3); return (int)(s % 3); }
    int s = 0; for (auto& [m, c] : mono) if ((x & m) == m) s += c; return s % 3; }
};
static void expand_sym(BPoly& b) { b.mono.clear(); for (int r = 0; r < NMONO; r++) { int k = __builtin_popcountll(MONO[r]); if (b.sym[k] % 3) b.mono.push_back({MONO[r], b.sym[k] % 3}); } }

// row of point x over the orbit columns (ncols = G.norb), RHS at bit ncols
static void point_row(u64 x, u64* row, int W) {
  memset(row, 0, W * 8);
  int p[64], w = 0; for (u64 t = x; t; t &= t - 1) p[w++] = __builtin_ctzll(t);
  auto tog = [&](u64 r) { int c = G.orb[r]; row[c >> 6] ^= 1ULL << (c & 63); };
  for (int a = 0; a < w; a++) { u64 r1 = Cb[p[a]][1]; tog(OFF[1] + r1);
    if (D < 2) continue;
    for (int b2 = a + 1; b2 < w; b2++) { u64 r2 = r1 + Cb[p[b2]][2]; tog(OFF[2] + r2);
      if (D < 3) continue;
      for (int c = b2 + 1; c < w; c++) { u64 r3 = r2 + Cb[p[c]][3]; tog(OFF[3] + r3);
        if (D < 4) continue;
        for (int d = c + 1; d < w; d++) tog(OFF[4] + r3 + Cb[p[d]][4]); } } }
  int nc = G.norb; row[nc >> 6] |= 1ULL << (nc & 63);
}

// ---------------------------------------------------------------- F2 incremental system
struct F2Sys {
  int nc, W; bool track; int MW = 0;
  vector<u64> rows; vector<int> pivcol; vector<int> pivof; vector<vector<u64>> comb;
  int nrows = 0, ndrop = 0, mincert = INT_MAX; long long sumcert = 0;
  F2Sys(int nc_, bool tr, int maxrows) : nc(nc_), W((nc_ + 1 + 63) / 64), track(tr) { pivof.assign(nc + 1, -1); MW = (maxrows + 63) / 64; }
  // returns 0 new pivot, 1 dependent consistent, 2 inconsistent (dropped)
  int add(const u64* r0) {
    vector<u64> r(r0, r0 + W); vector<u64> cb; int id = nrows++;
    if (track) { if (id >= MW * 64) { MW *= 2; for (auto& c : comb) c.resize(MW, 0); } cb.assign(MW, 0); cb[id >> 6] |= 1ULL << (id & 63); }
    for (int w = 0; w < W;) {
      u64 x = r[w]; if (!x) { w++; continue; }
      int col = w * 64 + __builtin_ctzll(x);
      if (col == nc) { ndrop++; if (track) { int pc = 0; for (u64 v : cb) pc += __builtin_popcountll(v); mincert = min(mincert, pc); sumcert += pc; } return 2; }
      int p = pivof[col];
      if (p < 0) { pivof[col] = (int)pivcol.size(); pivcol.push_back(col); rows.insert(rows.end(), r.begin(), r.end()); if (track) comb.push_back(cb); return 0; }
      const u64* pr = &rows[(size_t)p * W]; for (int j = w; j < W; j++) r[j] ^= pr[j];
      if (track) { auto& pc = comb[p]; for (int j = 0; j < MW; j++) cb[j] ^= pc[j]; }
    }
    return 1;
  }
  int rank() const { return (int)pivcol.size(); }
  vector<uint8_t> solve(Rng* rng = nullptr) const {   // free vars 0 (or random)
    vector<u64> x(W, 0);
    if (rng) for (int c = 0; c < nc; c++) if (pivof[c] < 0 && (rng->next() & 1)) x[c >> 6] |= 1ULL << (c & 63);
    vector<int> order(pivcol.size()); iota(order.begin(), order.end(), 0);
    sort(order.begin(), order.end(), [&](int a, int b) { return pivcol[a] > pivcol[b]; });
    for (int i : order) { const u64* r = &rows[(size_t)i * W]; int c = pivcol[i];
      int par = (r[nc >> 6] >> (nc & 63)) & 1; u64 save = x[nc >> 6]; x[nc >> 6] &= ~(1ULL << (nc & 63));
      for (int j = 0; j < W; j++) par ^= __builtin_popcountll(r[j] & x[j]) & 1; x[nc >> 6] = save;
      if (par) x[c >> 6] |= 1ULL << (c & 63); }
    vector<uint8_t> q(nc); for (int c = 0; c < nc; c++) q[c] = (x[c >> 6] >> (c & 63)) & 1; return q;
  }
};

static vector<u64> expand_q(const vector<uint8_t>& qo) { vector<u64> m; for (int o = 0; o < G.norb; o++) if (qo[o]) for (int r : G.mem[o]) m.push_back(MONO[r]); return m; }

// ---------------------------------------------------------------- subcube evaluator
static const u64 MS[6] = {0xAAAAAAAAAAAAAAAAULL, 0xCCCCCCCCCCCCCCCCULL, 0xF0F0F0F0F0F0F0F0ULL, 0xFF00FF00FF00FF00ULL, 0xFFFF0000FFFF0000ULL, 0xFFFFFFFF00000000ULL};
static inline void add3(u64& x1, u64& x2, u64 y1, u64 y2) { u64 n = ~(x1 | x2), ny = ~(y1 | y2); u64 r1 = (n & y1) | (x1 & ny) | (x2 & y2); u64 r2 = (n & y2) | (x2 & ny) | (x1 & y1); x1 = r1; x2 = r2; }
struct Subcube {
  int K; size_t nW; vector<u64> qa, bl, bh, viol;
  Subcube(int K_) : K(K_), nW(((size_t)1 << K_) / 64), qa(nW), bl(nW), bh(nW), viol(nW) {}
  // evaluate on {pdep(i, inner) | ufull}; returns #violations (q=0 and b=0, excluding the origin)
  u64 eval(const vector<u64>& qm, const BPoly& b, u64 inner, u64 ufull) {
    fill(qa.begin(), qa.end(), 0); fill(bl.begin(), bl.end(), 0); fill(bh.begin(), bh.end(), 0);
    for (u64 m : qm) { u64 mo = m & ~inner; if ((ufull & mo) == mo) { u64 i = _pext_u64(m, inner); qa[i >> 6] ^= 1ULL << (i & 63); } }
    for (auto& [m, c] : b.mono) { u64 mo = m & ~inner; if ((ufull & mo) == mo) { u64 i = _pext_u64(m, inner); u64 bit = 1ULL << (i & 63);
        u64 y1 = c == 1 ? bit : 0, y2 = c == 2 ? bit : 0; add3(bl[i >> 6], bh[i >> 6], y1, y2); } }
    // zeta transforms
    for (size_t j = 0; j < nW; j++) { u64 a = qa[j], l = bl[j], h = bh[j];
      for (int i = 0; i < 6; i++) { int s = 1 << i; a ^= (a << s) & MS[i]; add3(l, h, (l << s) & MS[i], (h << s) & MS[i]); }
      qa[j] = a; bl[j] = l; bh[j] = h; }
    for (size_t s = 1; s < nW; s <<= 1) for (size_t base = 0; base < nW; base += 2 * s) {
      u64* A = &qa[base]; u64* L = &bl[base]; u64* H = &bh[base];
      for (size_t j = 0; j < s; j++) { A[s + j] ^= A[j]; u64 x1 = L[s + j], x2 = H[s + j], y1 = L[j], y2 = H[j];
        u64 n = ~(x1 | x2), ny = ~(y1 | y2); L[s + j] = (n & y1) | (x1 & ny) | (x2 & y2); H[s + j] = (n & y2) | (x2 & ny) | (x1 & y1); } }
    u64 cnt = 0;
    for (size_t j = 0; j < nW; j++) { u64 v = ~(bl[j] | bh[j]) & ~qa[j]; viol[j] = v; }
    if (ufull == 0) viol[0] &= ~1ULL;
    for (size_t j = 0; j < nW; j++) cnt += __builtin_popcountll(viol[j]);
    return cnt;
  }
  u64 zeros_b(const BPoly& b, u64 inner, u64 ufull) {  // reuse eval with q = empty -> viol = Z(b)\0
    static const vector<u64> none; return eval(none, b, inner, ufull); }
  // pick up to k random set bits of viol, map to points
  void pick(u64 inner, u64 ufull, int k, Rng& rng, vector<u64>& out) {
    vector<size_t> nz; for (size_t j = 0; j < nW; j++) if (viol[j]) nz.push_back(j);
    if (nz.empty()) return;
    for (int t = 0; t < k; t++) { size_t j = nz[rng.below(nz.size())]; u64 v = viol[j]; int pc = __builtin_popcountll(v); int s = (int)rng.below(pc);
      while (s--) v &= v - 1; u64 idx = j * 64 + __builtin_ctzll(v); out.push_back(_pdep_u64(idx, inner) | ufull); }
  }
};
static u64 rand_inner(int K, Rng& rng) { vector<int> v(N); iota(v.begin(), v.end(), 0); for (int i = 0; i < K; i++) swap(v[i], v[i + rng.below(N - i)]); u64 m = 0; for (int i = 0; i < K; i++) m |= 1ULL << v[i]; return m; }
static u64 rand_outer(u64 inner, Rng& rng) { return rng.next() & ~inner & ((N == 64) ? ~0ULL : ((1ULL << N) - 1)); }

// exhaustive scan of all 2^N points; returns total violations, collects up to maxc counterexamples
static int KX = 20;
static long long exact_scan(const vector<u64>& qm, const BPoly& b, int threads, vector<u64>& cex, size_t maxc, bool& complete) {
  int K = min(N, KX); u64 inner = (K == 64) ? ~0ULL : ((1ULL << K) - 1); u64 nout = 1ULL << (N - K);
  atomic<u64> next(0); atomic<long long> total(0); mutex mu; atomic<bool> abort(false);
  auto work = [&](int tid) { Subcube sc(K); Rng rng(777 + tid);
    while (!abort) { u64 t = next++; if (t >= nout) break; if ((t & 63) == 0 && timed_out()) { abort = true; break; }
      u64 uf = t << K; long long c = (long long)sc.eval(qm, b, inner, uf); if (c) { total += c; lock_guard<mutex> g(mu); if (cex.size() < maxc) sc.pick(inner, uf, (int)min<size_t>(8, maxc - cex.size()), rng, cex); } } };
  vector<thread> th; for (int i = 0; i < threads; i++) th.emplace_back(work, i); for (auto& x : th) x.join();
  complete = !abort; return total;
}

// ---------------------------------------------------------------- b generation / statistics
struct BState { map<int,int> t; bool inv; };   // inv: key = orbit id; else key = mono rank. value in {1,2}
static BPoly to_poly(const BState& s) { BPoly b; for (auto& [k, c] : s.t) { if (s.inv) for (int r : G.mem[k]) b.mono.push_back({MONO[r], c}); else b.mono.push_back({MONO[k], c}); } return b; }
static vector<vector<int>> ORB_BY_DEG, MONO_BY_DEG;
static double avg_deg4(const BPoly& b) { int e = 0; for (auto& [m, c] : b.mono) if (__builtin_popcountll(m) == D) e++; return (double)D * e / N; }  // avg vertex degree of the top-degree hypergraph
static int count_deg(const BPoly& b, int k) { int e = 0; for (auto& [m, c] : b.mono) if (__builtin_popcountll(m) == k) e++; return e; }
// largest class of pairwise interchangeable variables (transposition invariance of b)
static int core_size(const BPoly& b) {
  map<u64,int> M; for (auto& [m, c] : b.mono) M[m] = c;
  vector<int> par(N); iota(par.begin(), par.end(), 0); function<int(int)> f = [&](int x) { return par[x] == x ? x : par[x] = f(par[x]); };
  for (int i = 0; i < N; i++) for (int j = i + 1; j < N; j++) { if (f(i) == f(j)) continue; bool ok = true;
      for (auto& [m, c] : b.mono) { u64 bi = (m >> i) & 1, bj = (m >> j) & 1; if (bi == bj) continue; u64 m2 = m ^ (1ULL << i) ^ (1ULL << j); auto it = M.find(m2); if (it == M.end() || it->second != c) { ok = false; break; } }
      if (ok) par[f(i)] = f(j); }
  map<int,int> cnt; int best = 0; for (int i = 0; i < N; i++) best = max(best, ++cnt[f(i)]); return best;
}
static BState random_b(bool inv, double avgdeg, int n3, int n2, int n1, Rng& rng) {
  BState s; s.inv = inv;
  auto& pool = inv ? ORB_BY_DEG : MONO_BY_DEG;
  auto sz = [&](int k) { return inv ? (int)G.mem[k].size() : 1; };
  double e4 = 0, target = avgdeg * N / (double)D;   // top-degree (D-uniform) hyperedges
  while (e4 < target && !pool[D].empty()) { int k = pool[D][rng.below(pool[D].size())]; if (s.t.count(k)) continue; s.t[k] = 1 + (int)rng.below(2); e4 += sz(k); }
  int cnt[4] = {0, n1, n2, n3};
  for (int d = 1; d < D; d++) for (int i = 0; i < cnt[d] && !pool[d].empty(); i++) { int k = pool[d][rng.below(pool[d].size())]; s.t[k] = 1 + (int)rng.below(2); }
  return s;
}

// ---------------------------------------------------------------- scoring / CEGAR
struct Opt { int M = 4000; int Lw = 4; int rounds = 60; int subcubes = 64; int perround = 256; int threads = 4; bool track = true; int K = 16; int verify_threads = 4; bool randfree = false; };
static Opt OPT;
static vector<u64> LOWREPS;   // canonical orbit representatives of points with 1 <= |x| <= Lw
static void build_lowreps() {
  set<u64> S; for (int k = 1; k <= OPT.Lw; k++) {
    vector<int> c(k); for (int i = 0; i < k; i++) c[i] = i;
    while (true) { u64 m = 0; for (int i = 0; i < k; i++) m |= 1ULL << c[i]; S.insert(G.canon(m));
      int i = k - 1; while (i >= 0 && c[i] == N - k + i) i--; if (i < 0) break; c[i]++; for (int j = i + 1; j < k; j++) c[j] = c[j-1] + 1; } }
  LOWREPS.assign(S.begin(), S.end()); sort(LOWREPS.begin(), LOWREPS.end(), [](u64 a, u64 b) { int pa = __builtin_popcountll(a), pb = __builtin_popcountll(b); return pa != pb ? pa < pb : a < b; });
}
// ---------------------------------------------------------------- exact (D+1)-set lemma
// If a (D+1)-set S contains no monomial support of b, then b = 0 on the subcube {x subset S}, so q = 1 on its
// 2^(D+1)-1 nonzero points and q(0) = 0: sum_{x subset S} q(x) = 1.  That sum is the x^S-coefficient of q,
// which is 0 for deg q <= D.  So U(b) = #uncovered (D+1)-sets must be 0 for any valid pair (any q).
static vector<int> FS_ALL, FS_REP; static vector<int> FS_REPW; static int FS_SUB = 0;   // flattened subset-rank lists
static void build_fivesets() {
  int k = D + 1; FS_SUB = (1 << k) - 2; vector<int> c(k); for (int i = 0; i < k; i++) c[i] = i; map<u64,int> repw;
  while (true) { u64 m = 0; for (int i = 0; i < k; i++) m |= 1ULL << c[i];
    for (u64 t = (m - 1) & m; t; t = (t - 1) & m) FS_ALL.push_back(mrank(t));
    repw[G.canon(m)]++;
    int i = k - 1; while (i >= 0 && c[i] == N - k + i) i--; if (i < 0) break; c[i]++; for (int j = i + 1; j < k; j++) c[j] = c[j-1] + 1; }
  for (auto& [m, w] : repw) { for (u64 t = (m - 1) & m; t; t = (t - 1) & m) FS_REP.push_back(mrank(t)); FS_REPW.push_back(w); }
}
static long long uncovered(const BPoly& b, bool inv) {
  vector<uint8_t> pres(NMONO, 0); for (auto& [m, c] : b.mono) pres[mrank(m)] = 1;
  const vector<int>& L = inv ? FS_REP : FS_ALL; long long u = 0; size_t nsets = L.size() / FS_SUB;
  for (size_t s = 0; s < nsets; s++) { const int* r = &L[s * FS_SUB]; bool hit = false; for (int j = 0; j < FS_SUB; j++) if (pres[r[j]]) { hit = true; break; } if (!hit) u += inv ? FS_REPW[s] : 1; }
  return u;
}
static bool FS_ON = false, FS_INV = true;

struct Result { int status = 0; // 0 infeasible (drops>0), 1 infeasible after CEGAR, 2 exact witness, 3 undecided (round cap), 4 aborted by the wall-clock cap
  long long U = -1; int drops = 0, rank = 0, rows = 0, rounds = 0, mincert = -1; double avgcert = 0; long long exact_viol = -1; double t = 0, density = 0; vector<uint8_t> q; };
static double score_of(const Result& r) { if (r.status == 4) return 1e18; if (r.status == 5) return 1e6 + r.U; if (r.status == 2) return 0; if (r.status == 0) return r.drops; if (r.status == 1) return 0.5 + 0.4 / (1 + r.rounds); return 0.5; }

// main evaluation of a fixed b. full=true: continue CEGAR to an exact verdict; else stop at seed drops.
static atomic<long long> N_CEGAR(0), N_EXACT(0);
static Result evaluate_b(const BPoly& b, Rng& rng, bool full, bool verbose, bool stop_first_drop = false, u64 sample_seed = 0) {
  Result R; double t0 = now_s(); Rng srng(sample_seed ? sample_seed : rng.next());   // common random numbers when sample_seed is fixed
  if (FS_ON) { R.U = uncovered(b, FS_INV); if (R.U > 0) { R.status = 5; R.t = now_s() - t0; if (verbose) printf("  (D+1)-set lemma: %lld uncovered %d-sets -> infeasible for every q\n", R.U, D + 1); return R; } }
  F2Sys sys(G.norb, OPT.track, OPT.M + 4096);
  vector<u64> row(sys.W);
  // seeds: low-weight orbit reps in Z(b), then uniform random zeros of b, by weight
  vector<u64> pts; for (u64 x : LOWREPS) if (b.eval(x) == 0) pts.push_back(x);
  vector<u64> rnd; long long tried = 0, hit = 0; u64 full_mask = (N == 64) ? ~0ULL : ((1ULL << N) - 1);
  while ((int)(pts.size() + rnd.size()) < OPT.M && tried < 200LL * OPT.M) {
    u64 x; if (tried & 1) x = srng.next() & full_mask; else { int w = OPT.Lw + 1 + (int)srng.below(max(1, N - OPT.Lw)); vector<int> v(N); iota(v.begin(), v.end(), 0); x = 0; for (int i = 0; i < w && i < N; i++) { int j = i + (int)srng.below(N - i); swap(v[i], v[j]); x |= 1ULL << v[i]; } }
    tried++; if (x && b.eval(x) == 0) { hit++; rnd.push_back(x); } }
  R.density = tried ? (double)hit / tried : 0;
  sort(rnd.begin(), rnd.end(), [](u64 a, u64 c) { return __builtin_popcountll(a) < __builtin_popcountll(c); });
  pts.insert(pts.end(), rnd.begin(), rnd.end());
  for (u64 x : pts) { point_row(x, row.data(), sys.W); sys.add(row.data()); if (stop_first_drop && sys.ndrop) break; if (timed_out()) break; }
  R.drops = sys.ndrop; R.rank = sys.rank(); R.rows = sys.nrows; if (sys.ndrop && OPT.track) { R.mincert = sys.mincert; R.avgcert = (double)sys.sumcert / sys.ndrop; }
  if (verbose) printf("  seeds: %zu low-weight reps in Z(b), %zu random zeros (density %.4f), rank %d, drops %d, mincert %d  [%.2fs]\n", pts.size() - rnd.size(), rnd.size(), R.density, R.rank, R.drops, R.mincert, now_s() - t0);
  if (timed_out()) { R.status = 4; R.t = now_s() - t0; return R; }
  if (sys.ndrop || !full) { R.status = sys.ndrop ? 0 : 3; R.t = now_s() - t0; return R; }
  // CEGAR with random subcube sampling, then exact scan
  N_CEGAR++;
  int K = min(N, OPT.K); Subcube sc(K);
  for (int round = 1; round <= OPT.rounds; round++) {
    if (timed_out()) { R.status = 4; break; }
    vector<uint8_t> qo = sys.solve(OPT.randfree ? &rng : nullptr); vector<u64> qm = expand_q(qo);
    vector<u64> cex; u64 tot = 0;
    for (int s = 0; s < OPT.subcubes && (int)cex.size() < OPT.perround; s++) { u64 in = rand_inner(K, rng), uf = rand_outer(in, rng); u64 c = sc.eval(qm, b, in, uf); tot += c; if (c) sc.pick(in, uf, 8, rng, cex); }
    bool from_exact = false;
    if (cex.empty()) {   // candidate: exhaustive scan
      N_EXACT++; bool complete; double te = now_s(); long long v = exact_scan(qm, b, OPT.verify_threads, cex, OPT.perround, complete);
      if (verbose) printf("  round %d: 0 sampled violations -> exact scan of 2^%d points: %lld violations%s [%.1fs]\n", round, N, v, complete ? "" : " (INCOMPLETE: timeout)", now_s() - te);
      if (!complete) { R.status = 4; R.rounds = round; break; }
      if (v == 0) { R.status = 2; R.exact_viol = 0; R.q = qo; R.rounds = round; break; }
      from_exact = true;
    }
    int before = sys.ndrop;
    set<u64> seen; for (u64 x : cex) { u64 c = G.canon(x); if (seen.count(c)) continue; seen.insert(c); point_row(c, row.data(), sys.W); sys.add(row.data()); }
    if (verbose && (round <= 3 || round % 10 == 0 || sys.ndrop)) printf("  round %d: %llu sampled violations, +%zu rows%s, rank %d, drops %d\n", round, (unsigned long long)tot, seen.size(), from_exact ? " (exact cex)" : "", sys.rank(), sys.ndrop);
    R.rounds = round; R.rank = sys.rank(); R.rows = sys.nrows;
    if (sys.ndrop > before) { R.status = 1; R.drops = sys.ndrop; if (OPT.track) R.mincert = sys.mincert; break; }
    if (round == OPT.rounds) R.status = 3;
  }
  R.t = now_s() - t0; return R;
}

static void dump_pair(const string& fn, const vector<uint8_t>& qo, const BPoly& b) {
  FILE* f = fopen(fn.c_str(), "w"); fprintf(f, "N %d D %d group %s\n", N, D, G.name.c_str());
  vector<u64> qm = expand_q(qo); fprintf(f, "q %zu\n", qm.size()); for (u64 m : qm) { for (u64 t = m; t; t &= t - 1) fprintf(f, "%d ", __builtin_ctzll(t)); fprintf(f, "\n"); }
  fprintf(f, "b %zu\n", b.mono.size()); for (auto& [m, c] : b.mono) { fprintf(f, "%d :", c); for (u64 t = m; t; t &= t - 1) fprintf(f, " %d", __builtin_ctzll(t)); fprintf(f, "\n"); }
  fclose(f);
}
static void dump_b(const string& fn, const BPoly& b) { FILE* f = fopen(fn.c_str(), "w"); fprintf(f, "N %d D %d\nb %zu\n", N, D, b.mono.size()); for (auto& [m, c] : b.mono) { fprintf(f, "%d :", c); for (u64 t = m; t; t &= t - 1) fprintf(f, " %d", __builtin_ctzll(t)); fprintf(f, "\n"); } fclose(f); }
static BPoly read_b(const string& fn) { BPoly b; ifstream in(fn); string line; while (getline(in, line)) { auto p = line.find(':'); if (p == string::npos) continue; int c = stoi(line.substr(0, p)); istringstream ss(line.substr(p + 1)); u64 m = 0; int v; while (ss >> v) m |= 1ULL << v; b.mono.push_back({m, c}); } return b; }

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
  if (argc < 4) { fprintf(stderr, "usage: hyperq MODE N D [key=val...]\n"); return 1; }
  string mode = argv[1]; N = atoi(argv[2]); D = atoi(argv[3]);
  map<string,string> kv; for (int i = 4; i < argc; i++) { string a = argv[i]; auto p = a.find('='); kv[a.substr(0, p)] = p == string::npos ? "1" : a.substr(p + 1); }
  auto gi = [&](const string& k, double d) { return kv.count(k) ? stod(kv[k]) : d; };
  auto gs = [&](const string& k, const string& d) { return kv.count(k) ? kv[k] : d; };
  double cap = gi("time", 60); DEADLINE = T0 + cap;
  OPT.M = (int)gi("M", 4000); OPT.Lw = (int)gi("Lw", 4); OPT.rounds = (int)gi("rounds", 60); OPT.subcubes = (int)gi("subcubes", 64); OPT.perround = (int)gi("perround", 256);
  OPT.threads = (int)gi("threads", 4); OPT.verify_threads = (int)gi("vthreads", 4); OPT.track = gi("track", 1) != 0; OPT.K = (int)gi("K", 16); KX = (int)gi("KX", 20); OPT.randfree = gi("randfree", 0) != 0;
  u64 seed = (u64)gi("seed", 1);
  double ti = now_s(); init_index(); G.build(gs("group", "cyc"));
  ORB_BY_DEG.assign(D + 1, {}); MONO_BY_DEG.assign(D + 1, {});
  for (int o = 0; o < G.norb; o++) ORB_BY_DEG[__builtin_popcountll(MONO[G.mem[o][0]])].push_back(o);
  for (int r = 0; r < NMONO; r++) MONO_BY_DEG[__builtin_popcountll(MONO[r])].push_back(r);
  build_lowreps(); FS_ON = gi("fiveset", 0) != 0; FS_INV = gs("bmode", "inv") == "inv" && gs("group", "cyc") != "none";
  if (FS_ON || mode == "solve") build_fivesets();
  printf("hyperq %s N=%d D=%d group=%s |G|=%zu monomials=%d q-columns=%d lowreps(<=%d)=%zu cap=%.0fs [init %.2fs]\n", mode.c_str(), N, D, G.name.c_str(), G.el.size(), NMONO, G.norb, OPT.Lw, LOWREPS.size(), cap, now_s() - ti);
  fflush(stdout);

  if (mode == "solve") {   // fixed b: sym=a1,a2,..,aD  or bfile=path
    BPoly b; if (kv.count("sym")) { b.sym.assign(D + 1, 0); istringstream ss(kv["sym"]); string t; int k = 1; while (getline(ss, t, ',')) b.sym[k++] = ((stoi(t) % 3) + 3) % 3; expand_sym(b); }
    else b = read_b(kv["bfile"]);
    Rng rng(seed);
    printf("  b: %zu monomials, quartic avg degree %.2f, core %d, uncovered %d-sets %lld\n", b.mono.size(), avg_deg4(b), kv.count("sym") ? N : core_size(b), D + 1, uncovered(b, false));
    Result R = evaluate_b(b, rng, true, true);
    const char* st[] = {"INFEASIBLE (seed active set inconsistent)", "INFEASIBLE (CEGAR active set inconsistent)", "WITNESS (exact: 0 violations on all 2^N-1 nonzero points)", "UNDECIDED (CEGAR round cap)", "ABORTED (wall-clock cap)", "INFEASIBLE for every q ((D+1)-set lemma)"};
    printf("RESULT %s  rows=%d rank=%d drops=%d mincert=%d rounds=%d time=%.2fs\n", st[R.status], R.rows, R.rank, R.drops, R.mincert, R.rounds, now_s() - T0);
    if (R.status == 2 && kv.count("out")) dump_pair(kv["out"], R.q, b);
    return 0;
  }
  if (mode == "verify") {  // independent exact scan of a dumped pair
    ifstream in(kv["pair"]); string line; vector<u64> qm; BPoly b; int sect = 0;
    while (getline(in, line)) { if (line.rfind("q ", 0) == 0) { sect = 1; continue; } if (line.rfind("b ", 0) == 0) { sect = 2; continue; } if (line.rfind("N ", 0) == 0) continue;
      if (sect == 1) { istringstream ss(line); u64 m = 0; int v; while (ss >> v) m |= 1ULL << v; qm.push_back(m); }
      else if (sect == 2) { auto p = line.find(':'); int c = stoi(line.substr(0, p)); istringstream ss(line.substr(p + 1)); u64 m = 0; int v; while (ss >> v) m |= 1ULL << v; b.mono.push_back({m, c}); } }
    int maxdeg = 0; for (u64 m : qm) maxdeg = max(maxdeg, __builtin_popcountll(m)); for (auto& [m, c] : b.mono) maxdeg = max(maxdeg, __builtin_popcountll(m));
    vector<u64> cex; bool complete; long long v = exact_scan(qm, b, OPT.verify_threads, cex, 16, complete);
    printf("VERIFY %s: |q|=%zu |b|=%zu maxdeg=%d violations=%lld %s time=%.2fs\n", kv["pair"].c_str(), qm.size(), b.mono.size(), maxdeg, v, complete ? (v == 0 && maxdeg <= D ? "VERIFIED" : "FAILED") : "INCOMPLETE", now_s() - T0);
    for (u64 x : cex) printf("  cex %llx\n", (unsigned long long)x);
    return 0;
  }
  if (mode == "anneal") {
    bool inv = gs("bmode", "inv") == "inv"; double avgdeg = gi("avgdeg", 8); int n3 = (int)gi("n3", 2), n2 = (int)gi("n2", 2), n1 = (int)gi("n1", 0);
    double Tstart = gi("T", 30), Tend = gi("Tend", 1); int restart = (int)gi("restart", 400); double dmin = gi("dmin", 6), dmax = gi("dmax", 10);
    printf("  bmode=%s avgdeg=%.1f n3=%d n2=%d n1=%d M=%d threads=%d\n", inv ? "inv(G-orbit sums; q reduction exact)" : (G.el.size() == 1 ? "free(exact, trivial group)" : "free(LOSSY: q restricted to G-invariant)"), avgdeg, n3, n2, n1, OPT.M, OPT.threads);
    mutex mu; double gbest = 1e18; int nwit = 0; atomic<long long> evals(0); vector<double> plateau; atomic<int> found(0);
    string outdir = gs("out", ".");
    auto work = [&](int tid) {
      Rng rng(seed * 1000 + tid);
      while (!timed_out() && !found) {
        BState cur = random_b(inv, avgdeg, n3, n2, n1, rng); BPoly cb = to_poly(cur); u64 sseed = rng.next() | 1; Result cr = evaluate_b(cb, rng, false, false, false, sseed); double cs = score_of(cr);
        if (cr.status == 3) { cr = evaluate_b(cb, rng, true, false, false, sseed); cs = score_of(cr); } evals++;
        if (cr.status == 4) break;
        double best = cs; int since = 0; long long step = 0;
        while (!timed_out() && since < restart && !found) {
          BState nxt = cur; auto& pool = inv ? ORB_BY_DEG : MONO_BY_DEG;
          int mv = (int)rng.below(4);
          if (mv == 0 && !nxt.t.empty()) { auto it = nxt.t.begin(); advance(it, rng.below(nxt.t.size())); it->second = 3 - it->second; }       // +-1 flip
          else if (mv == 1) {   // hyperedge swap (degree preserved)
            vector<int> keys; for (auto& [k, c] : nxt.t) keys.push_back(k); if (keys.empty()) continue; int k = keys[rng.below(keys.size())]; int dg = __builtin_popcountll(MONO[inv ? G.mem[k][0] : k]);
            int k2 = pool[dg][rng.below(pool[dg].size())]; if (nxt.t.count(k2)) continue; int c = nxt.t[k]; nxt.t.erase(k); nxt.t[k2] = c; }
          else if (mv == 2) { int dg = 1 + (int)rng.below(D); int k2 = pool[dg][rng.below(pool[dg].size())]; if (nxt.t.count(k2)) nxt.t.erase(k2); else nxt.t[k2] = 1 + (int)rng.below(2); }  // toggle a term
          else { // move one vertex of a quartic edge (free mode) / swap two orbits
            vector<int> keys; for (auto& [k, c] : nxt.t) keys.push_back(k); if (keys.empty()) continue; int k = keys[rng.below(keys.size())];
            u64 m = MONO[inv ? G.mem[k][0] : k]; int pc = __builtin_popcountll(m); u64 t = m; int s = (int)rng.below(pc); while (s--) t &= t - 1; int v = __builtin_ctzll(t); int w = (int)rng.below(N); if ((m >> w) & 1) continue;
            u64 m2 = (m & ~(1ULL << v)) | (1ULL << w); int k2 = inv ? G.orb[mrank(m2)] : mrank(m2); if (nxt.t.count(k2)) continue; int c = nxt.t[k]; nxt.t.erase(k); nxt.t[k2] = c; }
          // b(0)=0 automatic (no constant term)
          BPoly nb = to_poly(nxt); double dg = avg_deg4(nb); if ((dg < dmin - 1e-9 || dg > dmax + 1e-9) && (dg < avg_deg4(cb) - 1e-9 ? dg < dmin - 1e-9 : dg > dmax + 1e-9)) { since++; continue; }   // hard density window (moves toward the window allowed)
          Result nr = evaluate_b(nb, rng, false, false, false, sseed); double ns = score_of(nr);
          if (nr.status == 3) { nr = evaluate_b(nb, rng, true, false, false, sseed); ns = score_of(nr); }
          evals++; step++;
          double T = Tstart * pow(Tend / Tstart, min(1.0, (double)step / restart));
          if (ns <= cs || rng.unif() < exp(-(ns - cs) / T)) { cur = nxt; cs = ns; cr = nr; cb = nb; }
          if (cs < best - 1e-9) { best = cs; since = 0; } else since++;
          if (nr.status == 2) {
            lock_guard<mutex> g(mu); nwit++; found = 1; string fn = outdir + "/witness_N" + to_string(N) + "_D" + to_string(D) + "_t" + to_string(tid) + ".txt"; dump_pair(fn, nr.q, nb);
            printf("[%.1fs] t%d WITNESS (exact) |b|=%zu deg4avg=%.2f core=%d -> %s\n", now_s() - T0, tid, nb.mono.size(), avg_deg4(nb), core_size(nb), fn.c_str()); fflush(stdout);
          }
        }
        if (best >= 1e17) break;
        lock_guard<mutex> g(mu); plateau.push_back(best);
        if (best < gbest) { gbest = best; dump_b(outdir + "/best_b_N" + to_string(N) + "_D" + to_string(D) + ".txt", cb); }
        printf("[%.1fs] t%d restart done: best %.3f (cur U %lld drops %d rank %d rows %d mincert %d avgcert %.1f dens %.3f |b|=%zu deg4avg=%.2f core=%d) global best %.3f evals %lld\n", now_s() - T0, tid, best, FS_ON ? cr.U : uncovered(cb, false), cr.drops, cr.rank, cr.rows, cr.mincert, cr.avgcert, cr.density, cb.mono.size(), avg_deg4(cb), core_size(cb), gbest, (long long)evals); fflush(stdout);
      }
    };
    vector<thread> th; for (int i = 0; i < OPT.threads; i++) th.emplace_back(work, i); for (auto& x : th) x.join();
    sort(plateau.begin(), plateau.end());
    printf("ANNEAL-END N=%d D=%d witnesses=%d global_best=%.3f restarts=%zu median_restart_best=%.3f evals=%lld seed-consistent(CEGAR)=%lld exact-scans=%lld time=%.1fs\n", N, D, nwit, gbest, plateau.size(), plateau.empty() ? -1.0 : plateau[plateau.size() / 2], (long long)evals, (long long)N_CEGAR, (long long)N_EXACT, now_s() - T0);
    return 0;
  }
  if (mode == "bench") {   // timing of the unrestricted / reduced F2 elimination on random Z(b) points
    Rng rng(seed); BState s = random_b(gs("bmode", "free") == "inv", gi("avgdeg", 8), 2, 2, 0, rng); BPoly b = to_poly(s);
    F2Sys sys(G.norb, false, 1 << 20); vector<u64> row(sys.W); u64 fm = (1ULL << N) - 1; double t0 = now_s(); long long n = 0; double tb = 0;
    vector<pair<int,double>> marks;
    while (!timed_out()) { u64 x = rng.next() & fm; if (!x || b.eval(x)) continue; double a = now_s(); point_row(x, row.data(), sys.W); tb += now_s() - a; sys.add(row.data()); n++;
      if ((n & (n - 1)) == 0 && n >= 256) { marks.push_back({sys.rank(), now_s() - t0}); printf("  rows %lld rank %d drops %d elapsed %.2fs (row-build %.2fs)\n", n, sys.rank(), sys.ndrop, now_s() - t0, tb); fflush(stdout); } }
    printf("BENCH cols=%d words/row=%d rows=%lld rank=%d drops=%d time=%.1fs rows/s=%.1f\n", G.norb, sys.W, n, sys.rank(), sys.ndrop, now_s() - t0, n / (now_s() - t0));
    return 0;
  }
  if (mode == "selftest") {  // subcube evaluator vs direct evaluation
    Rng rng(seed); BState s = random_b(false, gi("avgdeg", 8), 3, 3, 2, rng); BPoly b = to_poly(s);
    vector<u64> qm; for (int r = 0; r < NMONO; r++) if (rng.below(3) == 0) qm.push_back(MONO[r]);
    int K = min(N, OPT.K); Subcube sc(K); long long bad = 0, tot = 0;
    for (int t = 0; t < 20; t++) { u64 in = rand_inner(K, rng), uf = rand_outer(in, rng); sc.eval(qm, b, in, uf);
      for (int s2 = 0; s2 < 2000; s2++) { u64 idx = rng.below(1ULL << K); u64 x = _pdep_u64(idx, in) | uf; int qv = 0; for (u64 m : qm) if ((x & m) == m) qv ^= 1; int bv = b.eval(x);
        bool viol = x && qv == 0 && bv == 0; bool got = (sc.viol[idx >> 6] >> (idx & 63)) & 1; tot++; if (viol != got) bad++; } }
    // also row/solve consistency: random q orbit vector vs point_row parity
    F2Sys sys(G.norb, false, 16); vector<u64> row(sys.W); vector<uint8_t> qo(G.norb); for (auto& v : qo) v = rng.below(2); vector<u64> qm2 = expand_q(qo); long long bad2 = 0;
    for (int t = 0; t < 2000; t++) { u64 x = rng.next() & ((1ULL << N) - 1); point_row(x, row.data(), sys.W); int p = 0; for (int c = 0; c < G.norb; c++) if (qo[c] && ((row[c >> 6] >> (c & 63)) & 1)) p ^= 1; int qv = 0; for (u64 m : qm2) if ((x & m) == m) qv ^= 1; if (p != qv) bad2++; }
    printf("SELFTEST subcube mismatches %lld/%lld, row-parity mismatches %lld/2000\n", bad, tot, bad2);
    return 0;
  }
  fprintf(stderr, "unknown mode\n"); return 1;
}
