// Z/6Z matching-vector search by unions of S_m coordinate orbits.
//
// A pattern P = (a, b, marks) with marks (s_i, t_i) in Z6^2 \ {(0,0)} stands
// for every pair u = a*1 + sum s_i e_{p_i}, v = b*1 + sum t_i e_{p_i} over
// injective placements p of the marks.  For u from P and v from Q,
//   <u,v> = m a_P b_Q + b_Q sum s_P + a_P sum t_Q + sum_{(i,j) in sigma} s_i t_j
// where sigma is the partial matching of marks sharing a coordinate.  The set
// of reachable sums over sigma is computed by a small DP, so compatibility of
// two orbits is exact and independent of placements (m >= 2*kmax).
//
// Usage: mvsearch m kmax seconds threads seed out.json
// Writes the best union found as explicit vectors plus its patterns.
// Optimality over the pattern class is claimed only if the exact
// branch-and-bound finishes (printed as CLIQUE_OPTIMAL); otherwise UNKNOWN.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned long long ull;

static int m, kmax;

struct Pat {
  int a, b;
  vector<int> s, t;  // marks, sorted lexicographically by (s,t)
  double w;          // orbit size
  int sumS, sumT;
};

// reachable values of sum s_i t_sigma(i) over partial injections sigma
static int reach(const vector<int>& S, const vector<int>& T) {
  int ks = S.size(), kt = T.size();
  // dp[mask] = bitmask of values reachable after processing prefix of S
  vector<int> dp(1 << kt, 0), nd(1 << kt);
  dp[0] = 1;
  for (int i = 0; i < ks; i++) {
    fill(nd.begin(), nd.end(), 0);
    for (int mask = 0; mask < (1 << kt); mask++) {
      if (!dp[mask]) continue;
      nd[mask] |= dp[mask];  // s_i unmatched
      for (int j = 0; j < kt; j++)
        if (!(mask >> j & 1)) {
          int add = (S[i] * T[j]) % 6, vals = 0;
          for (int v = 0; v < 6; v++)
            if (dp[mask] >> v & 1) vals |= 1 << ((v + add) % 6);
          nd[mask | 1 << j] |= vals;
        }
    }
    dp.swap(nd);
  }
  int r = 0;
  for (int x : dp) r |= x;
  return r;
}

// within one orbit: reachable values over sigma that do NOT give the same element
static int reachSelfNonId(const Pat& P) {
  int k = P.s.size();
  // state: mask, value, flag (all matched so far map i -> equal mark)
  // process i in order; flag stays true only if i is matched to an equal mark
  vector<array<int, 2>> dp(1 << k), nd(1 << k);
  for (auto& x : dp) x = {0, 0};
  dp[0][1] = 1;
  for (int i = 0; i < k; i++) {
    for (auto& x : nd) x = {0, 0};
    for (int mask = 0; mask < (1 << k); mask++)
      for (int f = 0; f < 2; f++) {
        int cur = dp[mask][f];
        if (!cur) continue;
        nd[mask][0] |= cur;  // i unmatched -> not identity
        for (int j = 0; j < k; j++)
          if (!(mask >> j & 1)) {
            int add = (P.s[i] * P.t[j]) % 6, vals = 0;
            for (int v = 0; v < 6; v++)
              if (cur >> v & 1) vals |= 1 << ((v + add) % 6);
            bool eq = (P.s[i] == P.s[j] && P.t[i] == P.t[j]);
            nd[mask | 1 << j][f && eq] |= vals;
          }
      }
    dp.swap(nd);
  }
  int r = 0;
  for (int mask = 0; mask < (1 << k); mask++) {
    r |= dp[mask][0];
    if (mask != (1 << k) - 1) r |= dp[mask][1];
  }
  return r;
}

static double orbitSize(const Pat& P) {
  int k = P.s.size();
  double w = 1;
  for (int i = 0; i < k; i++) w *= (m - i);
  map<pair<int, int>, int> mult;
  for (int i = 0; i < k; i++) mult[{P.s[i], P.t[i]}]++;
  for (auto& [key, c] : mult)
    for (int i = 2; i <= c; i++) w /= i;
  return w;
}

static vector<Pat> pats;
static vector<vector<ull>> adj;  // bitset adjacency
static int V;

static inline bool hasEdge(int i, int j) { return adj[i][j >> 6] >> (j & 63) & 1; }

// ---------------- max weight clique ----------------
static vector<int> bestSet;
static double bestW = 0;
static mutex mtx;

static double cliqueW(const vector<int>& c) {
  double s = 0;
  for (int x : c) s += pats[x].w;
  return s;
}

static void localSearch(unsigned seed, double secs) {
  mt19937_64 rng(seed);
  auto t0 = chrono::steady_clock::now();
  vector<int> order(V);
  iota(order.begin(), order.end(), 0);
  vector<char> in(V);
  vector<int> conflicts(V);  // number of clique members NOT adjacent
  while (true) {
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (el > secs) break;
    // randomized greedy start: sort by weight * random factor
    vector<pair<double, int>> key(V);
    for (int i = 0; i < V; i++) key[i] = {-pats[i].w * (0.5 + (rng() % 1000) / 1000.0), i};
    sort(key.begin(), key.end());
    fill(in.begin(), in.end(), 0);
    fill(conflicts.begin(), conflicts.end(), 0);
    vector<int> cl;
    auto addv = [&](int v) {
      in[v] = 1;
      cl.push_back(v);
      for (int u = 0; u < V; u++)
        if (u != v && !hasEdge(u, v)) conflicts[u]++;
    };
    auto remv = [&](int v) {
      in[v] = 0;
      cl.erase(find(cl.begin(), cl.end(), v));
      for (int u = 0; u < V; u++)
        if (u != v && !hasEdge(u, v)) conflicts[u]--;
    };
    for (auto& [kk, v] : key)
      if (!in[v] && conflicts[v] == 0) addv(v);
    // swap moves: add v, drop its conflicting members, accept if not worse
    double cw = cliqueW(cl);
    int stall = 0;
    while (stall < 4 * V) {
      int v = rng() % V;
      if (in[v]) { stall++; continue; }
      double loss = 0;
      vector<int> drop;
      for (int x : cl)
        if (!hasEdge(x, v)) { loss += pats[x].w; drop.push_back(x); }
      if (pats[v].w - loss >= 0 || (rng() % 1000 == 0 && drop.size() <= 1)) {
        for (int x : drop) remv(x);
        addv(v);
        // greedily refill
        for (auto& [kk, u] : key)
          if (!in[u] && conflicts[u] == 0) addv(u);
        double nw = cliqueW(cl);
        if (nw > cw) stall = 0; else stall++;
        cw = nw;
      } else stall++;
      if (cw > bestW) {
        lock_guard<mutex> g(mtx);
        if (cw > bestW) { bestW = cw; bestSet = cl; }
      }
    }
  }
}

// exact B&B with weighted greedy coloring bound
static bool bbTimeout;
static chrono::steady_clock::time_point bbStart;
static double bbLimit;
static vector<int> bbCur;
static double bbCurW;

static void expand(vector<int>& cand) {
  if (bbTimeout) return;
  if (chrono::duration<double>(chrono::steady_clock::now() - bbStart).count() > bbLimit) { bbTimeout = true; return; }
  if (cand.empty()) {
    if (bbCurW > bestW) { bestW = bbCurW; bestSet = bbCur; }
    return;
  }
  // weighted coloring bound: greedily partition cand into independent sets;
  // bound = sum over color classes of max weight
  int n = cand.size();
  vector<int> col(n, -1);
  vector<double> colMax;
  vector<vector<int>> classes;
  for (int i = 0; i < n; i++) {
    int v = cand[i], c = 0;
    for (; c < (int)classes.size(); c++) {
      bool ok = true;
      for (int u : classes[c]) if (hasEdge(u, v)) { ok = false; break; }
      if (ok) break;
    }
    if (c == (int)classes.size()) { classes.push_back({}); colMax.push_back(0); }
    classes[c].push_back(v);
    colMax[c] = max(colMax[c], pats[v].w);
  }
  // order: process classes; prefix bound
  vector<int> ord;
  vector<double> ub;
  double acc = 0;
  for (int c = 0; c < (int)classes.size(); c++) {
    acc += colMax[c];
    for (int v : classes[c]) { ord.push_back(v); ub.push_back(acc); }
  }
  for (int i = (int)ord.size() - 1; i >= 0; i--) {
    if (bbCurW + ub[i] <= bestW) return;
    int v = ord[i];
    vector<int> nc;
    for (int j = 0; j < i; j++) if (hasEdge(v, ord[j])) nc.push_back(ord[j]);
    bbCur.push_back(v);
    bbCurW += pats[v].w;
    expand(nc);
    bbCur.pop_back();
    bbCurW -= pats[v].w;
    if (bbTimeout) return;
  }
  if (bbCurW > bestW) { bestW = bbCurW; bestSet = bbCur; }
}

int main(int argc, char** argv) {
  if (argc < 7) { fprintf(stderr, "usage: m kmax seconds threads seed out.json\n"); return 1; }
  m = atoi(argv[1]); kmax = atoi(argv[2]);
  double secs = atof(argv[3]);
  int threads = atoi(argv[4]);
  unsigned seed = atoi(argv[5]);
  string out = argv[6];
  if (m < 2 * kmax) { fprintf(stderr, "need m >= 2*kmax\n"); return 1; }
  // enumerate patterns
  vector<int> markList;
  for (int s = 0; s < 6; s++) for (int t = 0; t < 6; t++) if (s || t) markList.push_back(s * 6 + t);
  vector<vector<int>> msets;  // multisets of mark indices (non-decreasing)
  function<void(vector<int>&, int)> gen = [&](vector<int>& cur, int start) {
    msets.push_back(cur);
    if ((int)cur.size() == kmax) return;
    for (int i = start; i < (int)markList.size(); i++) { cur.push_back(markList[i]); gen(cur, i); cur.pop_back(); }
  };
  vector<int> cur;
  gen(cur, 0);
  fprintf(stderr, "multisets=%zu\n", msets.size());
  // validity in parallel
  vector<vector<Pat>> part(threads);
  {
    vector<thread> th;
    for (int tI = 0; tI < threads; tI++)
      th.emplace_back([&, tI] {
        for (size_t idx = tI; idx < msets.size(); idx += threads) {
          auto& ms = msets[idx];
          for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) {
            Pat P; P.a = a; P.b = b;
            P.sumS = P.sumT = 0;
            int selfDot = 0;
            for (int x : ms) { P.s.push_back(x / 6); P.t.push_back(x % 6); P.sumS += x / 6; P.sumT += x % 6; selfDot += (x / 6) * (x % 6); }
            int ip0 = ((ll)m * a * b + b * P.sumS + a * P.sumT) % 6;
            if ((ip0 + selfDot) % 6 != 0) continue;
            int A = reachSelfNonId(P);
            int need = (6 - ip0) % 6;
            if (A >> need & 1) continue;
            P.w = orbitSize(P);
            part[tI].push_back(P);
          }
        }
      });
    for (auto& x : th) x.join();
  }
  for (auto& p : part) for (auto& P : p) pats.push_back(P);
  V = pats.size();
  fprintf(stderr, "valid patterns V=%d\n", V);
  if (secs == 0) {  // count-only mode: valid S_m-orbit patterns by number of marks
    vector<int> h(kmax + 1, 0);
    for (auto& P : pats) h[P.s.size()]++;
    printf("m=%d (m mod 6 = %d) valid patterns by mark count:", m, m % 6);
    for (int k = 0; k <= kmax; k++) printf(" k%d=%d", k, h[k]);
    printf("\n");
    return 0;
  }
  // cache reach by nonzero s-multiset (of P) and nonzero t-multiset (of Q)
  map<vector<int>, int> sId, tId;
  vector<int> pS(V), pT(V);
  vector<vector<int>> sL, tL;
  for (int i = 0; i < V; i++) {
    vector<int> s, t;
    for (int x : pats[i].s) if (x) s.push_back(x);
    for (int x : pats[i].t) if (x) t.push_back(x);
    sort(s.begin(), s.end()); sort(t.begin(), t.end());
    auto it = sId.find(s);
    if (it == sId.end()) { int id = sL.size(); sId[s] = id; sL.push_back(s); pS[i] = id; } else pS[i] = it->second;
    auto jt = tId.find(t);
    if (jt == tId.end()) { int id = tL.size(); tId[t] = id; tL.push_back(t); pT[i] = id; } else pT[i] = jt->second;
  }
  int nS = sL.size(), nT = tL.size();
  vector<unsigned char> R((size_t)nS * nT);
  for (int i = 0; i < nS; i++) for (int j = 0; j < nT; j++) R[(size_t)i * nT + j] = reach(sL[i], tL[j]);
  fprintf(stderr, "reach table %d x %d\n", nS, nT);
  int words = (V + 63) / 64;
  adj.assign(V, vector<ull>(words, 0));
  {
    vector<thread> th;
    for (int tI = 0; tI < threads; tI++)
      th.emplace_back([&, tI] {
        for (int i = tI; i < V; i += threads)
          for (int j = 0; j < V; j++) {
            if (i == j) continue;
            const Pat &P = pats[i], &Q = pats[j];
            int ip0 = ((ll)m * P.a * Q.b + Q.b * P.sumS + P.a * Q.sumT) % 6;
            int A = R[(size_t)pS[i] * nT + pT[j]];
            if (A >> ((6 - ip0) % 6) & 1) continue;
            int ip1 = ((ll)m * Q.a * P.b + P.b * Q.sumS + Q.a * P.sumT) % 6;
            int B = R[(size_t)pS[j] * nT + pT[i]];
            if (B >> ((6 - ip1) % 6) & 1) continue;
            adj[i][j >> 6] |= 1ULL << (j & 63);
          }
      });
    for (auto& x : th) x.join();
  }
  ll E = 0;
  for (int i = 0; i < V; i++) for (int w = 0; w < words; w++) E += __builtin_popcountll(adj[i][w]);
  fprintf(stderr, "edges(directed both)=%lld\n", E);
  // local search
  {
    vector<thread> th;
    for (int tI = 0; tI < threads; tI++) th.emplace_back(localSearch, seed * 1000 + tI, secs * 0.5);
    for (auto& x : th) x.join();
  }
  fprintf(stderr, "local search best=%.0f\n", bestW);
  // exact B&B
  bbStart = chrono::steady_clock::now();
  bbLimit = secs * 0.5;
  bbTimeout = false;
  {
    vector<int> all(V);
    iota(all.begin(), all.end(), 0);
    sort(all.begin(), all.end(), [&](int x, int y) { return pats[x].w < pats[y].w; });
    bbCur.clear(); bbCurW = 0;
    expand(all);
  }
  bool optimal = !bbTimeout;
  printf("m=%d kmax=%d V=%d best=%.0f %s\n", m, kmax, V, bestW, optimal ? "CLIQUE_OPTIMAL" : "CLIQUE_OPTIMALITY_UNKNOWN");
  // expand family
  vector<vector<int>> U, W;
  for (int pi : bestSet) {
    const Pat& P = pats[pi];
    int k = P.s.size();
    vector<int> idx(k);
    iota(idx.begin(), idx.end(), 0);
    // distinct orderings of marks (multiset permutations), placed on increasing positions
    vector<pair<int, int>> mk(k);
    for (int i = 0; i < k; i++) mk[i] = {P.s[i], P.t[i]};
    sort(mk.begin(), mk.end());
    do {
      vector<int> pos(k);
      // combinations of k positions out of m
      vector<int> c(k);
      iota(c.begin(), c.end(), 0);
      while (true) {
        vector<int> u(m, P.a), v(m, P.b);
        for (int i = 0; i < k; i++) { u[c[i]] = (P.a + mk[i].first) % 6; v[c[i]] = (P.b + mk[i].second) % 6; }
        U.push_back(u); W.push_back(v);
        int i = k - 1;
        while (i >= 0 && c[i] == m - k + i) i--;
        if (i < 0) break;
        c[i]++;
        for (int j = i + 1; j < k; j++) c[j] = c[j - 1] + 1;
      }
    } while (next_permutation(mk.begin(), mk.end()));
  }
  printf("expanded M=%zu\n", U.size());
  FILE* f = fopen(out.c_str(), "w");
  fprintf(f, "{\"m\":%d,\"M\":%zu,\"kmax\":%d,\"clique\":\"%s\",\"patterns\":[", m, U.size(), kmax, optimal ? "optimal_over_Sm_orbit_patterns" : "unknown");
  for (size_t q = 0; q < bestSet.size(); q++) {
    const Pat& P = pats[bestSet[q]];
    fprintf(f, "%s[%d,%d", q ? "," : "", P.a, P.b);
    for (size_t i = 0; i < P.s.size(); i++) fprintf(f, ",[%d,%d]", P.s[i], P.t[i]);
    fprintf(f, "]");
  }
  fprintf(f, "],\"u\":[");
  for (size_t i = 0; i < U.size(); i++) { fprintf(f, "%s\"", i ? "," : ""); for (int x : U[i]) fputc('0' + x, f); fputc('"', f); }
  fprintf(f, "],\"v\":[");
  for (size_t i = 0; i < W.size(); i++) { fprintf(f, "%s\"", i ? "," : ""); for (int x : W[i]) fputc('0' + x, f); fputc('"', f); }
  fprintf(f, "]}\n");
  fclose(f);
  return 0;
}
