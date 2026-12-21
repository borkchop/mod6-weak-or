// Z/6Z matching vectors from unions of Young-subgroup orbits (multi-block patterns).
//
// Coordinates are split into blocks of sizes n_1..n_r.  A pattern gives each block b a
// background (a_b, b_b) for (u, v) and a multiset of marks (s, t) != (0,0); the orbit is
// every placement of the marks inside their blocks.  u and v profiles are independent.
// For u from P and v from Q,
//   <u,v> = sum_b [ n_b a_b b'_b + b'_b sum s_b + a_b sum t'_b + sum_{sigma_b} s t' ]
// over partial matchings sigma_b of P-marks to Q-marks inside block b that are
// realizable: |sigma_b| >= k_b(P) + k_b(Q) - n_b.  Reachable value sets are computed
// exactly by DP and combined by sumset, so compatibility is exact.
// Seeds: an S_m-orbit family (json "patterns") decomposed into blocks is forced into
// the vertex set and used as the initial clique; ruin-and-recreate then searches.
//
// usage: mvblock m "n1,n2,..." kmax seconds threads seed seed.json out.json [Vmax]
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long ull;

static int m, R, kmax;
static vector<int> nb;

struct BPat {
  vector<int> a, b;                // per block background
  vector<vector<int>> s, t;        // per block marks (sorted by (s,t))
  double w;
  bool forced = false;
};

static double fact(int n) { double r = 1; for (int i = 2; i <= n; i++) r *= i; return r; }

// DP: reachable values by match count, partial injections S->T
static vector<int> reachByCount(const vector<int>& S, const vector<int>& T) {
  int ks = S.size(), kt = T.size();
  // dp[mask] -> value bitmask ; match count = popcount(mask)
  vector<int> dp(1 << kt, 0), nd(1 << kt);
  dp[0] = 1;
  for (int i = 0; i < ks; i++) {
    fill(nd.begin(), nd.end(), 0);
    for (int mask = 0; mask < (1 << kt); mask++) {
      if (!dp[mask]) continue;
      nd[mask] |= dp[mask];
      for (int j = 0; j < kt; j++) if (!(mask >> j & 1)) {
        int add = S[i] * T[j] % 6, vals = 0;
        for (int v = 0; v < 6; v++) if (dp[mask] >> v & 1) vals |= 1 << ((v + add) % 6);
        nd[mask | 1 << j] |= vals;
      }
    }
    dp.swap(nd);
  }
  vector<int> byc(min(ks, kt) + 1, 0);
  for (int mask = 0; mask < (1 << kt); mask++) byc[__builtin_popcount(mask)] |= dp[mask];
  return byc;
}

static map<tuple<vector<int>, vector<int>, int>, int> cacheR;
static mutex cacheMu;
static int reachBlock(const vector<int>& S, const vector<int>& T, int n) {
  int need = max(0, (int)S.size() + (int)T.size() - n);
  auto key = make_tuple(S, T, need);
  {
    lock_guard<mutex> g(cacheMu);
    auto it = cacheR.find(key);
    if (it != cacheR.end()) return it->second;
  }
  auto byc = reachByCount(S, T);
  int r = 0;
  for (int c = need; c < (int)byc.size(); c++) r |= byc[c];
  lock_guard<mutex> g(cacheMu);
  cacheR[key] = r;
  return r;
}

// self, non-identity within one block (realizable), and all (incl identity)
static pair<int, int> selfBlock(const vector<int>& s, const vector<int>& t, int n) {
  int k = s.size();
  int need = max(0, 2 * k - n);
  vector<array<int, 2>> dp(1 << k), nd(1 << k);
  for (auto& x : dp) x = {0, 0};
  dp[0][1] = 1;
  for (int i = 0; i < k; i++) {
    for (auto& x : nd) x = {0, 0};
    for (int mask = 0; mask < (1 << k); mask++)
      for (int f = 0; f < 2; f++) {
        int cur = dp[mask][f];
        if (!cur) continue;
        nd[mask][0] |= cur;
        for (int j = 0; j < k; j++) if (!(mask >> j & 1)) {
          int add = s[i] * t[j] % 6, vals = 0;
          for (int v = 0; v < 6; v++) if (cur >> v & 1) vals |= 1 << ((v + add) % 6);
          bool eq = (s[i] == s[j] && t[i] == t[j]);
          nd[mask | 1 << j][f && eq] |= vals;
        }
      }
    dp.swap(nd);
  }
  int non = 0, all = 0;
  for (int mask = 0; mask < (1 << k); mask++) {
    if (__builtin_popcount(mask) < need) continue;
    all |= dp[mask][0] | dp[mask][1];
    non |= dp[mask][0];
    if (mask != (1 << k) - 1) non |= dp[mask][1];
  }
  return {non, all};
}

static inline int sumset(int A, int B) {
  int r = 0;
  for (int x = 0; x < 6; x++) if (A >> x & 1) for (int y = 0; y < 6; y++) if (B >> y & 1) r |= 1 << ((x + y) % 6);
  return r;
}
static inline int shift(int A, int c) { int r = 0; for (int x = 0; x < 6; x++) if (A >> x & 1) r |= 1 << ((x + c) % 6); return r; }

static double orbitW(const BPat& P) {
  double w = 1;
  for (int b = 0; b < R; b++) {
    int k = P.s[b].size();
    w *= fact(nb[b]) / fact(nb[b] - k);
    map<pair<int, int>, int> mult;
    for (int i = 0; i < k; i++) mult[{P.s[b][i], P.t[b][i]}]++;
    for (auto& [kk, c] : mult) w /= fact(c);
  }
  return w;
}

static int ip0(const BPat& P, const BPat& Q) {
  long long v = 0;
  for (int b = 0; b < R; b++) {
    int ss = 0, tt = 0;
    for (int x : P.s[b]) ss += x;
    for (int x : Q.t[b]) tt += x;
    v += (long long)nb[b] * P.a[b] * Q.b[b] + Q.b[b] * ss + P.a[b] * tt;
  }
  return (int)(v % 6);
}

static bool compatible(const BPat& P, const BPat& Q) {
  int A = 1;
  for (int b = 0; b < R; b++) A = sumset(A, reachBlock(P.s[b], Q.t[b], nb[b]));
  return !(shift(A, ip0(P, Q)) & 1);
}

static bool selfValid(const BPat& P) {
  int idv = ip0(P, P);
  vector<int> non(R), all(R);
  for (int b = 0; b < R; b++) {
    auto pr = selfBlock(P.s[b], P.t[b], nb[b]);
    non[b] = pr.first; all[b] = pr.second;
    for (size_t i = 0; i < P.s[b].size(); i++) idv += P.s[b][i] * P.t[b][i];
  }
  if (idv % 6) return false;
  int U = 0;
  for (int b = 0; b < R; b++) {
    int A = non[b];
    for (int c = 0; c < R; c++) if (c != b) A = sumset(A, all[c]);
    U |= A;
  }
  return !(shift(U, ip0(P, P)) & 1);
}

static string keyOf(const BPat& P) {
  string k;
  for (int b = 0; b < R; b++) {
    k += char('0' + P.a[b]); k += char('0' + P.b[b]); k += '[';
    for (size_t i = 0; i < P.s[b].size(); i++) { k += char('0' + P.s[b][i]); k += char('0' + P.t[b][i]); }
    k += ']';
  }
  return k;
}

static void normalize(BPat& P) {
  for (int b = 0; b < R; b++) {
    vector<pair<int, int>> v;
    for (size_t i = 0; i < P.s[b].size(); i++) v.push_back({P.s[b][i], P.t[b][i]});
    sort(v.begin(), v.end());
    for (size_t i = 0; i < v.size(); i++) { P.s[b][i] = v[i].first; P.t[b][i] = v[i].second; }
  }
}

int main(int argc, char** argv) {
  if (argc < 9) { fprintf(stderr, "usage\n"); return 1; }
  m = atoi(argv[1]);
  { string s = argv[2]; stringstream ss(s); string x; while (getline(ss, x, ',')) nb.push_back(stoi(x)); }
  R = nb.size();
  if (accumulate(nb.begin(), nb.end(), 0) != m) { fprintf(stderr, "block sizes must sum to m\n"); return 1; }
  kmax = atoi(argv[3]);
  double secs = atof(argv[4]);
  int threads = atoi(argv[5]);
  unsigned seed = atoi(argv[6]);
  string seedFile = argv[7], out = argv[8];
  size_t Vmax = argc > 9 ? atol(argv[9]) : 30000;
  double wmin = argc > 10 ? atof(argv[10]) : 2;
  auto t0 = chrono::steady_clock::now();
  auto elapsed = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

  // marks
  vector<pair<int, int>> marksAll, marksG;
  for (int s = 0; s < 6; s++) for (int t = 0; t < 6; t++) if (s || t) { marksAll.push_back({s, t}); if (s * t % 6) marksG.push_back({s, t}); }
  // per-block multiset lists
  vector<vector<vector<pair<int, int>>>> blockSets(R);
  for (int b = 0; b < R; b++) {
    int kb = nb[b] == 1 ? 0 : min(kmax, nb[b]);
    auto& ML = nb[b] <= 5 ? marksAll : marksG;
    vector<pair<int, int>> cur;
    function<void(int)> gen = [&](int start) {
      blockSets[b].push_back(cur);
      if ((int)cur.size() == kb) return;
      for (int i = start; i < (int)ML.size(); i++) { cur.push_back(ML[i]); gen(i); cur.pop_back(); }
    };
    gen(0);
  }
  // valid mark distributions (validity does not depend on backgrounds beyond ip0 = -G)
  vector<vector<int>> dists;  // indices into blockSets
  {
    vector<int> idx(R, 0);
    function<void(int, int)> rec = [&](int b, int used) {
      if (b == R) { dists.push_back(idx); return; }
      for (size_t i = 0; i < blockSets[b].size(); i++) {
        int k = blockSets[b][i].size();
        if (used + k > kmax) continue;
        idx[b] = i; rec(b + 1, used + k);
      }
    };
    rec(0, 0);
  }
  fprintf(stderr, "mark distributions: %zu\n", dists.size());
  // backgrounds: all 36^R
  int nBG = 1; for (int b = 0; b < R; b++) nBG *= 36;
  vector<BPat> pats;
  mutex mu;
  {
    atomic<size_t> next(0);
    vector<thread> th;
    for (int tI = 0; tI < threads; tI++)
      th.emplace_back([&] {
        vector<BPat> loc;
        while (true) {
          size_t i = next++;
          if (i >= dists.size()) break;
          BPat P;
          P.a.assign(R, 0); P.b.assign(R, 0); P.s.assign(R, {}); P.t.assign(R, {});
          for (int b = 0; b < R; b++) for (auto& [s, t] : blockSets[b][dists[i][b]]) { P.s[b].push_back(s); P.t[b].push_back(t); }
          // validity with zero backgrounds tells us the non-identity set; test each bg cheaply
          int G = 0;
          vector<int> non(R), all(R);
          for (int b = 0; b < R; b++) {
            auto pr = selfBlock(P.s[b], P.t[b], nb[b]);
            non[b] = pr.first; all[b] = pr.second;
            for (size_t j = 0; j < P.s[b].size(); j++) G += P.s[b][j] * P.t[b][j];
          }
          int U = 0;
          for (int b = 0; b < R; b++) { int A = non[b]; for (int c = 0; c < R; c++) if (c != b) A = sumset(A, all[c]); U |= A; }
          G %= 6;
          if (U >> G & 1) continue;  // need ip0 = -G, and -ip0 = G must avoid U
          for (int bg = 0; bg < nBG; bg++) {
            int x = bg;
            for (int b = 0; b < R; b++) { P.a[b] = x % 36 / 6; P.b[b] = x % 6; x /= 36; }
            if ((ip0(P, P) + G) % 6) continue;
            P.w = orbitW(P);
            if (P.w >= wmin) loc.push_back(P);
          }
        }
        lock_guard<mutex> g(mu);
        for (auto& P : loc) pats.push_back(P);
      });
    for (auto& x : th) x.join();
  }
  fprintf(stderr, "valid block patterns: %zu (%.1fs)\n", pats.size(), elapsed());
  // decompose the S_m seed family into block patterns
  vector<BPat> seeds;
  double seedW = 0;
  {
    ifstream f(seedFile);
    string s((istreambuf_iterator<char>(f)), {});
    size_t p = s.find("\"patterns\":");
    p = s.find('[', p) + 1;
    vector<vector<int>> spats;
    while (s[p] != ']') {
      if (s[p] == ',') { p++; continue; }
      // parse [a,b,[s,t],...]
      vector<int> nums; int depth = 0;
      do {
        if (s[p] == '[') depth++;
        else if (s[p] == ']') depth--;
        else if (isdigit(s[p])) nums.push_back(s[p] - '0');
        p++;
      } while (depth > 0);
      spats.push_back(nums);
    }
    for (auto& sp : spats) {
      int a = sp[0], b = sp[1];
      vector<pair<int, int>> mk;
      for (size_t i = 2; i + 1 < sp.size(); i += 2) mk.push_back({sp[i], sp[i + 1]});
      // assign each mark to a block (all assignments, dedup by key)
      int k = mk.size();
      set<string> seen;
      vector<int> asg(k, 0);
      function<void(int)> rec = [&](int i) {
        if (i == k) {
          BPat P; P.a.assign(R, a); P.b.assign(R, b); P.s.assign(R, {}); P.t.assign(R, {});
          for (int j = 0; j < k; j++) { P.s[asg[j]].push_back(mk[j].first); P.t[asg[j]].push_back(mk[j].second); }
          for (int bb = 0; bb < R; bb++) {
            if ((int)P.s[bb].size() > nb[bb]) return;
            if (nb[bb] == 1 && P.s[bb].size() == 1) { P.a[bb] = (a + P.s[bb][0]) % 6; P.b[bb] = (b + P.t[bb][0]) % 6; P.s[bb].clear(); P.t[bb].clear(); }
          }
          normalize(P);
          string kk = keyOf(P);
          if (seen.count(kk)) return;
          seen.insert(kk);
          P.w = orbitW(P);
          P.forced = true;
          seeds.push_back(P);
          return;
        }
        for (int bb = 0; bb < R; bb++) { asg[i] = bb; rec(i + 1); }
      };
      rec(0);
    }
    for (auto& P : seeds) seedW += P.w;
    fprintf(stderr, "seed decomposed into %zu block patterns, weight %.0f\n", seeds.size(), seedW);
  }
  // vertex set: forced seeds + top-weight valid patterns (dedup)
  for (auto& P : pats) normalize(P);
  sort(pats.begin(), pats.end(), [](const BPat& x, const BPat& y) { return x.w > y.w; });
  vector<BPat> Vv;
  set<string> have;
  for (auto& P : seeds) {
    if (!selfValid(P)) { fprintf(stderr, "seed piece invalid?!\n"); return 2; }
    string k = keyOf(P); if (have.insert(k).second) Vv.push_back(P);
  }
  for (auto& P : pats) { if (Vv.size() >= Vmax) break; string k = keyOf(P); if (have.insert(k).second) Vv.push_back(P); }
  int V = Vv.size();
  fprintf(stderr, "V=%d (cap %zu) min weight kept %.0f\n", V, Vmax, Vv.back().w);
  int words = (V + 63) / 64;
  vector<vector<ull>> adj(V, vector<ull>(words, 0));
  {
    // per block ids of sorted s-lists and t-lists, then exact reach tables
    vector<vector<int>> sid(R, vector<int>(V)), tid(R, vector<int>(V));
    vector<vector<vector<int>>> sL(R), tL(R);
    for (int b = 0; b < R; b++) {
      map<vector<int>, int> ms, mt;
      for (int i = 0; i < V; i++) {
        auto S = Vv[i].s[b]; sort(S.begin(), S.end());
        auto T = Vv[i].t[b]; sort(T.begin(), T.end());
        auto it = ms.find(S); if (it == ms.end()) { int id = sL[b].size(); ms[S] = id; sL[b].push_back(S); sid[b][i] = id; } else sid[b][i] = it->second;
        auto jt = mt.find(T); if (jt == mt.end()) { int id = tL[b].size(); mt[T] = id; tL[b].push_back(T); tid[b][i] = id; } else tid[b][i] = jt->second;
      }
      fprintf(stderr, "block %d: %zu s-lists x %zu t-lists\n", b, sL[b].size(), tL[b].size());
    }
    vector<vector<uint8_t>> tab(R);
    for (int b = 0; b < R; b++) {
      size_t ns = sL[b].size(), nt = tL[b].size();
      tab[b].assign(ns * nt, 0);
      atomic<size_t> nx(0);
      vector<thread> th;
      for (int tI = 0; tI < threads; tI++)
        th.emplace_back([&, b] {
          while (true) {
            size_t i = nx++;
            if (i >= ns) break;
            for (size_t j = 0; j < nt; j++) {
              auto byc = reachByCount(sL[b][i], tL[b][j]);
              int need = max(0, (int)sL[b][i].size() + (int)tL[b][j].size() - nb[b]);
              int r = 0;
              for (int c = need; c < (int)byc.size(); c++) r |= byc[c];
              tab[b][i * nt + j] = r;
            }
          }
        });
      for (auto& x : th) x.join();
    }
    static int SUM[64][64];
    for (int x = 0; x < 64; x++) for (int y = 0; y < 64; y++) SUM[x][y] = sumset(x, y);
    vector<array<int, 4>> pre((size_t)V * R);  // a, b, sum s, sum t
    for (int i = 0; i < V; i++) for (int b = 0; b < R; b++) {
      int ss = 0, tt = 0;
      for (int x : Vv[i].s[b]) ss += x;
      for (int x : Vv[i].t[b]) tt += x;
      pre[(size_t)i * R + b] = {Vv[i].a[b], Vv[i].b[b], ss, tt};
    }
    auto comp = [&](int i, int j) {
      int A = 1, ip = 0;
      for (int b = 0; b < R; b++) {
        auto& P = pre[(size_t)i * R + b]; auto& Q = pre[(size_t)j * R + b];
        ip += nb[b] * P[0] * Q[1] + Q[1] * P[2] + P[0] * Q[3];
        A = SUM[A][tab[b][(size_t)sid[b][i] * tL[b].size() + tid[b][j]]];
      }
      ip %= 6;
      return !((A >> ((6 - ip) % 6)) & 1);
    };
    atomic<int> next(0);
    vector<thread> th;
    for (int tI = 0; tI < threads; tI++)
      th.emplace_back([&] {
        while (true) {
          int i = next++;
          if (i >= V) break;
          for (int j = i + 1; j < V; j++)
            if (comp(i, j) && comp(j, i)) adj[i][j >> 6] |= 1ULL << (j & 63);
        }
      });
    for (auto& x : th) x.join();
    for (int i = 0; i < V; i++) for (int j = i + 1; j < V; j++) if (adj[i][j >> 6] >> (j & 63) & 1) adj[j][i >> 6] |= 1ULL << (i & 63);
  }
  auto E = [&](int i, int j) { return (bool)(adj[i][j >> 6] >> (j & 63) & 1); };
  fprintf(stderr, "adjacency done %.1fs\n", elapsed());
  // initial clique = seeds (must be a clique)
  vector<int> init;
  for (int i = 0; i < V; i++) if (Vv[i].forced) init.push_back(i);
  for (int x : init) for (int y : init) if (x != y && !E(x, y)) { fprintf(stderr, "seed pieces not pairwise compatible?!\n"); return 2; }
  double bestW = 0; vector<int> best;
  for (int x : init) bestW += Vv[x].w;
  best = init;
  fprintf(stderr, "seed weight %.0f\n", bestW);
  // ruin and recreate
  {
    vector<thread> th;
    for (int tI = 0; tI < threads; tI++)
      th.emplace_back([&, tI] {
        mt19937_64 rng(seed * 101 + tI);
        vector<int> cl;
        { lock_guard<mutex> g(mu); cl = best; }
        vector<int> conf(V, 0);
        vector<char> in(V, 0);
        auto rebuild = [&] {
          fill(conf.begin(), conf.end(), 0); fill(in.begin(), in.end(), 0);
          for (int x : cl) { in[x] = 1; for (int u = 0; u < V; u++) if (u != x && !E(u, x)) conf[u]++; }
        };
        rebuild();
        double cw = 0; for (int x : cl) cw += Vv[x].w;
        while (elapsed() < secs) {
          vector<int> saved = cl; double savedW = cw;
          // ruin: remove 1..3 random members
          int rk = 1 + rng() % 3;
          for (int r = 0; r < rk && !cl.empty(); r++) {
            int pos = rng() % cl.size(), x = cl[pos];
            cl.erase(cl.begin() + pos); in[x] = 0; cw -= Vv[x].w;
            for (int u = 0; u < V; u++) if (u != x && !E(u, x)) conf[u]--;
          }
          // recreate: random-greedy by weight among conflict-free candidates
          while (true) {
            int bestC = -1; double bk = -1;
            for (int u = 0; u < V; u++) if (!in[u] && conf[u] == 0) {
              double key = Vv[u].w * (0.5 + (rng() % 1000) / 1000.0);
              if (key > bk) { bk = key; bestC = u; }
            }
            if (bestC < 0) break;
            cl.push_back(bestC); in[bestC] = 1; cw += Vv[bestC].w;
            for (int u = 0; u < V; u++) if (u != bestC && !E(u, bestC)) conf[u]++;
          }
          if (cw + 1e-9 < savedW && rng() % 20) { cl = saved; cw = savedW; rebuild(); }
          if (cw > bestW + 1e-9) {
            lock_guard<mutex> g(mu);
            if (cw > bestW + 1e-9) { bestW = cw; best = cl; fprintf(stderr, "improved %.0f at %.1fs\n", bestW, elapsed()); }
          }
        }
      });
    for (auto& x : th) x.join();
  }
  printf("m=%d blocks=%s V=%d seed=%.0f best=%.0f\n", m, argv[2], V, seedW, bestW);
  // expand
  vector<string> U, W;
  for (int pi : best) {
    const BPat& P = Vv[pi];
    // per block: list of (u-part, v-part) strings
    vector<vector<pair<string, string>>> parts(R);
    for (int b = 0; b < R; b++) {
      int n = nb[b], k = P.s[b].size();
      vector<pair<int, int>> mk(k);
      for (int i = 0; i < k; i++) mk[i] = {P.s[b][i], P.t[b][i]};
      sort(mk.begin(), mk.end());
      do {
        vector<int> c(k); iota(c.begin(), c.end(), 0);
        while (true) {
          string u(n, '0' + P.a[b]), v(n, '0' + P.b[b]);
          for (int i = 0; i < k; i++) { u[c[i]] = '0' + (P.a[b] + mk[i].first) % 6; v[c[i]] = '0' + (P.b[b] + mk[i].second) % 6; }
          parts[b].push_back({u, v});
          int i = k - 1;
          while (i >= 0 && c[i] == n - k + i) i--;
          if (i < 0) break;
          c[i]++; for (int j = i + 1; j < k; j++) c[j] = c[j - 1] + 1;
        }
      } while (next_permutation(mk.begin(), mk.end()));
    }
    function<void(int, string, string)> rec = [&](int b, string u, string v) {
      if (b == R) { U.push_back(u); W.push_back(v); return; }
      for (auto& [pu, pv] : parts[b]) rec(b + 1, u + pu, v + pv);
    };
    rec(0, "", "");
  }
  printf("expanded M=%zu\n", U.size());
  FILE* f = fopen(out.c_str(), "w");
  fprintf(f, "{\"m\":%d,\"M\":%zu,\"blocks\":\"%s\",\"block_patterns\":[", m, U.size(), argv[2]);
  for (size_t q = 0; q < best.size(); q++) fprintf(f, "%s\"%s\"", q ? "," : "", keyOf(Vv[best[q]]).c_str());
  fprintf(f, "],\"u\":[");
  for (size_t i = 0; i < U.size(); i++) fprintf(f, "%s\"%s\"", i ? "," : "", U[i].c_str());
  fprintf(f, "],\"v\":[");
  for (size_t i = 0; i < W.size(); i++) fprintf(f, "%s\"%s\"", i ? "," : "", W[i].c_str());
  fprintf(f, "]}\n");
  fclose(f);
}
