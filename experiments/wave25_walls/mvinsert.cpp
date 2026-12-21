// Exhaustive isotropic-pair insertion into a Z/6Z matching-vector family.
// Candidates: every pair (u, v) that equals a constant background (a, b) except on at
// most k coordinates (any values there).  A candidate is insertable if <u,v> = 0 and
// <u, v_j> != 0, <u_j, v> != 0 for every member j.  Insertable candidates are then
// combined greedily (they must also be pairwise compatible).  Reports whether the
// radius-k sweep completed (exact: no insertable pair) or hit the time cap (UNKNOWN).
// usage: mvinsert family.json k threads seconds out.json
#include <bits/stdc++.h>
using namespace std;

int main(int argc, char** argv) {
  string in = argv[1];
  int K = atoi(argv[2]), T = atoi(argv[3]);
  double secs = atof(argv[4]);
  string out = argv[5];
  ifstream f(in);
  string s((istreambuf_iterator<char>(f)), {});
  auto readList = [&](const string& key) {
    vector<string> v;
    size_t p = s.find("\"" + key + "\":[");
    p = s.find('[', p) + 1;
    while (s[p] != ']') {
      if (s[p] == '"') { size_t q = s.find('"', p + 1); v.push_back(s.substr(p + 1, q - p - 1)); p = q + 1; }
      else p++;
    }
    return v;
  };
  auto Us = readList("u"), Vs = readList("v");
  int M = Us.size(), m = Us[0].size();
  vector<vector<int8_t>> U(M, vector<int8_t>(m)), V(M, vector<int8_t>(m));
  for (int i = 0; i < M; i++) for (int j = 0; j < m; j++) { U[i][j] = Us[i][j] - '0'; V[i][j] = Vs[i][j] - '0'; }
  // column sums per member are used for O(k) inner products with background candidates:
  // <u, v_j> = a * sumV_j + sum_{dev i} (u_i - a) v_j[i]
  vector<int> sumU(M, 0), sumV(M, 0);
  for (int i = 0; i < M; i++) for (int j = 0; j < m; j++) { sumU[i] += U[i][j]; sumV[i] += V[i][j]; }
  auto t0 = chrono::steady_clock::now();
  auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
  mutex mu;
  vector<pair<vector<int>, vector<int>>> found;
  atomic<bool> timedOut(false);
  atomic<long long> tested(0);
  // work items: (a, b, positions combination) ; enumerate deviation values inside
  vector<vector<int>> combos;
  for (int k = 0; k <= K; k++) {
    vector<int> c(k); iota(c.begin(), c.end(), 0);
    while (true) {
      combos.push_back(c);
      int i = k - 1;
      while (i >= 0 && c[i] == m - k + i) i--;
      if (i < 0) break;
      c[i]++; for (int j = i + 1; j < k; j++) c[j] = c[j - 1] + 1;
    }
  }
  atomic<size_t> next(0);
  size_t total = combos.size() * 36;
  vector<thread> th;
  for (int t = 0; t < T; t++)
    th.emplace_back([&] {
      while (true) {
        size_t w = next++;
        if (w >= total) break;
        if (el() > secs) { timedOut = true; break; }
        int a = w % 36 / 6, b = w % 6;
        auto& c = combos[w / 36];
        int k = c.size();
        // deviation pairs (x_i, y_i) != (a, b)
        vector<int> dv(k, 0);  // index 0..34 over Z6^2 \ {(a,b)}
        while (true) {
          vector<int> du(k), dvv(k);
          for (int i = 0; i < k; i++) { int code = dv[i] >= (a * 6 + b) ? dv[i] + 1 : dv[i]; du[i] = code / 6; dvv[i] = code % 6; }
          tested++;
          long long self = (long long)a * b * (m - k);
          for (int i = 0; i < k; i++) self += du[i] * dvv[i];
          bool ok = self % 6 == 0;
          for (int j = 0; ok && j < M; j++) {
            long long x = (long long)a * sumV[j], y = (long long)b * sumU[j];
            for (int i = 0; i < k; i++) { x += (du[i] - a) * V[j][c[i]]; y += (dvv[i] - b) * U[j][c[i]]; }
            if (x % 6 == 0 || y % 6 == 0) ok = false;
          }
          if (ok) {
            vector<int> u(m, a), v(m, b);
            for (int i = 0; i < k; i++) { u[c[i]] = du[i]; v[c[i]] = dvv[i]; }
            lock_guard<mutex> g(mu);
            found.push_back({u, v});
          }
          int i = 0;
          while (i < k && ++dv[i] == 35) { dv[i] = 0; i++; }
          if (i == k) break;
        }
      }
    });
  for (auto& x : th) x.join();
  // dedup, then greedy mutual compatibility
  sort(found.begin(), found.end());
  found.erase(unique(found.begin(), found.end()), found.end());
  auto ip = [&](const vector<int>& x, const vector<int>& y) { int r = 0; for (int i = 0; i < m; i++) r += x[i] * y[i]; return r % 6; };
  // maximum clique among insertable candidates (branch and bound with greedy colouring,
  // time-capped: if the cap is hit the clique is the best found, optimality UNKNOWN)
  int n = found.size(), words = (n + 63) / 64;
  vector<vector<uint64_t>> adj(n, vector<uint64_t>(words, 0));
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++)
    if (ip(found[i].first, found[j].second) && ip(found[j].first, found[i].second)) { adj[i][j >> 6] |= 1ULL << (j & 63); adj[j][i >> 6] |= 1ULL << (i & 63); }
  vector<int> chosen, cur;
  bool bbTimeout = false;
  double bbLimit = secs * 2;
  auto t1 = chrono::steady_clock::now();
  function<void(vector<int>&)> expand = [&](vector<int>& cand) {
    if (chrono::duration<double>(chrono::steady_clock::now() - t1).count() > bbLimit) { bbTimeout = true; return; }
    // greedy colouring bound
    vector<int> order, bound;
    vector<int> rest = cand;
    int color = 0;
    while (!rest.empty()) {
      color++;
      vector<int> q = rest, nxt;
      vector<int> cls;
      for (int v : q) {
        bool ok = true;
        for (int u : cls) if (adj[u][v >> 6] >> (v & 63) & 1) { ok = false; break; }
        if (ok) cls.push_back(v); else nxt.push_back(v);
      }
      for (int v : cls) { order.push_back(v); bound.push_back(color); }
      rest = nxt;
    }
    for (int i = (int)order.size() - 1; i >= 0; i--) {
      if ((int)cur.size() + bound[i] <= (int)chosen.size()) return;
      int v = order[i];
      cur.push_back(v);
      vector<int> nc;
      for (int j = 0; j < i; j++) if (adj[v][order[j] >> 6] >> (order[j] & 63) & 1) nc.push_back(order[j]);
      if (nc.empty()) { if (cur.size() > chosen.size()) chosen = cur; }
      else expand(nc);
      cur.pop_back();
      if (bbTimeout) return;
    }
  };
  {
    vector<int> all(n);
    iota(all.begin(), all.end(), 0);
    if (n) expand(all);
  }
  printf("clique over insertable: size=%zu %s\n", chosen.size(), bbTimeout ? "OPTIMALITY_UNKNOWN(time cap)" : "OPTIMAL");
  printf("%s m=%d M=%d radius<=%d candidates_tested=%lld insertable=%zu inserted=%zu sweep=%s\n", in.c_str(), m, M, K,
         (long long)tested, found.size(), chosen.size(), timedOut ? "INCOMPLETE(UNKNOWN)" : "COMPLETE");
  if (!chosen.empty()) {
    FILE* fo = fopen(out.c_str(), "w");
    fprintf(fo, "{\"m\":%d,\"M\":%zu,\"u\":[", m, M + chosen.size());
    for (int i = 0; i < M; i++) fprintf(fo, "%s\"%s\"", i ? "," : "", Us[i].c_str());
    for (int i : chosen) { fprintf(fo, ",\""); for (int x : found[i].first) fputc('0' + x, fo); fputc('"', fo); }
    fprintf(fo, "],\"v\":[");
    for (int i = 0; i < M; i++) fprintf(fo, "%s\"%s\"", i ? "," : "", Vs[i].c_str());
    for (int i : chosen) { fprintf(fo, ",\""); for (int x : found[i].second) fputc('0' + x, fo); fputc('"', fo); }
    fprintf(fo, "]}\n");
    fclose(fo);
  }
}
