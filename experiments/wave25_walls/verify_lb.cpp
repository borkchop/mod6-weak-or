// Independent verifier for lbprobe claims.  Shares no code with lbprobe.
//
//   verify_lb cert   file.json ...     check explicit separators (+2 tampers)
//   verify_lb nosep  file.jsonl Nmax   recheck "no separator at degree K" claims
//
// cert: q is evaluated pointwise (parity of monomials contained in x); the
// separator P = sum c_S (-1)^{|S & x|} is evaluated pointwise mod 3; requires
// deg P <= Kstar, P(0) != 0, P = 0 on Z(q)\{0}.  Tampers that must be rejected:
// T1 add 1 to the constant-character coefficient, T2 delete the last term.
// Each changes P by a unit at every point, so a correct checker must reject.
// If Kstar > 0 also rechecks that NO separator of degree Kstar-1 exists.
//
// nosep: for each line {"N":..,"q":[..],"noSepAt":K} decide by direct F3 row
// elimination in the MONOMIAL basis whether the row e_0 = [S = empty] lies in
// the span of the rows ([S subset z])_S over z in Z(q)\{0}.  In span <=> no
// separator of degree <= K.
#include <bits/stdc++.h>
using namespace std;
typedef uint32_t u32;

static vector<long long> parseInts(const string& s, size_t& pos) {
  // parse a flat list of ints starting at s[pos]=='['
  vector<long long> v;
  pos++;
  while (pos < s.size() && s[pos] != ']') {
    while (s[pos] == ' ' || s[pos] == ',') pos++;
    if (s[pos] == ']') break;
    bool neg = false;
    if (s[pos] == '-') { neg = true; pos++; }
    long long x = 0;
    while (isdigit(s[pos])) x = x * 10 + (s[pos++] - '0');
    v.push_back(neg ? -x : x);
  }
  pos++;
  return v;
}
static long long getInt(const string& s, const string& key) {
  size_t p = s.find("\"" + key + "\":");
  if (p == string::npos) { fprintf(stderr, "missing %s\n", key.c_str()); exit(3); }
  p += key.size() + 3;
  return stoll(s.substr(p, 24));
}
static vector<long long> getList(const string& s, const string& key) {
  size_t p = s.find("\"" + key + "\":");
  p += key.size() + 3;
  return parseInts(s, p);
}
static vector<pair<u32, int>> getPairs(const string& s, const string& key) {
  vector<pair<u32, int>> r;
  size_t p = s.find("\"" + key + "\":");
  p += key.size() + 3;  // at '['
  p++;
  while (s[p] != ']') {
    if (s[p] == ',') { p++; continue; }
    auto v = parseInts(s, p);
    r.push_back({(u32)v[0], (int)v[1]});
  }
  return r;
}

static bool qAt(const vector<u32>& q, u32 x) {
  int par = 0;
  for (u32 m : q) if ((m & x) == m) par ^= 1;
  return par;
}

static int evalP(const vector<pair<u32, int>>& P, u32 x) {
  int s = 0;
  for (auto& [S, c] : P) s += (__builtin_popcount(S & x) & 1) ? -c : c;
  s %= 3;
  return s < 0 ? s + 3 : s;
}

static bool checkSep(int N, const vector<u32>& q, const vector<pair<u32, int>>& P, int K, string& why) {
  for (auto& [S, c] : P) if (__builtin_popcount(S) > K) { why = "degree"; return false; }
  if (evalP(P, 0) == 0) { why = "P(0)=0"; return false; }
  for (u32 x = 1; x < (1u << N); x++)
    if (!qAt(q, x) && evalP(P, x) != 0) { why = "nonzero on Z at " + to_string(x); return false; }
  why = "ok";
  return true;
}

// returns true if a separator of degree <= K exists (direct monomial elimination)
static bool sepExists(int N, const vector<u32>& q, int K, unsigned seed) {
  vector<u32> mons;
  for (u32 S = 0; S < (1u << N); S++) if (__builtin_popcount(S) <= K) mons.push_back(S);
  int M = mons.size();
  vector<u32> pts;
  for (u32 x = 1; x < (1u << N); x++) if (!qAt(q, x)) pts.push_back(x);
  mt19937 rng(seed);
  shuffle(pts.begin(), pts.end(), rng);
  vector<vector<uint8_t>> rows;
  vector<int> piv;
  vector<int> pivRow(M, -1);
  auto reduce = [&](vector<uint8_t>& v) {
    for (int c = 0; c < M; c++) {
      if (!v[c] || pivRow[c] < 0) continue;
      const auto& R = rows[pivRow[c]];
      int f = v[c];  // R[c]==1
      for (int j = c; j < M; j++) v[j] = (v[j] + 3 * 2 - f * R[j]) % 3;
    }
  };
  auto e0in = [&]() {
    vector<uint8_t> e(M, 0);
    e[0] = 1;  // mons[0] == 0 (empty set)
    reduce(e);
    for (int j = 0; j < M; j++) if (e[j]) return false;
    return true;
  };
  for (u32 z : pts) {
    vector<uint8_t> v(M);
    for (int j = 0; j < M; j++) v[j] = ((mons[j] & z) == mons[j]) ? 1 : 0;
    reduce(v);
    int c = 0;
    while (c < M && !v[c]) c++;
    if (c == M) continue;
    if (v[c] == 2) for (auto& x : v) x = (x * 2) % 3;
    pivRow[c] = rows.size();
    rows.push_back(v);
    if ((int)rows.size() == M) return false;
    if (rows.size() % 16 == 0 && e0in()) return false;
  }
  return !e0in();
}

int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
  string mode = argv[1];
  int bad = 0, good = 0;
  if (mode == "cert") {
    for (int a = 2; a < argc; a++) {
      ifstream f(argv[a]);
      string s((istreambuf_iterator<char>(f)), {});
      int N = getInt(s, "N"), K = getInt(s, "Kstar");
      vector<u32> q;
      for (auto x : getList(s, "q")) q.push_back((u32)x);
      auto P = getPairs(s, "sep_char_basis");
      string why;
      bool ok = checkSep(N, q, P, K, why);
      auto P1 = P;
      bool hasConst = false;
      for (auto& t : P1) if (t.first == 0) { t.second = (t.second + 1) % 3; hasConst = true; }
      if (!hasConst) P1.push_back({0, 1});
      string w1, w2;
      bool t1 = checkSep(N, q, P1, K, w1);
      auto P2 = P;
      P2.pop_back();
      bool t2 = P2.empty() ? false : checkSep(N, q, P2, K, w2);
      bool minimal = true;
      if (K > 0) minimal = !sepExists(N, q, K - 1, 12345);
      bool st = ok && !t1 && !t2 && minimal;
      printf("%s N=%d K*=%d sep=%s(%s) minimal=%d T1_rejected=%d T2_rejected=%d -> %s\n", argv[a], N, K, ok ? "valid" : "INVALID",
             why.c_str(), (int)minimal, (int)!t1, (int)!t2, st ? "VERIFIED" : "FAILED");
      st ? good++ : bad++;
    }
  } else if (mode == "nosep") {
    ifstream f(argv[2]);
    int Nmax = atoi(argv[3]);
    string line;
    while (getline(f, line)) {
      if (line.empty()) continue;
      int N = getInt(line, "N"), K = getInt(line, "noSepAt");
      if (N > Nmax || K < 0) continue;
      vector<u32> q;
      for (auto x : getList(line, "q")) q.push_back((u32)x);
      bool ex = sepExists(N, q, K, 777);
      bool st = !ex;
      st ? good++ : bad++;
      if (!st) printf("FAILED nosep line: N=%d K=%d exists=%d\n", N, K, ex);
    }
  }
  printf("verify_lb %s: VERIFIED=%d FAILED=%d\n", mode.c_str(), good, bad);
  return bad ? 1 : 0;
}
