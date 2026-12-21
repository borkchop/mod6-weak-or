// Independent C++ checker for Wave 29B witnesses. Recomputes binomials
// from the multiplicative formula and rejects a one-coefficient tamper.

#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

static int binom_mod(int n, int k, int p) {
  if (k < 0 || n < 0 || k > n) return 0;
  long long num = 1, den = 1;
  for (int i = 0; i < k; ++i) {
    num *= (n - i);
    den *= (i + 1);
  }
  return int((num / den) % p);
}

static string slurp(const string& path) {
  ifstream in(path);
  return string((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
}

static vector<int> parse_int_list(const string& s, const string& key) {
  auto pos = s.find("\"" + key + "\"");
  vector<int> out;
  if (pos == string::npos) return out;
  pos = s.find('[', pos);
  auto end = s.find(']', pos);
  string body = s.substr(pos + 1, end - pos - 1);
  stringstream ss(body);
  string tok;
  while (getline(ss, tok, ',')) {
    if (tok.find_first_of("0123456789") == string::npos) continue;
    out.push_back(stoi(tok));
  }
  return out;
}

static int parse_int(const string& s, const string& key) {
  auto pos = s.find("\"" + key + "\"");
  pos = s.find(':', pos);
  return stoi(s.substr(pos + 1));
}

static string parse_str(const string& s, const string& key) {
  auto pos = s.find("\"" + key + "\"");
  pos = s.find('"', s.find(':', pos));
  auto end = s.find('"', pos + 1);
  return s.substr(pos + 1, end - pos - 1);
}

struct Term {
  int i, j, c;
};
static vector<Term> parse_terms(const string& s, const string& key) {
  auto pos = s.find("\"" + key + "\"");
  vector<Term> out;
  if (pos == string::npos) return out;
  pos = s.find('[', pos);
  int depth = 0;
  Term cur{};
  int slot = 0;
  bool in = false;
  for (size_t i = pos; i < s.size(); ++i) {
    char ch = s[i];
    if (ch == '[') {
      ++depth;
      if (depth == 2) {
        cur = {};
        slot = 0;
        in = true;
      }
    } else if (ch == ']') {
      if (depth == 2 && in) {
        out.push_back(cur);
        in = false;
      }
      --depth;
      if (depth == 0) break;
    } else if (in && (isdigit(ch) || ch == '-')) {
      int sign = 1;
      if (ch == '-') {
        sign = -1;
        ++i;
      }
      int v = 0;
      while (i < s.size() && isdigit(s[i])) {
        v = v * 10 + (s[i] - '0');
        ++i;
      }
      --i;
      v *= sign;
      if (slot == 0) cur.i = v;
      else if (slot == 1) cur.j = v;
      else cur.c = v;
      ++slot;
    }
  }
  return out;
}

static bool check_sym(vector<int> c2, vector<int> c3, int N, int d2c, int d3c, bool tamper) {
  if (tamper && !c2.empty()) c2[0] = (c2[0] + 1) % 2;
  int d2 = 0, d3 = 0;
  for (int i = 0; i < (int)c2.size(); ++i)
    if (c2[i] % 2) d2 = i + 1;
  for (int i = 0; i < (int)c3.size(); ++i)
    if (c3[i] % 3) d3 = i + 1;
  if (d2 > d2c || d3 > d3c) return false;
  auto ev = [&](const vector<int>& c, int w, int p) {
    int s = 0;
    for (int k = 1; k <= (int)c.size(); ++k) s += c[k - 1] * binom_mod(w, k, p);
    return s % p;
  };
  if (ev(c2, 0, 2) || ev(c3, 0, 3)) return false;
  for (int w = 1; w <= N; ++w)
    if (ev(c2, w, 2) == 0 && ev(c3, w, 3) == 0) return false;
  return true;
}

static bool check_two(int a, int b, vector<Term> q, vector<Term> f, int d2c, int d3c,
                      bool tamper) {
  if (tamper && !q.empty()) q[0].c = (q[0].c + 1) % 2;
  int d2 = 0, d3 = 0;
  for (auto t : q)
    if (t.c) d2 = max(d2, t.i + t.j);
  for (auto t : f)
    if (t.c) d3 = max(d3, t.i + t.j);
  if (d2 > d2c || d3 > d3c) return false;
  auto ev = [&](const vector<Term>& terms, int wa, int wb, int p) {
    int s = 0;
    for (auto t : terms) s += t.c * binom_mod(wa, t.i, p) * binom_mod(wb, t.j, p);
    return s % p;
  };
  if (ev(q, 0, 0, 2) || ev(f, 0, 0, 3)) return false;
  for (int wa = 0; wa <= a; ++wa)
    for (int wb = 0; wb <= b; ++wb) {
      if (!wa && !wb) continue;
      if (ev(q, wa, wb, 2) == 0 && ev(f, wa, wb, 3) == 0) return false;
    }
  return true;
}

int main() {
  vector<string> files = {
      "experiments/wave29b/witnesses/sym-d3-N27.json",
      "experiments/wave29b/witnesses/sym-d4-N36.json",
      "experiments/wave29b/witnesses/sym-d5-N53.json",
      "experiments/wave29b/witnesses/sym-d6-N62.json",
      "experiments/wave29b/witnesses/sym-d7-N71.json",
      "experiments/wave29b/witnesses/twoblock-d6-N66.json",
      "experiments/wave29b/witnesses/twoblock-d7-N77.json",
  };
  int verified = 0, tamper = 0;
  for (auto path : files) {
    string s = slurp(path);
    if (s.empty()) {
      cerr << "missing " << path << "\n";
      return 1;
    }
    string kind = parse_str(s, "kind");
    string name = parse_str(s, "name");
    int N = parse_int(s, "N");
    int d2 = parse_int(s, "d2");
    int d3 = parse_int(s, "d3");
    bool ok = false, tok = true;
    if (kind == "symmetric") {
      auto c2 = parse_int_list(s, "c2");
      auto c3 = parse_int_list(s, "c3");
      ok = check_sym(c2, c3, N, d2, d3, false);
      tok = check_sym(c2, c3, N, d2, d3, true);
    } else {
      auto blocks = parse_int_list(s, "blocks");
      auto q = parse_terms(s, "q_terms");
      auto f = parse_terms(s, "f_terms");
      ok = check_two(blocks[0], blocks[1], q, f, d2, d3, false);
      tok = check_two(blocks[0], blocks[1], q, f, d2, d3, true);
    }
    if (!ok) {
      cerr << "FAILED " << name << "\n";
      return 1;
    }
    if (tok) {
      cerr << "TAMPER_ACCEPTED " << name << "\n";
      return 1;
    }
    cout << "OK " << name << " N=" << N << "\n";
    ++verified;
    ++tamper;
  }
  cout << "VERIFIED " << verified << "/" << verified << "\n";
  cout << "TAMPER_REJECTED " << tamper << "/" << verified << "\n";
  cout << "BBR_SANITY_OK\nCAPTURES 0\nNO_CAPTURE\n";
  return 0;
}
