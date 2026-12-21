// Wave 36A follow-up: per-split two-block maxima, three-block samples,
// wreath unions, and restricted-residue tensor seeds.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }

static inline int mod6(int x) {
  x %= 6;
  return x < 0 ? x + 6 : x;
}

static uint64_t binom(int n, int k) {
  if (k < 0 || k > n || n < 0) return 0;
  if (k > n - k) k = n - k;
  uint64_t r = 1;
  for (int i = 1; i <= k; ++i) r = r * uint64_t(n - k + i) / uint64_t(i);
  return r;
}

struct BT {
  int m, w, ui, uo, vi, vo;
  int ip[24];
};

static BT make_bt(int m, int w, int ui, int uo, int vi, int vo) {
  BT t{m, w, ui, uo, vi, vo, {}};
  for (int k = 0; k <= w; ++k)
    t.ip[k] = k * ui * vi + (w - k) * ui * vo + (w - k) * uo * vi +
              (m - 2 * w + k) * uo * vo;
  return t;
}

static vector<BT> catalog(int m) {
  vector<BT> out;
  for (int w = 0; w <= m; ++w)
    for (int ui = 0; ui < 6; ++ui)
      for (int uo = 0; uo < 6; ++uo)
        for (int vi = 0; vi < 6; ++vi)
          for (int vo = 0; vo < 6; ++vo)
            out.push_back(make_bt(m, w, ui, uo, vi, vo));
  return out;
}

static bool two_ok(const BT &L, const BT &R) {
  if (mod6(L.ip[L.w] + R.ip[R.w]) != 0) return false;
  int loL = max(0, 2 * L.w - L.m), loR = max(0, 2 * R.w - R.m);
  for (int k1 = loL; k1 <= L.w; ++k1)
    for (int k2 = loR; k2 <= R.w; ++k2) {
      if (k1 == L.w && k2 == R.w) continue;
      if (mod6(L.ip[k1] + R.ip[k2]) == 0) return false;
    }
  return true;
}

static void split_scan(int m) {
  uint64_t overall = 0;
  int bm1 = 0;
  BT bL{}, bR{};
  for (int m1 = 1; m1 <= m / 2; ++m1) {
    int m2 = m - m1;
    auto left = catalog(m1), right = catalog(m2);
    uint64_t best = 0;
    BT BL{}, BR{};
    int checked = 0, okc = 0;
    for (const auto &L : left) {
      if (timed_out()) break;
      uint64_t sL = binom(m1, L.w);
      for (const auto &R : right) {
        uint64_t sz = sL * binom(m2, R.w);
        if (sz <= best) continue;
        ++checked;
        if (two_ok(L, R)) {
          ++okc;
          best = sz;
          BL = L;
          BR = R;
        }
      }
    }
    printf("SPLIT m=%d %d+%d best=%llu ok_improvements=%d L=w%d %d%d/%d%d R=w%d %d%d/%d%d\n",
           m, m1, m2, (unsigned long long)best, okc, BL.w, BL.ui, BL.uo, BL.vi,
           BL.vo, BR.w, BR.ui, BR.uo, BR.vi, BR.vo);
    if (best > overall) {
      overall = best;
      bm1 = m1;
      bL = BL;
      bR = BR;
    }
  }
  printf("SPLIT_OVERALL m=%d best=%llu m1=%d cross_weight=%d\n", m,
         (unsigned long long)overall, bm1, bL.w + bR.w);
}

// Three-block random and structured scan. Size C(m1,w1)C(m2,w2)C(m3,w3).
static bool three_ok(const BT &A, const BT &B, const BT &C) {
  if (mod6(A.ip[A.w] + B.ip[B.w] + C.ip[C.w]) != 0) return false;
  int loA = max(0, 2 * A.w - A.m), loB = max(0, 2 * B.w - B.m),
      loC = max(0, 2 * C.w - C.m);
  for (int ka = loA; ka <= A.w; ++ka)
    for (int kb = loB; kb <= B.w; ++kb)
      for (int kc = loC; kc <= C.w; ++kc) {
        if (ka == A.w && kb == B.w && kc == C.w) continue;
        if (mod6(A.ip[ka] + B.ip[kb] + C.ip[kc]) == 0) return false;
      }
  return true;
}

static void three_scan(int m, int trials) {
  mt19937 rng(100 + m);
  uint64_t best = 0;
  BT bA{}, bB{}, bC{};
  int bm1 = 0, bm2 = 0;
  // Structured: equal or near-equal blocks, modest weights.
  for (int m1 = 2; m1 <= m / 3; ++m1) {
    for (int m2 = m1; m2 <= (m - m1) / 2; ++m2) {
      int m3 = m - m1 - m2;
      if (m3 < m2) continue;
      for (int w1 = 0; w1 <= min(m1, 5); ++w1)
        for (int w2 = 0; w2 <= min(m2, 5); ++w2)
          for (int w3 = 0; w3 <= min(m3, 5); ++w3) {
            uint64_t sz = binom(m1, w1) * binom(m2, w2) * binom(m3, w3);
            if (sz <= best) continue;
            // Sample value tuples rather than 6^12.
            for (int t = 0; t < 80 && !timed_out(); ++t) {
              BT A = make_bt(m1, w1, rng() % 6, rng() % 6, rng() % 6, rng() % 6);
              BT B = make_bt(m2, w2, rng() % 6, rng() % 6, rng() % 6, rng() % 6);
              BT C = make_bt(m3, w3, rng() % 6, rng() % 6, rng() % 6, rng() % 6);
              if (three_ok(A, B, C)) {
                best = sz;
                bA = A;
                bB = B;
                bC = C;
                bm1 = m1;
                bm2 = m2;
                break;
              }
            }
          }
    }
  }
  for (int t = 0; t < trials && !timed_out(); ++t) {
    int m1 = 1 + rng() % (m - 2);
    int m2 = 1 + rng() % (m - m1 - 1);
    int m3 = m - m1 - m2;
    int w1 = rng() % (m1 + 1), w2 = rng() % (m2 + 1), w3 = rng() % (m3 + 1);
    uint64_t sz = binom(m1, w1) * binom(m2, w2) * binom(m3, w3);
    if (sz <= best) continue;
    BT A = make_bt(m1, w1, rng() % 6, rng() % 6, rng() % 6, rng() % 6);
    BT B = make_bt(m2, w2, rng() % 6, rng() % 6, rng() % 6, rng() % 6);
    BT C = make_bt(m3, w3, rng() % 6, rng() % 6, rng() % 6, rng() % 6);
    if (three_ok(A, B, C)) {
      best = sz;
      bA = A;
      bB = B;
      bC = C;
      bm1 = m1;
      bm2 = m2;
    }
  }
  printf("THREE m=%d best=%llu blocks=%d+%d+%d w=%d,%d,%d\n", m,
         (unsigned long long)best, bm1, bm2, m - bm1 - bm2, bA.w, bB.w, bC.w);
}

// Asymmetric two-block: left vector uses supports (wL,wR), right vector uses
// complementary or equal supports independently. We test the case where u is
// paired on both blocks but v uses the complementary support on the right
// block only.
static int ip_mixed_right_comp(const BT &R, int k) {
  // u: ui on S, uo off; v: vo on S, vi off S  (complementary values already in vi/vo swapped)
  int m = R.m, w = R.w;
  return k * R.ui * R.vo + (w - k) * R.ui * R.vi + (w - k) * R.uo * R.vo +
         (m - 2 * w + k) * R.uo * R.vi;
}

static void asym_scan(int m) {
  uint64_t best = 0;
  for (int m1 = 1; m1 <= m / 2 && !timed_out(); ++m1) {
    int m2 = m - m1;
    auto left = catalog(m1);
    auto right = catalog(m2);
    for (const auto &L : left) {
      uint64_t sL = binom(m1, L.w);
      for (auto R : right) {
        uint64_t sz = sL * binom(m2, R.w);
        if (sz <= best) continue;
        // right block complementary
        int ipR[24];
        for (int k = 0; k <= R.w; ++k) ipR[k] = ip_mixed_right_comp(R, k);
        if (mod6(L.ip[L.w] + ipR[R.w]) != 0) continue;
        int loL = max(0, 2 * L.w - L.m), loR = max(0, 2 * R.w - R.m);
        bool ok = true;
        for (int k1 = loL; k1 <= L.w && ok; ++k1)
          for (int k2 = loR; k2 <= R.w && ok; ++k2) {
            if (k1 == L.w && k2 == R.w) continue;
            if (mod6(L.ip[k1] + ipR[k2]) == 0) ok = false;
          }
        if (ok) best = sz;
      }
    }
  }
  printf("ASYM_RIGHT_COMP m=%d best=%llu\n", m, (unsigned long long)best);
}

static bool family_mv(const vector<vector<int>> &U, const vector<vector<int>> &V,
                      int allowed = 62) {
  int M = (int)U.size();
  if (!M || (int)V.size() != M) return false;
  int m = (int)U[0].size();
  for (int i = 0; i < M; ++i) {
    int d = 0;
    for (int k = 0; k < m; ++k) d += U[i][k] * V[i][k];
    if (mod6(d) != 0) return false;
    for (int j = 0; j < M; ++j) {
      if (i == j) continue;
      int s = 0;
      for (int k = 0; k < m; ++k) s += U[i][k] * V[j][k];
      int r = mod6(s);
      if (r == 0) return false;
      if (allowed != 62 && ((allowed >> r) & 1) == 0) return false;
    }
  }
  return true;
}

static void write_family(const string &path, int m, const vector<vector<int>> &U,
                         const vector<vector<int>> &V, const string &tag) {
  ofstream f(path);
  f << m << " " << U.size() << " " << tag << "\n";
  for (auto &u : U)
    for (int i = 0; i < m; ++i) f << u[i] << (i + 1 == m ? '\n' : ' ');
  for (auto &v : V)
    for (int i = 0; i < m; ++i) f << v[i] << (i + 1 == m ? '\n' : ' ');
}

// Build a restricted family by greedy insertion of isotropic pairs whose
// off-diagonal residues stay inside allowed.
static void greedy_restricted(int m, int allowed, int trials, const string &out) {
  mt19937 rng(7 + m + allowed);
  vector<vector<int>> U, V;
  auto residue_ok = [&](const vector<int> &u, const vector<int> &v) {
    int d = 0;
    for (int k = 0; k < m; ++k) d += u[k] * v[k];
    if (mod6(d) != 0) return false;
    for (size_t i = 0; i < U.size(); ++i) {
      int s1 = 0, s2 = 0;
      for (int k = 0; k < m; ++k) {
        s1 += u[k] * V[i][k];
        s2 += U[i][k] * v[k];
      }
      int r1 = mod6(s1), r2 = mod6(s2);
      if (r1 == 0 || r2 == 0) return false;
      if (((allowed >> r1) & 1) == 0 || ((allowed >> r2) & 1) == 0) return false;
    }
    return true;
  };
  for (int t = 0; t < trials && !timed_out(); ++t) {
    vector<int> u(m), v(m);
    for (int k = 0; k < m; ++k) {
      u[k] = rng() % 6;
      v[k] = rng() % 6;
    }
    // repair diagonal
    int d = 0;
    for (int k = 0; k < m; ++k) d += u[k] * v[k];
    if (mod6(d) != 0) {
      bool fixed = false;
      for (int x = 0; x < 6; ++x) {
        v[m - 1] = x;
        d = 0;
        for (int k = 0; k < m; ++k) d += u[k] * v[k];
        if (mod6(d) == 0) {
          fixed = true;
          break;
        }
      }
      if (!fixed) continue;
    }
    if (residue_ok(u, v)) {
      U.push_back(u);
      V.push_back(v);
    }
  }
  bool mv = U.empty() ? false : family_mv(U, V, allowed);
  printf("GREEDY_RESTRICT m=%d allowed=%d M=%zu mv=%d\n", m, allowed, U.size(),
         mv ? 1 : 0);
  if (mv && U.size() >= 2)
    write_family(out, m, U, V, "restrict");
}

static bool load_family(const string &path, int &m, vector<vector<int>> &U,
                        vector<vector<int>> &V) {
  ifstream f(path);
  if (!f) return false;
  int M;
  string tag;
  if (!(f >> m >> M >> tag)) return false;
  U.assign(M, vector<int>(m));
  V.assign(M, vector<int>(m));
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (!(f >> U[i][k])) return false;
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k)
      if (!(f >> V[i][k])) return false;
  return true;
}

static bool tensor_concat(const vector<vector<int>> &U1, const vector<vector<int>> &V1,
                          const vector<vector<int>> &U2, const vector<vector<int>> &V2,
                          vector<vector<int>> &U, vector<vector<int>> &V) {
  U.clear();
  V.clear();
  for (size_t i = 0; i < U1.size(); ++i)
    for (size_t p = 0; p < U2.size(); ++p) {
      auto u = U1[i], v = V1[i];
      u.insert(u.end(), U2[p].begin(), U2[p].end());
      v.insert(v.end(), V2[p].begin(), V2[p].end());
      U.push_back(move(u));
      V.push_back(move(v));
    }
  return family_mv(U, V);
}

// Bilinear gadget on residues: g(a,b)=a+b+c*a*b. Search c and a residue set.
static void gadget_search() {
  for (int c = 0; c < 6; ++c) {
    for (int mask = 1; mask < 64; ++mask) {
      if (mask & 1) continue; // 0 cannot be an off-diagonal residue
      bool ok = true;
      for (int a = 1; a < 6 && ok; ++a)
        if (mask & (1 << a))
          for (int b = 1; b < 6 && ok; ++b)
            if (mask & (1 << b))
              if (mod6(a + b + c * a * b) == 0) ok = false;
      if (ok) {
        int bits = __builtin_popcount(mask);
        if (bits >= 2)
          printf("GADGET c=%d mask=%d bits=%d\n", c, mask, bits);
      }
    }
  }
}

int main(int argc, char **argv) {
  string outdir = argc > 1 ? argv[1] : "experiments/wave36a/out";
  int time_ms = argc > 2 ? atoi(argv[2]) : 150000;
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(time_ms);
  system(("mkdir -p " + outdir).c_str());

  gadget_search();
  for (int m : {12, 16, 17, 18, 20}) {
    if (timed_out()) break;
    split_scan(m);
    asym_scan(m);
    three_scan(m, 4000);
  }
  for (int m : {6, 8, 10, 12}) {
    if (timed_out()) break;
    greedy_restricted(m, (1 << 1) | (1 << 2), 20000,
                      outdir + "/restrict12_m" + to_string(m) + ".txt");
    greedy_restricted(m, (1 << 1) | (1 << 3) | (1 << 4), 20000,
                      outdir + "/restrict134_m" + to_string(m) + ".txt");
  }

  // Tensor restricted seeds if both exist.
  for (int m : {6, 8}) {
    int m1 = 0, m2 = 0;
    vector<vector<int>> U1, V1, U2, V2, U, V;
    string p1 = outdir + "/restrict12_m" + to_string(m) + ".txt";
    if (load_family(p1, m1, U1, V1) && load_family(p1, m2, U2, V2)) {
      bool ok = tensor_concat(U1, V1, U2, V2, U, V);
      printf("TENSOR_RESTRICT12 m=%d seedM=%zu tensorM=%zu ok=%d\n", m, U1.size(),
             U.size(), ok ? 1 : 0);
      if (ok)
        write_family(outdir + "/tensor12_m" + to_string(2 * m) + ".txt", 2 * m, U,
                     V, "tensor12");
    }
    string p2 = outdir + "/restrict134_m" + to_string(m) + ".txt";
    if (load_family(p2, m1, U1, V1)) {
      // Apply residue gadget? Concatenation may fail; report residue tensor
      // only when family_mv succeeds. For {1,3,4} use a one-coordinate
      // bilinear correction is not implemented here; just test concat.
      bool ok = tensor_concat(U1, V1, U1, V1, U, V);
      printf("TENSOR_RESTRICT134_CONCAT m=%d seedM=%zu ok=%d\n", m, U1.size(),
             ok ? 1 : 0);
    }
  }
  printf("SEARCH_BLOCKS2_DONE\n");
  return 0;
}
