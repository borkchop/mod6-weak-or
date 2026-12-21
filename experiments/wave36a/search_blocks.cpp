// Wave 36A: multi-block, wreath, asymmetric, restricted-residue and tensor
// search for Z/6Z matching vectors. Single-block 6-mark S_m orbits are omitted.
// Compile: g++ -O3 -march=native -std=c++17 search_blocks.cpp -o search_blocks
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <numeric>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static chrono::steady_clock::time_point g_deadline;
static bool timed_out() { return chrono::steady_clock::now() >= g_deadline; }
static void set_deadline_ms(int ms) {
  g_deadline = chrono::steady_clock::now() + chrono::milliseconds(ms);
}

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

struct BlockType {
  int m = 0, w = 0;
  int ui = 0, uo = 0, vi = 0, vo = 0;
  int ip[32]{};
  int mode = 0; // 0 paired same support, 1 complementary support
};

static int ip_paired(int m, int w, int ui, int uo, int vi, int vo, int k) {
  return k * ui * vi + (w - k) * ui * vo + (w - k) * uo * vi +
         (m - 2 * w + k) * uo * vo;
}

static int ip_comp(int m, int w, int ui, int uo, int vc, int vs, int k) {
  // u: ui on S, uo off S; v: vs on S, vc off S. Complement means vs/vc swapped
  // relative to a paired type, already encoded as (vs on S, vc off S).
  return k * ui * vs + (w - k) * ui * vc + (w - k) * uo * vs +
         (m - 2 * w + k) * uo * vc;
}

static void fill_ip(BlockType &t) {
  for (int k = 0; k <= t.w; ++k) {
    if (t.mode == 0)
      t.ip[k] = ip_paired(t.m, t.w, t.ui, t.uo, t.vi, t.vo, k);
    else
      t.ip[k] = ip_comp(t.m, t.w, t.ui, t.uo, t.vi, t.vo, k);
  }
}

static int cross_paired(const BlockType &A, const BlockType &B, int k) {
  int m = A.m, w = A.w, z = B.w;
  return k * A.ui * B.vi + (w - k) * A.ui * B.vo + (z - k) * A.uo * B.vi +
         (m - w - z + k) * A.uo * B.vo;
}

struct TwoBlock {
  BlockType L, R;
  uint64_t size = 0;
  int diag = 0;
};

static bool two_self_ok(const TwoBlock &t, int allowed) {
  int d = mod6(t.L.ip[t.L.w] + t.R.ip[t.R.w]);
  if (d != 0) return false;
  int loL = max(0, 2 * t.L.w - t.L.m), loR = max(0, 2 * t.R.w - t.R.m);
  for (int k1 = loL; k1 <= t.L.w; ++k1) {
    for (int k2 = loR; k2 <= t.R.w; ++k2) {
      if (k1 == t.L.w && k2 == t.R.w) continue;
      int r = mod6(t.L.ip[k1] + t.R.ip[k2]);
      if (r == 0) return false;
      if (allowed != 62 && ((allowed >> r) & 1) == 0) return false;
    }
  }
  return true;
}

static bool two_cross_ok(const TwoBlock &A, const TwoBlock &B, int allowed) {
  if (A.L.m != B.L.m || A.R.m != B.R.m) return false;
  if (A.L.mode != 0 || A.R.mode != 0 || B.L.mode != 0 || B.R.mode != 0)
    return false;
  int loL = max(0, A.L.w + B.L.w - A.L.m);
  int hiL = min(A.L.w, B.L.w);
  int loR = max(0, A.R.w + B.R.w - A.R.m);
  int hiR = min(A.R.w, B.R.w);
  for (int k1 = loL; k1 <= hiL; ++k1) {
    for (int k2 = loR; k2 <= hiR; ++k2) {
      int r1 = mod6(cross_paired(A.L, B.L, k1) + cross_paired(A.R, B.R, k2));
      int r2 = mod6(cross_paired(B.L, A.L, k1) + cross_paired(B.R, A.R, k2));
      if (r1 == 0 || r2 == 0) return false;
      if (allowed != 62) {
        if (((allowed >> r1) & 1) == 0 || ((allowed >> r2) & 1) == 0) return false;
      }
    }
  }
  return true;
}

static vector<BlockType> all_block_types(int m, int mode) {
  vector<BlockType> out;
  out.reserve((m + 1) * 1296);
  for (int w = 0; w <= m; ++w) {
    for (int ui = 0; ui < 6; ++ui)
      for (int uo = 0; uo < 6; ++uo)
        for (int vi = 0; vi < 6; ++vi)
          for (int vo = 0; vo < 6; ++vo) {
            BlockType t;
            t.m = m;
            t.w = w;
            t.ui = ui;
            t.uo = uo;
            t.vi = vi;
            t.vo = vo;
            t.mode = mode;
            fill_ip(t);
            out.push_back(t);
          }
  }
  return out;
}

static void materialize_two(int m1, int m2, const TwoBlock &t,
                            vector<vector<int>> &U, vector<vector<int>> &V) {
  int m = m1 + m2;
  vector<int> idx1(m1), idx2(m2);
  iota(idx1.begin(), idx1.end(), 0);
  iota(idx2.begin(), idx2.end(), 0);
  function<void(int, int, vector<int> &)> choose =
      [&](int start, int left, vector<int> &cur) {
        if (left == 0) {
          // handled by nested loops below
          return;
        }
        for (int i = start; i <= (int)cur.size() - left; ++i) {
        }
      };
  (void)choose;
  vector<vector<char>> sets1, sets2;
  auto gen_sets = [](int m, int w, vector<vector<char>> &out) {
    vector<char> s(m, 0);
    function<void(int, int)> rec = [&](int i, int left) {
      if (left == 0) {
        out.push_back(s);
        return;
      }
      if (i == m) return;
      if (m - i < left) return;
      s[i] = 1;
      rec(i + 1, left - 1);
      s[i] = 0;
      rec(i + 1, left);
    };
    rec(0, w);
  };
  gen_sets(m1, t.L.w, sets1);
  gen_sets(m2, t.R.w, sets2);
  for (auto &s1 : sets1) {
    for (auto &s2 : sets2) {
      vector<int> u(m), v(m);
      for (int i = 0; i < m1; ++i) {
        bool in = s1[i];
        u[i] = in ? t.L.ui : t.L.uo;
        if (t.L.mode == 0)
          v[i] = in ? t.L.vi : t.L.vo;
        else
          v[i] = in ? t.L.vo : t.L.vi; // complementary: vi stores off-S value
      }
      for (int i = 0; i < m2; ++i) {
        bool in = s2[i];
        u[m1 + i] = in ? t.R.ui : t.R.uo;
        if (t.R.mode == 0)
          v[m1 + i] = in ? t.R.vi : t.R.vo;
        else
          v[m1 + i] = in ? t.R.vo : t.R.vi;
      }
      U.push_back(move(u));
      V.push_back(move(v));
    }
  }
}

static bool family_mv(const vector<vector<int>> &U, const vector<vector<int>> &V,
                      int allowed = 62) {
  int M = (int)U.size();
  if (!M || (int)V.size() != M) return false;
  int m = (int)U[0].size();
  unordered_set<string> seenU, seenV;
  auto enc = [&](const vector<int> &a) {
    string s(m, '0');
    for (int i = 0; i < m; ++i) s[i] = char('0' + a[i]);
    return s;
  };
  for (int i = 0; i < M; ++i) {
    if (!seenU.insert(enc(U[i])).second) return false;
    if (!seenV.insert(enc(V[i])).second) return false;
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
  for (auto &u : U) {
    for (int i = 0; i < m; ++i) f << u[i] << (i + 1 == m ? '\n' : ' ');
  }
  for (auto &v : V) {
    for (int i = 0; i < m; ++i) f << v[i] << (i + 1 == m ? '\n' : ' ');
  }
}

static int64_t standing(int m) {
  switch (m) {
  case 6: return 124;
  case 17: return 8228;
  case 18: return 9844;
  case 20: return 19114;
  default: return 0;
  }
}

struct BestTwo {
  uint64_t size = 0;
  TwoBlock t;
  int m1 = 0, m2 = 0;
};

static BestTwo search_two_block(int m, int mode, int allowed, int time_ms) {
  set_deadline_ms(time_ms);
  BestTwo best;
  for (int m1 = 1; m1 < m && !timed_out(); ++m1) {
    int m2 = m - m1;
    if (m1 > m2) break; // symmetric split
    auto left = all_block_types(m1, mode);
    auto right = all_block_types(m2, mode);
    // Prefer heavier types first.
    auto lighter = [](const BlockType &a, const BlockType &b) {
      uint64_t sa = binom(a.m, a.w), sb = binom(b.m, b.w);
      return sa > sb;
    };
    sort(left.begin(), left.end(), lighter);
    sort(right.begin(), right.end(), lighter);
    for (const auto &L : left) {
      if (timed_out()) break;
      uint64_t sL = binom(m1, L.w);
      if (sL == 0) continue;
      for (const auto &R : right) {
        uint64_t sz = sL * binom(m2, R.w);
        if (sz <= best.size) continue;
        TwoBlock t{L, R, sz, 0};
        if (two_self_ok(t, allowed)) {
          best.size = sz;
          best.t = t;
          best.m1 = m1;
          best.m2 = m2;
        }
      }
    }
  }
  return best;
}

static uint64_t greedy_two_union(int m, int allowed, int time_ms,
                                 vector<TwoBlock> &chosen, int &out_m1) {
  set_deadline_ms(time_ms);
  uint64_t best_union = 0;
  chosen.clear();
  out_m1 = 1;
  for (int m1 = 1; m1 <= m / 2 && !timed_out(); ++m1) {
    int m2 = m - m1;
    auto left = all_block_types(m1, 0);
    auto right = all_block_types(m2, 0);
    vector<TwoBlock> pool;
    for (const auto &L : left) {
      if (timed_out()) break;
      for (const auto &R : right) {
        TwoBlock t{L, R, binom(m1, L.w) * binom(m2, R.w), 0};
        if (t.size == 0) continue;
        if (two_self_ok(t, allowed)) pool.push_back(t);
      }
    }
    sort(pool.begin(), pool.end(),
         [](const TwoBlock &a, const TwoBlock &b) { return a.size > b.size; });
    if (pool.size() > 400) pool.resize(400);
    vector<TwoBlock> take;
    uint64_t total = 0;
    for (const auto &cand : pool) {
      bool ok = true;
      for (const auto &prev : take)
        if (!two_cross_ok(prev, cand, allowed)) {
          ok = false;
          break;
        }
      if (ok) {
        take.push_back(cand);
        total += cand.size;
      }
    }
    if (total > best_union) {
      best_union = total;
      chosen = take;
      out_m1 = m1;
    }
  }
  return best_union;
}

// Wreath type: r blocks of size b. t active blocks. On an active block, a
// w-set carries (ui,vi) and the other b-w coords carry (um,vm). Inactive
// blocks are constantly (uo,vo).
struct Wreath {
  int b = 0, r = 0, t = 0, w = 0;
  int ui = 0, vi = 0, um = 0, vm = 0, uo = 0, vo = 0;
  uint64_t size = 0;
};

static int wreath_block_ip_active_active(const Wreath &W, int k) {
  // two active blocks, intersection k of the w-sets
  int b = W.b, w = W.w;
  return k * W.ui * W.vi + (w - k) * W.ui * W.vm + (w - k) * W.um * W.vi +
         (b - 2 * w + k) * W.um * W.vm;
}

static int wreath_block_ip_active_inactive(const Wreath &W) {
  int b = W.b, w = W.w;
  return w * W.ui * W.vo + (b - w) * W.um * W.vo;
}

static int wreath_block_ip_inactive_active(const Wreath &W) {
  int b = W.b, w = W.w;
  return w * W.uo * W.vi + (b - w) * W.uo * W.vm;
}

static int wreath_block_ip_inactive_inactive(const Wreath &W) {
  return W.b * W.uo * W.vo;
}

static bool wreath_self_ok(const Wreath &W, int allowed) {
  int t = W.t, r = W.r, w = W.w, b = W.b;
  if (t < 0 || t > r || w < 0 || w > b) return false;
  // Diagonal: all t active blocks fully matched, r-t inactive.
  int diag = t * wreath_block_ip_active_active(W, w) +
             (r - t) * wreath_block_ip_inactive_inactive(W);
  if (mod6(diag) != 0) return false;
  int lo = max(0, 2 * w - b);
  // Relative position of two configurations: s = |T cap T'|, then for each
  // overlapping active block an intersection size k, and the non-overlapping
  // active blocks pair active with inactive.
  for (int s = 0; s <= t; ++s) {
    int only = t - s; // active only on left or only on right
    if (s + 2 * only > r) continue;
    // Enumerate intersection sizes on the s overlapping blocks.
    vector<int> ks(s, lo);
    function<bool(int)> rec = [&](int i) -> bool {
      if (timed_out()) return false;
      if (i == s) {
        bool same = (s == t);
        int ip = 0;
        for (int z = 0; z < s; ++z) {
          ip += wreath_block_ip_active_active(W, ks[z]);
          if (ks[z] != w) same = false;
        }
        ip += only * wreath_block_ip_active_inactive(W);
        ip += only * wreath_block_ip_inactive_active(W);
        int inactive_both = r - s - 2 * only;
        ip += inactive_both * wreath_block_ip_inactive_inactive(W);
        if (same) return true;
        int res = mod6(ip);
        if (res == 0) return false;
        if (allowed != 62 && ((allowed >> res) & 1) == 0) return false;
        return true;
      }
      for (int k = lo; k <= w; ++k) {
        ks[i] = k;
        if (!rec(i + 1)) return false;
      }
      return true;
    };
    if (s == 0) {
      if (!rec(0)) return false;
    } else if (!rec(0))
      return false;
  }
  return true;
}

static BestTwo dummy;

static void search_wreath(int m, int allowed, int time_ms, Wreath &best) {
  set_deadline_ms(time_ms);
  best = Wreath{};
  for (int b = 2; b <= m / 2 && !timed_out(); ++b) {
    if (m % b) continue;
    int r = m / b;
    if (r < 2) continue;
    for (int t = 1; t <= r && !timed_out(); ++t) {
      for (int w = 0; w <= b; ++w) {
        uint64_t sz = binom(r, t);
        for (int i = 0; i < t; ++i) sz *= binom(b, w);
        if (sz <= best.size) continue;
        for (int ui = 0; ui < 6; ++ui)
          for (int vi = 0; vi < 6; ++vi)
            for (int um = 0; um < 6; ++um)
              for (int vm = 0; vm < 6; ++vm)
                for (int uo = 0; uo < 6; ++uo)
                  for (int vo = 0; vo < 6; ++vo) {
                    Wreath W{b, r, t, w, ui, vi, um, vm, uo, vo, sz};
                    if (wreath_self_ok(W, allowed)) {
                      best = W;
                      goto next_weight;
                    }
                  }
      next_weight:;
      }
    }
  }
}

static void materialize_wreath(const Wreath &W, vector<vector<int>> &U,
                               vector<vector<int>> &V) {
  int m = W.b * W.r;
  vector<vector<char>> local;
  vector<char> s(W.b, 0);
  function<void(int, int)> rec = [&](int i, int left) {
    if (left == 0) {
      local.push_back(s);
      return;
    }
    if (i == W.b || W.b - i < left) return;
    s[i] = 1;
    rec(i + 1, left - 1);
    s[i] = 0;
    rec(i + 1, left);
  };
  rec(0, W.w);
  vector<int> active(W.r, 0);
  function<void(int, int)> pick = [&](int i, int left) {
    if (left == 0) {
      // product of local sets on active blocks
      vector<int> choice(W.t, 0);
      function<void(int)> prod = [&](int z) {
        if (z == W.t) {
          vector<int> u(m), v(m);
          int ai = 0;
          for (int blk = 0; blk < W.r; ++blk) {
            if (!active[blk]) {
              for (int j = 0; j < W.b; ++j) {
                u[blk * W.b + j] = W.uo;
                v[blk * W.b + j] = W.vo;
              }
            } else {
              const auto &ls = local[choice[ai++]];
              for (int j = 0; j < W.b; ++j) {
                u[blk * W.b + j] = ls[j] ? W.ui : W.um;
                v[blk * W.b + j] = ls[j] ? W.vi : W.vm;
              }
            }
          }
          U.push_back(move(u));
          V.push_back(move(v));
          return;
        }
        for (int c = 0; c < (int)local.size(); ++c) {
          choice[z] = c;
          prod(z + 1);
        }
      };
      prod(0);
      return;
    }
    if (i == W.r || W.r - i < left) return;
    active[i] = 1;
    pick(i + 1, left - 1);
    active[i] = 0;
    pick(i + 1, left);
  };
  pick(0, W.t);
}

// Restricted residue scan on one block, used as tensor seeds.
static void scan_restricted(int m, int allowed, int time_ms) {
  set_deadline_ms(time_ms);
  uint64_t best = 0;
  BlockType bt{};
  auto types = all_block_types(m, 0);
  for (auto &t : types) {
    if (timed_out()) break;
    TwoBlock tb{t, BlockType{}, binom(m, t.w), 0};
    // single block: treat as two-block with empty second? handle directly
    if (mod6(t.ip[t.w]) != 0) continue;
    int lo = max(0, 2 * t.w - t.m);
    bool ok = true;
    for (int k = lo; k < t.w; ++k) {
      int r = mod6(t.ip[k]);
      if (r == 0 || ((allowed >> r) & 1) == 0) {
        ok = false;
        break;
      }
    }
    if (ok && binom(m, t.w) > best) {
      best = binom(m, t.w);
      bt = t;
    }
  }
  printf("RESTRICT m=%d allowed=%d best_cw=%llu type=[%d,%d,%d,%d,%d]\n", m,
         allowed, (unsigned long long)best, bt.w, bt.ui, bt.uo, bt.vi, bt.vo);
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
    for (int k = 0; k < m; ++k) f >> U[i][k];
  for (int i = 0; i < M; ++i)
    for (int k = 0; k < m; ++k) f >> V[i][k];
  return true;
}

static void residue_set(const vector<vector<int>> &U, const vector<vector<int>> &V,
                        int mask[6]) {
  fill(mask, mask + 6, 0);
  int M = (int)U.size(), m = (int)U[0].size();
  for (int i = 0; i < M; ++i)
    for (int j = 0; j < M; ++j) {
      if (i == j) continue;
      int s = 0;
      for (int k = 0; k < m; ++k) s += U[i][k] * V[j][k];
      mask[mod6(s)] = 1;
    }
}

// Tensor two families by concatenation. Succeeds only when every cross residue
// sum is nonzero, which is automatic if one index agrees, and otherwise needs
// the residue sets to avoid additive inverses.
static bool tensor_concat(const vector<vector<int>> &U1,
                          const vector<vector<int>> &V1,
                          const vector<vector<int>> &U2,
                          const vector<vector<int>> &V2,
                          vector<vector<int>> &U, vector<vector<int>> &V) {
  int M1 = (int)U1.size(), M2 = (int)U2.size();
  int m1 = (int)U1[0].size(), m2 = (int)U2[0].size();
  U.clear();
  V.clear();
  U.reserve(M1 * M2);
  V.reserve(M1 * M2);
  for (int i = 0; i < M1; ++i)
    for (int p = 0; p < M2; ++p) {
      vector<int> u = U1[i], v = V1[i];
      u.insert(u.end(), U2[p].begin(), U2[p].end());
      v.insert(v.end(), V2[p].begin(), V2[p].end());
      U.push_back(move(u));
      V.push_back(move(v));
    }
  return family_mv(U, V);
}

// Gadget lift: new coordinate realizing g(a,b) contribution. We append one
// coordinate whose product equals a correction. Here we use the explicit
// bilinear gadget g = a + b + c*a*b on an extra coordinate pair encoded by
// values (x,y) solving x*y ≡ correction.
static int find_gadget_c() {
  // Search c such that a+b+c*a*b != 0 for all a,b in 1..5, and reduces to a
  // or b on the axes.
  for (int c = 0; c < 6; ++c) {
    bool ok = true;
    for (int a = 1; a < 6 && ok; ++a)
      for (int b = 1; b < 6 && ok; ++b)
        if (mod6(a + b + c * a * b) == 0) ok = false;
    if (ok) return c;
  }
  return -1;
}

int main(int argc, char **argv) {
  string outdir = argc > 1 ? argv[1] : "experiments/wave36a/out";
  int time_ms = argc > 2 ? atoi(argv[2]) : 20000;
  string seed124 = argc > 3 ? argv[3] : "";
  system(("mkdir -p " + outdir).c_str());

  printf("GADGET_FULL_NONEMPTY_C %d\n", find_gadget_c());

  vector<int> ms = {6, 8, 12, 16, 17, 18, 20};
  int per = max(1500, time_ms / 18);

  for (int m : ms) {
    auto t0 = chrono::steady_clock::now();
    BestTwo paired = search_two_block(m, 0, 62, per);
    BestTwo asym = search_two_block(m, 1, 62, per);
    printf("TWO_PAIRED m=%d size=%llu split=%d+%d L=[w=%d %d%d/%d%d] R=[w=%d %d%d/%d%d] record=%lld\n",
           m, (unsigned long long)paired.size, paired.m1, paired.m2, paired.t.L.w,
           paired.t.L.ui, paired.t.L.uo, paired.t.L.vi, paired.t.L.vo, paired.t.R.w,
           paired.t.R.ui, paired.t.R.uo, paired.t.R.vi, paired.t.R.vo,
           (long long)standing(m));
    printf("TWO_COMP   m=%d size=%llu split=%d+%d L=[w=%d %d%d/%d%d] R=[w=%d %d%d/%d%d]\n",
           m, (unsigned long long)asym.size, asym.m1, asym.m2, asym.t.L.w,
           asym.t.L.ui, asym.t.L.uo, asym.t.L.vi, asym.t.L.vo, asym.t.R.w,
           asym.t.R.ui, asym.t.R.uo, asym.t.R.vi, asym.t.R.vo);

    vector<TwoBlock> uni;
    int um1 = 0;
    uint64_t usz = greedy_two_union(m, 62, per, uni, um1);
    printf("TWO_UNION m=%d size=%llu parts=%zu split_m1=%d\n", m,
           (unsigned long long)usz, uni.size(), um1);

    auto dump_best = [&](const BestTwo &b, const string &tag) {
      if (!b.size) return;
      vector<vector<int>> U, V;
      materialize_two(b.m1, b.m2, b.t, U, V);
      bool mv = family_mv(U, V);
      printf("CHECK %s m=%d M=%zu mv=%d\n", tag.c_str(), m, U.size(), mv ? 1 : 0);
      if (mv) {
        write_family(outdir + "/" + tag + "_m" + to_string(m) + ".txt", m, U, V,
                     tag);
        if (standing(m) && (int64_t)U.size() > standing(m))
          printf("CAPTURE %s m=%d M=%zu\n", tag.c_str(), m, U.size());
      }
    };
    dump_best(paired, "two_paired");
    dump_best(asym, "two_comp");
    if (usz) {
      vector<vector<int>> U, V;
      int m2 = m - um1;
      for (auto &tb : uni) materialize_two(um1, m2, tb, U, V);
      bool mv = family_mv(U, V);
      printf("CHECK two_union m=%d M=%zu mv=%d\n", m, U.size(), mv ? 1 : 0);
      if (mv) {
        write_family(outdir + "/two_union_m" + to_string(m) + ".txt", m, U, V,
                     "two_union");
        if (standing(m) && (int64_t)U.size() > standing(m))
          printf("CAPTURE two_union m=%d M=%zu\n", m, U.size());
      }
    }

    Wreath wr;
    search_wreath(m, 62, per, wr);
    printf("WREATH m=%d size=%llu b=%d r=%d t=%d w=%d vals=%d%d %d%d %d%d\n", m,
           (unsigned long long)wr.size, wr.b, wr.r, wr.t, wr.w, wr.ui, wr.vi,
           wr.um, wr.vm, wr.uo, wr.vo);
    if (wr.size) {
      vector<vector<int>> U, V;
      materialize_wreath(wr, U, V);
      bool mv = family_mv(U, V);
      printf("CHECK wreath m=%d M=%zu mv=%d\n", m, U.size(), mv ? 1 : 0);
      if (mv) {
        write_family(outdir + "/wreath_m" + to_string(m) + ".txt", m, U, V,
                     "wreath");
        if (standing(m) && (int64_t)U.size() > standing(m))
          printf("CAPTURE wreath m=%d M=%zu\n", m, U.size());
      }
    }

    scan_restricted(m, /*{1,2}*/ (1 << 1) | (1 << 2), 800);
    scan_restricted(m, /*{1,3,4}*/ (1 << 1) | (1 << 3) | (1 << 4), 800);
    scan_restricted(m, /*{1,5}*/ (1 << 1) | (1 << 5), 800);

    auto ms_used = chrono::duration_cast<chrono::milliseconds>(
                       chrono::steady_clock::now() - t0)
                       .count();
    printf("DONE_M m=%d ms=%lld\n", m, (long long)ms_used);
  }

  // Tensor the stored m=6 family with itself if residues permit, and with a
  // tiny explicit restricted seed.
  if (!seed124.empty()) {
    int m = 0;
    vector<vector<int>> U, V;
    if (load_family(seed124, m, U, V) && family_mv(U, V)) {
      int mask[6];
      residue_set(U, V, mask);
      printf("SEED124 residues");
      for (int r = 0; r < 6; ++r)
        if (mask[r]) printf(" %d", r);
      printf("\n");
      vector<vector<int>> TU, TV;
      bool ok = tensor_concat(U, V, U, V, TU, TV);
      printf("TENSOR124_CONCAT ok=%d M=%zu m=%d\n", ok ? 1 : 0, TU.size(),
             TU.empty() ? 0 : (int)TU[0].size());
    } else {
      printf("SEED124_LOAD_FAIL\n");
    }
  }

  // Explicit {1,2}-friendly seed: weight-1 type if it works, else report.
  {
    vector<vector<int>> U, V;
    // Try m=6 weight-2 paired type search already covered; build any restricted
    // CW family of size >= 2 for a toy tensor.
    BestTwo b = search_two_block(6, 0, (1 << 1) | (1 << 2), 1000);
    printf("RESTRICT_TWO m=6 S=12 size=%llu\n", (unsigned long long)b.size);
  }

  printf("SEARCH_BLOCKS_DONE\n");
  return 0;
}
