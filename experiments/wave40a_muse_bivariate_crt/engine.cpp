// Wave 40A engine: asymmetric bivariate split-coordinate CRT covering,
// finite (M, m) scan, and explicit witness emission.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <map>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

static int binom_mod(int n, int k, int p) {
  if (k < 0 || n < 0 || k > n) return 0;
  int res = 1;
  while (n > 0 || k > 0) {
    int ni = n % p, ki = k % p;
    if (ki > ni) return 0;
    int num = 1, den = 1;
    for (int i = 1; i <= ki; ++i) {
      num *= (ni - ki + i);
      den *= i;
    }
    res = (res * (num / den)) % p;
    n /= p;
    k /= p;
  }
  return res;
}

static long long binom_ll(int n, int k) {
  if (k < 0 || n < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  long long r = 1;
  for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
  return r;
}

static long long dim_upto(int n, int d) {
  if (n < 0) return 0;
  if (d < 0) return 0;
  if (d > n) d = n;
  long long s = 0;
  for (int k = 0; k <= d; ++k) s += binom_ll(n, k);
  return s;
}

static int eval_u(const vector<int> &c, int s, int p) {
  int v = 0;
  for (int k = 0; k < (int)c.size(); ++k) v += c[k] * binom_mod(s, k, p);
  return v % p;
}

static void enum_zero(int d, int p, vector<vector<int>> &out) {
  int n = 1;
  for (int i = 0; i < d; ++i) n *= p;
  out.assign(n, {});
  for (int mask = 0; mask < n; ++mask) {
    out[mask].assign(d + 1, 0);
    int x = mask;
    for (int k = 1; k <= d; ++k) {
      out[mask][k] = x % p;
      x /= p;
    }
  }
}

static int enc(int a, int b) { return a * 3 + b; }

struct Seq {
  int cover = 0;
  vector<int> val; // val[s] for s=0..cover
  vector<int> c2, c3;
};

static int g_limit(int d2, int d3) { return 6 * (d2 + 1) * (d3 + 1) + 24; }

static void build_seqs(int d2, int d3, vector<Seq> &seqs) {
  vector<vector<int>> U2, U3;
  enum_zero(d2, 2, U2);
  enum_zero(d3, 3, U3);
  int limit = g_limit(d2, d3);
  seqs.clear();
  for (auto &c2 : U2) {
    for (auto &c3 : U3) {
      Seq q;
      q.c2 = c2;
      q.c3 = c3;
      q.val.push_back(0);
      int cov = 0;
      for (int s = 1; s <= limit; ++s) {
        int a = eval_u(c2, s, 2);
        int b = eval_u(c3, s, 3);
        if (a == 0 && b == 0) break;
        q.val.push_back(enc(a, b));
        cov = s;
      }
      q.cover = cov;
      seqs.push_back(std::move(q));
    }
  }
}

static int mask_prefix(const Seq &q, int L) {
  int m = 0;
  for (int s = 1; s <= L; ++s) m |= 1 << q.val[s];
  return m;
}

static int prime_run(int d, int p) {
  vector<vector<int>> U;
  enum_zero(d, p, U);
  int best = 0;
  int limit = 4 * d + 16;
  for (auto &c : U) {
    int W = 0;
    for (int s = 1; s <= limit; ++s) {
      if (eval_u(c, s, p) == 0) break;
      W = s;
    }
    best = max(best, W);
  }
  return best;
}

static int univ_W_from_seqs(const vector<Seq> &seqs) {
  int best = 0;
  for (auto &q : seqs) best = max(best, q.cover);
  return best;
}

// Disjoint nonzero value masks for covering lengths Lx, Ly.
static bool masks_disjoint_exist(const vector<Seq> &sx, const vector<Seq> &sy, int Lx,
                                 int Ly) {
  if (Lx <= 0 || Ly <= 0) return true;
  unordered_set<int> A, B;
  for (auto &q : sx)
    if (q.cover >= Lx) A.insert(mask_prefix(q, Lx));
  for (auto &q : sy)
    if (q.cover >= Ly) B.insert(mask_prefix(q, Ly));
  for (int a : A)
    for (int b : B)
      if ((a & b) == 0) return true;
  return false;
}

static bool find_pair(const vector<Seq> &sx, const vector<Seq> &sy, int Lx, int Ly,
                      Seq &ox, Seq &oy) {
  if (Lx <= 0) {
    ox = sx[0];
    // still need y to cover
  }
  for (auto &qx : sx) {
    if (qx.cover < Lx) continue;
    int mx = Lx > 0 ? mask_prefix(qx, Lx) : 0;
    for (auto &qy : sy) {
      if (qy.cover < Ly) continue;
      int my = Ly > 0 ? mask_prefix(qy, Ly) : 0;
      if ((mx & my) == 0) {
        ox = qx;
        oy = qy;
        return true;
      }
    }
  }
  return false;
}

struct CoverRow {
  int d2, d3, W, p2, p3, max_min, best_wx, best_wy;
  int lambda_num, lambda_den;
};

static void write_json_escape(ostream &o, const string &s) {
  o << '"';
  for (char c : s) o << c;
  o << '"';
}

int main(int argc, char **argv) {
  string outdir = argc > 1 ? argv[1] : "experiments/wave40a_muse_bivariate_crt/out";
  string cmd = argc > 2 ? argv[2] : "all";

  const int DMAX = 6;
  vector<vector<vector<Seq>>> SEQ(DMAX + 1, vector<vector<Seq>>(DMAX + 1));
  vector<vector<int>> WCAP(DMAX + 1, vector<int>(DMAX + 1));
  vector<int> P2(DMAX + 1), P3(DMAX + 1);
  for (int d = 0; d <= DMAX; ++d) {
    P2[d] = prime_run(d, 2);
    P3[d] = prime_run(d, 3);
  }
  for (int d2 = 0; d2 <= DMAX; ++d2)
    for (int d3 = 0; d3 <= DMAX; ++d3) {
      build_seqs(d2, d3, SEQ[d2][d3]);
      WCAP[d2][d3] = univ_W_from_seqs(SEQ[d2][d3]);
    }

  ofstream cover_out(outdir + "/covering_census.txt");
  cover_out << "UNIVARIATE_AND_ADDITIVE\n";
  printf("PRIME");
  for (int d = 0; d <= DMAX; ++d) printf(" d=%d:(%d,%d)", d, P2[d], P3[d]);
  printf("\n");
  cover_out << "PRIME";
  for (int d = 0; d <= DMAX; ++d)
    cover_out << " d=" << d << ":(" << P2[d] << "," << P3[d] << ")";
  cover_out << "\n";

  int collision_violations = 0;
  int max_lambda_num = 0, max_lambda_den = 1;
  for (int d2 = 0; d2 <= DMAX; ++d2) {
    for (int d3 = 0; d3 <= DMAX; ++d3) {
      int W = WCAP[d2][d3];
      // lambda = (W+1)/((d2+1)(d3+1))
      int num = W + 1, den = (d2 + 1) * (d3 + 1);
      if ((long long)num * max_lambda_den > (long long)max_lambda_num * den) {
        max_lambda_num = num;
        max_lambda_den = den;
      }
      int max_min = 0, bwx = 0, bwy = 0, best_prod = -1;
      auto &seqs = SEQ[d2][d3];
      for (int wx = 1; wx <= W; ++wx) {
        for (int wy = W; wy >= 1; --wy) {
          if (masks_disjoint_exist(seqs, seqs, wx, wy)) {
            if (min(wx, wy) > max_min) max_min = min(wx, wy);
            if (wx * wy > best_prod) {
              best_prod = wx * wy;
              bwx = wx;
              bwy = wy;
            }
            break;
          }
        }
      }
      // Collision theorem check on the same degree for both blocks:
      // covering with wx > p3 and wy > p3 is impossible.
      bool both_above = false;
      if (P3[d3] < W && masks_disjoint_exist(seqs, seqs, P3[d3] + 1, P3[d3] + 1))
        both_above = true;
      if (both_above) ++collision_violations;
      // Also the one-sided form is recorded by max_min <= p3 when degrees match.
      char buf[512];
      snprintf(buf, sizeof(buf),
               "DEG d2=%d d3=%d W=%d lam=%.6f p2=%d p3=%d max_min=%d best=(%d,%d) "
               "both_above_p3=%d\n",
               d2, d3, W, double(num) / double(den), P2[d2], P3[d3], max_min, bwx, bwy,
               both_above ? 1 : 0);
      fputs(buf, stdout);
      cover_out << buf;
    }
  }
  printf("COLLISION_VIOLATIONS %d\n", collision_violations);
  printf("MAX_UNIV_LAMBDA %.6f\n", double(max_lambda_num) / double(max_lambda_den));
  cover_out << "COLLISION_VIOLATIONS " << collision_violations << "\n";
  cover_out << "MAX_UNIV_LAMBDA " << (double(max_lambda_num) / double(max_lambda_den))
            << "\n";

  // Lift-degree sweep: A=2^a, B=3^b, monomial degrees A-1 and B-1, clipped to DMAX.
  cover_out << "LIFT_SWEEP\n";
  printf("LIFT_SWEEP\n");
  for (int a = 1; a <= 5; ++a) {
    for (int b = 1; b <= 4; ++b) {
      int A = 1 << a;
      int B = 1;
      for (int i = 0; i < b; ++i) B *= 3;
      int d2 = A - 1;
      int d3 = B - 1;
      long long pairs = 1;
      bool feasible = true;
      for (int i = 0; i < d2; ++i) {
        if (pairs > 2000000) {
          feasible = false;
          break;
        }
        pairs *= 2;
      }
      for (int i = 0; i < d3 && feasible; ++i) {
        if (pairs > 2000000) {
          feasible = false;
          break;
        }
        pairs *= 3;
      }
      int W = -1;
      int p3 = -1;
      if (d2 <= DMAX && d3 <= DMAX) {
        W = WCAP[d2][d3];
        p3 = P3[d3];
      } else if (feasible) {
        vector<Seq> seqs;
        build_seqs(d2, d3, seqs);
        W = univ_W_from_seqs(seqs);
        p3 = prime_run(d3, 3);
      }
      printf("LIFT a=%d b=%d A=%d B=%d d2=%d d3=%d W=%d p3=%d exhaustive=%d\n", a, b, A, B,
             d2, d3, W, p3, W >= 0 ? 1 : 0);
      cover_out << "LIFT a=" << a << " b=" << b << " A=" << A << " B=" << B << " d2=" << d2
                << " d3=" << d3 << " W=" << W << " p3=" << p3
                << " exhaustive=" << (W >= 0 ? 1 : 0) << "\n";
    }
  }

  // Non-additive exhaustive, degree (2,2) on both moduli, both blocks.
  // Axis univariate cap for (2,2) is WCAP[2][2].
  {
    const int dx = 2;
    int n2 = 1 << 9;
    int n3 = 1;
    for (int i = 0; i < 9; ++i) n3 *= 3;
    int B2[12][3], B3[12][3];
    for (int s = 0; s <= 11; ++s)
      for (int k = 0; k <= 2; ++k) {
        B2[s][k] = binom_mod(s, k, 2);
        B3[s][k] = binom_mod(s, k, 3);
      }
    int best_square = 0, best_min = 0, bwx = 0, bwy = 0;
    vector<int> wit2(9), wit3(9);
    long long checked = 0;
    vector<int> c2(9), c3(9);
    for (int m3 = 0; m3 < n3; ++m3) {
      int x = m3;
      for (int t = 0; t < 9; ++t) {
        c3[t] = x % 3;
        x /= 3;
      }
      if (c3[0] != 0) continue;
      for (int m2 = 0; m2 < n2; ++m2) {
        for (int t = 0; t < 9; ++t) c2[t] = (m2 >> t) & 1;
        if (c2[0] != 0) continue;
        ++checked;
        auto covers = [&](int wx, int wy) {
          for (int sx = 0; sx <= wx; ++sx)
            for (int sy = 0; sy <= wy; ++sy) {
              if (!sx && !sy) continue;
              int g2 = 0, g3 = 0;
              for (int i = 0; i <= dx; ++i)
                for (int j = 0; j <= dx; ++j) {
                  g2 += c2[i * 3 + j] * B2[sx][i] * B2[sy][j];
                  g3 += c3[i * 3 + j] * B3[sx][i] * B3[sy][j];
                }
              if ((g2 & 1) == 0 && (g3 % 3) == 0) return false;
            }
          return true;
        };
        for (int W = 8; W > best_square; --W) {
          if (covers(W, W)) {
            best_square = W;
            wit2 = c2;
            wit3 = c3;
            break;
          }
        }
        for (int wx = 1; wx <= 8; ++wx) {
          for (int wy = 8; wy >= 1; --wy) {
            if (min(wx, wy) < best_min) break;
            if (covers(wx, wy)) {
              if (min(wx, wy) > best_min ||
                  (min(wx, wy) == best_min && wx * wy > bwx * bwy)) {
                best_min = min(wx, wy);
                bwx = wx;
                bwy = wy;
              }
              break;
            }
          }
        }
      }
    }
    printf("NONADD d=2 checked=%lld best_square=%d best_min=%d pair=(%d,%d) Wcap=%d\n",
           checked, best_square, best_min, bwx, bwy, WCAP[2][2]);
    cover_out << "NONADD d=2 checked=" << checked << " best_square=" << best_square
              << " best_min=" << best_min << " pair=(" << bwx << "," << bwy
              << ") Wcap=" << WCAP[2][2] << "\n";
    cover_out << "NONADD_WIT c2=";
    for (int v : wit2) cover_out << v;
    cover_out << " c3=";
    for (int v : wit3) cover_out << v;
    cover_out << " square=" << best_square << "\n";
    // Save witness coefficients as decimals per cell.
    ofstream nw(outdir + "/nonadd_witness.txt");
    nw << "dx 2 dy 2 d3x 2 d3y 2 square " << best_square << "\n";
    nw << "c2";
    for (int v : wit2) nw << " " << v;
    nw << "\nc3";
    for (int v : wit3) nw << " " << v;
    nw << "\n";
  }

  // Finite scan for additive families, shared CRT packing and direct sum.
  // Records to beat:
  map<int, long long> record = {{17, 8228}, {18, 9844}, {20, 19114}, {21, 21679},
                                {22, 33649}, {23, 33925}, {24, 44853}};
  ofstream fin(outdir + "/finite_scan.txt");
  fin << "FINITE_SCAN additive shared-CRT and direct-sum, m<=32\n";
  // Precompute, for each degree pair, masks by length.
  // Use the same degree on both moduli globally for the scan, and also allow
  // the two blocks to share those degrees. This matches the sweep request.
  struct BestM {
    long long M = 0;
    int m = 0;
    string how;
  };
  map<int, BestM> best_shared, best_sum, best_univ, best_both;
  long long record_beats = 0;

  auto consider = [&](map<int, BestM> &tab, int m, long long M, const string &how) {
    if (m <= 0 || m > 32) return;
    if (M > tab[m].M) tab[m] = BestM{M, m, how};
  };

  for (int d2 = 0; d2 <= DMAX; ++d2) {
    for (int d3 = 0; d3 <= DMAX; ++d3) {
      auto &seqs = SEQ[d2][d3];
      int W = WCAP[d2][d3];
      vector<vector<int>> masks_at(W + 1);
      for (int L = 1; L <= W; ++L) {
        unordered_set<int> seen;
        for (auto &q : seqs)
          if (q.cover >= L) seen.insert(mask_prefix(q, L));
        masks_at[L].assign(seen.begin(), seen.end());
      }
      auto disjoint = [&](int Lx, int Ly) {
        if (Lx <= 0 || Ly <= 0) return true;
        if (Lx > W || Ly > W) return false;
        for (int a : masks_at[Lx])
          for (int b : masks_at[Ly])
            if ((a & b) == 0) return true;
        return false;
      };
      // Univariate baseline on one block.
      for (int n = 1; n <= 32; ++n) {
        int D = max(d2, d3);
        long long m = dim_upto(n, D);
        if (m > 32) continue;
        for (int w = 0; w <= min(W, n); ++w) {
          int delta = min(w, n - w);
          if (delta > W) continue;
          if (delta > 0) {
            bool ok = false;
            for (auto &q : seqs)
              if (q.cover >= delta) {
                ok = true;
                break;
              }
            if (!ok) continue;
          }
          long long M = binom_ll(n, w);
          consider(best_univ, (int)m, M, "univ");
        }
      }
      // Additive two-block, possibly unequal sizes and weights.
      for (int nx = 1; nx <= 32; ++nx) {
        for (int ny = 1; ny <= nx; ++ny) {
          long long m2 = dim_upto(nx, d2) + dim_upto(ny, d2);
          long long m3 = dim_upto(nx, d3) + dim_upto(ny, d3);
          long long m_shared = max(m2, m3);
          long long m_sum = m2 + m3;
          if (m_shared > 32 && m_sum > 32) continue;
          for (int wx = 0; wx <= min(W, nx); ++wx) {
            int dx = min(wx, nx - wx);
            for (int wy = 0; wy <= min(W, ny); ++wy) {
              int dy = min(wy, ny - wy);
              if (wx == 0 && wy == 0) continue;
              if (!disjoint(dx, dy)) continue;
              long long M = binom_ll(nx, wx) * binom_ll(ny, wy);
              char how[256];
              snprintf(how, sizeof(how),
                       "add d2=%d d3=%d nx=%d wx=%d ny=%d wy=%d dx=%d dy=%d m2=%lld m3=%lld",
                       d2, d3, nx, wx, ny, wy, dx, dy, m2, m3);
              if (m_shared <= 32) consider(best_shared, (int)m_shared, M, how);
              if (m_sum <= 32) consider(best_sum, (int)m_sum, M, how);
              if (binom_ll(nx, wx) > 1 && binom_ll(ny, wy) > 1 && m_shared <= 32)
                consider(best_both, (int)m_shared, M, how);
              // symmetric swap of the two blocks
              if (nx != ny) {
                char how2[256];
                snprintf(how2, sizeof(how2),
                         "add d2=%d d3=%d nx=%d wx=%d ny=%d wy=%d dx=%d dy=%d m2=%lld m3=%lld",
                         d2, d3, ny, wy, nx, wx, dy, dx, m2, m3);
                if (m_shared <= 32) consider(best_shared, (int)m_shared, M, how2);
                if (m_sum <= 32) consider(best_sum, (int)m_sum, M, how2);
              }
            }
          }
        }
      }
    }
  }

  // Pure split scan: mod2 covers x alone, mod3 covers y alone.
  map<int, BestM> best_split;
  for (int d2 = 0; d2 <= 4; ++d2) {
    for (int d3 = 0; d3 <= 4; ++d3) {
      for (int nx = 1; nx <= 32; ++nx) {
        long long m2 = dim_upto(nx, d2);
        for (int wx = 0; wx <= nx; ++wx) {
          int dx = min(wx, nx - wx);
          if (dx > P2[d2]) continue;
          for (int ny = 1; ny <= 32; ++ny) {
            long long m3 = dim_upto(ny, d3);
            long long m_shared = max(m2, m3);
            long long m_sum = m2 + m3;
            if (m_shared > 32 && m_sum > 32) continue;
            for (int wy = 0; wy <= ny; ++wy) {
              int dy = min(wy, ny - wy);
              if (dy > P3[d3]) continue;
              if (wx == 0 && wy == 0) continue;
              long long M = binom_ll(nx, wx) * binom_ll(ny, wy);
              char how[256];
              snprintf(how, sizeof(how), "split d2=%d d3=%d nx=%d wx=%d ny=%d wy=%d", d2,
                       d3, nx, wx, ny, wy);
              if (m_shared <= 32) consider(best_split, (int)m_shared, M, how);
              if (m_sum <= 32) consider(best_split, (int)m_sum, M, string(how) + " sum");
            }
          }
        }
      }
    }
  }

  auto dump_best = [&](const char *name, map<int, BestM> &tab) {
    fin << name << "\n";
    printf("%s\n", name);
    for (int m = 1; m <= 32; ++m) {
      if (!tab.count(m)) continue;
      fin << "  m=" << m << " M=" << tab[m].M << " " << tab[m].how << "\n";
      if (record.count(m) && tab[m].M > record[m]) {
        printf("RECORD_BEAT %s m=%d M=%lld record=%lld\n", name, m, tab[m].M, record[m]);
        fin << "RECORD_BEAT m=" << m << " M=" << tab[m].M << "\n";
        ++record_beats;
      }
    }
  };
  dump_best("BEST_UNIV", best_univ);
  dump_best("BEST_ADD_SHARED", best_shared);
  dump_best("BEST_ADD_BOTH", best_both);
  dump_best("BEST_ADD_SUM", best_sum);
  dump_best("BEST_SPLIT", best_split);

  // Non-additive product embedding, degree at most 2, product dimension.
  // Covering uses the full attainable rectangle; the degree-(2,2) witness covers
  // every square up to the univariate cap W=8, so any attainable square with
  // delta<=8 is admissible for that degree. Smaller degrees are checked by the
  // same witness only when the witness square covers the needed delta; otherwise
  // the scan skips them. This is a lower-bound scan, not an upper-bound scan.
  map<int, BestM> best_nonadd;
  {
    ifstream nw(outdir + "/nonadd_witness.txt");
    string tag;
    int dx = 0, dy = 0, d3x = 0, d3y = 0, square = 0;
    if (nw) {
      nw >> tag >> dx >> tag >> dy >> tag >> d3x >> tag >> d3y >> tag >> square;
    }
    for (int nx = 1; nx <= 16; ++nx) {
      for (int ny = 1; ny <= 16; ++ny) {
        long long m2 = dim_upto(nx, dx) * dim_upto(ny, dy);
        long long m3 = dim_upto(nx, d3x) * dim_upto(ny, d3y);
        long long m_shared = max(m2, m3);
        long long m_sum = m2 + m3;
        if (m_shared > 32 && m_sum > 32) continue;
        for (int wx = 0; wx <= nx; ++wx) {
          int delx = min(wx, nx - wx);
          if (delx > square) continue;
          for (int wy = 0; wy <= ny; ++wy) {
            int dely = min(wy, ny - wy);
            if (dely > square) continue;
            if (wx == 0 && wy == 0) continue;
            long long M = binom_ll(nx, wx) * binom_ll(ny, wy);
            char how[256];
            snprintf(how, sizeof(how), "nonadd nx=%d wx=%d ny=%d wy=%d m2=%lld m3=%lld", nx,
                     wx, ny, wy, m2, m3);
            if (m_shared <= 32) consider(best_nonadd, (int)m_shared, M, how);
            if (m_sum <= 32) consider(best_nonadd, (int)m_sum, M, string(how) + " sum");
          }
        }
      }
    }
  }
  dump_best("BEST_NONADD", best_nonadd);
  printf("RECORD_BEATS %lld\n", record_beats);
  fin << "RECORD_BEATS " << record_beats << "\n";

  // Emit explicit witnesses for independent inner-product checks.
  // 1) pure split
  // 2) additive bivariate with both weights positive
  // 3) nonadditive product family, small
  ofstream wit(outdir + "/witnesses.txt");
  auto emit_header = [&](const string &name, int m, long long M, const string &kind) {
    wit << "FAMILY " << name << " kind=" << kind << " m=" << m << " M=" << M << "\n";
  };

  // Build combinations
  auto combinations = [&](int n, int w) {
    vector<int> idx(w);
    vector<vector<int>> out;
    if (w == 0) {
      out.push_back({});
      return out;
    }
    for (int i = 0; i < w; ++i) idx[i] = i;
    while (true) {
      out.push_back(idx);
      int i = w - 1;
      while (i >= 0 && idx[i] == n - w + i) --i;
      if (i < 0) break;
      ++idx[i];
      for (int j = i + 1; j < w; ++j) idx[j] = idx[j - 1] + 1;
    }
    return out;
  };

  // Feature list: all subsets of [n] with size <= d, encoded as bitmasks if n<=20.
  auto features = [&](int n, int d) {
    vector<int> masks;
    int lim = 1 << n;
    for (int mask = 0; mask < lim; ++mask)
      if (__builtin_popcount(mask) <= d) masks.push_back(mask);
    return masks;
  };

  auto subset_mask = [&](const vector<int> &comb) {
    int m = 0;
    for (int x : comb) m |= 1 << x;
    return m;
  };

  // CRT pack
  auto crt = [&](int a2, int a3) {
    // 3*a2 + 4*a3 mod 6, a2 in 0..1, a3 in 0..2
    return (3 * a2 + 4 * a3) % 6;
  };

  // Witness A: pure split, d2=1, d3=1, nx=4, wx=1, ny=5, wy=2.
  // mod2 degree 1 covers W=1; mod3 degree 1 covers W=2.
  {
    int d2 = 1, d3 = 1, nx = 4, wx = 1, ny = 5, wy = 2;
    // Choose prime polynomials: mod2 c = 0,1 so f(s)=s mod 2, run W=1.
    // mod3 c=0,1 so f(s)=s mod 3, run W=2.
    vector<int> c2 = {0, 1};
    vector<int> c3 = {0, 1};
    auto fx = features(nx, d2);
    auto fy = features(ny, d3);
    int m2 = (int)fx.size(), m3 = (int)fy.size();
    int m = max(m2, m3);
    auto xs = combinations(nx, wx);
    auto ys = combinations(ny, wy);
    long long M = (long long)xs.size() * ys.size();
    emit_header("pure_split_d1", m, M, "split_shared");
    wit << "m2 " << m2 << " m3 " << m3 << "\n";
    for (auto &xc : xs) {
      for (auto &yc : ys) {
        int xm = subset_mask(xc), ym = subset_mask(yc);
        vector<int> u(m, 0), v(m, 0);
        for (int i = 0; i < m2; ++i) {
          int T = fx[i];
          int a2 = ((T & xm) == T) ? c2[__builtin_popcount(T)] : 0;
          // v mod2: 1 iff T disjoint from the partner? Use the Lean convention on the
          // SAME side index. Here both u and v are built from the indexed set, and the
          // inner product uses u of the left index and v of the right index.
          // v coordinate: [T subset complement] = [T disjoint from set], with coeff 1.
          // We store u from this index; v is stored too.
          u[i] = crt(a2, 0);
        }
        for (int i = 0; i < m3; ++i) {
          int T = fy[i];
          int a3 = ((T & ym) == T) ? c3[__builtin_popcount(T)] : 0;
          // shared packing: F3 lives on the same coordinates, padded.
          int prev2 = 0;
          // decode existing u mod 2 part is awkward; rebuild from components.
          (void)prev2;
          (void)a3;
        }
        // Rebuild cleanly from components.
        vector<int> u2(m, 0), v2(m, 0), u3(m, 0), v3(m, 0);
        for (int i = 0; i < m2; ++i) {
          int T = fx[i];
          u2[i] = ((T & xm) == T) ? c2[__builtin_popcount(T)] % 2 : 0;
          v2[i] = ((T & xm) == 0) ? 1 : 0; // T disjoint from x
        }
        for (int i = 0; i < m3; ++i) {
          int T = fy[i];
          u3[i] = ((T & ym) == T) ? c3[__builtin_popcount(T)] % 3 : 0;
          v3[i] = ((T & ym) == 0) ? 1 : 0;
        }
        for (int i = 0; i < m; ++i) {
          u[i] = crt(u2[i], u3[i]);
          v[i] = crt(v2[i], v3[i]);
        }
        wit << "U";
        for (int z : u) wit << " " << z;
        wit << "\nV";
        for (int z : v) wit << " " << z;
        wit << "\n";
      }
    }
    wit << "ENDFAMILY\n";
  }

  // Witness B: additive bivariate, d2=2, d3=2, wx=2, wy=2, nx=ny=6.
  // Need an actual disjoint pair of sequences covering length 2.
  {
    int d2 = 2, d3 = 2, nx = 6, wx = 2, ny = 6, wy = 2;
    Seq sx, sy;
    bool found = find_pair(SEQ[d2][d3], SEQ[d2][d3], wx, wy, sx, sy);
    printf("ADD_WITNESS_FOUND %d\n", found ? 1 : 0);
    if (found) {
      auto fx = features(nx, max(d2, d3));
      auto fy = features(ny, max(d2, d3));
      // Use separate degree bounds: F2 uses d2, F3 uses d3. Build feature lists per modulus
      // and concatenate blocks.
      auto fx2 = features(nx, d2), fy2 = features(ny, d2);
      auto fx3 = features(nx, d3), fy3 = features(ny, d3);
      int m2 = (int)fx2.size() + (int)fy2.size();
      int m3 = (int)fx3.size() + (int)fy3.size();
      int m = max(m2, m3);
      auto xs = combinations(nx, wx);
      auto ys = combinations(ny, wy);
      long long M = (long long)xs.size() * ys.size();
      emit_header("additive_d2", m, M, "additive_shared");
      wit << "m2 " << m2 << " m3 " << m3 << "\n";
      wit << "seqx";
      for (int v : sx.c2) wit << " " << v;
      wit << " |";
      for (int v : sx.c3) wit << " " << v;
      wit << "\nseqy";
      for (int v : sy.c2) wit << " " << v;
      wit << " |";
      for (int v : sy.c3) wit << " " << v;
      wit << "\n";
      for (auto &xc : xs) {
        for (auto &yc : ys) {
          int xm = subset_mask(xc), ym = subset_mask(yc);
          vector<int> u2(m, 0), v2(m, 0), u3(m, 0), v3(m, 0);
          int p = 0;
          for (int T : fx2) {
            u2[p] = ((T & xm) == T) ? sx.c2[__builtin_popcount(T)] % 2 : 0;
            v2[p] = ((T & xm) == 0) ? 1 : 0;
            ++p;
          }
          for (int T : fy2) {
            u2[p] = ((T & ym) == T) ? sy.c2[__builtin_popcount(T)] % 2 : 0;
            v2[p] = ((T & ym) == 0) ? 1 : 0;
            ++p;
          }
          p = 0;
          for (int T : fx3) {
            u3[p] = ((T & xm) == T) ? sx.c3[__builtin_popcount(T)] % 3 : 0;
            v3[p] = ((T & xm) == 0) ? 1 : 0;
            ++p;
          }
          for (int T : fy3) {
            u3[p] = ((T & ym) == T) ? sy.c3[__builtin_popcount(T)] % 3 : 0;
            v3[p] = ((T & ym) == 0) ? 1 : 0;
            ++p;
          }
          wit << "U";
          for (int i = 0; i < m; ++i) wit << " " << crt(u2[i], u3[i]);
          wit << "\nV";
          for (int i = 0; i < m; ++i) wit << " " << crt(v2[i], v3[i]);
          wit << "\n";
        }
      }
      wit << "ENDFAMILY\n";
    }
  }

  // Witness C: nonadditive product embedding, small square.
  // Use the saved witness if square>=1. Build for nx=ny=5, w=min(2,square).
  {
    ifstream nw(outdir + "/nonadd_witness.txt");
    string tag;
    int dx, dy, d3x, d3y, square;
    nw >> tag >> dx >> tag >> dy >> tag >> d3x >> tag >> d3y >> tag >> square;
    vector<int> c2(9), c3(9);
    nw >> tag;
    for (int i = 0; i < 9; ++i) nw >> c2[i];
    nw >> tag;
    for (int i = 0; i < 9; ++i) nw >> c3[i];
    int w = min(2, square);
    int nx = 5, ny = 5;
    if (square >= 1 && w >= 1) {
      auto fx2 = features(nx, dx), fy2 = features(ny, dy);
      auto fx3 = features(nx, d3x), fy3 = features(ny, d3y);
      // product features
      int m2 = (int)fx2.size() * (int)fy2.size();
      int m3 = (int)fx3.size() * (int)fy3.size();
      int m = max(m2, m3);
      auto xs = combinations(nx, w);
      auto ys = combinations(ny, w);
      long long M = (long long)xs.size() * ys.size();
      emit_header("nonadd_product", m, M, "nonadd_shared");
      wit << "m2 " << m2 << " m3 " << m3 << " square " << square << "\n";
      for (auto &xc : xs) {
        for (auto &yc : ys) {
          int xm = subset_mask(xc), ym = subset_mask(yc);
          vector<int> u2(m, 0), v2(m, 0), u3(m, 0), v3(m, 0);
          int p = 0;
          for (int Tx : fx2)
            for (int Ty : fy2) {
              int i = __builtin_popcount(Tx), j = __builtin_popcount(Ty);
              int inside = ((Tx & xm) == Tx) && ((Ty & ym) == Ty);
              u2[p] = inside ? c2[i * 3 + j] % 2 : 0;
              int disj = ((Tx & xm) == 0) && ((Ty & ym) == 0);
              v2[p] = disj ? 1 : 0;
              ++p;
            }
          p = 0;
          for (int Tx : fx3)
            for (int Ty : fy3) {
              int i = __builtin_popcount(Tx), j = __builtin_popcount(Ty);
              int inside = ((Tx & xm) == Tx) && ((Ty & ym) == Ty);
              u3[p] = inside ? c3[i * 3 + j] % 3 : 0;
              int disj = ((Tx & xm) == 0) && ((Ty & ym) == 0);
              v3[p] = disj ? 1 : 0;
              ++p;
            }
          wit << "U";
          for (int i = 0; i < m; ++i) wit << " " << crt(u2[i], u3[i]);
          wit << "\nV";
          for (int i = 0; i < m; ++i) wit << " " << crt(v2[i], v3[i]);
          wit << "\n";
        }
      }
      wit << "ENDFAMILY\n";
    }
  }

  // Also emit a direct-sum copy note: verifier checks shared families; direct sum is
  // the same inner products on a longer zero-padded layout, checked separately for
  // the pure split witness.
  printf("WITNESSES_WRITTEN\n");
  return collision_violations ? 2 : 0;
}
