// Exact zero-forcing engine over the Boolean cube.
// Computes, for S subset {0,1}^N containing 0:
//   o(S)     = min F3-degree of P with P(0)=1, P=0 on S\{0}
//   d3(S)    = min F3-degree of b with b(0)=0, b != 0 on S\{0}
//   cube(S)  = largest linear-subspace dimension contained in S
// Partner search is exhaustive at degree 1 (all 3^N forms) and a
// complete backtrack at degree >= 2 with a node budget.
//
// Build: g++ -O3 -std=c++17 zf_engine.cpp -o zf_engine
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unistd.h>
#include <signal.h>

using namespace std;

static const int MAXN = 16;
static int N = 0;
static int M = 0; // 1<<N
static vector<uint8_t> inS; // size M
static vector<int> pts;     // nonzero points of S
static volatile sig_atomic_t timed_out = 0;

static void on_alarm(int) { timed_out = 1; }

static inline int wt(int x) { return __builtin_popcount((unsigned)x); }

// ---------- F3 linear algebra (dense, small) ----------
static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

// Solve A x = b over F3. A is rows x cols, row-major. Returns true if solvable.
// If sol != nullptr and solvable, writes one solution of length cols.
static bool f3_solve(vector<int> A, vector<int> b, int rows, int cols, vector<int> *sol) {
    vector<int> Mtx(rows * (cols + 1));
    for (int i = 0; i < rows; i++) {
        for (int j = 0; j < cols; j++) Mtx[i * (cols + 1) + j] = mod3(A[i * cols + j]);
        Mtx[i * (cols + 1) + cols] = mod3(b[i]);
    }
    vector<int> pivot_col(rows, -1);
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; col++) {
        int piv = -1;
        for (int r = rank; r < rows; r++)
            if (Mtx[r * (cols + 1) + col] != 0) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int j = col; j <= cols; j++)
                swap(Mtx[piv * (cols + 1) + j], Mtx[rank * (cols + 1) + j]);
        }
        int inv = Mtx[rank * (cols + 1) + col] == 1 ? 1 : 2; // 2*2=1 mod 3
        for (int j = col; j <= cols; j++)
            Mtx[rank * (cols + 1) + j] = mod3(Mtx[rank * (cols + 1) + j] * inv);
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            int f = Mtx[r * (cols + 1) + col];
            if (!f) continue;
            for (int j = col; j <= cols; j++)
                Mtx[r * (cols + 1) + j] = mod3(Mtx[r * (cols + 1) + j] - f * Mtx[rank * (cols + 1) + j]);
        }
        pivot_col[rank] = col;
        rank++;
    }
    for (int r = rank; r < rows; r++)
        if (Mtx[r * (cols + 1) + cols] != 0) return false;
    if (sol) {
        sol->assign(cols, 0);
        for (int r = 0; r < rank; r++)
            (*sol)[pivot_col[r]] = Mtx[r * (cols + 1) + cols];
    }
    return true;
}

// Dual: exists w on pts such that
//   sum_x w_x = 1
//   for every monomial m with 1 <= |m| <= D: sum_{x supset m} w_x = 0
static bool dual_exists(int D, vector<int> *witness) {
    int rows_pts = (int)pts.size();
    if (rows_pts == 0) return false;
    vector<int> monos;
    for (int m = 1; m < M; m++)
        if (wt(m) <= D) monos.push_back(m);
    int cols = rows_pts;
    int rows = 1 + (int)monos.size();
    vector<int> A(rows * cols, 0), b(rows, 0);
    for (int j = 0; j < cols; j++) A[0 * cols + j] = 1;
    b[0] = 1;
    for (int i = 0; i < (int)monos.size(); i++) {
        int m = monos[i];
        for (int j = 0; j < cols; j++)
            if ((pts[j] & m) == m) A[(i + 1) * cols + j] = 1;
        b[i + 1] = 0;
    }
    vector<int> sol;
    if (!f3_solve(A, b, rows, cols, witness ? &sol : nullptr)) return false;
    if (witness) *witness = sol;
    return true;
}

// Primal separator of degree <= D: constant 1, P=0 on pts.
static bool primal_sep(int D, vector<int> *coeff_out, vector<int> *mono_out) {
    vector<int> monos;
    for (int m = 1; m < M; m++)
        if (wt(m) <= D) monos.push_back(m);
    int cols = (int)monos.size();
    int rows = (int)pts.size();
    if (rows == 0) {
        if (coeff_out) coeff_out->clear();
        if (mono_out) mono_out->clear();
        return true;
    }
    vector<int> A(rows * cols, 0), b(rows, 2); // 1 + sum = 0 => sum = 2
    for (int i = 0; i < rows; i++)
        for (int j = 0; j < cols; j++)
            if ((pts[i] & monos[j]) == monos[j]) A[i * cols + j] = 1;
    vector<int> sol;
    if (!f3_solve(A, b, rows, cols, coeff_out ? &sol : nullptr)) return false;
    if (coeff_out) *coeff_out = sol;
    if (mono_out) *mono_out = monos;
    return true;
}

static int origin_degree(vector<int> *sep_coeff, vector<int> *sep_mono,
                         vector<int> *dual_w, int *dual_D) {
    if (pts.empty()) return 0;
    // o >= 1
    int lo = 0, hi = N;
    // find minimal D with primal
    if (primal_sep(0, nullptr, nullptr)) return 0;
    int D = 1;
    while (D < N && !primal_sep(D, nullptr, nullptr)) D++;
    // D is feasible (degree N always represents)
    if (!primal_sep(D, sep_coeff, sep_mono) && D == N) {
        // still fill
    }
    primal_sep(D, sep_coeff, sep_mono);
    // dual at D-1
    if (dual_w && dual_D) {
        *dual_D = D - 1;
        dual_w->clear();
        if (D >= 1) dual_exists(D - 1, dual_w);
    }
    (void)lo; (void)hi;
    return D;
}

// ---------- evaluation ----------
static inline int eval_poly(const vector<int> &monos, const vector<int> &coef, int x) {
    int s = 0;
    for (int j = 0; j < (int)monos.size(); j++)
        if (coef[j] && (x & monos[j]) == monos[j]) s += coef[j];
    return mod3(s);
}

// ---------- partner search ----------
struct PartnerSearch {
    vector<int> monos;
    vector<int> coef;
    vector<int> pts_local;
    long long nodes = 0;
    long long node_budget = 0;
    bool found = false;
    bool budget_hit = false;

    bool point_ok_partial(int x, int assigned_mask_unused) {
        (void)assigned_mask_unused;
        return true;
    }

    // After all coefficients assigned, check.
    bool check_full() {
        for (int x : pts_local) {
            if (eval_poly(monos, coef, x) == 0) return false;
        }
        return true;
    }

    void rec(int idx) {
        if (found || timed_out) return;
        if (node_budget > 0 && nodes >= node_budget) { budget_hit = true; return; }
        nodes++;
        // prune: any point whose supporting monomials are all assigned and eval 0
        // We assign in order, so monomials 0..idx-1 are assigned.
        if (idx > 0) {
            for (int x : pts_local) {
                bool fully = true;
                int s = 0;
                for (int j = 0; j < (int)monos.size(); j++) {
                    if ((x & monos[j]) != monos[j]) continue;
                    if (j >= idx) { fully = false; break; }
                    s += coef[j];
                }
                if (fully && mod3(s) == 0) return;
            }
        }
        if (idx == (int)monos.size()) {
            if (check_full()) found = true;
            return;
        }
        for (int v = 0; v < 3; v++) {
            coef[idx] = v;
            rec(idx + 1);
            if (found || budget_hit || timed_out) return;
        }
        coef[idx] = 0;
    }
};

static bool partner_deg1_exact(vector<int> *coef_out) {
    // b = sum c_i x_i, c in F3^N, not all zero automatically if some point is e_i
    // Enumerate all 3^N assignments.
    if (N > 12) return false; // caller should not ask
    int total = 1;
    for (int i = 0; i < N; i++) total *= 3;
    vector<int> c(N, 0);
    for (int code = 0; code < total; code++) {
        int t = code;
        bool all0 = true;
        for (int i = 0; i < N; i++) {
            c[i] = t % 3;
            t /= 3;
            if (c[i]) all0 = false;
        }
        if (all0 && !pts.empty()) continue;
        bool ok = true;
        for (int x : pts) {
            int s = 0;
            int y = x;
            while (y) {
                int i = __builtin_ctz((unsigned)y);
                s += c[i];
                y &= y - 1;
            }
            if (mod3(s) == 0) { ok = false; break; }
        }
        if (ok) {
            if (coef_out) *coef_out = c;
            return true;
        }
        if (timed_out) return false;
    }
    return false;
}

static bool partner_random(int D, int trials, vector<int> *monos_out, vector<int> *coef_out) {
    vector<int> monos;
    for (int m = 1; m < M; m++)
        if (wt(m) <= D) monos.push_back(m);
    int C = (int)monos.size();
    if (C == 0) return false;
    vector<int> coef(C);
    // deterministic LCG
    uint32_t rng = 0xC0FFEEu ^ (uint32_t)(D * 1009 + N * 17 + pts.size());
    auto rnd = [&]() {
        rng = rng * 1664525u + 1013904223u;
        return rng;
    };
    auto check = [&]() {
        for (int x : pts) {
            if (eval_poly(monos, coef, x) == 0) return false;
        }
        return true;
    };
    for (int t = 0; t < trials; t++) {
        for (int j = 0; j < C; j++) coef[j] = (int)(rnd() % 3);
        if (check()) {
            if (monos_out) *monos_out = monos;
            if (coef_out) *coef_out = coef;
            return true;
        }
        // local repair
        for (int pass = 0; pass < 3; pass++) {
            bool improved = false;
            for (int j = 0; j < C; j++) {
                int best_v = coef[j];
                int best_bad = 1e9;
                int old = coef[j];
                for (int v = 0; v < 3; v++) {
                    coef[j] = v;
                    int bad = 0;
                    for (int x : pts) if (eval_poly(monos, coef, x) == 0) bad++;
                    if (bad < best_bad) { best_bad = bad; best_v = v; }
                    if (bad == 0) {
                        if (monos_out) *monos_out = monos;
                        if (coef_out) *coef_out = coef;
                        return true;
                    }
                }
                if (best_v != old) improved = true;
                coef[j] = best_v;
            }
            if (!improved) break;
        }
        if (timed_out) return false;
    }
    return false;
}

static int partner_backtrack(int D, long long budget, vector<int> *monos_out, vector<int> *coef_out,
                             bool *complete) {
    // returns 1 found, 0 not found and complete, -1 incomplete
    vector<int> monos;
    for (int m = 1; m < M; m++)
        if (wt(m) <= D) monos.push_back(m);
    PartnerSearch ps;
    ps.monos = monos;
    ps.coef.assign(monos.size(), 0);
    ps.pts_local = pts;
    ps.node_budget = budget;
    ps.rec(0);
    if (ps.found) {
        if (monos_out) *monos_out = monos;
        if (coef_out) *coef_out = ps.coef;
        if (complete) *complete = true;
        return 1;
    }
    if (ps.budget_hit || timed_out) {
        if (complete) *complete = false;
        return -1;
    }
    if (complete) *complete = true;
    return 0;
}

// ---------- largest linear subspace in S ----------
static int cube_best;
static long long cube_nodes;
static long long cube_budget;
static vector<int> cube_pts; // nonzero of S, sorted
static vector<uint8_t> inS_ref;

static bool span_in_S(const vector<int> &basis, int v) {
    int k = (int)basis.size();
    int lim = 1 << k;
    for (int mask = 0; mask < lim; mask++) {
        int x = v;
        for (int i = 0; i < k; i++) if (mask & (1 << i)) x ^= basis[i];
        // x is v + span(basis); also need span itself already in S (invariant)
        if (!inS_ref[x]) return false;
    }
    return true;
}

static bool in_span(const vector<int> &basis, int v) {
    // Gaussian on the fly, small k
    int k = (int)basis.size();
    // reduce v by basis treated as rows — use bit elimination
    int a[16];
    for (int i = 0; i < k; i++) a[i] = basis[i];
    int x = v;
    for (int i = 0; i < k; i++) {
        int piv = 31 - __builtin_clz((unsigned)a[i] ? (unsigned)a[i] : 1u);
        // find pivot bit of a[i]
        if (a[i] == 0) continue;
        piv = __builtin_ctz((unsigned)a[i]); // lowest bit; order doesn't matter if we eliminate fully
        // better: use highest bit
        piv = 31 - __builtin_clz((unsigned)a[i]);
        for (int j = i + 1; j < k; j++)
            if ((a[j] >> piv) & 1) a[j] ^= a[i];
        if ((x >> piv) & 1) x ^= a[i];
    }
    // x may not be fully reduced if pivots collide; do a second pass
    // Safer: brute if k small
    if (k <= 12) {
        int lim = 1 << k;
        for (int mask = 0; mask < lim; mask++) {
            int y = 0;
            for (int i = 0; i < k; i++) if (mask & (1 << i)) y ^= basis[i];
            if (y == v) return true;
        }
        return false;
    }
    return x == 0;
}

static void cube_dfs(int start, vector<int> &basis) {
    if (timed_out) return;
    if (cube_budget > 0 && cube_nodes >= cube_budget) return;
    cube_nodes++;
    if ((int)basis.size() > cube_best) cube_best = (int)basis.size();
    if ((int)basis.size() >= N) return;
    // prune: remaining points
    int remain = (int)cube_pts.size() - start;
    if ((int)basis.size() + 1 > N) return;
    (void)remain;
    for (int i = start; i < (int)cube_pts.size(); i++) {
        int v = cube_pts[i];
        if (in_span(basis, v)) continue;
        if (!span_in_S(basis, v)) continue;
        basis.push_back(v);
        cube_dfs(i + 1, basis);
        basis.pop_back();
        if (cube_best == N) return;
        if (timed_out) return;
        if (cube_budget > 0 && cube_nodes >= cube_budget) return;
    }
}

static int largest_cube(bool *complete) {
    cube_best = 0;
    cube_nodes = 0;
    cube_budget = 400000LL;
    cube_pts = pts;
    inS_ref = inS;
    vector<int> basis;
    cube_dfs(0, basis);
    if (complete) *complete = !(cube_nodes >= cube_budget || timed_out);
    return cube_best;
}

// ---------- I/O ----------
static void load_set_from_masks(const vector<int> &masks) {
    inS.assign(M, 0);
    pts.clear();
    inS[0] = 1;
    for (int x : masks) {
        if (x <= 0 || x >= M) continue;
        if (!inS[x]) {
            inS[x] = 1;
            pts.push_back(x);
        }
    }
    sort(pts.begin(), pts.end());
}

static void emit_sep(const vector<int> &monos, const vector<int> &coef) {
    // format: const=1; then mono:coef for nonzero
    printf("SEP 1");
    for (int j = 0; j < (int)monos.size(); j++)
        if (coef[j]) printf(" %d:%d", monos[j], coef[j]);
    printf("\n");
}

static void emit_dual(int D, const vector<int> &w) {
    printf("DUAL %d", D);
    for (int j = 0; j < (int)pts.size(); j++)
        if (w[j]) printf(" %d:%d", pts[j], w[j]);
    printf("\n");
}

static void emit_partner(const vector<int> &monos, const vector<int> &coef) {
    printf("PART");
    int any = 0;
    for (int j = 0; j < (int)monos.size(); j++)
        if (coef[j]) { printf(" %d:%d", monos[j], coef[j]); any = 1; }
    if (!any) printf(" 0:0");
    printf("\n");
}

int main(int argc, char **argv) {
    // usage:
    //   zf_engine N --masks m1 m2 ...     (nonzero points; 0 added)
    //   optional flags: --partner-budget B --rand-trials T --cube 0/1 --max-d3 D
    signal(SIGALRM, on_alarm);
    alarm(180);

    if (argc < 2) {
        fprintf(stderr, "usage: zf_engine N [--flags] --masks ...\n");
        return 2;
    }
    N = atoi(argv[1]);
    if (N < 0 || N > MAXN) { fprintf(stderr, "bad N\n"); return 2; }
    M = 1 << N;
    long long partner_budget = 3000000;
    int rand_trials = 80;
    int do_cube = 1;
    int max_d3 = N;
    int exact_d3_upto = 2; // complete search for d3 decisions up to this degree
    vector<int> masks;
    for (int i = 2; i < argc; i++) {
        string a = argv[i];
        if (a == "--partner-budget" && i + 1 < argc) partner_budget = atoll(argv[++i]);
        else if (a == "--rand-trials" && i + 1 < argc) rand_trials = atoi(argv[++i]);
        else if (a == "--cube" && i + 1 < argc) do_cube = atoi(argv[++i]);
        else if (a == "--max-d3" && i + 1 < argc) max_d3 = atoi(argv[++i]);
        else if (a == "--exact-d3-upto" && i + 1 < argc) exact_d3_upto = atoi(argv[++i]);
        else if (a == "--masks") {
            for (int j = i + 1; j < argc; j++) masks.push_back(atoi(argv[j]));
            break;
        } else if (a == "--file" && i + 1 < argc) {
            FILE *f = fopen(argv[++i], "r");
            if (!f) { perror("file"); return 2; }
            int x;
            while (fscanf(f, "%d", &x) == 1) masks.push_back(x);
            fclose(f);
        }
    }
    load_set_from_masks(masks);

    vector<int> sep_c, sep_m, dual_w;
    int dual_D = -1;
    int o = origin_degree(&sep_c, &sep_m, &dual_w, &dual_D);

    int cube = -1;
    bool cube_complete = true;
    if (do_cube) cube = largest_cube(&cube_complete);

    // d3 lower bound
    // o(S) <= 2 d3(S), so d3 >= ceil(o/2). Subspace dimension is NOT a
    // lower bound: the even-weight hyperplane of dimension N-1 has
    // o = floor(N/2). Coordinate-cube bounds are applied by the driver.
    int d3_lo = (o + 1) / 2;

    int d3_hi = o; // b = 1-P works? P(0)=1, P=0 on S\{0} => b=1-P: b(0)=0, b=1 on S\{0}. deg b = deg P = o.
    // Wait: 1-P has constant 0 and same higher coefficients negated. Yes degree o. So d3 <= o.
    // Also d3 <= N.

    vector<int> part_mono, part_coef;
    int d3_exact = -1;
    int d3_found = -1;
    string d3_status = "bracket";

    // Try degrees from d3_lo upward
    for (int D = max(1, d3_lo); D <= min(max_d3, d3_hi); D++) {
        if (timed_out) break;
        bool got = false;
        bool complete = false;
        if (D == 1 && N <= 12) {
            vector<int> c1;
            got = partner_deg1_exact(&c1);
            complete = !timed_out;
            if (got) {
                part_mono.clear(); part_coef.clear();
                for (int i = 0; i < N; i++) {
                    part_mono.push_back(1 << i);
                    part_coef.push_back(c1[i]);
                }
            }
        } else if (D <= exact_d3_upto) {
            int r = partner_backtrack(D, partner_budget, &part_mono, &part_coef, &complete);
            got = (r == 1);
            if (r < 0) complete = false;
        } else {
            got = partner_random(D, rand_trials, &part_mono, &part_coef);
            complete = false;
            if (!got) {
                // try a modest backtrack
                int r = partner_backtrack(D, partner_budget / 4, &part_mono, &part_coef, &complete);
                got = (r == 1);
                if (r < 0) complete = false;
            }
        }
        if (got) {
            d3_found = D;
            d3_hi = D;
            if (D == d3_lo) { d3_exact = D; d3_status = "exact"; }
            else d3_status = "upper";
            break;
        } else if (complete) {
            // no partner of degree D
            d3_lo = D + 1;
        } else {
            // cannot raise lower bound
            d3_status = "incomplete";
            break;
        }
    }
    if (d3_found < 0 && d3_lo > d3_hi) {
        // should not happen
    }
    if (d3_found < 0) {
        // fall back: separator gives partner of degree o
        // build b = 1-P restricted: coefficients of P negated, no constant
        part_mono = sep_m;
        part_coef = sep_c;
        for (int &c : part_coef) c = mod3(-c);
        d3_found = o;
        d3_hi = o;
        if (d3_lo == o) { d3_exact = o; d3_status = "exact"; }
        else if (d3_status != "incomplete") d3_status = "sep_upper";
    }
    if (d3_found >= 0 && d3_lo == d3_found) {
        d3_exact = d3_found;
        d3_status = "exact";
    }

    printf("N %d\n", N);
    printf("SIZE %d\n", (int)pts.size() + 1);
    printf("O %d\n", o);
    printf("CUBE %d COMPLETE %d\n", cube, cube_complete ? 1 : 0);
    printf("D3LO %d D3HI %d D3STATUS %s\n", d3_lo, d3_hi, d3_status.c_str());
    if (d3_exact >= 0) printf("D3 %d\n", d3_exact);
    emit_sep(sep_m, sep_c);
    if (!dual_w.empty()) emit_dual(dual_D, dual_w);
    else printf("DUAL %d\n", dual_D);
    emit_partner(part_mono, part_coef);
    printf("TIMEOUT %d\n", timed_out ? 1 : 0);
    return timed_out ? 3 : 0;
}
