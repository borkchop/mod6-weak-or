// Wave 13A exact engine: w=2 cuts, even-cross quadratics, block reductions,
// F2/F3 degrees, M=6 CRT exhaustive DFS, M=12 local search.
// Compile: g++ -O3 -std=c++17 -o scripts/wave13a_engine scripts/wave13a_engine.cpp

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <utility>
#include <vector>

using namespace std;

static inline int popcnt(unsigned x) { return __builtin_popcount(x); }

// ---------- evaluation ----------

// Cut form: Q(x) = sum_i a_i x_i + sum_{i<j} b_ij (x_i XOR x_j)  (mod M)
static int eval_cut(int N, int M, const vector<int>& a, const vector<int>& b,
                    unsigned mask) {
    long long q = 0;
    int idx = 0;
    for (int i = 0; i < N; i++) {
        if ((mask >> i) & 1u) q += a[i];
        for (int j = i + 1; j < N; j++, idx++) {
            int xi = (mask >> i) & 1u, xj = (mask >> j) & 1u;
            if (xi ^ xj) q += b[idx];
        }
    }
    int r = (int)(q % M);
    if (r < 0) r += M;
    return r;
}

// Quadratic: Q(x) = sum_i a_i x_i + sum_{i<j} c_ij x_i x_j  (mod M)
static int eval_quad(int N, int M, const vector<int>& a, const vector<int>& c,
                     unsigned mask) {
    long long q = 0;
    int idx = 0;
    for (int i = 0; i < N; i++) {
        if ((mask >> i) & 1u) q += a[i];
        for (int j = i + 1; j < N; j++, idx++) {
            if (((mask >> i) & 1u) && ((mask >> j) & 1u)) q += c[idx];
        }
    }
    int r = (int)(q % M);
    if (r < 0) r += M;
    return r;
}

static int count_bad_cut(int N, int M, const vector<int>& a, const vector<int>& b,
                         unsigned* first_bad) {
    int bad = 0;
    unsigned fb = 0;
    unsigned lim = 1u << N;
    for (unsigned m = 1; m < lim; m++) {
        if (eval_cut(N, M, a, b, m) == 0) {
            if (!fb) fb = m;
            bad++;
        }
    }
    if (first_bad) *first_bad = fb;
    return bad;
}

static int count_bad_quad(int N, int M, const vector<int>& a, const vector<int>& c,
                          unsigned* first_bad) {
    int bad = 0;
    unsigned fb = 0;
    unsigned lim = 1u << N;
    for (unsigned m = 1; m < lim; m++) {
        if (eval_quad(N, M, a, c, m) == 0) {
            if (!fb) fb = m;
            bad++;
        }
    }
    if (first_bad) *first_bad = fb;
    return bad;
}

// Convert cut (a,b) to quadratic (A,C) with C_ij = -2 b_ij, A_i = a_i + sum_j b_ij
static void cut_to_quad(int N, int M, const vector<int>& a, const vector<int>& b,
                        vector<int>& A, vector<int>& C) {
    A.assign(N, 0);
    C = b;
    int idx = 0;
    for (int i = 0; i < N; i++) {
        int deg = 0;
        for (int j = 0; j < N; j++) {
            if (i == j) continue;
            int p = (i < j) ? i : j;
            int q = (i < j) ? j : i;
            int id = p * (2 * N - p - 1) / 2 + (q - p - 1);
            deg += b[id];
        }
        A[i] = (a[i] + deg) % M;
        if (A[i] < 0) A[i] += M;
    }
    for (int& x : C) {
        x = ((-2 * x) % M + M) % M;
    }
    (void)idx;
}

// ---------- degrees ----------

static int deg_f2_from_truth(int N, const vector<uint8_t>& f) {
    int n = 1 << N;
    vector<uint8_t> anf(f.begin(), f.end());
    for (int i = 0; i < N; i++) {
        for (int mask = 0; mask < n; mask++) {
            if (mask & (1 << i)) anf[mask] ^= anf[mask ^ (1 << i)];
        }
    }
    int d = 0;
    for (int mask = 0; mask < n; mask++) if (anf[mask]) d = max(d, popcnt(mask));
    return d;
}

// Multilinear interpolation over F3. f values in {0,1,2}.
static int deg_f3_from_truth(int N, const vector<uint8_t>& f) {
    int n = 1 << N;
    vector<int> c(n);
    for (int i = 0; i < n; i++) c[i] = f[i] % 3;
    // successive substitution: c[S] := f[S] - sum_{T subset S} c[T] wait
    // Standard: for each i, for masks with bit i, c[mask] -= c[mask without i]
    for (int i = 0; i < N; i++) {
        for (int mask = 0; mask < n; mask++) {
            if (mask & (1 << i)) {
                c[mask] -= c[mask ^ (1 << i)];
                c[mask] %= 3;
                if (c[mask] < 0) c[mask] += 3;
            }
        }
    }
    int d = 0;
    for (int mask = 0; mask < n; mask++) if (c[mask]) d = max(d, popcnt(mask));
    return d;
}

static void degrees_from_Q(int N, int M, int two_k, int three_r,
                           const vector<int>& Qvals, int& dq, int& dP, int& dF) {
    // Qvals[mask] = Q(mask) in 0..M-1, Qvals[0]=0
    int n = 1 << N;
    vector<uint8_t> q(n), P(n), F(n);
    for (int m = 0; m < n; m++) {
        int v = Qvals[m];
        q[m] = (v % two_k) != 0 ? 1 : 0;          // q=0 iff 2^k | Q
        P[m] = (v % three_r) == 0 ? 1 : 0;         // mission P
        F[m] = (v % three_r) != 0 ? 1 : 0;         // weak-OR partner F=0 iff 3^r | Q
    }
    dq = deg_f2_from_truth(N, q);
    dP = deg_f3_from_truth(N, P);
    dF = deg_f3_from_truth(N, F);
}

// ---------- known witnesses ----------

static void witness_m6_n7(vector<int>& a, vector<int>& b) {
    // 2-block 2+5, mission: a=[0,1], w11=4, w22=2, w12=2
    int N = 7;
    a.assign(N, 0);
    b.assign(N * (N - 1) / 2, 0);
    auto id = [&](int i, int j) {
        if (i > j) swap(i, j);
        return i * (2 * N - i - 1) / 2 + (j - i - 1);
    };
    for (int i = 0; i < 2; i++) a[i] = 0;
    for (int i = 2; i < 7; i++) a[i] = 1;
    for (int i = 0; i < 2; i++)
        for (int j = i + 1; j < 2; j++) b[id(i, j)] = 4;
    for (int i = 2; i < 7; i++)
        for (int j = i + 1; j < 7; j++) b[id(i, j)] = 2;
    for (int i = 0; i < 2; i++)
        for (int j = 2; j < 7; j++) b[id(i, j)] = 2;
}

static void witness_m24_n25(vector<int>& a, vector<int>& b) {
    int N = 25;
    a.assign(N, 0);
    b.assign(N * (N - 1) / 2, 0);
    auto id = [&](int i, int j) {
        if (i > j) swap(i, j);
        return i * (2 * N - i - 1) / 2 + (j - i - 1);
    };
    for (int i = 0; i < 2; i++) a[i] = 0;
    for (int i = 2; i < 25; i++) a[i] = 1;
    for (int i = 0; i < 2; i++)
        for (int j = i + 1; j < 2; j++) b[id(i, j)] = 16;
    for (int i = 2; i < 25; i++)
        for (int j = i + 1; j < 25; j++) b[id(i, j)] = 8;
    for (int i = 0; i < 2; i++)
        for (int j = 2; j < 25; j++) b[id(i, j)] = 8;
}

// Hamming w=1: a_i=1, b=0, N=M-1
static void witness_hamming(int N, vector<int>& a, vector<int>& b) {
    a.assign(N, 1);
    b.assign(N * (N - 1) / 2, 0);
}

// ---------- block evaluation ----------

struct BlockCut {
    int M, nb;
    vector<int> n;          // sizes
    vector<int> a;          // per block
    vector<int> win;        // within
    vector<int> cross;      // nb*(nb-1)/2
};

static int cross_id(int nb, int u, int v) {
    if (u > v) swap(u, v);
    return u * (2 * nb - u - 1) / 2 + (v - u - 1);
}

static int eval_block(const BlockCut& B, const vector<int>& g) {
    long long c = 0;
    for (int u = 0; u < B.nb; u++) {
        c += 1LL * B.a[u] * g[u];
        c += 1LL * B.win[u] * g[u] * (B.n[u] - g[u]);
    }
    for (int u = 0; u < B.nb; u++)
        for (int v = u + 1; v < B.nb; v++) {
            int w = B.cross[cross_id(B.nb, u, v)];
            c += 1LL * w * (g[u] * (B.n[v] - g[v]) + g[v] * (B.n[u] - g[u]));
        }
    int r = (int)(c % B.M);
    if (r < 0) r += B.M;
    return r;
}

static int block_bad(const BlockCut& B, vector<int>* first) {
    int bad = 0;
    vector<int> g(B.nb, 0);
    function<void(int)> rec = [&](int u) {
        if (u == B.nb) {
            bool nonempty = false;
            for (int x : g) if (x) nonempty = true;
            if (!nonempty) return;
            if (eval_block(B, g) == 0) {
                if (bad == 0 && first) *first = g;
                bad++;
            }
            return;
        }
        for (int t = 0; t <= B.n[u]; t++) {
            g[u] = t;
            rec(u + 1);
        }
    };
    rec(0);
    return bad;
}

static int expand_block_cut(const BlockCut& B, vector<int>& a, vector<int>& b) {
    int N = 0;
    for (int s : B.n) N += s;
    a.assign(N, 0);
    b.assign(N * (N - 1) / 2, 0);
    vector<int> owner(N);
    int p = 0;
    for (int u = 0; u < B.nb; u++)
        for (int k = 0; k < B.n[u]; k++) owner[p++] = u;
    auto id = [&](int i, int j) {
        if (i > j) swap(i, j);
        return i * (2 * N - i - 1) / 2 + (j - i - 1);
    };
    for (int i = 0; i < N; i++) a[i] = B.a[owner[i]];
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) {
            int u = owner[i], v = owner[j];
            b[id(i, j)] = (u == v) ? B.win[u] : B.cross[cross_id(B.nb, u, v)];
        }
    return N;
}

// Exhaustive 2-block search: max N, and whether target N exists.
static void search_2block(int M, int Nmax, int Nmin_report) {
    int best = 0;
    BlockCut bestB;
    auto t0 = chrono::steady_clock::now();
    for (int N = 1; N <= Nmax; N++) {
        bool found = false;
        BlockCut wit;
        for (int n1 = 0; n1 <= N / 2; n1++) {
            int n2 = N - n1;
            for (int a1 = 0; a1 < M && !found; a1++)
            for (int a2 = 0; a2 < M && !found; a2++)
            for (int w11 = 0; w11 < M && !found; w11++)
            for (int w22 = 0; w22 < M && !found; w22++)
            for (int w12 = 0; w12 < M && !found; w12++) {
                BlockCut B;
                B.M = M; B.nb = 2;
                B.n = {n1, n2};
                B.a = {a1, a2};
                B.win = {w11, w22};
                B.cross = {w12};
                if (block_bad(B, nullptr) == 0) {
                    found = true;
                    wit = B;
                }
            }
            if (found) break;
        }
        auto ms = chrono::duration_cast<chrono::milliseconds>(
                      chrono::steady_clock::now() - t0)
                      .count();
        if (found) {
            best = N;
            bestB = wit;
            if (N >= Nmin_report) {
                printf("2BLOCK M=%d N=%d SAT sizes=%d+%d a=%d,%d win=%d,%d cross=%d t=%lldms\n",
                       M, N, wit.n[0], wit.n[1], wit.a[0], wit.a[1], wit.win[0],
                       wit.win[1], wit.cross[0], (long long)ms);
            }
        } else {
            printf("2BLOCK M=%d N=%d UNSAT t=%lldms best=%d\n", M, N, (long long)ms, best);
            break;
        }
        fflush(stdout);
    }
    printf("2BLOCK_MAX M=%d bestN=%d\n", M, best);
}

// Random + hillclimb for k-block at given N. Returns true if found.
static bool search_kblock_rand(int M, int nb, int N, int trials, uint64_t seed,
                               BlockCut& out) {
    mt19937_64 rng(seed);
    vector<int> sizes(nb, N / nb);
    for (int i = 0; i < N % nb; i++) sizes[i]++;
    // also try a few skewed partitions
    vector<vector<int>> parts;
    parts.push_back(sizes);
    if (nb >= 2) {
        vector<int> s2(nb, 1);
        s2[nb - 1] = N - (nb - 1);
        if (s2[nb - 1] > 0) parts.push_back(s2);
        vector<int> s3(nb, 2);
        int rem = N - 2 * nb;
        if (rem >= 0) {
            s3[nb - 1] += rem;
            parts.push_back(s3);
        }
    }
    int ncross = nb * (nb - 1) / 2;
    uniform_int_distribution<int> UM(0, M - 1);
    for (auto& n : parts) {
        for (int tr = 0; tr < trials; tr++) {
            BlockCut B;
            B.M = M; B.nb = nb; B.n = n;
            B.a.resize(nb); B.win.resize(nb); B.cross.resize(ncross);
            for (int i = 0; i < nb; i++) { B.a[i] = UM(rng); B.win[i] = UM(rng); }
            for (int i = 0; i < ncross; i++) B.cross[i] = UM(rng);
            int bad = block_bad(B, nullptr);
            // hill climb
            for (int step = 0; step < 400 && bad > 0; step++) {
                BlockCut C = B;
                int which = rng() % (2 * nb + ncross);
                if (which < nb) C.a[which] = UM(rng);
                else if (which < 2 * nb) C.win[which - nb] = UM(rng);
                else C.cross[which - 2 * nb] = UM(rng);
                int nbv = block_bad(C, nullptr);
                if (nbv <= bad) { B = C; bad = nbv; }
            }
            if (bad == 0) { out = B; return true; }
        }
    }
    return false;
}

// Exhaustive 3-block for small M: iterate sizes and params. Cap time via max_param_enum.
static void search_3block_smallM(int M, int N, int /*unused*/) {
    int ncross = 3;
    long long checked = 0;
    auto t0 = chrono::steady_clock::now();
    for (int n1 = 0; n1 <= N; n1++)
    for (int n2 = 0; n2 <= N - n1; n2++) {
        int n3 = N - n1 - n2;
        if (n1 > n2 || n2 > n3) continue; // unordered sizes n1<=n2<=n3
        for (int a1 = 0; a1 < M; a1++)
        for (int a2 = 0; a2 < M; a2++)
        for (int a3 = 0; a3 < M; a3++)
        for (int w11 = 0; w11 < M; w11++)
        for (int w22 = 0; w22 < M; w22++)
        for (int w33 = 0; w33 < M; w33++)
        for (int w12 = 0; w12 < M; w12++)
        for (int w13 = 0; w13 < M; w13++)
        for (int w23 = 0; w23 < M; w23++) {
            BlockCut B;
            B.M = M; B.nb = 3;
            B.n = {n1, n2, n3};
            B.a = {a1, a2, a3};
            B.win = {w11, w22, w33};
            B.cross = {w12, w13, w23};
            checked++;
            if (block_bad(B, nullptr) == 0) {
                auto ms = chrono::duration_cast<chrono::milliseconds>(
                              chrono::steady_clock::now() - t0).count();
                printf("3BLOCK M=%d N=%d SAT sizes=%d+%d+%d a=%d,%d,%d win=%d,%d,%d cross=%d,%d,%d checked=%lld t=%lldms\n",
                       M, N, n1, n2, n3, a1, a2, a3, w11, w22, w33, w12, w13, w23,
                       checked, (long long)ms);
                return;
            }
            if ((checked & ((1 << 22) - 1)) == 0) {
                auto ms = chrono::duration_cast<chrono::milliseconds>(
                              chrono::steady_clock::now() - t0).count();
                if (ms > 150000) {
                    printf("3BLOCK M=%d N=%d TIMEOUT checked=%lld t=%lldms\n",
                           M, N, checked, (long long)ms);
                    return;
                }
            }
        }
    }
    auto ms = chrono::duration_cast<chrono::milliseconds>(
                  chrono::steady_clock::now() - t0).count();
    printf("3BLOCK M=%d N=%d UNSAT checked=%lld t=%lldms\n", M, N, checked, (long long)ms);
}

// ---------- M=6 CRT exhaustive DFS ----------
// C mod 2 linear: Bmask bit i = C({i}) odd
// C mod 3 quadratic over F3: g(S) = sum_{i in S} c_i + sum_{pairs in S} d_ij
// Need: every nonempty S with even |S cap B| has g(S) != 0 mod 3.

struct M6DFS {
    int N;
    int Bmask;          // odd vertices
    vector<int> c;      // 0..2
    vector<int> d;      // pairs
    long long nodes = 0;
    bool found = false;
    vector<int> wit_c, wit_d;
    int wit_B = 0;
    chrono::steady_clock::time_point t0;
    double tlim = 120.0;
    bool timeout = false;

    int pair_id(int i, int j) const {
        if (i > j) swap(i, j);
        return i * (2 * N - i - 1) / 2 + (j - i - 1);
    }

    int g_of(unsigned mask) const {
        int s = 0;
        for (int i = 0; i < N; i++) if (mask & (1u << i)) s += c[i];
        int idx = 0;
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++, idx++)
                if ((mask & (1u << i)) && (mask & (1u << j))) s += d[idx];
        s %= 3;
        if (s < 0) s += 3;
        return s;
    }

    bool even_on_B(unsigned mask) const {
        return (popcnt(mask & (unsigned)Bmask) % 2) == 0;
    }

    // check all nonempty even-on-B subsets of {0..vmax} that include vmax
    bool ok_new_vertex(int vmax) const {
        unsigned lim = 1u << (vmax + 1);
        for (unsigned m = 1; m < lim; m++) {
            if (((m >> vmax) & 1u) == 0) continue;
            if (!even_on_B(m)) continue;
            if (g_of(m) == 0) return false;
        }
        return true;
    }

    bool elapsed() {
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        return sec > tlim;
    }

    void rec(int v) {
        if (found || timeout) return;
        if ((++nodes & 0xFFFFF) == 0 && elapsed()) { timeout = true; return; }
        if (v == N) {
            found = true;
            wit_c = c; wit_d = d; wit_B = Bmask;
            return;
        }
        // symmetry: labels of equal B-type, keep c nondecreasing within type? skip for completeness
        for (int cv = 0; cv < 3; cv++) {
            c[v] = cv;
            // edges to previous
            int nprev = v;
            int configs = 1;
            for (int i = 0; i < nprev; i++) configs *= 3;
            for (int cfg = 0; cfg < configs; cfg++) {
                int x = cfg;
                for (int i = 0; i < nprev; i++) {
                    d[pair_id(i, v)] = x % 3;
                    x /= 3;
                }
                if (ok_new_vertex(v)) rec(v + 1);
                if (found || timeout) return;
            }
        }
    }

    void run_for_B(int B) {
        Bmask = B;
        c.assign(N, 0);
        d.assign(N * (N - 1) / 2, 0);
        rec(0);
    }
};

static void m6_dfs(int N, int maxA, double tlim) {
    M6DFS S;
    S.N = N;
    S.tlim = tlim;
    S.t0 = chrono::steady_clock::now();
    // A = even C({i}) vertices. |A| <= maxA. B = complement bits.
    int foundB = -1;
    for (int A = 0; A <= maxA && !S.found && !S.timeout; A++) {
        // choose A positions among N, Bmask = complement
        vector<int> pos(N);
        iota(pos.begin(), pos.end(), 0);
        vector<int> chooseA(N, 0);
        for (int i = 0; i < A; i++) chooseA[N - 1 - i] = 1;
        // combinations
        vector<int> idx(A);
        function<void(int, int)> comb = [&](int start, int k) {
            if (S.found || S.timeout) return;
            if (k == A) {
                int Bmask = (N == 32) ? ~0 : ((1 << N) - 1);
                for (int t = 0; t < A; t++) Bmask ^= (1 << idx[t]);
                // symmetry: place A vertices last
                S.run_for_B(Bmask);
                return;
            }
            for (int i = start; i < N; i++) {
                idx[k] = i;
                comb(i + 1, k + 1);
                if (S.found || S.timeout) return;
            }
        };
        if (A == 0) {
            S.run_for_B((1 << N) - 1);
        } else {
            comb(0, 0);
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - S.t0).count();
    if (S.found) {
        printf("M6_DFS N=%d SAT Bmask=%d nodes=%lld t=%.3f\n", N, S.wit_B, S.nodes, sec);
        printf("c:");
        for (int x : S.wit_c) printf(" %d", x);
        printf("\nd:");
        for (int x : S.wit_d) printf(" %d", x);
        printf("\n");
    } else if (S.timeout) {
        printf("M6_DFS N=%d TIMEOUT nodes=%lld t=%.3f\n", N, S.nodes, sec);
    } else {
        printf("M6_DFS N=%d UNSAT maxA=%d nodes=%lld t=%.3f\n", N, maxA, S.nodes, sec);
    }
}

// Realize a M=6 CRT witness as cut coefficients.
// C({i}) mod 2 = Bbit, C mod 3 = g.
// We search a_i, b_ij in 0..5 matching both.
static bool realize_m6(int N, int Bmask, const vector<int>& c, const vector<int>& d,
                       vector<int>& a, vector<int>& b) {
    // Direct construction:
    // Over F2, C(S) = sum_{i in S} beta_i with beta_i = C({i}) mod 2 = bit i of Bmask
    // Over F3, C(S) = g(S)
    // We need integer cut whose residues match.
    // Brute small? N=8, too many. Construct:
    // Choose b_ij so that b_ij mod 3 = d_ij  (since over F3, XOR contributes +1 * b? )
    // Cut: Q = sum a_i x_i + sum b_ij (xi XOR xj)
    // mod 3: xi XOR xj = xi + xj + xi xj, so
    // Q ≡ sum_i (a_i + sum_{j!=i} b_ij) x_i + sum b_ij x_i x_j   (mod 3)
    // We need linear_F3 = c_i, pair = d_ij, so b_ij ≡ d_ij (mod 3)
    // and a_i + deg_b(i) ≡ c_i (mod 3).
    // mod 2: Q ≡ sum_i (a_i + deg_b(i)) x_i  (mod 2), since XOR ≡ xi+xj mod 2
    // and we need a_i + deg_b(i) ≡ Bbit_i (mod 2).
    int np = N * (N - 1) / 2;
    b.assign(np, 0);
    a.assign(N, 0);
    for (int i = 0; i < np; i++) {
        // b ≡ d (mod 3), b in 0..5: d, d+3
        b[i] = d[i]; // 0,1,2
    }
    // deg_b mod 3 and mod 2
    auto pid = [&](int i, int j) {
        if (i > j) swap(i, j);
        return i * (2 * N - i - 1) / 2 + (j - i - 1);
    };
    for (int i = 0; i < N; i++) {
        int deg = 0;
        for (int j = 0; j < N; j++) if (j != i) deg += b[pid(i, j)];
        int want_mod3 = c[i];
        int want_mod2 = (Bmask >> i) & 1;
        // need a_i + deg ≡ want_mod3 (mod 3) and ≡ want_mod2 (mod 2)
        // i.e. a_i + deg ≡ target (mod 6) for the unique CRT target in 0..5
        int target = -1;
        for (int t = 0; t < 6; t++) if (t % 3 == want_mod3 && t % 2 == want_mod2) target = t;
        int ai = (target - (deg % 6) + 12) % 6;
        a[i] = ai;
    }
    // verify
    unsigned fb;
    int bad = count_bad_cut(N, 6, a, b, &fb);
    return bad == 0;
}

// ---------- unrestricted cut local search ----------

static bool local_search_cut(int N, int M, int restarts, int steps, uint64_t seed,
                             vector<int>& best_a, vector<int>& best_b, int& best_bad) {
    mt19937_64 rng(seed);
    uniform_int_distribution<int> UM(0, M - 1);
    int np = N * (N - 1) / 2;
    best_bad = 1 << 30;
    vector<int> a(N), b(np);
    for (int r = 0; r < restarts; r++) {
        for (int i = 0; i < N; i++) a[i] = UM(rng);
        for (int i = 0; i < np; i++) b[i] = UM(rng);
        unsigned fb;
        int bad = count_bad_cut(N, M, a, b, &fb);
        for (int s = 0; s < steps && bad > 0; s++) {
            int which = rng() % (N + np);
            int old;
            if (which < N) { old = a[which]; a[which] = UM(rng); }
            else { old = b[which - N]; b[which - N] = UM(rng); }
            unsigned fb2;
            int nb = count_bad_cut(N, M, a, b, &fb2);
            if (nb <= bad || (rng() % 20 == 0)) bad = nb;
            else {
                if (which < N) a[which] = old;
                else b[which - N] = old;
            }
        }
        if (bad < best_bad) {
            best_bad = bad;
            best_a = a; best_b = b;
        }
        if (best_bad == 0) return true;
    }
    return best_bad == 0;
}

static bool local_search_quad_even(int N, int M, int restarts, int steps, uint64_t seed,
                                   vector<int>& best_a, vector<int>& best_c, int& best_bad) {
    mt19937_64 rng(seed);
    uniform_int_distribution<int> UM(0, M - 1);
    int np = N * (N - 1) / 2;
    best_bad = 1 << 30;
    vector<int> a(N), c(np);
    vector<int> evens;
    for (int x = 0; x < M; x += 2) evens.push_back(x);
    uniform_int_distribution<int> UE(0, (int)evens.size() - 1);
    for (int r = 0; r < restarts; r++) {
        for (int i = 0; i < N; i++) a[i] = UM(rng);
        for (int i = 0; i < np; i++) c[i] = evens[UE(rng)];
        unsigned fb;
        int bad = count_bad_quad(N, M, a, c, &fb);
        for (int s = 0; s < steps && bad > 0; s++) {
            int which = rng() % (N + np);
            int old;
            if (which < N) { old = a[which]; a[which] = UM(rng); }
            else { old = c[which - N]; c[which - N] = evens[UE(rng)]; }
            unsigned fb2;
            int nb = count_bad_quad(N, M, a, c, &fb2);
            if (nb <= bad || (rng() % 20 == 0)) bad = nb;
            else {
                if (which < N) a[which] = old;
                else c[which - N] = old;
            }
        }
        if (bad < best_bad) {
            best_bad = bad;
            best_a = a; best_c = c;
        }
        if (best_bad == 0) return true;
    }
    return best_bad == 0;
}

// CP-SAT is Python; here a complete backtrack for unrestricted M=6 N=8 cuts is
// 6^{8+28}=6^36 impossible. Use DFS on reduced CRT instead.

static void dump_cut_jsonish(int N, int M, const vector<int>& a, const vector<int>& b) {
    unsigned fb;
    int bad = count_bad_cut(N, M, a, b, &fb);
    printf("CUT N=%d M=%d bad=%d first_bad=%u\n", N, M, bad, fb);
    printf("a:");
    for (int x : a) printf(" %d", x);
    printf("\nb:");
    for (int x : b) printf(" %d", x);
    printf("\n");
    if (N <= 16) {
        vector<int> Q(1 << N);
        for (int m = 0; m < (1 << N); m++) Q[m] = eval_cut(N, M, a, b, m);
        int two_k = 1, three_r = 1, mm = M;
        while (mm % 2 == 0) { two_k *= 2; mm /= 2; }
        while (mm % 3 == 0) { three_r *= 3; mm /= 3; }
        int dq, dP, dF;
        degrees_from_Q(N, M, two_k, three_r, Q, dq, dP, dF);
        printf("degF2_q=%d degF3_P=%d degF3_F=%d two_k=%d three_r=%d\n",
               dq, dP, dF, two_k, three_r);
    }
}

static void cmd_verify_baselines() {
    {
        vector<int> a, b;
        witness_m6_n7(a, b);
        dump_cut_jsonish(7, 6, a, b);
        // Lean witness
        int N = 7;
        vector<int> a2(N), b2(N * (N - 1) / 2, 0);
        a2 = {0, 0, 1, 1, 1, 1, 1};
        auto id = [&](int i, int j) {
            if (i > j) swap(i, j);
            return i * (2 * N - i - 1) / 2 + (j - i - 1);
        };
        b2[id(0, 1)] = 1;
        for (int i = 2; i < 7; i++)
            for (int j = i + 1; j < 7; j++) b2[id(i, j)] = 2;
        for (int i = 0; i < 2; i++)
            for (int j = 2; j < 7; j++) b2[id(i, j)] = 2;
        dump_cut_jsonish(7, 6, a2, b2);
    }
    {
        vector<int> a, b;
        witness_m24_n25(a, b);
        dump_cut_jsonish(25, 24, a, b);
    }
    {
        vector<int> a, b;
        witness_hamming(5, a, b);
        dump_cut_jsonish(5, 6, a, b);
        witness_hamming(11, a, b);
        dump_cut_jsonish(11, 12, a, b);
        witness_hamming(23, a, b);
        dump_cut_jsonish(23, 24, a, b);
    }
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 2) {
        fprintf(stderr, "usage: wave13a_engine <cmd> ...\n");
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "baselines") {
        cmd_verify_baselines();
        return 0;
    }
    if (cmd == "2block") {
        int M = atoi(argv[2]);
        int Nmax = atoi(argv[3]);
        int nmin = argc > 4 ? atoi(argv[4]) : 1;
        search_2block(M, Nmax, nmin);
        return 0;
    }
    if (cmd == "2blockN") {
        int M = atoi(argv[2]);
        int N = atoi(argv[3]);
        auto t0 = chrono::steady_clock::now();
        bool found = false;
        BlockCut wit;
        long long checked = 0;
        for (int n1 = 0; n1 <= N / 2 && !found; n1++) {
            int n2 = N - n1;
            for (int a1 = 0; a1 < M && !found; a1++)
            for (int a2 = 0; a2 < M && !found; a2++)
            for (int w11 = 0; w11 < M && !found; w11++)
            for (int w22 = 0; w22 < M && !found; w22++)
            for (int w12 = 0; w12 < M && !found; w12++) {
                BlockCut B; B.M = M; B.nb = 2; B.n = {n1, n2};
                B.a = {a1, a2}; B.win = {w11, w22}; B.cross = {w12};
                checked++;
                if (block_bad(B, nullptr) == 0) { found = true; wit = B; }
            }
        }
        auto ms = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
        if (found) {
            printf("2BLOCKN M=%d N=%d SAT sizes=%d+%d a=%d,%d win=%d,%d cross=%d checked=%lld t=%lldms\n",
                   M, N, wit.n[0], wit.n[1], wit.a[0], wit.a[1], wit.win[0], wit.win[1], wit.cross[0],
                   checked, (long long)ms);
        } else {
            printf("2BLOCKN M=%d N=%d UNSAT checked=%lld t=%lldms\n", M, N, checked, (long long)ms);
        }
        return 0;
    }
    if (cmd == "3block_small") {
        int M = atoi(argv[2]);
        int N = atoi(argv[3]);
        search_3block_smallM(M, N, 0);
        return 0;
    }
    if (cmd == "kblock_rand") {
        int M = atoi(argv[2]);
        int nb = atoi(argv[3]);
        int N = atoi(argv[4]);
        int trials = atoi(argv[5]);
        uint64_t seed = argc > 6 ? strtoull(argv[6], 0, 10) : 1;
        BlockCut out;
        bool ok = search_kblock_rand(M, nb, N, trials, seed, out);
        if (ok) {
            printf("KBLOCK SAT M=%d nb=%d N=%d sizes=", M, nb, N);
            for (int s : out.n) printf("%d ", s);
            printf("a=");
            for (int s : out.a) printf("%d ", s);
            printf("win=");
            for (int s : out.win) printf("%d ", s);
            printf("cross=");
            for (int s : out.cross) printf("%d ", s);
            printf("\n");
            vector<int> a, b;
            int NN = expand_block_cut(out, a, b);
            dump_cut_jsonish(NN, M, a, b);
        } else {
            printf("KBLOCK NOSAT M=%d nb=%d N=%d trials=%d\n", M, nb, N, trials);
        }
        return 0;
    }
    if (cmd == "m6dfs") {
        int N = atoi(argv[2]);
        int maxA = atoi(argv[3]);
        double tlim = argc > 4 ? atof(argv[4]) : 60;
        m6_dfs(N, maxA, tlim);
        return 0;
    }
    if (cmd == "localsearch") {
        int N = atoi(argv[2]);
        int M = atoi(argv[3]);
        int restarts = atoi(argv[4]);
        int steps = atoi(argv[5]);
        uint64_t seed = argc > 6 ? strtoull(argv[6], 0, 10) : 1;
        vector<int> a, b;
        int bad;
        bool ok = local_search_cut(N, M, restarts, steps, seed, a, b, bad);
        printf("LS_CUT N=%d M=%d ok=%d best_bad=%d\n", N, M, (int)ok, bad);
        if (ok || N <= 16) dump_cut_jsonish(N, M, a, b);
        return 0;
    }
    if (cmd == "localsearch_even") {
        int N = atoi(argv[2]);
        int M = atoi(argv[3]);
        int restarts = atoi(argv[4]);
        int steps = atoi(argv[5]);
        uint64_t seed = argc > 6 ? strtoull(argv[6], 0, 10) : 1;
        vector<int> a, c;
        int bad;
        bool ok = local_search_quad_even(N, M, restarts, steps, seed, a, c, bad);
        printf("LS_EVEN N=%d M=%d ok=%d best_bad=%d\n", N, M, (int)ok, bad);
        if (ok) {
            unsigned fb;
            int b2 = count_bad_quad(N, M, a, c, &fb);
            printf("QUAD bad=%d\na:", b2);
            for (int x : a) printf(" %d", x);
            printf("\nc:");
            for (int x : c) printf(" %d", x);
            printf("\n");
        }
        return 0;
    }
    if (cmd == "evalcut") {
        int N = atoi(argv[2]);
        int M = atoi(argv[3]);
        vector<int> a(N), b(N * (N - 1) / 2);
        for (int i = 0; i < N; i++) a[i] = atoi(argv[4 + i]);
        for (int i = 0; i < N * (N - 1) / 2; i++) b[i] = atoi(argv[4 + N + i]);
        dump_cut_jsonish(N, M, a, b);
        return 0;
    }
    fprintf(stderr, "unknown cmd\n");
    return 1;
}
