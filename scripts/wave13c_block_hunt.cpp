// Block-symmetric weak-OR hunt: q,P depend on block weights.
// Degrees via prod C(k_i,j_i) mod 2 / mod 3.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using std::vector;

static int binom_mod(int n, int k, int p) {
    if (k < 0 || n < 0 || k > n) return 0;
    // Pascal mod p, k small
    int C[64];
    if (k > n - k) k = n - k;
    for (int i = 0; i <= k; ++i) C[i] = 0;
    C[0] = 1;
    for (int i = 1; i <= n; ++i) {
        int up = std::min(i, k);
        for (int j = up; j >= 1; --j) {
            C[j] += C[j - 1];
            if (C[j] >= p) C[j] -= p;
            // C[j] could exceed p if p>2 and we add twice? C[j-1]<p, C[j]<p, sum<2p
            if (C[j] >= p) C[j] -= p;
        }
    }
    return C[k] % p;
}

struct Idx {
    int b;
    int j[4];
    int sum() const { return j[0] + j[1] + j[2] + j[3]; }
};

static void gen_indices(int b, int deg, const int* sizes, vector<Idx>& out, bool skip0) {
    out.clear();
    int lim[4] = {0, 0, 0, 0};
    for (int i = 0; i < b; ++i) lim[i] = std::min(deg, sizes[i]);
    Idx cur{};
    cur.b = b;
    auto rec = [&](auto&& self, int pos, int left) -> void {
        if (pos == b) {
            if (skip0 && cur.sum() == 0) return;
            out.push_back(cur);
            return;
        }
        for (int v = 0; v <= std::min(lim[pos], left); ++v) {
            cur.j[pos] = v;
            self(self, pos + 1, left - v);
        }
        cur.j[pos] = 0;
    };
    rec(rec, 0, deg);
}

static int lattice_size(int b, const int* sizes) {
    int L = 1;
    for (int i = 0; i < b; ++i) L *= sizes[i] + 1;
    return L;
}

static void decode_point(int id, int b, const int* sizes, int* k) {
    for (int i = b - 1; i >= 0; --i) {
        int base = sizes[i] + 1;
        k[i] = id % base;
        id /= base;
    }
}

static int eval_mono(const int* k, const Idx& js, int p) {
    int v = 1;
    for (int i = 0; i < js.b; ++i) {
        int c = binom_mod(k[i], js.j[i], p);
        if (!c) return 0;
        v = (v * c) % p;
    }
    return v;
}

// Solve A x = rhs over F3. A is n x m row-major. Returns true if solvable.
// If sol != nullptr, writes one solution of length m.
static bool f3_solve(vector<int>& A, vector<int>& rhs, int n, int m, vector<int>* sol) {
    // augmented
    vector<int> M(n * (m + 1));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) M[i * (m + 1) + j] = A[i * m + j] % 3;
        M[i * (m + 1) + m] = rhs[i] % 3;
    }
    vector<int> pivrow(m, -1);
    int row = 0;
    int W = m + 1;
    for (int col = 0; col < m; ++col) {
        int piv = -1;
        for (int i = row; i < n; ++i) {
            if (M[i * W + col] % 3) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != row) {
            for (int j = 0; j < W; ++j) std::swap(M[piv * W + j], M[row * W + j]);
        }
        if (M[row * W + col] == 2) {
            for (int j = 0; j < W; ++j) M[row * W + j] = (M[row * W + j] * 2) % 3;
        }
        for (int i = 0; i < n; ++i) {
            if (i == row) continue;
            int f = M[i * W + col];
            if (!f) continue;
            for (int j = col; j < W; ++j) {
                int v = M[i * W + j] - f * M[row * W + j];
                v %= 3;
                if (v < 0) v += 3;
                M[i * W + j] = v;
            }
        }
        pivrow[col] = row;
        ++row;
        if (row == n) break;
    }
    for (int i = row; i < n; ++i) {
        if (M[i * W + m] % 3) return false;
    }
    if (sol) {
        sol->assign(m, 0);
        for (int col = 0; col < m; ++col) {
            if (pivrow[col] >= 0) (*sol)[col] = M[pivrow[col] * W + m] % 3;
        }
    }
    return true;
}

struct Witness {
    int sizes[4];
    int b, N, d, K;
    vector<Idx> qidx, pidx;
    vector<int> qcoeff, pcoeff;
};

struct Engine {
    int b, d, K, N;
    int sizes[4];
    int L;
    vector<Idx> qidx, pidx;
    vector<uint8_t> Q;  // L * nq  mod 2
    vector<uint8_t> P;  // L * np  mod 3
    int origin;
    int nq, np;

    void init(int b_, const int* sz, int d_, int K_) {
        b = b_;
        d = d_;
        K = K_;
        N = 0;
        for (int i = 0; i < 4; ++i) sizes[i] = 0;
        for (int i = 0; i < b; ++i) {
            sizes[i] = sz[i];
            N += sz[i];
        }
        gen_indices(b, d, sizes, qidx, true);
        gen_indices(b, K, sizes, pidx, false);
        nq = (int)qidx.size();
        np = (int)pidx.size();
        L = lattice_size(b, sizes);
        Q.assign(L * nq, 0);
        P.assign(L * np, 0);
        origin = 0;
        int k[4];
        for (int id = 0; id < L; ++id) {
            decode_point(id, b, sizes, k);
            bool is0 = true;
            for (int i = 0; i < b; ++i) if (k[i]) is0 = false;
            if (is0) origin = id;
            for (int j = 0; j < nq; ++j) Q[id * nq + j] = (uint8_t)eval_mono(k, qidx[j], 2);
            for (int j = 0; j < np; ++j) P[id * np + j] = (uint8_t)eval_mono(k, pidx[j], 3);
        }
    }

    mutable vector<uint8_t> qv;
    mutable vector<int> zeros, A, rhs, sol, aug;
    mutable vector<int> pivrow;

    void prep_buffers() {
        qv.assign(L, 0);
        zeros.reserve(L);
        A.reserve(L * np);
        rhs.reserve(L);
        aug.reserve(L * (np + 1));
        pivrow.assign(np, -1);
        sol.assign(np, 0);
    }

    bool solve_from_qv(Witness* wit, uint32_t mask) const {
        if (qv[origin] != 0) return false;
        zeros.clear();
        for (int id = 0; id < L; ++id) if (qv[id] == 0) zeros.push_back(id);
        int n = (int)zeros.size();
        int m = np;
        int W = m + 1;
        aug.resize(n * W);
        for (int i = 0; i < n; ++i) {
            int id = zeros[i];
            for (int j = 0; j < m; ++j) aug[i * W + j] = P[id * m + j];
            aug[i * W + m] = (id == origin) ? 1 : 0;
        }
        for (int j = 0; j < m; ++j) pivrow[j] = -1;
        int row = 0;
        for (int col = 0; col < m; ++col) {
            int piv = -1;
            for (int i = row; i < n; ++i) {
                if (aug[i * W + col]) { piv = i; break; }
            }
            if (piv < 0) continue;
            if (piv != row) {
                for (int j = col; j < W; ++j) std::swap(aug[piv * W + j], aug[row * W + j]);
            }
            if (aug[row * W + col] == 2) {
                for (int j = col; j < W; ++j) aug[row * W + j] = (aug[row * W + j] * 2) % 3;
            }
            for (int i = 0; i < n; ++i) {
                if (i == row) continue;
                int f = aug[i * W + col];
                if (!f) continue;
                for (int j = col; j < W; ++j) {
                    int v = aug[i * W + j] - f * aug[row * W + j];
                    v %= 3;
                    if (v < 0) v += 3;
                    aug[i * W + j] = v;
                }
            }
            pivrow[col] = row;
            ++row;
            if (row == n) break;
        }
        for (int i = row; i < n; ++i) if (aug[i * W + m]) return false;
        if (wit) {
            sol.assign(m, 0);
            for (int col = 0; col < m; ++col)
                if (pivrow[col] >= 0) sol[col] = aug[pivrow[col] * W + m];
            wit->b = b;
            wit->N = N;
            wit->d = d;
            wit->K = K;
            for (int i = 0; i < 4; ++i) wit->sizes[i] = sizes[i];
            wit->qidx = qidx;
            wit->pidx = pidx;
            wit->qcoeff.assign(nq, 0);
            for (int j = 0; j < nq; ++j) wit->qcoeff[j] = (mask >> j) & 1u;
            wit->pcoeff = sol;
        }
        return true;
    }

    bool try_mask(uint32_t mask, Witness* wit) const {
        if ((int)qv.size() != L) const_cast<Engine*>(this)->prep_buffers();
        std::fill(qv.begin(), qv.end(), 0);
        for (int j = 0; j < nq; ++j) {
            if ((mask >> j) & 1u) {
                for (int id = 0; id < L; ++id) qv[id] ^= Q[id * nq + j];
            }
        }
        return solve_from_qv(wit, mask);
    }

    // Exhaustive Gray-code scan. Returns true on first hit.
    bool exhaustive_scan(Witness* wit) const {
        if ((int)qv.size() != L) const_cast<Engine*>(this)->prep_buffers();
        std::fill(qv.begin(), qv.end(), 0);
        if (solve_from_qv(wit, 0)) return true;
        uint32_t total = 1u << nq;
        uint32_t prev = 0;
        for (uint32_t t = 1; t < total; ++t) {
            uint32_t g = t ^ (t >> 1);
            uint32_t diff = g ^ prev;
            int bit = __builtin_ctz(diff);
            for (int id = 0; id < L; ++id) qv[id] ^= Q[id * nq + bit];
            if (solve_from_qv(wit, g)) return true;
            prev = g;
        }
        return false;
    }
};

static uint32_t rng_state = 2463534242u;
static uint32_t rnd() {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

static bool search_engine(Engine& eng, Witness& wit, bool exhaustive, int nrand, int nsteps) {
    int nq = eng.nq;
    if (exhaustive && nq <= 20) {
        return eng.exhaustive_scan(&wit);
    }
    // structured
    if (eng.try_mask(0, &wit)) return true;
    for (int i = 0; i < nq; ++i) {
        if (eng.try_mask(1u << i, &wit)) return true;
    }
    int cap = std::min(nq, 10);
    for (int i = 0; i < cap; ++i)
        for (int j = i + 1; j < cap; ++j)
            if (eng.try_mask((1u << i) | (1u << j), &wit)) return true;
    uint32_t maskbits = (nq >= 32) ? 0xffffffffu : ((1u << nq) - 1u);
    for (int t = 0; t < nrand; ++t) {
        uint32_t mask = rnd() & maskbits;
        if (eng.try_mask(mask, &wit)) return true;
    }
    uint32_t cur = rnd() & maskbits;
    for (int t = 0; t < nsteps; ++t) {
        int bit = (int)(rnd() % (uint32_t)nq);
        cur ^= (1u << bit);
        if (eng.try_mask(cur, &wit)) return true;
    }
    return false;
}

static void add_shape(vector<vector<int>>& shapes, vector<int> s) {
    std::sort(s.begin(), s.end(), std::greater<int>());
    for (int x : s) if (x < 1) return;
    for (auto& t : shapes) if (t == s) return;
    shapes.push_back(std::move(s));
}

static vector<vector<int>> shapes_for(int N, int b) {
    vector<vector<int>> shapes;
    if (b == 1) {
        add_shape(shapes, {N});
        return shapes;
    }
    if (b == 2) {
        for (int a = 1; a < N; ++a) add_shape(shapes, {a, N - a});
        return shapes;
    }
    if (b == 3) {
        // all compositions if N small, else a sample of imbalances
        if (N <= 30) {
            for (int a = 1; a < N; ++a)
                for (int c = 1; c < N - a; ++c)
                    add_shape(shapes, {a, c, N - a - c});
        } else {
            int base = N / 3;
            add_shape(shapes, {base + (N % 3 > 0), base + (N % 3 > 1), base});
            for (int h = base; h <= N - 2; h += std::max(1, N / 10)) {
                int rest = N - h;
                add_shape(shapes, {h, rest / 2, rest - rest / 2});
            }
        }
        return shapes;
    }
    // b == 4: near-balanced, one-heavy, and two-plus-two splits.
    {
        int base = N / 4;
        add_shape(shapes, {base + (N % 4 > 0), base + (N % 4 > 1), base + (N % 4 > 2), base});
        for (int h = 1; h <= N - 3; ++h) {
            int rest = N - h;
            int b0 = rest / 3;
            add_shape(shapes, {h, b0 + (rest % 3 > 0), b0 + (rest % 3 > 1), b0});
        }
        for (int a = 1; a < N; ++a) {
            int rest = N - a;
            if (rest >= 3) add_shape(shapes, {a, rest / 3, rest / 3, rest - 2 * (rest / 3)});
        }
        if (N <= 18) {
            for (int a = 1; a < N; ++a)
                for (int c = 1; c < N - a; ++c)
                    for (int d = 1; d < N - a - c; ++d) {
                        vector<int> s = {a, c, d, N - a - c - d};
                        int mn = *std::min_element(s.begin(), s.end());
                        int mx = *std::max_element(s.begin(), s.end());
                        if (mx - mn <= 3) add_shape(shapes, s);
                    }
        }
    }
    return shapes;
}

static void print_witness_json(const Witness& w, FILE* f) {
    fprintf(f, "{\"sizes\":[");
    for (int i = 0; i < w.b; ++i) fprintf(f, "%s%d", i ? "," : "", w.sizes[i]);
    fprintf(f, "],\"N\":%d,\"d\":%d,\"K\":%d,\"q_indices\":[", w.N, w.d, w.K);
    for (size_t i = 0; i < w.qidx.size(); ++i) {
        fprintf(f, "%s[", i ? "," : "");
        for (int t = 0; t < w.b; ++t) fprintf(f, "%s%d", t ? "," : "", w.qidx[i].j[t]);
        fprintf(f, "]");
    }
    fprintf(f, "],\"q_coeffs\":[");
    for (size_t i = 0; i < w.qcoeff.size(); ++i) fprintf(f, "%s%d", i ? "," : "", w.qcoeff[i]);
    fprintf(f, "],\"p_indices\":[");
    for (size_t i = 0; i < w.pidx.size(); ++i) {
        fprintf(f, "%s[", i ? "," : "");
        for (int t = 0; t < w.b; ++t) fprintf(f, "%s%d", t ? "," : "", w.pidx[i].j[t]);
        fprintf(f, "]");
    }
    fprintf(f, "],\"p_coeffs\":[");
    for (size_t i = 0; i < w.pcoeff.size(); ++i) fprintf(f, "%s%d", i ? "," : "", w.pcoeff[i]);
    fprintf(f, "]}");
}

int main(int argc, char** argv) {
    // usage: hunt d K Nsym Nhi
    if (argc < 5) {
        fprintf(stderr, "usage: %s d K Nsym Nhi\n", argv[0]);
        return 1;
    }
    int d = atoi(argv[1]);
    int K = atoi(argv[2]);
    int Nsym = atoi(argv[3]);
    int Nhi = atoi(argv[4]);
    int best = Nsym;
    Witness bestw{};
    bool have = false;
    int scans = 0, hits = 0;
    for (int N = Nsym + 1; N <= Nhi; ++N) {
        bool foundN = false;
        for (int b = 2; b <= 4 && !foundN; ++b) {
            auto shapes = shapes_for(N, b);
            for (auto& sh : shapes) {
                int sz[4] = {0, 0, 0, 0};
                int L = 1;
                for (int i = 0; i < b; ++i) {
                    sz[i] = sh[i];
                    L *= sh[i] + 1;
                }
                if (L > 12000) continue;
                Engine eng;
                eng.init(b, sz, d, K);
                int spread = sh.front() - sh.back();
                bool exhaustive = (eng.nq <= 14) || (b == 2 && eng.nq <= 16);
                if (b == 2 && eng.nq <= 20 && spread <= 1) exhaustive = true;
                // 3-block spaces of size ~2^19 are exhausted only on near-balanced shapes.
                if (b == 3 && eng.nq <= 19 && L <= 2500 && spread <= 2) exhaustive = true;
                Witness wit;
                ++scans;
                int nrand = (b == 2) ? 200 : 600;
                int nsteps = (b == 2) ? 80 : 300;
                if (search_engine(eng, wit, exhaustive, nrand, nsteps)) {
                    foundN = true;
                    ++hits;
                    best = N;
                    bestw = wit;
                    have = true;
                    fprintf(stderr, "HIT d=%d K=%d N=%d sizes=", d, K, N);
                    for (int i = 0; i < b; ++i) fprintf(stderr, "%d%s", sh[i], i + 1 < b ? "," : "");
                    fprintf(stderr, " nq=%d exhaustive=%d\n", eng.nq, (int)exhaustive);
                    break;
                }
            }
        }
        if (!foundN) {
            fprintf(stderr, "MISS d=%d K=%d N=%d\n", d, K, N);
            // Block-family feasibility is not strictly monotone in N, but a miss
            // at N and N+1 with exhaustive 2-block coverage is already strong.
            // Continue through Nhi so a later unbalanced shape can still appear.
        }
    }
    printf("{\"d\":%d,\"K\":%d,\"N_sym\":%d,\"best_block_N\":%d,\"scans\":%d,\"hits\":%d,\"witness\":",
           d, K, Nsym, best, scans, hits);
    if (have) print_witness_json(bestw, stdout);
    else printf("null");
    printf("}\n");
    return 0;
}
