// Wave 41B: N=28, d=3 weak-OR witness hunt.
// F-first: fix degree-<=3 F over F3 with F(0)=0, solve the exact F2 system
// q(0)=0 and q(x)=1 on Z(F)\{0} by streaming bitset row-echelon.
// Scan zeros from weight N downward; abort on 0=1.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <mutex>
#include <random>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u32 = uint32_t;
using u64 = uint64_t;
using std::vector;

static double now_sec() {
    using clock = std::chrono::steady_clock;
    static const auto t0 = clock::now();
    return std::chrono::duration<double>(clock::now() - t0).count();
}

static int mod3(int x) {
    x %= 3;
    return x < 0 ? x + 3 : x;
}

// ---------------------------------------------------------------------------
// Monomials of degree 1..3
// ---------------------------------------------------------------------------
struct Mons {
    int N = 0;
    int n1 = 0, n2 = 0, n3 = 0, D = 0;
    vector<int> pair_id;   // N*N, i<j
    vector<int> trip_off;  // offset of triples with first index i
    vector<int> trip3;     // N*N*N, sorted i<j<k
    vector<u64> mask;

    void build(int N_) {
        N = N_;
        n1 = N;
        n2 = N * (N - 1) / 2;
        n3 = N * (N - 1) * (N - 2) / 6;
        D = n1 + n2 + n3;
        pair_id.assign(N * N, -1);
        int pid = n1;
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j) {
                pair_id[i * N + j] = pair_id[j * N + i] = pid++;
            }
        trip_off.assign(N, 0);
        int acc = n1 + n2;
        for (int i = 0; i < N; ++i) {
            trip_off[i] = acc;
            int rem = N - 1 - i;
            acc += rem * (rem - 1) / 2;
        }
        trip3.assign(N * N * N, -1);
        mask.assign(D, 0);
        for (int i = 0; i < N; ++i) mask[i] = 1ULL << i;
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                mask[pair_id[i * N + j]] = (1ULL << i) | (1ULL << j);
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                for (int k = j + 1; k < N; ++k) {
                    int base = trip_off[i];
                    for (int jj = i + 1; jj < j; ++jj) base += (N - 1 - jj);
                    base += (k - j - 1);
                    trip3[(i * N + j) * N + k] = base;
                    mask[base] = (1ULL << i) | (1ULL << j) | (1ULL << k);
                }
    }

    int trip_id(int i, int j, int k) const {
        return trip3[(i * N + j) * N + k];
    }
};

// ---------------------------------------------------------------------------
// F3 cubic, dense tables
// ---------------------------------------------------------------------------
struct Cub3 {
    int N = 0;
    vector<int> c;  // absolute monomial indices, same layout as Mons.mask
    vector<int> c2;  // N*N symmetric view for pair updates from campaigns
    const Mons* M = nullptr;

    void init(const Mons& mons) {
        M = &mons;
        N = mons.N;
        c.assign(mons.D, 0);
        c2.assign(N * N, 0);
    }

    void sync_pairs_from_c2() {
        for (int i = 0; i < N; ++i)
            for (int j = i + 1; j < N; ++j)
                c[M->pair_id[i * N + j]] = c2[i * N + j];
    }

    void set_mask(u64 m, int cf) {
        cf = mod3(cf);
        int bits[3], w = 0;
        for (int i = 0; i < N; ++i)
            if (m & (1ULL << i)) bits[w++] = i;
        if (w == 1) c[bits[0]] = cf;
        else if (w == 2) {
            int id = M->pair_id[bits[0] * N + bits[1]];
            c[id] = cf;
            c2[bits[0] * N + bits[1]] = c2[bits[1] * N + bits[0]] = cf;
        } else if (w == 3) {
            c[M->trip_id(bits[0], bits[1], bits[2])] = cf;
        }
    }

    int eval_bits(const int* b, int w) const {
        int v = 0;
        for (int a = 0; a < w; ++a) v += c[b[a]];
        for (int a = 0; a < w; ++a)
            for (int d = a + 1; d < w; ++d) v += c[M->pair_id[b[a] * N + b[d]]];
        for (int a = 0; a < w; ++a)
            for (int d = a + 1; d < w; ++d)
                for (int e = d + 1; e < w; ++e)
                    v += c[M->trip_id(b[a], b[d], b[e])];
        return mod3(v);
    }

    int eval(u64 x) const {
        int b[32], w = 0;
        u64 t = x;
        while (t) {
            int i = __builtin_ctzll(t);
            b[w++] = i;
            t &= t - 1;
        }
        return eval_bits(b, w);
    }
};

// ---------------------------------------------------------------------------
// F2 cubic q
// ---------------------------------------------------------------------------
struct Cub2 {
    int N = 0, D = 0;
    vector<uint8_t> c;
    const Mons* M = nullptr;
    void init(const Mons& mons) {
        M = &mons;
        N = mons.N;
        D = mons.D;
        c.assign(D, 0);
    }
    int eval_bits(const int* b, int w) const {
        int v = 0;
        for (int a = 0; a < w; ++a) v ^= c[b[a]];
        for (int a = 0; a < w; ++a)
            for (int d = a + 1; d < w; ++d) v ^= c[M->pair_id[b[a] * N + b[d]]];
        for (int a = 0; a < w; ++a)
            for (int d = a + 1; d < w; ++d)
                for (int e = d + 1; e < w; ++e)
                    v ^= c[M->trip_id(b[a], b[d], b[e])];
        return v;
    }
    int eval(u64 x) const {
        int b[32], w = 0;
        u64 t = x;
        while (t) {
            int i = __builtin_ctzll(t);
            b[w++] = i;
            t &= t - 1;
        }
        return eval_bits(b, w);
    }
};

// ---------------------------------------------------------------------------
// Streaming F2 row echelon. Rows have D coefficient bits + 1 rhs bit.
// ---------------------------------------------------------------------------
struct F2GE {
    int D = 0;
    int rank = 0;
    int Ww = 0;
    vector<u64> row;
    vector<u64> pivrow;       // indexed by pivot column
    vector<uint8_t> pivrhs;   // indexed by pivot column
    vector<uint8_t> is_piv;
    vector<int> pivcols;      // sorted ascending

    void init(int D_) {
        D = D_;
        Ww = (D + 63) / 64;
        rank = 0;
        pivrow.assign((size_t)D * Ww, 0);
        pivrhs.assign(D, 0);
        is_piv.assign(D, 0);
        pivcols.clear();
        row.assign(Ww, 0);
    }

    void clear_row() { std::fill(row.begin(), row.end(), 0); }
    void setb(int i) { row[i >> 6] |= 1ULL << (i & 63); }
    int getb(int i) const { return (int)((row[i >> 6] >> (i & 63)) & 1ULL); }

    static int ctz_row(const u64* r, int Ww) {
        for (int w = 0; w < Ww; ++w)
            if (r[w]) return (w << 6) + __builtin_ctzll(r[w]);
        return -1;
    }

    // Insert current row with rhs. Return false on 0=1.
    // Pivot rows are kept in column-echelon form: pivot column is the lowest
    // set bit, so reducing against pivots in ascending column order is valid.
    bool add(int rhs) {
        rhs &= 1;
        for (int pc : pivcols) {
            if (getb(pc)) {
                const u64* pr = &pivrow[(size_t)pc * Ww];
                for (int w = 0; w < Ww; ++w) row[w] ^= pr[w];
                rhs ^= pivrhs[pc];
            }
        }
        int pc = ctz_row(row.data(), Ww);
        if (pc < 0) return rhs == 0;
        u64* dst = &pivrow[(size_t)pc * Ww];
        std::memcpy(dst, row.data(), sizeof(u64) * Ww);
        pivrhs[pc] = (uint8_t)rhs;
        is_piv[pc] = 1;
        auto it = std::lower_bound(pivcols.begin(), pivcols.end(), pc);
        pivcols.insert(it, pc);
        ++rank;
        return true;
    }

    void extract(vector<uint8_t>& sol) const {
        sol.assign(D, 0);
        for (int i = (int)pivcols.size() - 1; i >= 0; --i) {
            int pc = pivcols[i];
            int v = pivrhs[pc];
            const u64* pr = &pivrow[(size_t)pc * Ww];
            for (int j = pc + 1; j < D; ++j)
                if ((pr[j >> 6] >> (j & 63)) & 1ULL) v ^= sol[j];
            sol[pc] = (uint8_t)v;
        }
    }
};

static void fill_q_row(F2GE& ge, const Mons& M, const int* b, int w) {
    ge.clear_row();
    for (int a = 0; a < w; ++a) ge.setb(b[a]);
    for (int a = 0; a < w; ++a)
        for (int c = a + 1; c < w; ++c) ge.setb(M.pair_id[b[a] * M.N + b[c]]);
    for (int a = 0; a < w; ++a)
        for (int c = a + 1; c < w; ++c)
            for (int d = c + 1; d < w; ++d) ge.setb(M.trip_id(b[a], b[c], b[d]));
}

static void truth_f2(const Cub2& q, const Mons& M, vector<uint8_t>& tab);
static void truth_f3(const Cub3& F, const Mons& M, vector<uint8_t>& tab);

static void bits_of(u64 x, int* b, int& w) {
    w = 0;
    while (x) {
        b[w++] = __builtin_ctzll(x);
        x &= x - 1;
    }
}

// Combination enumerator: Gosper, masks of weight w on N bits.
struct Comb {
    int N = 0, w = 0;
    u64 x = 0, lim = 0;
    bool done = true;
    void start(int N_, int w_) {
        N = N_;
        w = w_;
        done = (w < 0 || w > N);
        if (done) return;
        if (w == 0) {
            x = 0;
            lim = 1;
            return;
        }
        x = (w == 64) ? ~0ULL : ((1ULL << w) - 1);
        lim = 1ULL << N;
    }
    bool next(u64& out) {
        if (done) return false;
        out = x;
        if (w == 0) {
            done = true;
            return true;
        }
        u64 c = x & -x;
        u64 r = x + c;
        if (r >= lim || r == 0) {
            done = true;
            return true;
        }
        x = (((r ^ x) >> 2) / c) | r;
        if (x >= lim) done = true;
        return true;
    }
};

// 4-cube through origin obstruction: some 4 coordinates whose 16-set is in Z(F).
static bool cube4_obstruction(const Cub3& F) {
    int N = F.N;
    int idx[4];
    for (idx[0] = 0; idx[0] < N; ++idx[0])
        for (idx[1] = idx[0] + 1; idx[1] < N; ++idx[1])
            for (idx[2] = idx[1] + 1; idx[2] < N; ++idx[2])
                for (idx[3] = idx[2] + 1; idx[3] < N; ++idx[3]) {
                    bool all0 = true;
                    for (int m = 0; m < 16; ++m) {
                        int b[4], w = 0;
                        for (int t = 0; t < 4; ++t)
                            if (m & (1 << t)) b[w++] = idx[t];
                        if (F.eval_bits(b, w) != 0) {
                            all0 = false;
                            break;
                        }
                    }
                    if (all0) return true;
                }
    return false;
}

struct SolveResult {
    bool sat = false;
    bool cube = false;
    bool unknown = false;
    int zeros = 0;     // nonzero zeros of F scanned / counted
    int rank = 0;
    vector<uint8_t> q;
};

// CEGAR F-first solve. enumerate_zeros(cb) must visit every nonzero zero of F,
// preferably from high weight downward. cb(x, bits, w) returns false to abort.
template <class Enum>
static SolveResult solve_q_cegar(Enum enumerate_zeros, const Mons& M) {
    SolveResult R;
    F2GE ge;
    ge.init(M.D);
    vector<uint8_t> sol(M.D, 0);
    vector<uint8_t> qt;

    auto add_point = [&](const int* bits, int w) -> bool {
        fill_q_row(ge, M, bits, w);
        return ge.add(1);
    };
    auto rebuild_qtab = [&]() {
        Cub2 qq;
        qq.init(M);
        qq.c = sol;
        truth_f2(qq, M, qt);
    };

    int seeded = 0;
    bool unsat = false;
    enumerate_zeros([&](u64, const int* bits, int w) -> bool {
        ++R.zeros;
        if (!add_point(bits, w)) {
            unsat = true;
            return false;
        }
        ++seeded;
        return seeded < 80000 && ge.rank < M.D;
    });
    R.zeros = 0;
    if (unsat) {
        R.rank = ge.rank;
        return R;
    }
    ge.extract(sol);
    rebuild_qtab();

    for (int round = 0; round < 64; ++round) {
        int viol = 0;
        int rank0 = ge.rank;
        bool finished_scan = true;
        enumerate_zeros([&](u64 x, const int* bits, int w) -> bool {
            if (round == 0) ++R.zeros;
            if (qt[(size_t)x] == 1) return true;
            ++viol;
            if (!add_point(bits, w)) {
                unsat = true;
                finished_scan = false;
                return false;
            }
            // Keep the current q table fixed for this scan, but do not stop
            // after a tiny batch: near full rank a handful of new pivots
            // can decide the system.
            return viol < 4096;
        });
        if (!finished_scan && viol >= 4096) finished_scan = false;
        if (unsat) {
            R.rank = ge.rank;
            return R;
        }
        if (viol == 0 && finished_scan) {
            R.sat = true;
            R.rank = ge.rank;
            R.q = sol;
            return R;
        }
        ge.extract(sol);
        rebuild_qtab();
        if (ge.rank == rank0 && viol > 0 && finished_scan) {
            // Every violating zero was dependent on the current system, yet
            // the extracted solution misses them: inconsistent.
            R.rank = ge.rank;
            return R;
        }
    }
    R.unknown = true;
    R.rank = ge.rank;
    return R;
}

static SolveResult solve_q_for_F(const Cub3& F, const Mons& M, bool use_cube_filter) {
    if (use_cube_filter && cube4_obstruction(F)) {
        SolveResult R;
        R.cube = true;
        return R;
    }
    vector<uint8_t> ft;
    truth_f3(F, M, ft);
    return solve_q_cegar(
        [&](auto cb) {
            int b[32];
            for (int w = M.N; w >= 1; --w) {
                Comb cbw;
                cbw.start(M.N, w);
                u64 x;
                while (cbw.next(x)) {
                    if (ft[(size_t)x] != 0) continue;
                    int ww;
                    bits_of(x, b, ww);
                    if (!cb(x, b, ww)) return;
                }
            }
        },
        M);
}

// Faster 2-block path: F depends only on block weights.
static int twoblock_eval(const int tc[4][4], int a, int b) {
    auto C2 = [](int n) { return n * (n - 1) / 2; };
    auto C3 = [](int n) { return n * (n - 1) * (n - 2) / 6; };
    int v = 0;
    v += tc[1][0] * a + tc[0][1] * b;
    v += tc[2][0] * C2(a) + tc[1][1] * a * b + tc[0][2] * C2(b);
    v += tc[3][0] * C3(a) + tc[2][1] * C2(a) * b + tc[1][2] * a * C2(b) + tc[0][3] * C3(b);
    return mod3(v);
}

static void fill_twoblock_F(Cub3& F, const Mons& M, int A, const int tc[4][4]) {
    F.init(M);
    for (int i = 0; i < M.D; ++i) {
        u64 m = M.mask[i];
        int ka = 0, kb = 0;
        for (int bit = 0; bit < M.N; ++bit)
            if (m & (1ULL << bit)) {
                if (bit < A) ++ka;
                else ++kb;
            }
        int c = tc[ka][kb];
        if (c) F.set_mask(m, c);
    }
}

// Enumerate points with popcount a in block A and b in block B.
template <class Fn>
static void foreach_slice(int N, int A, int a, int b, Fn fn) {
    int B = N - A;
    if (a < 0 || b < 0 || a > A || b > B) return;
    Comb ca, cb;
    ca.start(A, a);
    u64 xa;
    while (ca.next(xa)) {
        cb.start(B, b);
        u64 xb;
        while (cb.next(xb)) {
            u64 x = xa | (xb << A);
            fn(x);
        }
    }
}

static SolveResult solve_q_for_twoblock(int N, int A, const int tc[4][4], const Mons& M) {
    SolveResult R;
    int B = N - A;
    int Fv[32][32];
    bool any = false;
    for (int a = 0; a <= A; ++a)
        for (int b = 0; b <= B; ++b) {
            Fv[a][b] = twoblock_eval(tc, a, b);
            if ((a | b) && Fv[a][b] == 0) any = true;
        }
    if (!any) {
        // F never zero off origin: q=0 works
        R.sat = true;
        R.q.assign(M.D, 0);
        return R;
    }

    return solve_q_cegar(
        [&](auto cb) {
            int bits[32];
            for (int w = N; w >= 1; --w) {
                for (int a = 0; a <= A; ++a) {
                    int b = w - a;
                    if (b < 0 || b > B) continue;
                    if (Fv[a][b] != 0) continue;
                    bool cont = true;
                    foreach_slice(N, A, a, b, [&](u64 x) {
                        if (!cont) return;
                        int ww;
                        bits_of(x, bits, ww);
                        if (!cb(x, bits, ww)) cont = false;
                    });
                    if (!cont) return;
                }
            }
        },
        M);
}

static void truth_f2(const Cub2& q, const Mons& M, vector<uint8_t>& tab) {
    u64 lim = 1ULL << M.N;
    tab.assign((size_t)lim, 0);
    for (int i = 0; i < M.D; ++i)
        if (q.c[i]) tab[(size_t)M.mask[i]] = 1;
    for (int i = 0; i < M.N; ++i) {
        u64 bit = 1ULL << i;
        u64 step = bit << 1;
        for (u64 base = 0; base < lim; base += step) {
            uint8_t* t = tab.data() + base;
            for (u64 x = 0; x < bit; ++x) t[x + bit] ^= t[x];
        }
    }
}

static void truth_f3(const Cub3& F, const Mons& M, vector<uint8_t>& tab) {
    u64 lim = 1ULL << M.N;
    tab.assign((size_t)lim, 0);
    for (int i = 0; i < M.D; ++i) tab[(size_t)M.mask[i]] = (uint8_t)mod3(F.c[i]);
    for (int i = 0; i < M.N; ++i) {
        u64 bit = 1ULL << i;
        u64 step = bit << 1;
        for (u64 base = 0; base < lim; base += step) {
            uint8_t* t = tab.data() + base;
            for (u64 x = 0; x < bit; ++x) {
                int v = t[x + bit] + t[x];
                t[x + bit] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
        }
    }
}

static int count_bad(const Cub2& q, const Cub3& F) {
    const Mons& M = *q.M;
    vector<uint8_t> qt, ft;
    truth_f2(q, M, qt);
    truth_f3(F, M, ft);
    int bad = 0;
    u64 lim = 1ULL << M.N;
    for (u64 x = 1; x < lim; ++x)
        if (qt[(size_t)x] == 0 && ft[(size_t)x] == 0) ++bad;
    return bad;
}

static void write_witness(const std::string& path, int N, const vector<uint8_t>& q,
                          const Cub3& F, const Mons& M) {
    std::ofstream out(path);
    out << "N " << N << "\nD " << M.D << "\nQ";
    for (int i = 0; i < M.D; ++i) out << ' ' << int(q[i]);
    out << "\nF";
    for (int i = 0; i < M.N; ++i) out << ' ' << F.c[i];
    for (int i = 0; i < M.N; ++i)
        for (int j = i + 1; j < M.N; ++j) out << ' ' << F.c[M.pair_id[i * M.N + j]];
    for (int i = M.n1 + M.n2; i < M.D; ++i) out << ' ' << F.c[i];
    out << "\n";
}

// Symmetric BBR-style d=3: q = e1+e2+e3, F = 2 e2 + e3
static void set_symmetric_q(Cub2& q, const Mons& M) {
    q.init(M);
    for (int i = 0; i < M.D; ++i) q.c[i] = 1;
}
static void set_symmetric_F(Cub3& F, const Mons& M) {
    F.init(M);
    for (int i = 0; i < M.N; ++i)
        for (int j = i + 1; j < M.N; ++j) {
            int id = M.pair_id[i * M.N + j];
            F.c[id] = 2;
            F.c2[i * M.N + j] = F.c2[j * M.N + i] = 2;
        }
    for (int i = M.n1 + M.n2; i < M.D; ++i) F.c[i] = 1;
}

static std::mutex g_log_mu;
static std::atomic<int> g_captures{0};
static std::atomic<long long> g_tested{0};
static std::atomic<long long> g_unsat{0};
static std::atomic<long long> g_cube{0};

static void log_line(const std::string& s) {
    std::lock_guard<std::mutex> lk(g_log_mu);
    std::printf("%s\n", s.c_str());
    std::fflush(stdout);
}

static bool handle_sat(const char* tag, int N, const Mons& M, const Cub3& F,
                       const vector<uint8_t>& qcoeff) {
    Cub2 q;
    q.init(M);
    q.c = qcoeff;
    int bad = count_bad(q, F);
    char buf[256];
    std::snprintf(buf, sizeof(buf), "SAT_CANDIDATE %s bad=%d", tag, bad);
    log_line(buf);
    if (bad == 0) {
        write_witness("witness.txt", N, qcoeff, F, M);
        g_captures++;
        log_line(std::string("CAPTURE ") + tag);
        return true;
    }
    return false;
}

// -------------------- campaigns --------------------
static int calibrate() {
    Mons M;
    M.build(27);
    Cub3 F;
    set_symmetric_F(F, M);
    auto R = solve_q_for_F(F, M, true);
    if (!R.sat) {
        log_line("CALIBRATE_FAIL N=27 symmetric F-first UNSAT");
        return 1;
    }
    Cub2 q;
    q.init(M);
    q.c = R.q;
    int bad = count_bad(q, F);
    char buf[128];
    std::snprintf(buf, sizeof(buf), "CALIBRATE N=27 zeros=%d rank=%d bad=%d", R.zeros, R.rank, bad);
    log_line(buf);
    if (bad != 0) return 1;

    // Known pair itself
    Cub2 q0;
    set_symmetric_q(q0, M);
    int bad0 = count_bad(q0, F);
    std::snprintf(buf, sizeof(buf), "CALIBRATE known_pair bad=%d", bad0);
    log_line(buf);
    if (bad0 != 0) return 1;

    // N=28 symmetric must fail
    Mons M28;
    M28.build(28);
    Cub3 F28;
    set_symmetric_F(F28, M28);
    auto R28 = solve_q_for_F(F28, M28, true);
    std::snprintf(buf, sizeof(buf), "CALIBRATE N=28 symmetric sat=%d cube=%d zeros=%d",
                  (int)R28.sat, (int)R28.cube, R28.zeros);
    log_line(buf);
    if (R28.sat) {
        log_line("CALIBRATE_FAIL N=28 symmetric unexpectedly SAT");
        return 1;
    }
    log_line("CALIBRATE_OK");
    return 0;
}

static void decode_tc(int code, int tc[4][4]) {
    std::memset(tc, 0, sizeof(int) * 16);
    // 9 coefficients in order: 10,01,20,11,02,30,21,12,03
    const int pos[9][2] = {{1, 0}, {0, 1}, {2, 0}, {1, 1}, {0, 2}, {3, 0}, {2, 1}, {1, 2}, {0, 3}};
    for (int i = 0; i < 9; ++i) {
        tc[pos[i][0]][pos[i][1]] = code % 3;
        code /= 3;
    }
}

static int campaign_twoblock(double deadline) {
    Mons M;
    M.build(28);
    int splits[][2] = {{14, 14}, {13, 15}, {12, 16}, {27, 1}};
    const int nsplit = 4;
    long long sat_n = 0, unsat_n = 0, cube_n = 0;
    for (int s = 0; s < nsplit; ++s) {
        int A = splits[s][0], B = splits[s][1];
        const int TOTAL = 19683;  // 3^9
        std::atomic<int> next{1};  // skip 0
        std::atomic<int> local_sat{0}, local_unsat{0}, local_cube{0}, local_unk{0};
        std::atomic<int> stop{0};
#pragma omp parallel
        {
            int tc[4][4];
            while (!stop.load()) {
                if (now_sec() > deadline) break;
                int code = next.fetch_add(1);
                if (code >= TOTAL) break;
                decode_tc(code, tc);
                auto R = solve_q_for_twoblock(28, A, tc, M);
                g_tested++;
                if (R.cube) {
                    local_cube++;
                    g_cube++;
                } else if (R.unknown) {
                    local_unk++;
                } else if (!R.sat) {
                    local_unsat++;
                    g_unsat++;
                } else {
                    local_sat++;
                    Cub3 F;
                    fill_twoblock_F(F, M, A, tc);
                    char tag[80];
                    std::snprintf(tag, sizeof(tag), "twoblock_%d_%d_code%d", A, B, code);
                    if (handle_sat(tag, 28, M, F, R.q)) stop = 1;
                }
            }
        }
        sat_n += local_sat;
        unsat_n += local_unsat;
        cube_n += local_cube;
        int tested_split = local_sat + local_unsat + local_cube + local_unk;
        char buf[220];
        std::snprintf(buf, sizeof(buf),
                      "TWOBLOCK %d+%d tested=%d sat=%d unsat=%d unknown=%d cube=%d t=%.2f",
                      A, B, tested_split, local_sat.load(), local_unsat.load(), local_unk.load(),
                      local_cube.load(), now_sec());
        log_line(buf);
        if (g_captures.load()) return 0;
        if (now_sec() > deadline) break;
    }
    char buf[160];
    std::snprintf(buf, sizeof(buf), "TWOBLOCK_DONE sat=%lld unsat=%lld cube=%lld t=%.2f",
                  sat_n, unsat_n, cube_n, now_sec());
    log_line(buf);
    return 0;
}

// 4-block 7+7+7+7 type coefficients. Types by occupancy (k0,k1,k2,k3) with sum<=3.
struct FourType {
    int n = 0;
    int occ[80][4];
    int id_of[4][4][4][4];
    void build() {
        n = 0;
        std::memset(id_of, -1, sizeof(id_of));
        for (int a = 0; a <= 3; ++a)
            for (int b = 0; b <= 3 - a; ++b)
                for (int c = 0; c <= 3 - a - b; ++c)
                    for (int d = 0; d <= 3 - a - b - c; ++d) {
                        if (a + b + c + d == 0) continue;
                        occ[n][0] = a;
                        occ[n][1] = b;
                        occ[n][2] = c;
                        occ[n][3] = d;
                        id_of[a][b][c][d] = n;
                        ++n;
                    }
    }
};

static void fill_fourblock_F(Cub3& F, const Mons& M, const FourType& T, const int* coeff) {
    F.init(M);
    for (int i = 0; i < M.D; ++i) {
        u64 m = M.mask[i];
        int k[4] = {0, 0, 0, 0};
        for (int bit = 0; bit < 28; ++bit)
            if (m & (1ULL << bit)) k[bit / 7]++;
        int id = T.id_of[k[0]][k[1]][k[2]][k[3]];
        int c = coeff[id];
        if (c) F.set_mask(m, c);
    }
}

static int fourblock_eval_w(const FourType& T, const int* coeff, const int w[4]) {
    auto C = [](int n, int k) {
        if (k == 0) return 1;
        if (k == 1) return n;
        if (k == 2) return n * (n - 1) / 2;
        if (k == 3) return n * (n - 1) * (n - 2) / 6;
        return 0;
    };
    int v = 0;
    for (int t = 0; t < T.n; ++t) {
        int c = coeff[t];
        if (!c) continue;
        int ways = C(w[0], T.occ[t][0]) * C(w[1], T.occ[t][1]) * C(w[2], T.occ[t][2]) *
                   C(w[3], T.occ[t][3]);
        v += c * ways;
    }
    return mod3(v);
}

static SolveResult solve_q_for_fourblock(const FourType& T, const int* coeff, const Mons& M) {
    int Fv[8][8][8][8];
    for (int a = 0; a <= 7; ++a)
        for (int b = 0; b <= 7; ++b)
            for (int c = 0; c <= 7; ++c)
                for (int d = 0; d <= 7; ++d) {
                    int w[4] = {a, b, c, d};
                    Fv[a][b][c][d] = fourblock_eval_w(T, coeff, w);
                }
    return solve_q_cegar(
        [&](auto cb) {
            int bits[32];
            for (int wt = 28; wt >= 1; --wt) {
                for (int a = 0; a <= 7; ++a)
                    for (int b = 0; b <= 7; ++b)
                        for (int c = 0; c <= 7; ++c) {
                            int d = wt - a - b - c;
                            if (d < 0 || d > 7) continue;
                            if (Fv[a][b][c][d] != 0) continue;
                            Comb c0, c1, c2, c3;
                            c0.start(7, a);
                            u64 x0;
                            bool cont = true;
                            while (cont && c0.next(x0)) {
                                c1.start(7, b);
                                u64 x1;
                                while (cont && c1.next(x1)) {
                                    c2.start(7, c);
                                    u64 x2;
                                    while (cont && c2.next(x2)) {
                                        c3.start(7, d);
                                        u64 x3;
                                        while (c3.next(x3)) {
                                            u64 x = x0 | (x1 << 7) | (x2 << 14) | (x3 << 21);
                                            int ww;
                                            bits_of(x, bits, ww);
                                            if (!cb(x, bits, ww)) {
                                                cont = false;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                            if (!cont) return;
                        }
            }
        },
        M);
}

static int campaign_fourblock(double deadline, int random_trials) {
    Mons M;
    M.build(28);
    FourType T;
    T.build();
    char buf[160];
    std::snprintf(buf, sizeof(buf), "FOURBLOCK types=%d", T.n);
    log_line(buf);

    auto try_coeff = [&](const int* coeff, const char* tag) -> bool {
        auto R = solve_q_for_fourblock(T, coeff, M);
        g_tested++;
        if (R.cube) g_cube++;
        else if (R.unknown) { /* incomplete CEGAR; not an UNSAT certificate */ }
        else if (!R.sat) g_unsat++;
        else {
            Cub3 F;
            fill_fourblock_F(F, M, T, coeff);
            if (handle_sat(tag, 28, M, F, R.q)) return true;
        }
        return false;
    };

    // Structured seeds: copy of 2e2+e3 inside each block, plus a few cross terms.
    {
        vector<int> coeff(T.n, 0);
        auto set_occ = [&](int a, int b, int c, int d, int v) {
            int id = T.id_of[a][b][c][d];
            if (id >= 0) coeff[id] = v;
        };
        // within-block pairs coeff 2, triples coeff 1
        set_occ(2, 0, 0, 0, 2);
        set_occ(0, 2, 0, 0, 2);
        set_occ(0, 0, 2, 0, 2);
        set_occ(0, 0, 0, 2, 2);
        set_occ(3, 0, 0, 0, 1);
        set_occ(0, 3, 0, 0, 1);
        set_occ(0, 0, 3, 0, 1);
        set_occ(0, 0, 0, 3, 1);
        if (try_coeff(coeff.data(), "four_internal_sym")) return 0;
        // add cross pairs
        for (int v = 0; v < 3; ++v) {
            auto c2 = coeff;
            auto set2 = [&](int a, int b, int c, int d, int val) {
                int id = T.id_of[a][b][c][d];
                if (id >= 0) c2[id] = val;
            };
            set2(1, 1, 0, 0, v);
            set2(1, 0, 1, 0, v);
            set2(1, 0, 0, 1, v);
            set2(0, 1, 1, 0, v);
            set2(0, 1, 0, 1, v);
            set2(0, 0, 1, 1, v);
            char tag[64];
            std::snprintf(tag, sizeof(tag), "four_crosspair_%d", v);
            if (try_coeff(c2.data(), tag)) return 0;
        }
    }

    // All {0,1,2} assignments of the 8 most important types, others patterned.
    // 3^8 = 6561, feasible.
    {
        const int key[8][4] = {{1, 0, 0, 0}, {2, 0, 0, 0}, {3, 0, 0, 0}, {1, 1, 0, 0},
                               {2, 1, 0, 0}, {1, 1, 1, 0}, {2, 0, 1, 0}, {1, 2, 0, 0}};
        std::atomic<int> next{0};
        std::atomic<int> stop{0};
#pragma omp parallel
        {
            vector<int> coeff(T.n);
            while (!stop.load() && now_sec() < deadline) {
                int code = next.fetch_add(1);
                if (code >= 6561) break;
                std::fill(coeff.begin(), coeff.end(), 0);
                int x = code;
                int vals[8];
                for (int i = 0; i < 8; ++i) {
                    vals[i] = x % 3;
                    x /= 3;
                }
                // broadcast each key type to all permutations of blocks
                for (int t = 0; t < T.n; ++t) {
                    int o[4] = {T.occ[t][0], T.occ[t][1], T.occ[t][2], T.occ[t][3]};
                    std::sort(o, o + 4);
                    // match against sorted keys? keys are not unique under sort of occupancy
                    // Use exact type equality up to permutation of the 4 blocks.
                    for (int k = 0; k < 8; ++k) {
                        int p[4] = {key[k][0], key[k][1], key[k][2], key[k][3]};
                        int oo[4] = {T.occ[t][0], T.occ[t][1], T.occ[t][2], T.occ[t][3]};
                        std::sort(p, p + 4);
                        std::sort(oo, oo + 4);
                        if (p[0] == oo[0] && p[1] == oo[1] && p[2] == oo[2] && p[3] == oo[3]) {
                            coeff[t] = vals[k];
                            break;
                        }
                    }
                }
                auto R = solve_q_for_fourblock(T, coeff.data(), M);
                g_tested++;
                if (R.cube) g_cube++;
                else if (R.unknown) { }
                else if (!R.sat) g_unsat++;
                else {
                    Cub3 F;
                    fill_fourblock_F(F, M, T, coeff.data());
                    char tag[64];
                    std::snprintf(tag, sizeof(tag), "four_key8_%d", code);
                    if (handle_sat(tag, 28, M, F, R.q)) stop = 1;
                }
            }
        }
        log_line("FOURBLOCK key8 done t=" + std::to_string(now_sec()));
        if (g_captures.load()) return 0;
    }

    std::mt19937 rng(7777);
    for (int t = 0; t < random_trials && now_sec() < deadline; ++t) {
        vector<int> coeff(T.n);
        for (int i = 0; i < T.n; ++i) coeff[i] = (int)(rng() % 3);
        char tag[64];
        std::snprintf(tag, sizeof(tag), "four_rand_%d", t);
        if (try_coeff(coeff.data(), tag)) return 0;
        if ((t + 1) % 20 == 0) {
            std::snprintf(buf, sizeof(buf), "FOURBLOCK rand %d/%d t=%.2f", t + 1, random_trials,
                          now_sec());
            log_line(buf);
        }
    }
    log_line("FOURBLOCK_DONE t=" + std::to_string(now_sec()));
    return 0;
}

// q-first: evaluate whether a structured F family can cover Z(q).
static int common_zeros_sample_or_full(const Cub2& q, const Cub3& F, bool full) {
    if (full) return count_bad(q, F);
    int bad = 0;
    int b[32];
    u64 x = 0x9e3779b97f4a7c15ULL;
    for (int t = 0; t < 80000; ++t) {
        x = x * 6364136223846793005ULL + 1;
        u64 y = (x >> 36) & ((1ULL << q.N) - 1);
        if (y == 0) continue;
        int w;
        bits_of(y, b, w);
        if (q.eval_bits(b, w) == 0 && F.eval_bits(b, w) == 0) ++bad;
        if (bad) return bad;
    }
    return bad;
}

static void set_q_from_triples(Cub2& q, const Mons& M, const vector<u64>& triples, bool add_linear) {
    q.init(M);
    if (add_linear)
        for (int i = 0; i < M.N; ++i) q.c[i] = 1;
    for (u64 m : triples) {
        int b[3], w = 0;
        bits_of(m, b, w);
        if (w == 3) q.c[M.trip_id(b[0], b[1], b[2])] ^= 1;
    }
}

static int campaign_sparse(double deadline) {
    Mons M;
    M.build(28);
    Cub3 Fsym;
    set_symmetric_F(Fsym, M);

    auto try_q_with_Ffamily = [&](Cub2& q, const char* qtag) {
        // 1) try symmetric F, then 2-block F random, then F-first is not q-first.
        // For q-first we search F: random sparse F and 2-block F, check common zeros.
        if (common_zeros_sample_or_full(q, Fsym, true) == 0) {
            vector<uint8_t> qc = q.c;
            handle_sat((std::string(qtag) + "_with_symF").c_str(), 28, M, Fsym, qc);
            return g_captures.load() > 0;
        }
        std::mt19937 rng(12345 + (int)qtag[0] * 17);
        // random 2-block F on 14+14
        for (int t = 0; t < 40 && now_sec() < deadline; ++t) {
            int tc[4][4] = {};
            decode_tc(1 + (int)(rng() % 19682), tc);
            Cub3 F;
            fill_twoblock_F(F, M, 14, tc);
            if (common_zeros_sample_or_full(q, F, false) == 0) {
                if (common_zeros_sample_or_full(q, F, true) == 0) {
                    handle_sat((std::string(qtag) + "_tbF").c_str(), 28, M, F, q.c);
                    return true;
                }
            }
        }
        // random sparse F: k monomials
        for (int t = 0; t < 80 && now_sec() < deadline; ++t) {
            Cub3 F;
            F.init(M);
            int k = 6 + (int)(rng() % 24);
            for (int i = 0; i < k; ++i) {
                int id = (int)(rng() % M.D);
                F.set_mask(M.mask[id], 1 + (int)(rng() % 2));
            }
            if (common_zeros_sample_or_full(q, F, false) == 0) {
                if (common_zeros_sample_or_full(q, F, true) == 0) {
                    handle_sat((std::string(qtag) + "_spF").c_str(), 28, M, F, q.c);
                    return true;
                }
            }
        }
        return false;
    };

    // Sparse hypergraph q families
    vector<std::pair<std::string, vector<u64>>> families;

    // 1) 9 disjoint triples + leftover bit unused: 27+1 matching of triples
    {
        vector<u64> tr;
        for (int i = 0; i < 9; ++i) tr.push_back(7ULL << (3 * i));
        families.push_back({"disjoint9", tr});
    }
    // 2) circulant triples (i, i+1, i+3) mod 28
    {
        vector<u64> tr;
        for (int i = 0; i < 28; ++i) {
            u64 m = (1ULL << i) | (1ULL << ((i + 1) % 28)) | (1ULL << ((i + 3) % 28));
            tr.push_back(m);
        }
        families.push_back({"circ_1_3", tr});
    }
    // 3) circulant (i, i+1, i+4)
    {
        vector<u64> tr;
        for (int i = 0; i < 28; ++i) {
            u64 m = (1ULL << i) | (1ULL << ((i + 1) % 28)) | (1ULL << ((i + 4) % 28));
            tr.push_back(m);
        }
        families.push_back({"circ_1_4", tr});
    }
    // 4) Z7 x Z4 block-circulant: triples inside each Z7 row, plus vertical
    {
        vector<u64> tr;
        for (int r = 0; r < 4; ++r)
            for (int i = 0; i < 7; ++i) {
                int a = r * 7 + i;
                int b = r * 7 + (i + 1) % 7;
                int c = r * 7 + (i + 3) % 7;
                u64 m = (1ULL << a) | (1ULL << b) | (1ULL << c);
                tr.push_back(m);
            }
        families.push_back({"z7z4_rows", tr});
    }
    // 5) 14+14: all triples inside each block of 14? too dense. Use stride triples.
    {
        vector<u64> tr;
        for (int blk = 0; blk < 2; ++blk)
            for (int i = 0; i < 14; ++i) {
                int base = blk * 14;
                int a = base + i, b = base + (i + 1) % 14, c = base + (i + 4) % 14;
                tr.push_back((1ULL << a) | (1ULL << b) | (1ULL << c));
            }
        families.push_back({"block14_circ", tr});
    }
    // 6) STS-like on 27 + apex mixed triples
    {
        vector<u64> tr;
        // cyclic STS(27)? 27 = 3^3, AG(3,3) lines. Build from F3^3.
        auto enc = [](int x, int y, int z) { return x + 3 * y + 9 * z; };
        for (int x = 0; x < 3; ++x)
            for (int y = 0; y < 3; ++y)
                for (int z = 0; z < 3; ++z)
                    for (int dx = 0; dx < 3; ++dx)
                        for (int dy = 0; dy < 3; ++dy)
                            for (int dz = 0; dz < 3; ++dz) {
                                if ((dx | dy | dz) == 0) continue;
                                // direction unique: first nonzero of (dx,dy,dz) is 1
                                int fx = dx, fy = dy, fz = dz;
                                if (fx == 0 && fy == 0) {
                                    if (fz != 1) continue;
                                } else if (fx == 0) {
                                    if (fy != 1) continue;
                                } else if (fx != 1)
                                    continue;
                                int p0 = enc(x, y, z);
                                int p1 = enc((x + dx) % 3, (y + dy) % 3, (z + dz) % 3);
                                int p2 = enc((x + 2 * dx) % 3, (y + 2 * dy) % 3, (z + 2 * dz) % 3);
                                if (p0 < p1 && p0 < p2) {
                                    int a = p0, b = std::min(p1, p2), c = std::max(p1, p2);
                                    if (a > b) std::swap(a, b);
                                    if (b > c) std::swap(b, c);
                                    if (a > b) std::swap(a, b);
                                    tr.push_back((1ULL << a) | (1ULL << b) | (1ULL << c));
                                }
                            }
        families.push_back({"ag33_sts27", tr});
        // plus apex 27 mixed with some pairs
        vector<u64> tr2 = tr;
        for (int i = 0; i < 27; ++i)
            tr2.push_back((1ULL << i) | (1ULL << ((i + 1) % 27)) | (1ULL << 27));
        families.push_back({"ag33_plus_apex", tr2});
    }

    char buf[160];
    for (auto& fam : families) {
        if (now_sec() > deadline) break;
        for (int add_lin = 0; add_lin <= 1; ++add_lin) {
            Cub2 q;
            set_q_from_triples(q, M, fam.second, add_lin);
            std::string tag = fam.first + (add_lin ? "_lin" : "");
            std::snprintf(buf, sizeof(buf), "SPARSE_Q %s triples=%zu t=%.2f", tag.c_str(),
                          fam.second.size(), now_sec());
            log_line(buf);
            if (try_q_with_Ffamily(q, tag.c_str())) return 0;

            // F-first on a sparse F built from the SAME hypergraph
            Cub3 F;
            F.init(M);
            for (u64 m : fam.second) F.set_mask(m, 1);
            auto R = solve_q_for_F(F, M, true);
            g_tested++;
            if (R.sat) {
                if (handle_sat((tag + "_Fhyper").c_str(), 28, M, F, R.q)) return 0;
            } else if (R.cube) g_cube++;
            else if (!R.unknown) g_unsat++;
        }
    }

    // 27+1 extensions of the N=27 symmetric q, F-first on padded F
    {
        Mons M27;
        M27.build(27);
        // pad symmetric F on 27 bits, vary coefficients involving bit 27
        std::mt19937 rng(2727);
        for (int t = 0; t < 60 && now_sec() < deadline; ++t) {
            Cub3 F;
            set_symmetric_F(F, M);  // full 28-bit symmetric first
            // then zero out some star coefficients and randomize the star of bit 27
            int apex = 27;
            F.c[apex] = (int)(rng() % 3);
            for (int i = 0; i < 27; ++i) {
                int cf = (int)(rng() % 3);
                F.c[M.pair_id[i * 28 + apex]] = cf;
            }
            for (int i = 0; i < 27; ++i)
                for (int j = i + 1; j < 27; ++j) {
                    if ((rng() % 7) == 0)
                        F.c[M.trip_id(i, j, apex)] = (int)(rng() % 3);
                }
            auto R = solve_q_for_F(F, M, false);  // cube filter expensive; skip for speed
            g_tested++;
            char tag[64];
            std::snprintf(tag, sizeof(tag), "ext27_%d", t);
            if (R.sat) {
                if (handle_sat(tag, 28, M, F, R.q)) return 0;
            } else if (!R.unknown) g_unsat++;
        }
        log_line("EXT27_DONE t=" + std::to_string(now_sec()));
    }

    log_line("SPARSE_DONE t=" + std::to_string(now_sec()));
    return 0;
}

int main(int argc, char** argv) {
    std::string mode = argc > 1 ? argv[1] : "all";
    double budget = argc > 2 ? std::atof(argv[2]) : 170.0;
    double deadline = now_sec() + budget;
    setvbuf(stdout, nullptr, _IONBF, 0);
#ifdef _OPENMP
    std::printf("OpenMP threads=%d\n", omp_get_max_threads());
#endif
    if (mode == "calibrate" || mode == "all") {
        if (calibrate() != 0) return 1;
    }
    if (g_captures.load()) goto done;
    if (mode == "twoblock" || mode == "all") campaign_twoblock(deadline);
    if (g_captures.load()) goto done;
    if (mode == "fourblock" || mode == "all") campaign_fourblock(deadline, 40);
    if (g_captures.load()) goto done;
    if (mode == "sparse" || mode == "all") campaign_sparse(deadline);
done:
    std::printf("TESTED %lld UNSAT %lld CUBE %lld CAPTURES %d t=%.2f\n",
                (long long)g_tested.load(), (long long)g_unsat.load(),
                (long long)g_cube.load(), g_captures.load(), now_sec());
    std::printf(g_captures.load() ? "VERDICT CAPTURE\n" : "VERDICT NO_CAPTURE\n");
    return 0;
}
