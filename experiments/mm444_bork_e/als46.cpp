// Unseeded alternating exact GF(2) rank-46 factorization of <4,4,4>.
// U,V start as random sparse full-rank matrices. W is recovered by 16 exact
// 256 x 46 systems. Cycles W -> U -> V. No AlphaTensor/Chen seed is loaded.

#include "gf2.hpp"
#include "seeds.hpp"

#include <atomic>
#include <chrono>
#include <cmath>
#include <iostream>
#include <mutex>
#include <omp.h>

static constexpr int R46 = 46;
static constexpr int NROW = 256;

struct Fac {
    uint16_t u[R46]{};
    uint16_t v[R46]{};
    uint16_t w[R46]{};
};

static uint8_t TGT_W[16][NROW]; // slice c, row (i,j)
static uint8_t TGT_U[16][NROW]; // coord i, row (j,c)
static uint8_t TGT_V[16][NROW]; // coord j, row (i,c)
static std::mutex Gmu;
static std::atomic<bool> STOP{false};
static std::atomic<long long> RESTARTS{0};
static std::atomic<long long> CYCLES{0};
static std::atomic<int> BEST_RES{4096};
static std::atomic<int> BEST_RES_NODEG{4096};
static std::atomic<int> HITS46{0};
static std::atomic<int> REPAIRS{0};
static Fac BEST_FAC{};
static int BEST_FLAT[3] = {0, 0, 0};
static std::string OUTDIR = ".";
static int SECONDS = 1800;
static int THREADS = 4;
static bool F4_MODE_GLOBAL = false;

static void build_targets() {
    Tensor T;
    matmul_tensor(T);
    for (int c = 0; c < 16; c++)
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++)
                TGT_W[c][i * 16 + j] = (uint8_t)((T.s[i][j] >> c) & 1);
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            for (int c = 0; c < 16; c++)
                TGT_U[i][j * 16 + c] = (uint8_t)((T.s[i][j] >> c) & 1);
    for (int j = 0; j < 16; j++)
        for (int i = 0; i < 16; i++)
            for (int c = 0; c < 16; c++)
                TGT_V[j][i * 16 + c] = (uint8_t)((T.s[i][j] >> c) & 1);
}

static Scheme to_scheme(const Fac& F) {
    Scheme S{};
    for (int r = 0; r < R46; r++) {
        S.u[r] = F.u[r];
        S.v[r] = F.v[r];
        S.w[r] = F.w[r];
    }
    S.r = R46;
    drop_zeros(S);
    return S;
}

static int residual_of(const Fac& F) {
    return brent_failures(to_scheme(F));
}

static int rank16_cols(const uint16_t* f) {
    return rank_bits(f, R46);
}

static void flattening_ranks(const Fac& F, int out[3]) {
    Tensor T;
    scheme_tensor(to_scheme(F), T);
    // U-flattening: 16 x 256, rows i, cols (j,c)
    {
        uint16_t dummy = 0;
        (void)dummy;
        // Gaussian on 16 rows of 256 bits: store as 4 x u64 per row.
        uint64_t row[16][4]{};
        for (int i = 0; i < 16; i++)
            for (int j = 0; j < 16; j++)
                for (int c = 0; c < 16; c++)
                    if ((T.s[i][j] >> c) & 1) {
                        int col = j * 16 + c;
                        row[i][col >> 6] |= 1ull << (col & 63);
                    }
        int r = 0;
        for (int col = 0; col < 256 && r < 16; col++) {
            int piv = -1;
            for (int i = r; i < 16; i++)
                if ((row[i][col >> 6] >> (col & 63)) & 1ull) { piv = i; break; }
            if (piv < 0) continue;
            for (int k = 0; k < 4; k++) std::swap(row[r][k], row[piv][k]);
            for (int i = 0; i < 16; i++) if (i != r && ((row[i][col >> 6] >> (col & 63)) & 1ull))
                for (int k = 0; k < 4; k++) row[i][k] ^= row[r][k];
            r++;
        }
        out[0] = r;
    }
    {
        uint64_t row[16][4]{};
        for (int j = 0; j < 16; j++)
            for (int i = 0; i < 16; i++)
                for (int c = 0; c < 16; c++)
                    if ((T.s[i][j] >> c) & 1) {
                        int col = i * 16 + c;
                        row[j][col >> 6] |= 1ull << (col & 63);
                    }
        int r = 0;
        for (int col = 0; col < 256 && r < 16; col++) {
            int piv = -1;
            for (int i = r; i < 16; i++)
                if ((row[i][col >> 6] >> (col & 63)) & 1ull) { piv = i; break; }
            if (piv < 0) continue;
            for (int k = 0; k < 4; k++) std::swap(row[r][k], row[piv][k]);
            for (int i = 0; i < 16; i++) if (i != r && ((row[i][col >> 6] >> (col & 63)) & 1ull))
                for (int k = 0; k < 4; k++) row[i][k] ^= row[r][k];
            r++;
        }
        out[1] = r;
    }
    {
        uint64_t row[16][4]{};
        for (int c = 0; c < 16; c++)
            for (int i = 0; i < 16; i++)
                for (int j = 0; j < 16; j++)
                    if ((T.s[i][j] >> c) & 1) {
                        int col = i * 16 + j;
                        row[c][col >> 6] |= 1ull << (col & 63);
                    }
        int r = 0;
        for (int col = 0; col < 256 && r < 16; col++) {
            int piv = -1;
            for (int i = r; i < 16; i++)
                if ((row[i][col >> 6] >> (col & 63)) & 1ull) { piv = i; break; }
            if (piv < 0) continue;
            for (int k = 0; k < 4; k++) std::swap(row[r][k], row[piv][k]);
            for (int i = 0; i < 16; i++) if (i != r && ((row[i][col >> 6] >> (col & 63)) & 1ull))
                for (int k = 0; k < 4; k++) row[i][k] ^= row[r][k];
            r++;
        }
        out[2] = r;
    }
}

static bool nondegenerate(const Fac& F, int* flat_out = nullptr) {
    if (rank16_cols(F.u) < 16 || rank16_cols(F.v) < 16) return false;
    int live = 0;
    uint16_t ww[R46];
    for (int r = 0; r < R46; r++) {
        if (F.u[r] && F.v[r] && F.w[r]) ww[live++] = F.w[r];
    }
    if (live < 16) return false;
    if (rank_bits(ww, live) < 16) return false;
    int fl[3];
    flattening_ranks(F, fl);
    if (flat_out) { flat_out[0] = fl[0]; flat_out[1] = fl[1]; flat_out[2] = fl[2]; }
    // Matmul flattenings have rank 16. Reject collapsed / near-zero tensors.
    if (fl[0] < 16 || fl[1] < 16 || fl[2] < 16) return false;
    Tensor T;
    scheme_tensor(to_scheme(F), T);
    if (T.weight() < 32) return false;
    return true;
}

static uint16_t sparse16(Rng& rng, int maxw) {
    int w = 1 + rng(std::max(1, maxw));
    uint16_t x = 0;
    while (pop16(x) < w) x |= (uint16_t)(1u << rng(16));
    return x;
}

static uint16_t omega_mul4(uint16_t x) {
    // F_4^2 bits: 0=(1,0), 1=(w,0), 2=(0,1), 3=(0,w); w^2 = 1+w.
    uint16_t y = 0;
    for (int blk = 0; blk < 4; blk++) {
        int b0 = (x >> (4 * blk + 0)) & 1; // unused layout: operate on nibble of 4 coords
        (void)b0;
    }
    // Treat 16-bit matrix as 4x4; apply omega on the 4-vector of columns? Use row action.
    // Simpler: linear action on each row independently.
    for (int i = 0; i < 4; i++) {
        int r0 = (x >> (4 * i + 0)) & 1;
        int r1 = (x >> (4 * i + 1)) & 1;
        int r2 = (x >> (4 * i + 2)) & 1;
        int r3 = (x >> (4 * i + 3)) & 1;
        int n0 = r1;
        int n1 = r0 ^ r1;
        int n2 = r3;
        int n3 = r2 ^ r3;
        if (n0) y |= (uint16_t)(1u << (4 * i + 0));
        if (n1) y |= (uint16_t)(1u << (4 * i + 1));
        if (n2) y |= (uint16_t)(1u << (4 * i + 2));
        if (n3) y |= (uint16_t)(1u << (4 * i + 3));
    }
    return y;
}

static uint16_t random_f4_linear_factor(Rng& rng) {
    // Random F_4-linear map F_4^2 -> F_4^2, written as 4x4 over F_2, sparsified.
    uint16_t img[4];
    img[0] = sparse16(rng, 3) & 0xFFFF;
    // Force even/odd pairing loosely by closing under omega once.
    img[1] = omega_mul4(img[0]);
    img[2] = sparse16(rng, 3);
    img[3] = omega_mul4(img[2]);
    uint16_t m = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if ((img[i] >> j) & 1) m |= (uint16_t)(1u << (i * 4 + j));
    if (!m) m = sparse16(rng, 2);
    return m;
}

static void force_full_rank(uint16_t* f, Rng& rng) {
    for (int tries = 0; tries < 64 && rank_bits(f, R46) < 16; tries++) {
        int r = rng(R46);
        f[r] = (uint16_t)(1u << (tries % 16));
        if (rank_bits(f, R46) < 16) f[r] ^= rng.nz16();
    }
    // Insert identity basis into the first 16 columns if still deficient.
    if (rank_bits(f, R46) < 16) {
        for (int i = 0; i < 16; i++) f[i] = (uint16_t)(1u << i);
    }
}

static int scheme_weight(const Fac& F) {
    Tensor T;
    scheme_tensor(to_scheme(F), T);
    return T.weight();
}

static void from_scheme_pad(Fac& F, const Scheme& S, Rng& rng) {
    for (int r = 0; r < R46; r++) {
        if (r < S.r) { F.u[r] = S.u[r]; F.v[r] = S.v[r]; F.w[r] = S.w[r]; }
        else { F.u[r] = sparse16(rng, 2); F.v[r] = sparse16(rng, 2); F.w[r] = 0; }
    }
}

static void random_init(Fac& F, Rng& rng, int mode) {
    // mode 0 sparse random, 1 dense random, 2 schoolbook 46-subset,
    // 3 Strassen^2 minus 3, 4 F4-structured. None of these are rank-47 catalogue seeds.
    if (mode == 2) {
        Scheme S = schoolbook_444();
        random_isotropy(S, rng);
        // Drop 18 random terms, keep 46.
        while (S.r > R46) {
            int i = rng(S.r);
            S.u[i] = S.u[S.r - 1];
            S.v[i] = S.v[S.r - 1];
            S.w[i] = S.w[S.r - 1];
            S.r--;
        }
        from_scheme_pad(F, S, rng);
    } else if (mode == 3) {
        Scheme S = strassen_squared();
        random_isotropy(S, rng);
        while (S.r > R46) {
            int i = rng(S.r);
            S.u[i] = S.u[S.r - 1];
            S.v[i] = S.v[S.r - 1];
            S.w[i] = S.w[S.r - 1];
            S.r--;
        }
        from_scheme_pad(F, S, rng);
    } else {
        bool f4 = (mode == 4);
        bool dense = (mode == 1);
        for (int r = 0; r < R46; r++) {
            if (f4 && (r % 3 != 0)) {
                F.u[r] = random_f4_linear_factor(rng);
                F.v[r] = random_f4_linear_factor(rng);
            } else if (dense) {
                F.u[r] = rng.nz16();
                F.v[r] = rng.nz16();
            } else {
                int maxw = 1 + rng(4);
                F.u[r] = sparse16(rng, maxw);
                F.v[r] = sparse16(rng, maxw);
            }
            F.w[r] = 0;
        }
    }
    force_full_rank(F.u, rng);
    force_full_rank(F.v, rng);
}

static void residual_replace(Fac& F, Rng& rng) {
    Tensor M, A;
    matmul_tensor(M);
    scheme_tensor(to_scheme(F), A);
    int pi = -1, pj = -1, pc = -1;
    int seen = 0;
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) {
            uint16_t d = (uint16_t)(M.s[i][j] ^ A.s[i][j]);
            for (int c = 0; c < 16; c++) if ((d >> c) & 1) {
                seen++;
                if (rng(seen) == 0) { pi = i; pj = j; pc = c; }
            }
        }
    if (pi < 0) return;
    int r = rng(R46);
    F.u[r] = (uint16_t)(1u << pi);
    F.v[r] = (uint16_t)(1u << pj);
    F.w[r] = (uint16_t)(1u << pc);
}

// Solve min-Hamming residual of A x = b over GF(2), A is m x 46 stored as row masks.
static int solve_minres(const uint64_t* rows_in, const uint8_t* rhs_in, int m,
                        uint64_t& x_out, Rng& rng, int isd_trials) {
    uint64_t rows[NROW];
    uint8_t rhs[NROW];
    for (int i = 0; i < m; i++) { rows[i] = rows_in[i]; rhs[i] = rhs_in[i]; }

    int pivrow[R46];
    int where[R46];
    for (int i = 0; i < R46; i++) { pivrow[i] = -1; where[i] = -1; }
    int rank = 0;
    for (int col = 0; col < R46; col++) {
        int piv = -1;
        for (int i = rank; i < m; i++) if ((rows[i] >> col) & 1ull) { piv = i; break; }
        if (piv < 0) continue;
        std::swap(rows[rank], rows[piv]);
        std::swap(rhs[rank], rhs[piv]);
        for (int i = 0; i < m; i++) if (i != rank && ((rows[i] >> col) & 1ull)) {
            rows[i] ^= rows[rank];
            rhs[i] ^= rhs[rank];
        }
        pivrow[col] = rank;
        where[rank] = col;
        rank++;
    }
    bool consistent = true;
    for (int i = rank; i < m; i++) if (rhs[i]) { consistent = false; break; }

    auto backsub = [&](uint64_t freebits) {
        uint64_t x = 0;
        for (int i = rank - 1; i >= 0; i--) {
            int col = where[i];
            uint64_t row = rows[i];
            int bit = rhs[i];
            uint64_t rest = row & ~(1ull << col);
            uint64_t y = rest & (x | freebits);
            bit ^= __builtin_parityll(y);
            if (bit) x |= 1ull << col;
            else x &= ~(1ull << col);
        }
        // free columns
        for (int col = 0; col < R46; col++) if (pivrow[col] < 0) {
            if ((freebits >> col) & 1ull) x |= 1ull << col;
        }
        return x;
    };

    auto eval = [&](uint64_t x) {
        int res = 0;
        for (int i = 0; i < m; i++) {
            int bit = __builtin_parityll(rows_in[i] & x) ^ rhs_in[i];
            res += bit;
        }
        return res;
    };

    uint64_t bestx = backsub(0);
    int best = eval(bestx);
    if (consistent && best == 0) {
        x_out = bestx;
        return 0;
    }

    // Coordinate descent / greedy bit flips.
    auto greedy = [&](uint64_t x) {
        int rx = eval(x);
        bool moved = true;
        int guard = 0;
        while (moved && guard++ < 8) {
            moved = false;
            for (int col = 0; col < R46; col++) {
                uint64_t y = x ^ (1ull << col);
                int ry = eval(y);
                if (ry < rx) { x = y; rx = ry; moved = true; }
            }
        }
        return std::pair<uint64_t, int>(x, rx);
    };
    {
        auto g = greedy(bestx);
        if (g.second < best) { best = g.second; bestx = g.first; }
    }
    for (int t = 0; t < 4; t++) {
        uint64_t x = rng.u64() & ((1ull << R46) - 1);
        auto g = greedy(x);
        if (g.second < best) { best = g.second; bestx = g.first; }
    }

    // Information-set decoding: pick 46 random rows, solve, keep best residual.
    int trials = isd_trials;
    for (int t = 0; t < trials; t++) {
        uint64_t sub[R46];
        uint8_t sb[R46];
        int got = 0;
        for (int tries = 0; tries < 400 && got < R46; tries++) {
            int i = rng(m);
            sub[got] = rows_in[i];
            sb[got] = rhs_in[i];
            // cheap independence test later via GE
            got++;
        }
        // GE on the square-ish system
        uint64_t a[R46];
        uint8_t b[R46];
        for (int i = 0; i < R46; i++) { a[i] = sub[i]; b[i] = sb[i]; }
        int rr = 0;
        int wh[R46];
        for (int i = 0; i < R46; i++) wh[i] = -1;
        bool full = true;
        for (int col = 0; col < R46; col++) {
            int piv = -1;
            for (int i = rr; i < R46; i++) if ((a[i] >> col) & 1ull) { piv = i; break; }
            if (piv < 0) { full = false; break; }
            std::swap(a[rr], a[piv]); std::swap(b[rr], b[piv]);
            for (int i = 0; i < R46; i++) if (i != rr && ((a[i] >> col) & 1ull)) {
                a[i] ^= a[rr]; b[i] ^= b[rr];
            }
            wh[rr] = col;
            rr++;
        }
        if (!full) continue;
        uint64_t x = 0;
        for (int i = R46 - 1; i >= 0; i--) {
            int col = wh[i];
            int bit = b[i] ^ __builtin_parityll((a[i] & ~(1ull << col)) & x);
            if (bit) x |= 1ull << col;
        }
        int rx = eval(x);
        if (rx < best) { best = rx; bestx = x; }
        if (best == 0) break;
    }

    x_out = bestx;
    return best;
}

static void build_KR_W(const Fac& F, uint64_t* rows) {
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) {
            uint64_t m = 0;
            for (int r = 0; r < R46; r++)
                if (((F.u[r] >> i) & 1) && ((F.v[r] >> j) & 1)) m |= 1ull << r;
            rows[i * 16 + j] = m;
        }
}

static void build_KR_U(const Fac& F, uint64_t* rows) {
    // For fixed U-coordinate i, K[(j,c), r] = V_r[j] * W_r[c]
    for (int j = 0; j < 16; j++)
        for (int c = 0; c < 16; c++) {
            uint64_t m = 0;
            for (int r = 0; r < R46; r++)
                if (((F.v[r] >> j) & 1) && ((F.w[r] >> c) & 1)) m |= 1ull << r;
            rows[j * 16 + c] = m;
        }
}

static void build_KR_V(const Fac& F, uint64_t* rows) {
    for (int i = 0; i < 16; i++)
        for (int c = 0; c < 16; c++) {
            uint64_t m = 0;
            for (int r = 0; r < R46; r++)
                if (((F.u[r] >> i) & 1) && ((F.w[r] >> c) & 1)) m |= 1ull << r;
            rows[i * 16 + c] = m;
        }
}

static int update_W(Fac& F, Rng& rng, int isd) {
    uint64_t rows[NROW];
    build_KR_W(F, rows);
    int tot = 0;
    uint64_t bits[16];
    for (int c = 0; c < 16; c++) {
        tot += solve_minres(rows, TGT_W[c], NROW, bits[c], rng, isd);
    }
    for (int r = 0; r < R46; r++) {
        uint16_t w = 0;
        for (int c = 0; c < 16; c++) if ((bits[c] >> r) & 1ull) w |= (uint16_t)(1u << c);
        F.w[r] = w;
    }
    return tot;
}

static int update_U(Fac& F, Rng& rng, int isd) {
    uint64_t rows[NROW];
    build_KR_U(F, rows);
    int tot = 0;
    uint64_t bits[16];
    for (int i = 0; i < 16; i++) tot += solve_minres(rows, TGT_U[i], NROW, bits[i], rng, isd);
    for (int r = 0; r < R46; r++) {
        uint16_t u = 0;
        for (int i = 0; i < 16; i++) if ((bits[i] >> r) & 1ull) u |= (uint16_t)(1u << i);
        F.u[r] = u;
    }
    return tot;
}

static int update_V(Fac& F, Rng& rng, int isd) {
    uint64_t rows[NROW];
    build_KR_V(F, rows);
    int tot = 0;
    uint64_t bits[16];
    for (int j = 0; j < 16; j++) tot += solve_minres(rows, TGT_V[j], NROW, bits[j], rng, isd);
    for (int r = 0; r < R46; r++) {
        uint16_t v = 0;
        for (int j = 0; j < 16; j++) if ((bits[j] >> r) & 1ull) v |= (uint16_t)(1u << j);
        F.v[r] = v;
    }
    return tot;
}

static void sa_bits(Fac& F, Rng& rng, int steps, double t0) {
    int cur = residual_of(F);
    double temp = t0;
    for (int s = 0; s < steps; s++) {
        Fac G = F;
        int r = rng(R46);
        int axis = rng(3);
        int bit = rng(16);
        if (axis == 0) G.u[r] ^= (uint16_t)(1u << bit);
        else if (axis == 1) G.v[r] ^= (uint16_t)(1u << bit);
        else G.w[r] ^= (uint16_t)(1u << bit);
        if (!G.u[r] || !G.v[r]) continue;
        int nxt = residual_of(G);
        int d = nxt - cur;
        if (d <= 0 || (temp > 1e-6 && rng.u64() / double(~0ull) < std::exp(-d / temp))) {
            F = G;
            cur = nxt;
        }
        temp *= 0.999;
        if (cur == 0) break;
    }
}

static bool verify_rank46_scheme(const Scheme& S, const std::string& tag) {
    if (S.r > 46 || S.r <= 0) return false;
    if (brent_failures(S) != 0) return false;
    std::string sch = OUTDIR + "/certs/VERIFIED_RANK_46.sch";
    save_sch(sch, S, tag);
    save_json_scheme(OUTDIR + "/certs/VERIFIED_RANK_46.json", S, tag);
    std::string cmd = "python3 " + OUTDIR + "/verify_gf2_444.py --products 10000 " + sch;
    return std::system(cmd.c_str()) == 0;
}

static void record_best(const Fac& F, int res, bool nodeg) {
    std::lock_guard<std::mutex> lk(Gmu);
    if (res < BEST_RES.load()) {
        BEST_RES = res;
        BEST_FAC = F;
        save_sch(OUTDIR + "/certs/best_als_residual.sch", to_scheme(F), "best ALS residual");
    }
    if (nodeg && res < BEST_RES_NODEG.load()) {
        BEST_RES_NODEG = res;
        flattening_ranks(F, BEST_FLAT);
        save_sch(OUTDIR + "/certs/best_als_nondeg.sch", to_scheme(F), "best nondegenerate ALS residual");
        std::ofstream js(OUTDIR + "/logs/als_best.json");
        js << "{\"residual\":" << res << ",\"flattening\":[" << BEST_FLAT[0] << ","
           << BEST_FLAT[1] << "," << BEST_FLAT[2] << "],\"rank_u\":" << rank16_cols(F.u)
           << ",\"rank_v\":" << rank16_cols(F.v) << "}\n";
    }
}

static void repair_low(Fac& F, Rng& rng) {
    REPAIRS++;
    // Exact W given U,V, then neighborhood flips of U/V with W re-solved.
    update_W(F, rng, 24);
    int best = residual_of(F);
    Fac bestF = F;
    if (best == 0) return;
    for (int r = 0; r < R46; r++) {
        for (int bit = 0; bit < 16; bit++) {
            for (int axis = 0; axis < 2; axis++) {
                Fac G = F;
                if (axis == 0) G.u[r] ^= (uint16_t)(1u << bit);
                else G.v[r] ^= (uint16_t)(1u << bit);
                if (!G.u[r] || !G.v[r]) continue;
                update_W(G, rng, 8);
                int res = residual_of(G);
                if (res < best) { best = res; bestF = G; }
                if (best == 0) { F = bestF; return; }
            }
        }
    }
    // Random column replacements.
    for (int t = 0; t < 200; t++) {
        Fac G = bestF;
        int r = rng(R46);
        G.u[r] = sparse16(rng, 4);
        G.v[r] = sparse16(rng, 4);
        update_W(G, rng, 8);
        int res = residual_of(G);
        if (res < best) { best = res; bestF = G; }
        if (best == 0) break;
    }
    F = bestF;
}

static void als_restart(Rng& rng, int mode) {
    Fac F{};
    random_init(F, rng, mode);
    update_W(F, rng, 8);
    if (scheme_weight(F) < 24) {
        random_init(F, rng, 1);
        update_W(F, rng, 8);
    }
    int last = residual_of(F);
    int stall = 0;
    Fac bestF = F;
    int bestLocal = last;
    for (int cyc = 0; cyc < 80; cyc++) {
        CYCLES++;
        update_W(F, rng, 6);
        update_U(F, rng, 4);
        update_V(F, rng, 4);
        int res = residual_of(F);
        int wt = scheme_weight(F);
        if (wt < 24 || rank16_cols(F.u) < 16 || rank16_cols(F.v) < 16) {
            // Full-rank / non-zero guard: do not accept a collapse toward the zero tensor.
            F = bestF;
            residual_replace(F, rng);
            update_W(F, rng, 6);
            res = residual_of(F);
        }
        if (res < last) { last = res; stall = 0; }
        else stall++;
        if (res < bestLocal && scheme_weight(F) >= 24) {
            bestLocal = res;
            bestF = F;
        }
        if (stall >= 5) {
            for (int k = 0; k < 6; k++) residual_replace(F, rng);
            sa_bits(F, rng, 250, 3.0);
            update_W(F, rng, 10);
            last = residual_of(F);
            stall = 0;
        }
        if (res == 0) break;
        if (res <= 48) {
            for (int k = 0; k < 8; k++) residual_replace(F, rng);
            update_W(F, rng, 8);
            res = residual_of(F);
        }
        if (res <= 24) {
            repair_low(F, rng);
            res = residual_of(F);
            if (res == 0) break;
        }
        if (rank16_cols(F.u) < 16) force_full_rank(F.u, rng);
        if (rank16_cols(F.v) < 16) force_full_rank(F.v, rng);
    }
    F = bestF;
    if (bestLocal <= 30) {
        for (int cyc = 0; cyc < 40; cyc++) {
            CYCLES++;
            for (int k = 0; k < 4; k++) residual_replace(F, rng);
            update_W(F, rng, 12);
            update_U(F, rng, 6);
            update_V(F, rng, 6);
            sa_bits(F, rng, 80, 1.5);
            int res = residual_of(F);
            if (scheme_weight(F) >= 24 && res < bestLocal) {
                bestLocal = res;
                bestF = F;
            } else if (scheme_weight(F) < 24) {
                F = bestF;
            }
            if (bestLocal == 0) break;
        }
        F = bestF;
    }
    update_W(F, rng, 16);
    int res = residual_of(F);
    if (res > 0 && res <= 24) {
        repair_low(F, rng);
        res = residual_of(F);
        if (res < bestLocal) { bestLocal = res; bestF = F; }
    }
    int fl[3] = {0, 0, 0};
    bool nd = nondegenerate(F, fl);
    record_best(F, res, nd);
    if (res == 0 && nd) {
        Scheme S = to_scheme(F);
        full_reduce(S);
        if (scheme_equals_matmul(S) && S.r <= 46) {
            if (verify_rank46_scheme(S, mode == 4 ? "als-f4" : "als")) {
                HITS46++;
                std::cerr << "ALS RANK46 rank=" << S.r << "\n";
            }
        }
    }
    RESTARTS++;
}

static void write_summary(double elapsed) {
    std::lock_guard<std::mutex> lk(Gmu);
    std::ofstream out(OUTDIR + "/logs/als_summary.json");
    out << "{\n"
        << "  \"seconds\": " << elapsed << ",\n"
        << "  \"restarts\": " << RESTARTS.load() << ",\n"
        << "  \"cycles\": " << CYCLES.load() << ",\n"
        << "  \"best_residual\": " << BEST_RES.load() << ",\n"
        << "  \"best_nondegenerate_residual\": " << BEST_RES_NODEG.load() << ",\n"
        << "  \"best_flattening\": [" << BEST_FLAT[0] << "," << BEST_FLAT[1] << "," << BEST_FLAT[2] << "],\n"
        << "  \"repairs\": " << REPAIRS.load() << ",\n"
        << "  \"hits46\": " << HITS46.load() << "\n"
        << "}\n";
}

int main(int argc, char** argv) {
    bool selftest = false;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seconds" && i + 1 < argc) SECONDS = std::atoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) THREADS = std::atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) OUTDIR = argv[++i];
        else if (a == "--f4") F4_MODE_GLOBAL = true;
        else if (a == "--selftest") selftest = true;
    }
    build_targets();
    {
        Rng rng_iso(1);
        Scheme sb = schoolbook_444();
        if (!detect_isotropy_variant(sb, rng_iso)) {
            std::cerr << "isotropy detect failed\n";
            return 1;
        }
    }
    if (selftest) {
        // Recover W from schoolbook U,V of a 46-term prefix is not exact; instead
        // check that a full schoolbook W-solve with R=46 cannot magically succeed,
        // and that the linear solver returns residual 0 on a consistent planted system.
        Rng rng(1);
        uint64_t rows[NROW];
        uint8_t rhs[NROW];
        uint64_t planted = 0x2A2A2A2A2A2AULL & ((1ull << R46) - 1);
        for (int i = 0; i < NROW; i++) {
            rows[i] = rng.u64() & ((1ull << R46) - 1);
            rhs[i] = (uint8_t)__builtin_parityll(rows[i] & planted);
        }
        uint64_t x = 0;
        int res = solve_minres(rows, rhs, NROW, x, rng, 8);
        std::cerr << "selftest planted residual=" << res << "\n";
        Fac F{};
        random_init(F, rng, 0);
        update_W(F, rng, 4);
        int r0 = residual_of(F);
        std::cerr << "selftest random residual=" << r0
                  << " ranku=" << rank16_cols(F.u) << " rankv=" << rank16_cols(F.v)
                  << " weight=" << scheme_weight(F) << "\n";
        Scheme sb = schoolbook_444();
        detect_isotropy_variant(sb, rng);
        random_init(F, rng, 2);
        update_W(F, rng, 8);
        std::cerr << "selftest schoolbook46 residual=" << residual_of(F)
                  << " weight=" << scheme_weight(F) << "\n";
        return res == 0 ? 0 : 1;
    }

    omp_set_num_threads(THREADS);
    auto t0 = std::chrono::steady_clock::now();
#pragma omp parallel
    {
        Rng rng(0xA15A15ULL + 0x9e37u * (unsigned)omp_get_thread_num());
        int local = 0;
        while (!STOP.load()) {
            int mode = F4_MODE_GLOBAL ? 4 : (local % 5);
            als_restart(rng, mode);
            local++;
            double t = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            if (t >= SECONDS) STOP = true;
            if (omp_get_thread_num() == 0 && local % 8 == 0) {
                std::cerr << "als t=" << t << " restarts=" << RESTARTS.load()
                          << " best=" << BEST_RES.load()
                          << " nondeg=" << BEST_RES_NODEG.load()
                          << " hits46=" << HITS46.load() << "\n";
                write_summary(t);
            }
        }
    }
    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    write_summary(elapsed);
    std::cerr << "als done restarts=" << RESTARTS.load()
              << " best=" << BEST_RES.load()
              << " nondeg=" << BEST_RES_NODEG.load()
              << " hits46=" << HITS46.load() << "\n";
    return 0;
}
