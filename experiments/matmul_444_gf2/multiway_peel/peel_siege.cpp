// Engine 2: subspace-quotient / block peeling + residual search over GF(2).
// Peels p rank-1 terms that kill a chosen A/B/C subspace, then reduces the
// residual with flips, cluster collapses, and multi-way collapses.
// Also searches <3,4,4> from the AlphaTensor rank-38 seed for a possible rank-37.

#include "gf2_common.hpp"

#include <dirent.h>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

static std::string g_outdir, g_ckdir;
static std::atomic<bool> g_hit{false};

struct PeelBest {
    std::mutex mu;
    int total_rank = 999;
    int residual_rank = 999;
    int peel_p = 0;
    int best344 = 999;
    long long trials = 0;
    long long killed = 0;
    Scheme best444{};
    std::string note;
};

static void maybe_hit(const Scheme& S, const std::string& why) {
    if (S.r <= 46 && scheme_equals_matmul(S)) {
        save_sch(g_outdir + "/CANDIDATE_RANK_" + std::to_string(S.r) + ".sch", S, why);
        save_json_scheme(g_outdir + "/CANDIDATE_RANK_" + std::to_string(S.r) + ".json", S, why);
        std::ofstream f(g_outdir + "/HIT_RANK_LE_46");
        f << S.r << " " << why << "\n";
        g_hit = true;
        std::cerr << "HIT rank " << S.r << " " << why << "\n";
    }
}

// Build a mask of U-coordinates belonging to a subspace constraint.
// kind 0: one A-entry; 1: one A-row; 2: one A-column; 3: two A-rows; 4: rank-1 matrix line? 
static uint16_t constraint_u_mask(int kind, int arg) {
    uint16_t m = 0;
    if (kind == 0) {
        m = (uint16_t)(1u << (arg & 15));
    } else if (kind == 1) {
        int row = arg & 3;
        for (int j = 0; j < 4; j++) m |= (uint16_t)(1u << (row * 4 + j));
    } else if (kind == 2) {
        int col = arg & 3;
        for (int i = 0; i < 4; i++) m |= (uint16_t)(1u << (i * 4 + col));
    } else if (kind == 3) {
        int r0 = arg & 3, r1 = (arg >> 2) & 3;
        if (r0 == r1) r1 = (r0 + 1) & 3;
        for (int j = 0; j < 4; j++) {
            m |= (uint16_t)(1u << (r0 * 4 + j));
            m |= (uint16_t)(1u << (r1 * 4 + j));
        }
    } else {
        // 1D span of a random-looking fixed rank-1 matrix: use arg bits
        m = (uint16_t)(arg ? arg : 0x1111);
    }
    return m;
}

static bool residual_killed_u(const Tensor& T, uint16_t umask) {
    for (int i = 0; i < 16; i++) if ((umask >> i) & 1)
        for (int j = 0; j < 16; j++)
            if (T.s[i][j]) return false;
    return true;
}

static bool residual_killed_v(const Tensor& T, uint16_t vmask) {
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) if ((vmask >> j) & 1)
            if (T.s[i][j]) return false;
    return true;
}

static bool residual_killed_w(const Tensor& T, uint16_t wmask) {
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++)
            if (T.s[i][j] & wmask) return false;
    return true;
}

// Flattening ranks of residual: max of the three mode ranks, using 256-bit rows? 
// U-flattening is 16 x 256. Compute rank over GF(2) with bitsets of 256 bits = 4 x uint64.
static int flat_rank_u(const Tensor& T) {
    uint64_t row[16][4]{};
    for (int i = 0; i < 16; i++) {
        int p = 0;
        for (int j = 0; j < 16; j++) {
            uint16_t w = T.s[i][j];
            for (int k = 0; k < 16; k++, p++) if ((w >> k) & 1)
                row[i][p >> 6] |= 1ull << (p & 63);
        }
    }
    int r = 0;
    for (int col = 0; col < 256; col++) {
        int piv = -1;
        for (int i = r; i < 16; i++) if ((row[i][col >> 6] >> (col & 63)) & 1ull) { piv = i; break; }
        if (piv < 0) continue;
        for (int t = 0; t < 4; t++) std::swap(row[r][t], row[piv][t]);
        for (int i = 0; i < 16; i++) if (i != r && ((row[i][col >> 6] >> (col & 63)) & 1ull))
            for (int t = 0; t < 4; t++) row[i][t] ^= row[r][t];
        r++;
    }
    return r;
}

// Greedy residual decomposition: peel rank-1 terms that hit a current nonzero entry,
// choosing factors from the residual support. Not optimal, used as a fallback start.
static Scheme greedy_decompose(Tensor T, int cap) {
    Scheme S{};
    int guard = 0;
    while (!T.is_zero() && S.r < cap && guard++ < cap * 4) {
        int i0 = -1, j0 = -1, k0 = -1;
        for (int i = 0; i < 16 && i0 < 0; i++)
            for (int j = 0; j < 16 && i0 < 0; j++)
                if (T.s[i][j]) { i0 = i; j0 = j; k0 = __builtin_ctz(T.s[i][j]); }
        if (i0 < 0) break;
        // Build a rank-1 term from the pivot slice structure.
        uint16_t u = (uint16_t)(1u << i0);
        uint16_t v = (uint16_t)(1u << j0);
        uint16_t w = T.s[i0][j0];
        // Expand u/v greedily if other slices match.
        for (int i = 0; i < 16; i++) if (i != i0) {
            // if row i equals w on columns where we will set v, rough heuristic:
            if (T.s[i][j0] == w) u |= (uint16_t)(1u << i);
        }
        S.u[S.r] = u; S.v[S.r] = v; S.w[S.r] = w; S.r++;
        T.xor_term(u, v, w);
    }
    return S;
}

static void reduce_residual_scheme(Scheme& S, Rng& rng, int rounds) {
    full_reduce(S);
    for (int t = 0; t < rounds; t++) {
        // random flip if possible
        bool flipped = false;
        for (int z = 0; z < 8 && !flipped; z++) {
            int i = rng(S.r), j = rng(S.r);
            if (i == j) continue;
            for (int mode = 0; mode < 3; mode++) {
                if (try_flip(S, i, j, mode)) { flipped = true; break; }
            }
        }
        if ((t & 7) == 7) collapse_scan(S, rng, 4, 0, 0, 8000);
        full_reduce(S);
    }
}

// Decompose the projected constraint tensor: T restricted to U in umask, ignoring other U.
// We construct terms whose U projection equals a decomposition of the restricted slices.
static bool peel_u_constraint(uint16_t umask, int p, Rng& rng, Scheme& peeled, Tensor& residual) {
    Tensor T;
    matmul_tensor(T);
    // Collect restricted slices: for each u in mask, the 16x16 slice.
    // Rank of the restricted tensor is a lower bound on p.
    // Build an initial decomposition of the restriction by decomposing each nonzero slice matrix.
    Scheme local{};
    for (int ui = 0; ui < 16; ui++) if ((umask >> ui) & 1) {
        Mat16 M{};
        for (int v = 0; v < 16; v++) M.row[v] = T.s[ui][v];
        uint16_t L[16], R[16];
        int rr = mat16_rank1_decomp(M, L, R);
        for (int t = 0; t < rr; t++) {
            if (local.r >= MAXR) break;
            local.u[local.r] = (uint16_t)(1u << ui);
            local.v[local.r] = L[t];
            local.w[local.r] = R[t];
            local.r++;
        }
    }
    // local currently uses one-hot U. Rank may exceed p. Reduce by cluster collapse.
    full_reduce(local);
    // If still larger than p, try random flips/collapses briefly.
    reduce_residual_scheme(local, rng, 40);
    if (local.r > p) {
        // cannot meet the peel budget with this construction
        // still allow if we can drop to p
        if (local.r > p + 4) return false;
    }
    // Add random spill on U bits outside the mask, without changing the projection
    // if we XOR spill into U, the residual on the mask stays correct ONLY if the
    // spill is compensated. Simpler: keep U support inside the mask for the peel
    // terms? Then residual outside changes only if... U inside mask means peel
    // terms do not affect outside coordinates. Residual outside stays equal to T.
    // That is a valid peel, but residual rank stays high.
    // To allow spill, add a random outside bit to U and accept that residual changes;
    // the mask coordinates remain killed because the added U bits are outside the mask.
    peeled = local;
    for (int s = 0; s < peeled.r; s++) {
        uint16_t spill = (uint16_t)(rng.u64() & 0xffffu);
        spill &= (uint16_t)~umask;
        // keep some spills sparse
        if (rng(3) == 0) spill &= (uint16_t)rng.u64();
        peeled.u[s] ^= spill;
        if (peeled.u[s] == 0) peeled.u[s] = local.u[s];
    }
    // Verify projection still kills the mask: rebuild residual
    Tensor R = T;
    for (int s = 0; s < peeled.r; s++) R.xor_term(peeled.u[s], peeled.v[s], peeled.w[s]);
    if (!residual_killed_u(R, umask)) return false;
    residual = R;
    return peeled.r > 0;
}

static Scheme residual_start_from_parent(const Scheme& parent, const Scheme& peeled) {
    Scheme S = parent;
    for (int i = 0; i < peeled.r && S.r < MAXR; i++) {
        S.u[S.r] = peeled.u[i];
        S.v[S.r] = peeled.v[i];
        S.w[S.r] = peeled.w[i];
        S.r++;
    }
    full_reduce(S);
    return S;
}

static void checkpoint_peel(const PeelBest& B, double elapsed, const char* phase) {
    std::ofstream out(g_ckdir + "/peel_checkpoint.json");
    out << "{\n"
        << "  \"phase\": \"" << phase << "\",\n"
        << "  \"elapsed_sec\": " << elapsed << ",\n"
        << "  \"best_total_rank\": " << B.total_rank << ",\n"
        << "  \"best_residual_rank\": " << B.residual_rank << ",\n"
        << "  \"best_peel_p\": " << B.peel_p << ",\n"
        << "  \"best_344\": " << B.best344 << ",\n"
        << "  \"trials\": " << B.trials << ",\n"
        << "  \"killed\": " << B.killed << ",\n"
        << "  \"note\": \"" << B.note << "\"\n"
        << "}\n";
    std::cerr << "[peel ckpt] t=" << elapsed << "s best_total=" << B.total_rank
              << " residual=" << B.residual_rank << " p=" << B.peel_p
              << " best344=" << B.best344 << " trials=" << B.trials << "\n";
}

// ---- <3,4,4> support: 12 x 16 x 12 bits ----
struct Scheme344 {
    int r = 0;
    uint16_t u[MAXR]{}, v[MAXR]{}, w[MAXR]{};
};

static bool load_sch344(const std::string& path, Scheme344& S) {
    std::ifstream in(path);
    if (!in) return false;
    S = Scheme344{};
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        if (line.rfind("GF2SCH", 0) == 0) continue;
        std::stringstream ss(line);
        unsigned a, b, c;
        if (!(ss >> std::hex >> a >> b >> c)) return false;
        if (S.r >= MAXR) return false;
        S.u[S.r] = (uint16_t)a; S.v[S.r] = (uint16_t)b; S.w[S.r] = (uint16_t)c;
        S.r++;
    }
    return S.r > 0;
}

static bool verify_344(const Scheme344& S) {
    // U: 3x4 bit i*4+j (12 bits), V: 4x4, W: 3x4 bit a*4+b
    uint16_t T[12][16]{};
    for (int s = 0; s < S.r; s++) {
        uint16_t u = S.u[s] & 0x0fff, v = S.v[s], w = S.w[s] & 0x0fff;
        for (int i = 0; i < 12; i++) if ((u >> i) & 1)
            for (int j = 0; j < 16; j++) if ((v >> j) & 1)
                T[i][j] ^= w;
    }
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                for (int l = 0; l < 4; l++) {
                    uint16_t want = 0;
                    if (j == k) want = (uint16_t)(1u << (i * 4 + l));
                    if (T[i * 4 + j][k * 4 + l] != want) return false;
                }
    return true;
}

static void reduce_344(Scheme344& S) {
    // pairwise merge on equal factors
    bool ch = true;
    while (ch) {
        ch = false;
        int n = 0;
        for (int i = 0; i < S.r; i++) if (S.u[i] && S.v[i] && S.w[i]) {
            S.u[n] = S.u[i]; S.v[n] = S.v[i]; S.w[n] = S.w[i]; n++;
        }
        S.r = n;
        for (int i = 0; i < S.r; i++) for (int j = i + 1; j < S.r; j++) {
            if (S.u[i] == S.u[j] && S.v[i] == S.v[j]) { S.w[i] ^= S.w[j]; S.u[j] = S.v[j] = S.w[j] = 0; ch = true; }
            else if (S.u[i] == S.u[j] && S.w[i] == S.w[j]) { S.v[i] ^= S.v[j]; S.u[j] = S.v[j] = S.w[j] = 0; ch = true; }
            else if (S.v[i] == S.v[j] && S.w[i] == S.w[j]) { S.u[i] ^= S.u[j]; S.u[j] = S.v[j] = S.w[j] = 0; ch = true; }
        }
    }
    int n = 0;
    for (int i = 0; i < S.r; i++) if (S.u[i] && S.v[i] && S.w[i]) {
        S.u[n] = S.u[i]; S.v[n] = S.v[i]; S.w[n] = S.w[i]; n++;
    }
    S.r = n;
}

static void save_344(const std::string& path, const Scheme344& S) {
    std::ofstream out(path);
    out << "GF2SCH 3 4 4 " << S.r << "\n";
    char buf[64];
    for (int i = 0; i < S.r; i++) {
        std::snprintf(buf, sizeof(buf), "%03x %04x %03x\n", S.u[i], S.v[i], S.w[i]);
        out << buf;
    }
}

static void search_344(const std::string& seedpath, PeelBest& B, double t_end, uint64_t seed) {
    Scheme344 S;
    if (!load_sch344(seedpath, S)) return;
    if (!verify_344(S)) {
        std::cerr << "344 seed failed verify\n";
        return;
    }
    {
        std::lock_guard<std::mutex> lk(B.mu);
        if (S.r < B.best344) B.best344 = S.r;
    }
    Rng rng(seed);
    Scheme344 cur = S;
    while (now_sec() < t_end && !g_hit.load()) {
        // flips
        for (int z = 0; z < 20; z++) {
            int i = rng(cur.r), j = rng(cur.r);
            if (i == j) continue;
            int mode = rng(3);
            if (mode == 0 && cur.u[i] == cur.u[j]) {
                uint16_t v1 = cur.v[i], w1 = cur.w[i], v2 = cur.v[j], w2 = cur.w[j];
                cur.v[i] = v1 ^ v2; cur.w[i] = w1; cur.v[j] = v2; cur.w[j] = w1 ^ w2;
            } else if (mode == 1 && cur.v[i] == cur.v[j]) {
                uint16_t u1 = cur.u[i], w1 = cur.w[i], u2 = cur.u[j], w2 = cur.w[j];
                cur.u[i] = u1 ^ u2; cur.w[i] = w1; cur.u[j] = u2; cur.w[j] = w1 ^ w2;
            } else if (mode == 2 && cur.w[i] == cur.w[j]) {
                uint16_t u1 = cur.u[i], v1 = cur.v[i], u2 = cur.u[j], v2 = cur.v[j];
                cur.u[i] = u1 ^ u2; cur.v[i] = v1; cur.u[j] = u2; cur.v[j] = v1 ^ v2;
            }
        }
        // 2->3 expansion
        if (cur.r + 1 < MAXR && cur.r >= 2) {
            int i = rng(cur.r), j = rng(cur.r);
            if (i != j) {
                uint16_t u1 = cur.u[i], v1 = cur.v[i], w1 = cur.w[i];
                uint16_t u2 = cur.u[j], v2 = cur.v[j], w2 = cur.w[j];
                uint16_t w12 = w1 ^ w2, v12 = v1 ^ v2, u12 = u1 ^ u2;
                if (w12 && v12 && u12) {
                    cur.u[i] = u1; cur.v[i] = v1; cur.w[i] = w12;
                    cur.u[j] = u1; cur.v[j] = v12; cur.w[j] = w2;
                    cur.u[cur.r] = u12; cur.v[cur.r] = v2; cur.w[cur.r] = w2;
                    cur.r++;
                }
            }
        }
        reduce_344(cur);
        if (!verify_344(cur)) { cur = S; continue; }
        if (cur.r < B.best344) {
            std::lock_guard<std::mutex> lk(B.mu);
            if (cur.r < B.best344) {
                B.best344 = cur.r;
                save_344(g_ckdir + "/best_344.sch", cur);
                std::cerr << "NEW BEST 344 rank " << cur.r << "\n";
            }
        }
        if (cur.r > S.r + 3) cur = S;
        B.trials++;
    }
}

int main(int argc, char** argv) {
    std::string seed_dir = "seeds";
    double seconds = 60;
    int threads = 0;
    g_outdir = ".";
    g_ckdir = "checkpoints";
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--seeds" && i + 1 < argc) seed_dir = argv[++i];
        else if (a == "--seconds" && i + 1 < argc) seconds = std::atof(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = std::atoi(argv[++i]);
        else if (a == "--out" && i + 1 < argc) g_outdir = argv[++i];
        else if (a == "--ckpt" && i + 1 < argc) g_ckdir = argv[++i];
    }
    if (threads > 0) omp_set_num_threads(threads);

    // load parent schemes
    std::vector<Scheme> parents;
    std::vector<std::string> parent_names;
    auto add_parent = [&](const std::string& path) {
        Scheme S;
        if (load_sch(path, S) && scheme_equals_matmul(S)) {
            parents.push_back(S);
            parent_names.push_back(path);
        }
    };
    DIR* d = opendir(seed_dir.c_str());
    if (d) {
        while (auto* e = readdir(d)) {
            std::string n = e->d_name;
            if (n.size() > 4 && n.substr(n.size() - 4) == ".sch") add_parent(seed_dir + "/" + n);
        }
        closedir(d);
    }
    // a few rank-48 parents
    std::string r48dir = seed_dir + "/r48";
    d = opendir(r48dir.c_str());
    int added48 = 0;
    if (d) {
        while (auto* e = readdir(d)) {
            std::string n = e->d_name;
            if (n.size() > 4 && n.substr(n.size() - 4) == ".sch") {
                add_parent(r48dir + "/" + n);
                if (++added48 >= 40) break;
            }
        }
        closedir(d);
    }
    std::cerr << "peel parents=" << parents.size() << " seconds=" << seconds << "\n";
    if (parents.empty()) return 1;

    {
        Rng rng(7);
        detect_isotropy_variant(parents[0], rng);
    }

    PeelBest B;
    double t0 = now_sec();
    double t_end = t0 + seconds;
    double next_ck = t0 + 60.0;

    // Split time: most of it on 444 peeling, last portion on 344 if time allows.
    double t_344 = t0 + seconds * 0.82;

    #pragma omp parallel
    {
        Rng rng(0xBADC0DEULL ^ (uint64_t)omp_get_thread_num() * 0x9e3779b97f4a7c15ULL);
        while (now_sec() < t_344 && !g_hit.load()) {
            int kind = rng(5);
            int arg = rng(16);
            uint16_t umask = constraint_u_mask(kind, arg);
            int p = 8 + rng(9); // 8..16
            Scheme peeled;
            Tensor residual;
            bool ok = peel_u_constraint(umask, p, rng, peeled, residual);
            #pragma omp atomic
            B.trials++;
            if (!ok) continue;
            #pragma omp atomic
            B.killed++;

            int fr = flat_rank_u(residual);
            const Scheme& parent = parents[rng((int)parents.size())];
            Scheme comb = residual_start_from_parent(parent, peeled);
            // comb should equal residual tensor, not matmul. Check by rebuilding.
            Tensor CT; scheme_tensor(comb, CT);
            bool match = true;
            for (int i = 0; i < 16 && match; i++)
                for (int j = 0; j < 16; j++) if (CT.s[i][j] != residual.s[i][j]) match = false;
            if (!match) {
                // fall back to greedy residual decomposition
                comb = greedy_decompose(residual, 80);
                scheme_tensor(comb, CT);
                match = true;
                for (int i = 0; i < 16 && match; i++)
                    for (int j = 0; j < 16; j++) if (CT.s[i][j] != residual.s[i][j]) match = false;
                if (!match) continue;
            }
            reduce_residual_scheme(comb, rng, 60);
            // verify residual again
            scheme_tensor(comb, CT);
            match = true;
            for (int i = 0; i < 16 && match; i++)
                for (int j = 0; j < 16; j++) if (CT.s[i][j] != residual.s[i][j]) match = false;
            if (!match) continue;

            int total = peeled.r + comb.r;
            // Also form the full matmul scheme = peeled + residual decomposition
            Scheme full = peeled;
            for (int i = 0; i < comb.r && full.r < MAXR; i++) {
                full.u[full.r] = comb.u[i];
                full.v[full.r] = comb.v[i];
                full.w[full.r] = comb.w[i];
                full.r++;
            }
            full_reduce(full);
            if (scheme_equals_matmul(full)) {
                std::lock_guard<std::mutex> lk(B.mu);
                if (full.r < B.total_rank) {
                    B.total_rank = full.r;
                    B.residual_rank = comb.r;
                    B.peel_p = peeled.r;
                    B.best444 = full;
                    B.note = "peel_kind_" + std::to_string(kind) + "_flatU_" + std::to_string(fr);
                    save_sch(g_ckdir + "/best_peel.sch", full, B.note);
                    save_json_scheme(g_ckdir + "/best_peel.json", full, B.note);
                    std::cerr << "NEW BEST peel total " << full.r << " p=" << peeled.r
                              << " rem=" << comb.r << " flatU=" << fr << "\n";
                    maybe_hit(full, B.note);
                }
            }

            if (now_sec() >= next_ck) {
                #pragma omp critical
                {
                    if (now_sec() >= next_ck) {
                        checkpoint_peel(B, now_sec() - t0, "peel");
                        next_ck = now_sec() + 60.0;
                    }
                }
            }
        }
    }

    checkpoint_peel(B, now_sec() - t0, "peel_done");

    // Bonus: <3,4,4> search
    std::string s344 = seed_dir + "/rect/alphatensor_344_r38.sch";
    search_344(s344, B, t_end, 34438);

    // Also try peeling a 344-style restriction: not a full 444 scheme by itself.
    checkpoint_peel(B, now_sec() - t0, "done");
    std::cout << "peel best_total " << B.total_rank << " best_344 " << B.best344 << "\n";
    return 0;
}
