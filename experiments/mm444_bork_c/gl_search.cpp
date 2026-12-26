// Equivariant search for <4,4,4> over GF(2) under GL(4,2) conjugation.
// Build: g++ -O3 -std=c++17 -o gl_search gl_search.cpp
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <random>
#include <string>
#include <vector>

using Term = std::array<uint16_t, 3>;

static int pop16(uint16_t x) { return __builtin_popcount(x); }

struct Mat {
    uint8_t a[4][4];
};

static Mat I4() {
    Mat m{};
    for (int i = 0; i < 4; i++) m.a[i][i] = 1;
    return m;
}

static bool mat_eq(const Mat& A, const Mat& B) {
    return std::memcmp(A.a, B.a, sizeof(A.a)) == 0;
}

static Mat mat_mul(const Mat& A, const Mat& B) {
    Mat C{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) {
            uint8_t s = 0;
            for (int k = 0; k < 4; k++) s ^= A.a[i][k] & B.a[k][j];
            C.a[i][j] = s;
        }
    return C;
}

static Mat mat_T(const Mat& A) {
    Mat C{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) C.a[i][j] = A.a[j][i];
    return C;
}

static Mat mat_inv(const Mat& A) {
    uint8_t M[4][8];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) M[i][j] = A.a[i][j];
        for (int j = 0; j < 4; j++) M[i][4 + j] = (i == j);
    }
    for (int col = 0; col < 4; col++) {
        int piv = -1;
        for (int r = col; r < 4; r++) if (M[r][col]) { piv = r; break; }
        if (piv < 0) {
            std::fprintf(stderr, "singular matrix\n");
            std::exit(2);
        }
        if (piv != col) {
            for (int j = 0; j < 8; j++) std::swap(M[col][j], M[piv][j]);
        }
        for (int r = 0; r < 4; r++) if (r != col && M[r][col]) {
            for (int j = 0; j < 8; j++) M[r][j] ^= M[col][j];
        }
    }
    Mat Inv{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) Inv.a[i][j] = M[i][4 + j];
    return Inv;
}

static uint16_t mat_bits(const Mat& A) {
    uint16_t x = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (A.a[i][j]) x |= uint16_t(1u << (4 * i + j));
    return x;
}

static Mat bits_mat(uint16_t x) {
    Mat A{};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            A.a[i][j] = (x >> (4 * i + j)) & 1;
    return A;
}

static Mat family_gen(const std::string& name, int idx) {
    Mat m{};
    auto set = [&](int r, int c) { m.a[r][c] = 1; };
    if (name == "c7") {
        // diag(companion(x^3+x+1), 1)
        set(0, 2); set(1, 0); set(1, 2); set(2, 1); set(3, 3);
        return m;
    }
    if (name == "klein" || name == "d4") {
        if (idx == 0) { // 0<->1, 2<->3
            set(1, 0); set(0, 1); set(3, 2); set(2, 3);
            return m;
        }
        if (idx == 1) { // 0<->2, 1<->3
            set(2, 0); set(3, 1); set(0, 2); set(1, 3);
            return m;
        }
        // swap coordinates 1 and 2
        set(0, 0); set(2, 1); set(1, 2); set(3, 3);
        return m;
    }
    if (name == "c3a" || name == "c3b") {
        // companion of x^2+x+1 on the first block
        set(0, 1); set(1, 0); set(1, 1);
        if (name == "c3a") {
            set(2, 2); set(3, 3);
        } else {
            set(2, 3); set(3, 2); set(3, 3);
        }
        return m;
    }
    std::fprintf(stderr, "unknown family %s\n", name.c_str());
    std::exit(2);
}

static int family_ngens(const std::string& name) {
    if (name == "klein") return 2;
    if (name == "d4") return 3;
    return 1;
}

struct Action {
    std::vector<Mat> group;
    std::vector<std::vector<uint16_t>> umap;
    std::vector<std::vector<uint16_t>> wmap;
    std::vector<uint16_t> ufix;
    std::vector<uint16_t> wfix;
};

static Action build_action(const std::string& family) {
    Action act;
    act.group.push_back(I4());
    int ng = family_ngens(family);
    bool changed = true;
    while (changed) {
        changed = false;
        size_t n = act.group.size();
        for (size_t i = 0; i < n; i++) {
            for (int g = 0; g < ng; g++) {
                Mat h = mat_mul(act.group[i], family_gen(family, g));
                bool seen = false;
                for (const Mat& old : act.group) if (mat_eq(old, h)) { seen = true; break; }
                if (!seen) { act.group.push_back(h); changed = true; }
            }
        }
    }
    act.umap.assign(act.group.size(), std::vector<uint16_t>(65536));
    act.wmap.assign(act.group.size(), std::vector<uint16_t>(65536));
    for (size_t gi = 0; gi < act.group.size(); gi++) {
        Mat P = act.group[gi];
        Mat Pi = mat_inv(P);
        Mat PT = mat_T(P);
        Mat PiT = mat_T(Pi);
        for (int mask = 0; mask < 65536; mask++) {
            Mat U = bits_mat(uint16_t(mask));
            Mat U2 = mat_mul(mat_mul(PT, U), PiT);
            Mat W2 = mat_mul(mat_mul(Pi, U), P);
            act.umap[gi][mask] = mat_bits(U2);
            act.wmap[gi][mask] = mat_bits(W2);
        }
    }
    for (int mask = 1; mask < 65536; mask++) {
        bool uf = true, wf = true;
        for (size_t gi = 0; gi < act.group.size(); gi++) {
            if (act.umap[gi][mask] != mask) uf = false;
            if (act.wmap[gi][mask] != mask) wf = false;
        }
        if (uf) act.ufix.push_back(uint16_t(mask));
        if (wf) act.wfix.push_back(uint16_t(mask));
    }
    return act;
}

static Term apply_term(const Action& act, const Term& t, size_t gi) {
    return Term{act.umap[gi][t[0]], act.umap[gi][t[1]], act.wmap[gi][t[2]]};
}

static std::vector<Term> expand_cancel(const Action& act, const std::vector<Term>& fixed, const std::vector<Term>& reps) {
    std::vector<Term> raw;
    raw.reserve(fixed.size() + reps.size() * act.group.size());
    for (const Term& t : fixed) raw.push_back(t);
    for (const Term& t : reps) {
        for (size_t gi = 0; gi < act.group.size(); gi++) raw.push_back(apply_term(act, t, gi));
    }
    std::vector<Term> live;
    for (const Term& t : raw) {
        if (!t[0] || !t[1] || !t[2]) continue;
        auto it = std::find(live.begin(), live.end(), t);
        if (it == live.end()) live.push_back(t);
        else live.erase(it);
    }
    return live;
}

static int brent_bad(const std::vector<Term>& terms) {
    int bad = 0;
    for (int ij = 0; ij < 16; ij++) {
        int i = ij >> 2, j = ij & 3;
        for (int kl = 0; kl < 16; kl++) {
            int k = kl >> 2, l = kl & 3;
            for (int ab = 0; ab < 16; ab++) {
                int a = ab >> 2, b = ab & 3;
                int sum = 0;
                for (const Term& t : terms) {
                    if (((t[0] >> ij) & 1) && ((t[1] >> kl) & 1) && ((t[2] >> ab) & 1)) sum ^= 1;
                }
                int want = (j == k && i == a && l == b) ? 1 : 0;
                if (sum != want) bad++;
            }
        }
    }
    return bad;
}

// Solve W given UV. Returns false if inconsistent.
static bool solve_w(const std::vector<std::pair<uint16_t, uint16_t>>& uv, std::vector<Term>& out) {
    int r = int(uv.size());
    if (r > 64) return false;
    std::vector<uint16_t> W(r, 0);
    for (int ab = 0; ab < 16; ab++) {
        int a = ab >> 2, b = ab & 3;
        // 256 equations, r variables packed in low bits, rhs in bit r.
        std::vector<uint64_t> rows;
        rows.reserve(256);
        for (int ij = 0; ij < 16; ij++) {
            int i = ij >> 2, j = ij & 3;
            for (int kl = 0; kl < 16; kl++) {
                int k = kl >> 2, l = kl & 3;
                uint64_t row = 0;
                for (int s = 0; s < r; s++) {
                    if (((uv[s].first >> ij) & 1) && ((uv[s].second >> kl) & 1)) row |= 1ull << s;
                }
                if (j == k && i == a && l == b) row |= 1ull << r;
                rows.push_back(row);
            }
        }
        int rank = 0;
        std::vector<int> piv(r, -1);
        for (int col = 0; col < r; col++) {
            int pivrow = -1;
            for (int rr = rank; rr < int(rows.size()); rr++) if ((rows[rr] >> col) & 1ull) { pivrow = rr; break; }
            if (pivrow < 0) continue;
            std::swap(rows[rank], rows[pivrow]);
            for (int rr = 0; rr < int(rows.size()); rr++) if (rr != rank && ((rows[rr] >> col) & 1ull)) rows[rr] ^= rows[rank];
            piv[col] = rank++;
        }
        for (int rr = rank; rr < int(rows.size()); rr++) if ((rows[rr] >> r) & 1ull) return false;
        uint64_t sol = 0;
        for (int col = 0; col < r; col++) if (piv[col] >= 0 && ((rows[piv[col]] >> r) & 1ull)) sol |= 1ull << col;
        for (int s = 0; s < r; s++) if ((sol >> s) & 1ull) W[s] |= uint16_t(1u << ab);
    }
    out.clear();
    for (int s = 0; s < r; s++) out.push_back(Term{uv[s].first, uv[s].second, W[s]});
    return true;
}

static Term random_fixed(const Action& act, std::mt19937_64& rng) {
    std::uniform_int_distribution<int> du(0, int(act.ufix.size()) - 1);
    std::uniform_int_distribution<int> dw(0, int(act.wfix.size()) - 1);
    return Term{act.ufix[du(rng)], act.ufix[du(rng)], act.wfix[dw(rng)]};
}

static Term random_rep(std::mt19937_64& rng) {
    std::uniform_int_distribution<int> d(1, 65535);
    return Term{uint16_t(d(rng)), uint16_t(d(rng)), uint16_t(d(rng))};
}

static void write_scheme(const std::string& path, const std::vector<Term>& terms) {
    std::ofstream f(path);
    f << "{\n  \"n\": 4, \"m\": 4, \"p\": 4,\n  \"rank\": " << terms.size() << ",\n  \"terms\": [\n";
    for (size_t i = 0; i < terms.size(); i++) {
        f << "    [" << terms[i][0] << ", " << terms[i][1] << ", " << terms[i][2] << "]";
        f << (i + 1 == terms.size() ? "\n" : ",\n");
    }
    f << "  ]\n}\n";
}

int main(int argc, char** argv) {
    std::string family = "c7";
    int n_fixed = 4, n_orbits = 6;
    int trials = 20000, als = 2000, hill = 20000;
    uint64_t seed = 1;
    std::string out = "";
    std::string cert = "";
    std::string check = "";
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        auto need = [&](const char* name) -> const char* {
            if (i + 1 >= argc) { std::fprintf(stderr, "missing value for %s\n", name); std::exit(2); }
            return argv[++i];
        };
        if (a == "--family") family = need("--family");
        else if (a == "--fixed") n_fixed = std::atoi(need("--fixed"));
        else if (a == "--orbits") n_orbits = std::atoi(need("--orbits"));
        else if (a == "--trials") trials = std::atoi(need("--trials"));
        else if (a == "--als") als = std::atoi(need("--als"));
        else if (a == "--hill") hill = std::atoi(need("--hill"));
        else if (a == "--seed") seed = std::strtoull(need("--seed"), nullptr, 10);
        else if (a == "--out") out = need("--out");
        else if (a == "--cert") cert = need("--cert");
        else if (a == "--check") check = need("--check");
        else { std::fprintf(stderr, "unknown arg %s\n", a.c_str()); return 2; }
    }

    if (!check.empty()) {
        std::ifstream in(check);
        if (!in) { std::fprintf(stderr, "cannot open %s\n", check.c_str()); return 2; }
        std::string text((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
        std::vector<Term> terms;
        // Parse integer triples from a JSON terms list.
        const char* p = std::strstr(text.c_str(), "\"terms\"");
        if (!p) { std::fprintf(stderr, "no terms\n"); return 2; }
        std::vector<long> nums;
        for (; *p; p++) {
            if (*p == '-' || (*p >= '0' && *p <= '9')) {
                char* end = nullptr;
                nums.push_back(std::strtol(p, &end, 10));
                p = end - 1;
            }
        }
        if (nums.size() < 3 || nums.size() % 3 != 0) {
            std::fprintf(stderr, "parsed %zu integers after terms\n", nums.size());
            return 2;
        }
        for (size_t i = 0; i < nums.size(); i += 3) {
            terms.push_back(Term{uint16_t(nums[i]), uint16_t(nums[i + 1]), uint16_t(nums[i + 2])});
        }
        int bad = brent_bad(terms);
        std::printf("{\"check\":\"%s\",\"rank\":%zu,\"brent_bad\":%d}\n", check.c_str(), terms.size(), bad);
        return bad == 0 ? 0 : 1;
    }

    Action act = build_action(family);
    std::mt19937_64 rng(seed);
    int best = 4096;
    int best_rank = -1;
    int hits = 0;
    int als_solvable = 0;
    int als_best = 4096;
    std::vector<Term> best_scheme;
    std::vector<Term> hit_scheme;

    auto consider = [&](const std::vector<Term>& scheme) {
        int bad = brent_bad(scheme);
        if (bad < best) {
            best = bad;
            best_rank = int(scheme.size());
            best_scheme = scheme;
        }
        if (bad == 0 && int(scheme.size()) <= 46) {
            hits++;
            hit_scheme = scheme;
        }
        return bad;
    };

    // Random equivariant schemes.
    for (int t = 0; t < trials; t++) {
        std::vector<Term> fixed, reps;
        for (int i = 0; i < n_fixed; i++) fixed.push_back(random_fixed(act, rng));
        for (int i = 0; i < n_orbits; i++) reps.push_back(random_rep(rng));
        consider(expand_cancel(act, fixed, reps));
        if (hits) break;
    }

    // ALS: sample equivariant UV, solve W, accept any Brent solution.
    for (int t = 0; t < als && !hits; t++) {
        std::vector<Term> fixed, reps;
        for (int i = 0; i < n_fixed; i++) {
            Term ft = random_fixed(act, rng);
            ft[2] = 1;
            fixed.push_back(ft);
        }
        for (int i = 0; i < n_orbits; i++) {
            Term rt = random_rep(rng);
            rt[2] = 1;
            reps.push_back(rt);
        }
        std::vector<Term> expanded = expand_cancel(act, fixed, reps);
        // expand_cancel drops W, so rebuild UV expansion without W cancellation dependence.
        std::vector<std::pair<uint16_t, uint16_t>> uv;
        std::vector<Term> raw;
        for (const Term& ft : fixed) raw.push_back(ft);
        for (const Term& rt : reps) for (size_t gi = 0; gi < act.group.size(); gi++) raw.push_back(apply_term(act, rt, gi));
        for (const Term& tm : raw) if (tm[0] && tm[1]) uv.push_back({tm[0], tm[1]});
        if (uv.empty() || uv.size() > 64) continue;
        std::vector<Term> solved;
        if (!solve_w(uv, solved)) continue;
        als_solvable++;
        std::vector<Term> live;
        for (const Term& tm : solved) if (tm[0] && tm[1] && tm[2]) live.push_back(tm);
        // GF(2) cancellation of identical triples.
        std::vector<Term> cancelled;
        for (const Term& tm : live) {
            auto it = std::find(cancelled.begin(), cancelled.end(), tm);
            if (it == cancelled.end()) cancelled.push_back(tm);
            else cancelled.erase(it);
        }
        int bad = brent_bad(cancelled);
        if (bad < als_best) als_best = bad;
        consider(cancelled);
    }

    // Hill climb on representative bits.
    std::vector<Term> cur_fixed, cur_reps;
    for (int i = 0; i < n_fixed; i++) cur_fixed.push_back(random_fixed(act, rng));
    for (int i = 0; i < n_orbits; i++) cur_reps.push_back(random_rep(rng));
    auto cur_scheme = expand_cancel(act, cur_fixed, cur_reps);
    int cur_bad = brent_bad(cur_scheme);
    consider(cur_scheme);
    std::uniform_int_distribution<int> bitd(0, 15);
    std::uniform_real_distribution<double> uni(0.0, 1.0);
    for (int step = 0; step < hill && !hits; step++) {
        auto next_fixed = cur_fixed;
        auto next_reps = cur_reps;
        if (!next_reps.empty() && (next_fixed.empty() || (rng() & 1))) {
            int s = int(rng() % next_reps.size());
            int which = int(rng() % 3);
            next_reps[s][which] ^= uint16_t(1u << bitd(rng));
            if (!next_reps[s][which]) next_reps[s][which] = 1;
        } else if (!next_fixed.empty()) {
            int s = int(rng() % next_fixed.size());
            Term cand = random_fixed(act, rng);
            next_fixed[s] = cand;
        }
        auto scheme = expand_cancel(act, next_fixed, next_reps);
        int bad = brent_bad(scheme);
        double temp = 8.0 * (1.0 - double(step) / std::max(1, hill));
        if (bad <= cur_bad || uni(rng) < std::exp((cur_bad - bad) / std::max(0.5, temp))) {
            cur_fixed.swap(next_fixed);
            cur_reps.swap(next_reps);
            cur_bad = bad;
            cur_scheme.swap(scheme);
            consider(cur_scheme);
        }
    }

    if (hits && !cert.empty()) write_scheme(cert, hit_scheme);

    std::printf(
        "{\"family\":\"%s\",\"group_order\":%zu,\"n_fixed\":%d,\"n_orbits\":%d,"
        "\"u_fixed\":%zu,\"w_fixed\":%zu,\"trials\":%d,\"als\":%d,\"hill\":%d,"
        "\"best_brent_bad\":%d,\"best_rank\":%d,\"als_solvable\":%d,\"als_best_brent_bad\":%d,"
        "\"hits\":%d}\n",
        family.c_str(), act.group.size(), n_fixed, n_orbits,
        act.ufix.size(), act.wfix.size(), trials, als, hill,
        best, best_rank, als_solvable, als_solvable ? als_best : -1, hits
    );
    if (!out.empty()) {
        std::ofstream f(out);
        f << "{\"family\":\"" << family << "\",\"group_order\":" << act.group.size()
          << ",\"n_fixed\":" << n_fixed << ",\"n_orbits\":" << n_orbits
          << ",\"best_brent_bad\":" << best << ",\"best_rank\":" << best_rank
          << ",\"als_solvable\":" << als_solvable << ",\"hits\":" << hits << "}\n";
    }
    return hits ? 0 : 0;
}
