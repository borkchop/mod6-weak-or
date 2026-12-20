// Exact / heuristic census of thin degree-<=3 polynomials on F_3^r.
#include "f3cube.hpp"

#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

static void dump_poly(const F3Cube& F, const std::vector<int>& idx, const std::vector<int>& coeff) {
    bool first = true;
    for (size_t i = 0; i < idx.size(); ++i) {
        int c = coeff[i];
        if (!c) continue;
        if (!first) std::printf(" + ");
        first = false;
        if (c != 1) std::printf("%d*", c);
        const auto& m = F.monos[idx[i]];
        bool any = false;
        for (int k = 0; k < F.R; ++k) {
            if (!m.e[k]) continue;
            any = true;
            std::printf("y%d", k + 1);
            if (m.e[k] == 2) std::printf("^2");
        }
        if (!any) std::printf("1");
    }
    if (first) std::printf("0");
}

static void print_zeros(const F3Cube& F, const std::vector<uint8_t>& val) {
    std::printf("zeros:");
    for (int p = 0; p < F.Q; ++p)
        if (!val[p]) {
            std::printf(" (");
            for (int k = 0; k < F.R; ++k)
                std::printf("%d%s", F.pt(p, k), k + 1 == F.R ? "" : ",");
            std::printf(")");
        }
    std::printf("\n");
}

static void families(const F3Cube& F) {
    std::printf("\n=== structured families on F_3^%d ===\n", F.R);
    auto report_val = [&](const char* name, const std::vector<uint8_t>& val) {
        std::printf("family %-42s |Z|=%d fullrank=%d subspaceZ=%d\n", name, F.zeros(val),
                    (int)F.full_rank(val), (int)F.zeros_are_subspace(val));
    };
    std::vector<uint8_t> val(F.Q);
    for (int p = 0; p < F.Q; ++p)
        val[p] = (uint8_t)norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2));
    report_val("N_F27(y1,y2,y3)", val);

    if (F.R >= 4) {
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)F3Cube::mod3(norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2)) + F.pt(p, 3));
        report_val("N+y4", val);
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)F3Cube::mod3(norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2)) +
                                           F.pt(p, 3) * F.pt(p, 3) * F.pt(p, 0));
        report_val("N+y4^2*y1", val);
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)F3Cube::mod3(norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2)) +
                                           F.pt(p, 3) * F.pt(p, 0) * F.pt(p, 1));
        report_val("N+y4*y1*y2", val);
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)F3Cube::mod3(norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2)) +
                                           F.pt(p, 3) * F.pt(p, 0));
        report_val("N+y4*y1", val);
    }
    if (F.R >= 5) {
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)F3Cube::mod3(norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2)) +
                                           F.pt(p, 3) * F.pt(p, 3) * F.pt(p, 4));
        report_val("N(y1,y2,y3)+y4^2*y5", val);
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)F3Cube::mod3(norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2)) +
                                           F.pt(p, 3) * F.pt(p, 4) * F.pt(p, 0));
        report_val("N+y4*y5*y1", val);
        for (int p = 0; p < F.Q; ++p)
            val[p] = (uint8_t)norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2));
        // already reported
        for (int p = 0; p < F.Q; ++p) {
            int n = norm_f27(F.pt(p, 0), F.pt(p, 1), F.pt(p, 2));
            val[p] = (uint8_t)F3Cube::mod3(n + F.pt(p, 3) * F.pt(p, 3) * F.pt(p, 0) +
                                           F.pt(p, 4) * F.pt(p, 1) * F.pt(p, 2));
        }
        report_val("N+y4^2 y1 + y5 y2 y3", val);
    }
}

static void hom_exhaustive(const F3Cube& F) {
    const auto& idx = F.idx_hom;
    int n = (int)idx.size();
    long long total = F3Cube::ipow(3, n);
    std::printf("homogeneous cubic forms on F_3^%d: %d monomials, 3^%d = %lld\n", F.R, n, n, total);
    if (F.R != 4 || n != 20) {
        std::printf("exhaustive homogeneous census only for F_3^4\n");
        return;
    }
    std::vector<uint8_t> contrib(n * F.Q);
    for (int i = 0; i < n; ++i)
        for (int p = 0; p < F.Q; ++p) contrib[i * F.Q + p] = F.em(p, idx[i]);

    std::vector<int> coeff(n, 0);
    std::vector<uint8_t> val(F.Q, 0);
    std::vector<long long> hist(F.Q + 1, 0), hist4(F.Q + 1, 0), hist3(F.Q + 1, 0), hsub(F.Q + 1, 0);
    int minz = F.Q + 1, min4 = F.Q + 1;
    std::vector<int> ex_min, ex_min4;
    long long nonzero = 0, seen = 0;
    const int CUT = 18;

    auto rank_bucket = [&](int z) {
        bool full = F.full_rank(val);
        if (full) {
            hist4[z]++;
            if (z < min4) {
                min4 = z;
                ex_min4 = coeff;
            }
        } else hist3[z]++;
        if (F.zeros_are_subspace(val)) hsub[z]++;
    };

    while (true) {
        int z = 0;
        for (int p = 0; p < F.Q; ++p) z += val[p] == 0;
        hist[z]++;
        bool zp = true;
        for (int c : coeff)
            if (c) zp = false;
        if (!zp) {
            nonzero++;
            if (z < minz) {
                minz = z;
                ex_min = coeff;
            }
            if (z <= CUT) rank_bucket(z);
        }
        ++seen;
        if (seen % 100000000LL == 0) {
            std::printf("  ... %lld / %lld  minz=%d min_fullrank=%d\n", seen, total, minz, min4);
            std::fflush(stdout);
        }
        int pos = 0;
        while (pos < n) {
            int old = coeff[pos];
            if (old < 2) {
                coeff[pos] = old + 1;
                for (int p = 0; p < F.Q; ++p)
                    val[p] = (uint8_t)F3Cube::mod3(val[p] + contrib[pos * F.Q + p]);
                break;
            } else {
                coeff[pos] = 0;
                int dlt = F3Cube::mod3(-old);
                for (int p = 0; p < F.Q; ++p)
                    val[p] = (uint8_t)F3Cube::mod3(val[p] + dlt * contrib[pos * F.Q + p]);
                ++pos;
            }
        }
        if (pos == n) break;
    }

    std::printf("enumerated %lld forms, nonzero %lld\n", seen, nonzero);
    std::printf("zero-count histogram:\n");
    for (int z = 0; z <= F.Q; ++z)
        if (hist[z]) std::printf("  |Z|=%d : %lld\n", z, hist[z]);
    std::printf("min |Z| = %d  example: ", minz);
    dump_poly(F, idx, ex_min);
    std::printf("\nmin full-rank |Z| among |Z|<=%d : %d  example: ", CUT, min4);
    if (!ex_min4.empty()) dump_poly(F, idx, ex_min4);
    std::printf("\n");
    if (!ex_min4.empty()) {
        F.eval_on_idx(idx, ex_min4, val);
        print_zeros(F, val);
    }
    std::printf("thin full-rank histogram:\n");
    for (int z = 0; z <= CUT; ++z)
        if (hist4[z]) std::printf("  fullrank |Z|=%d : %lld\n", z, hist4[z]);
    std::printf("thin rank<=3 histogram:\n");
    for (int z = 0; z <= CUT; ++z)
        if (hist3[z]) std::printf("  rank<=3 |Z|=%d : %lld\n", z, hist3[z]);
    std::printf("thin subspace zero sets:\n");
    for (int z = 0; z <= CUT; ++z)
        if (hsub[z]) std::printf("  subspace |Z|=%d : %lld\n", z, hsub[z]);
}

static uint32_t rng_state = 1;
static uint32_t rnd() {
    rng_state = rng_state * 1664525u + 1013904223u;
    return rng_state;
}

static void local_search(const F3Cube& F, bool homogeneous, int samples, int steps) {
    const auto& idx = homogeneous ? F.idx_hom : F.idx_le3;
    int n = (int)idx.size();
    std::printf("\n=== local search %s deg, %d monomials, %d x %d ===\n",
                homogeneous ? "homogeneous cubic" : "general <=3", n, samples, steps);
    std::vector<uint8_t> contrib(n * F.Q);
    for (int i = 0; i < n; ++i)
        for (int p = 0; p < F.Q; ++p) contrib[i * F.Q + p] = F.em(p, idx[i]);

    int best_any = F.Q + 1, best_full = F.Q + 1;
    std::vector<int> best_any_c, best_full_c;
    std::vector<int> coeff(n);
    std::vector<uint8_t> val(F.Q);

    auto evalc = [&]() {
        for (int p = 0; p < F.Q; ++p) {
            int s = 0;
            for (int i = 0; i < n; ++i) s += coeff[i] * contrib[i * F.Q + p];
            val[p] = (uint8_t)F3Cube::mod3(s);
        }
    };

    for (int s = 0; s < samples; ++s) {
        bool zero = true;
        while (zero) {
            zero = true;
            for (int i = 0; i < n; ++i) {
                coeff[i] = rnd() % 3;
                if (coeff[i]) zero = false;
            }
        }
        evalc();
        int z = F.zeros(val);
        int stall = 0;
        for (int t = 0; t < steps; ++t) {
            int i = rnd() % n;
            int old = coeff[i];
            int neu = (old + 1 + (rnd() % 2)) % 3;
            int dlt = F3Cube::mod3(neu - old);
            for (int p = 0; p < F.Q; ++p)
                val[p] = (uint8_t)F3Cube::mod3(val[p] + dlt * contrib[i * F.Q + p]);
            int z2 = F.zeros(val);
            // Prefer fewer zeros; occasionally accept sideways moves.
            if (z2 < z || (z2 == z && (rnd() % 6 == 0)) || (z2 == z + 3 && (rnd() % 40 == 0))) {
                coeff[i] = neu;
                if (z2 < z) stall = 0;
                z = z2;
            } else {
                int back = F3Cube::mod3(old - neu);
                for (int p = 0; p < F.Q; ++p)
                    val[p] = (uint8_t)F3Cube::mod3(val[p] + back * contrib[i * F.Q + p]);
                stall++;
            }
            if (stall > 80) {
                // random kick
                int j = rnd() % n;
                int o2 = coeff[j];
                int n2 = (o2 + 1) % 3;
                int d2 = F3Cube::mod3(n2 - o2);
                coeff[j] = n2;
                for (int p = 0; p < F.Q; ++p)
                    val[p] = (uint8_t)F3Cube::mod3(val[p] + d2 * contrib[j * F.Q + p]);
                z = F.zeros(val);
                stall = 0;
            }
        }
        evalc();
        z = F.zeros(val);
        bool zp = true;
        for (int c : coeff)
            if (c) zp = false;
        if (zp) continue;
        if (z < best_any) {
            best_any = z;
            best_any_c = coeff;
        }
        if (F.full_rank(val) && z < best_full) {
            best_full = z;
            best_full_c = coeff;
        }
    }
    std::printf("best |Z| any: %d  ", best_any);
    dump_poly(F, idx, best_any_c);
    std::printf("\nbest |Z| full rank: %d  ", best_full);
    if (!best_full_c.empty()) dump_poly(F, idx, best_full_c);
    std::printf("\n");
    if (!best_full_c.empty()) {
        F.eval_on_idx(idx, best_full_c, val);
        print_zeros(F, val);
        std::printf("fullrank=%d subspaceZ=%d\n", (int)F.full_rank(val), (int)F.zeros_are_subspace(val));
    }
}

int main(int argc, char** argv) {
    int R = 4;
    std::string mode = "all";
    int samples = 3000, steps = 600;
    if (argc >= 2) R = std::atoi(argv[1]);
    if (argc >= 3) mode = argv[2];
    if (argc >= 4) samples = std::atoi(argv[3]);
    if (argc >= 5) steps = std::atoi(argv[4]);
    F3Cube F;
    F.init(R);
    std::printf("F_3^%d Q=%d monomials=%d le3=%d hom=%d\n", F.R, F.Q, (int)F.monos.size(),
                (int)F.idx_le3.size(), (int)F.idx_hom.size());
    int nz = 0;
    for (int a = 0; a < 3; ++a)
        for (int b = 0; b < 3; ++b)
            for (int c = 0; c < 3; ++c) nz += norm_f27(a, b, c) == 0;
    std::printf("norm_f27 zeros on F_3^3: %d (expect 1)\n", nz);
    if (nz != 1) return 1;

    families(F);
    if (mode == "families") return 0;
    if (mode == "hom" || (mode == "all" && R == 4)) hom_exhaustive(F);
    if (mode == "search" || mode == "all") {
        local_search(F, true, samples, steps);
        local_search(F, false, samples, steps);
    }
    return 0;
}
