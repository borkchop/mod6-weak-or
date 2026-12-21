// Standalone verifier for Wave 43B Z/6Z matching-vector families.
// Reloads raw vectors, checks every ordered inner product modulo 6,
// rejects a one-coordinate tamper, and prints the required verdict lines.

#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

struct Family {
    std::string path;
    int m = 0;
    int M = 0;
    std::vector<std::vector<int>> U;
    std::vector<std::vector<int>> V;
};

static bool load_family(const std::string& path, Family& F) {
    std::ifstream in(path);
    if (!in) return false;
    F.path = path;
    if (!(in >> F.m >> F.M)) return false;
    if (F.m <= 0 || F.M <= 0) return false;
    F.U.assign(F.M, std::vector<int>(F.m));
    F.V.assign(F.M, std::vector<int>(F.m));
    for (int i = 0; i < F.M; ++i) {
        for (int t = 0; t < F.m; ++t) {
            if (!(in >> F.U[i][t])) return false;
            if (F.U[i][t] < 0 || F.U[i][t] > 5) return false;
        }
        for (int t = 0; t < F.m; ++t) {
            if (!(in >> F.V[i][t])) return false;
            if (F.V[i][t] < 0 || F.V[i][t] > 5) return false;
        }
    }
    return true;
}

static int ip_mod6(const std::vector<int>& u, const std::vector<int>& v) {
    long long s = 0;
    for (size_t t = 0; t < u.size(); ++t) s += 1LL * u[t] * v[t];
    int r = (int)(s % 6);
    if (r < 0) r += 6;
    return r;
}

static bool is_matching(const Family& F, std::string& err) {
    for (int i = 0; i < F.M; ++i) {
        int d = ip_mod6(F.U[i], F.V[i]);
        if (d != 0) {
            err = "diagonal nonzero at " + std::to_string(i);
            return false;
        }
        for (int j = 0; j < F.M; ++j) {
            if (i == j) continue;
            int p = ip_mod6(F.U[i], F.V[j]);
            if (p == 0) {
                err = "off-diagonal zero at (" + std::to_string(i) + "," +
                      std::to_string(j) + ")";
                return false;
            }
        }
    }
    return true;
}

static bool tamper_rejected(Family F) {
    // Flip one coordinate of the first left vector.
    F.U[0][0] = (F.U[0][0] + 1) % 6;
    std::string err;
    return !is_matching(F, err);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: verify family.txt [family.txt ...]\n";
        return 2;
    }
    int ok = 0;
    int tamper_ok = 0;
    int n = argc - 1;
    bool any_asym_candidate = false;
    for (int a = 1; a < argc; ++a) {
        Family F;
        if (!load_family(argv[a], F)) {
            std::cerr << "LOAD_FAIL " << argv[a] << "\n";
            return 1;
        }
        std::string err;
        if (!is_matching(F, err)) {
            std::cerr << "MATCH_FAIL " << argv[a] << " " << err << "\n";
            return 1;
        }
        if (!tamper_rejected(F)) {
            std::cerr << "TAMPER_FAIL " << argv[a] << "\n";
            return 1;
        }
        ++ok;
        ++tamper_ok;
        double log2M = std::log2((double)F.M);
        double csqrt = log2M / std::sqrt((double)F.m);
        double ratio = (double)F.m / (log2M * log2M);
        std::cout << "OK " << argv[a] << " m=" << F.m << " M=" << F.M
                  << " c_sqrt=" << csqrt
                  << " m_over_log2M_sq=" << ratio << "\n";
        // A finite family can exceed the numerical ratio without being a
        // recursive asymptotic construction. The flag below stays no unless
        // a later certificate sets it. Record the finite comparison only.
        if (F.M >= 1024 && csqrt > 0.5 && ratio < 4.0) {
            any_asym_candidate = true;
        }
    }
    std::cout << "VERIFIED " << ok << "/" << n << "\n";
    std::cout << "VERIFIED\n";
    std::cout << "TAMPER_REJECTED " << tamper_ok << "/" << n << "\n";
    std::cout << "TAMPER_REJECTED\n";
    // Asymptotic c > 1/2 requires a verified recursive family whose
    // linearized dimension grows slower than (log M)^2. Finite tables alone
    // do not establish that statement.
    (void)any_asym_candidate;
    std::cout << "ASYMPTOTIC_C_GT_HALF no\n";
    return 0;
}
