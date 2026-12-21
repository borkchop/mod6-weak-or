// Standalone verifier for mod-6 weak-OR witnesses.
// Independent of search.cpp: zeta/Möbius evaluation on the Boolean cube
// for N <= 28, and necklace/bracelet enumeration for cyclic/dihedral
// witnesses at larger N.
//
// Usage:
//   ./verify witness.txt
//   ./verify --tamper witness.txt
//
// Prints VERIFIED or FAIL, and TAMPER_REJECTED under --tamper.

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using u64 = uint64_t;

struct Witness {
    int d = 0;
    int N = 0;
    std::string group = "none";
    // Unrestricted monomial list: mask -> coeff
    std::vector<std::pair<u64, int>> qmon;
    std::vector<std::pair<u64, int>> fmon;
    // Orbit coefficient vectors for cyclic/dihedral (optional)
    std::vector<int> qorb;
    std::vector<int> forb;
    bool orbit_mode = false;
};

static int popcnt(u64 x) { return __builtin_popcountll(x); }

static u64 rotl_n(u64 x, int n, int k) {
    k %= n;
    if (k < 0) k += n;
    u64 mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    x &= mask;
    if (k == 0) return x;
    return ((x << k) | (x >> (n - k))) & mask;
}

static u64 reflect_n(u64 x, int n) {
    u64 y = 0;
    for (int i = 0; i < n; i++)
        if (x & (1ULL << i)) y |= 1ULL << (n - 1 - i);
    return y;
}

static u64 canon_cyclic(u64 x, int n) {
    u64 best = x;
    for (int k = 1; k < n; k++) best = std::min(best, rotl_n(x, n, k));
    return best;
}

static u64 canon_dihedral(u64 x, int n) {
    u64 best = canon_cyclic(x, n);
    u64 r = reflect_n(x, n);
    best = std::min(best, canon_cyclic(r, n));
    return best;
}

static bool parse_witness(const std::string& path, Witness& w, std::string& err) {
    std::ifstream in(path);
    if (!in) {
        err = "cannot open " + path;
        return false;
    }
    std::string line;
    enum { NONE, QO, FO } mode = NONE;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream ss(line);
        std::string tok;
        ss >> tok;
        if (tok == "d") {
            ss >> w.d;
        } else if (tok == "N") {
            ss >> w.N;
        } else if (tok == "group") {
            ss >> w.group;
        } else if (tok == "qorb") {
            w.orbit_mode = true;
            mode = QO;
            int v;
            while (ss >> v) w.qorb.push_back(v);
        } else if (tok == "forb") {
            w.orbit_mode = true;
            mode = FO;
            int v;
            while (ss >> v) w.forb.push_back(v);
        } else if (tok == "q") {
            mode = NONE;
            u64 mask = 0;
            int c, idx;
            // format: q c i1 i2 ... ik     coeff then 0-based indices
            if (!(ss >> c)) continue;
            while (ss >> idx) {
                if (idx < 0 || idx >= 63) {
                    err = "bad q index";
                    return false;
                }
                mask |= 1ULL << idx;
            }
            w.qmon.push_back({mask, c & 1});
        } else if (tok == "F") {
            mode = NONE;
            int c, idx;
            u64 mask = 0;
            if (!(ss >> c)) continue;
            while (ss >> idx) {
                if (idx < 0 || idx >= 63) {
                    err = "bad F index";
                    return false;
                }
                mask |= 1ULL << idx;
            }
            int cc = c % 3;
            if (cc < 0) cc += 3;
            w.fmon.push_back({mask, cc});
        } else if (mode == QO) {
            // continuation line of orbit coeffs
            std::istringstream s2(line);
            int v;
            while (s2 >> v) w.qorb.push_back(v);
        } else if (mode == FO) {
            std::istringstream s2(line);
            int v;
            while (s2 >> v) w.forb.push_back(v);
        }
    }
    if (w.d < 1 || w.N < 1 || w.N > 42) {
        err = "bad d/N";
        return false;
    }
    return true;
}

// Build unrestricted coefficient tables from monomial lists, checking degree.
static bool materialize_unrestricted(const Witness& w, std::vector<int>& qtab,
                                    std::vector<int>& ftab, int& maxdeg,
                                    std::string& err) {
    size_t M = 1ULL << w.N;
    qtab.assign(M, 0);
    ftab.assign(M, 0);
    maxdeg = 0;
    auto apply = [&](const std::vector<std::pair<u64, int>>& mons, std::vector<int>& tab,
                     int mod, const char* name) -> bool {
        for (auto [mask, c] : mons) {
            if (mask == 0) {
                err = std::string(name) + " has constant term";
                return false;
            }
            if (mask >= M) {
                err = std::string(name) + " monomial outside N";
                return false;
            }
            int k = popcnt(mask);
            if (k > w.d) {
                err = std::string(name) + " degree exceeds d";
                return false;
            }
            maxdeg = std::max(maxdeg, k);
            tab[mask] = (tab[mask] + c) % mod;
        }
        return true;
    };
    if (!apply(w.qmon, qtab, 2, "q")) return false;
    if (!apply(w.fmon, ftab, 3, "F")) return false;
    return true;
}

static void zeta_f2(std::vector<int>& a, int N) {
    size_t M = 1ULL << N;
    for (int i = 0; i < N; i++) {
        size_t bit = 1ULL << i;
        for (size_t m = 0; m < M; m++)
            if (m & bit) a[m] ^= a[m ^ bit];
    }
}

static void zeta_f3(std::vector<int>& a, int N) {
    size_t M = 1ULL << N;
    for (int i = 0; i < N; i++) {
        size_t bit = 1ULL << i;
        for (size_t m = 0; m < M; m++)
            if (m & bit) {
                int v = a[m] + a[m ^ bit];
                if (v >= 3) v -= 3;
                a[m] = v;
            }
    }
}

// Expand orbit coefficients into unrestricted monomials.
static bool expand_orbits(const Witness& w, Witness& out, std::string& err) {
    out = w;
    out.qmon.clear();
    out.fmon.clear();
    out.orbit_mode = false;
    // Enumerate monomials of size 1..d, group by canonical form, assign orbit ids
    // in increasing canonical mask order so the encoding is deterministic.
    std::vector<u64> reps;
    std::vector<u64> monomials;
    std::vector<int> oid;
    auto canon = [&](u64 m) {
        if (w.group == "cyclic") return canon_cyclic(m, w.N);
        if (w.group == "dihedral") return canon_dihedral(m, w.N);
        if (w.group == "palindrome") return std::min(m, reflect_n(m, w.N));
        return m;
    };
    // Collect unique canonical reps
    std::vector<u64> cans;
    std::function<void(int, int, u64)> rec = [&](int start, int left, u64 mask) {
        if (left == 0) {
            monomials.push_back(mask);
            cans.push_back(canon(mask));
            return;
        }
        for (int i = start; i <= w.N - left; i++) rec(i + 1, left - 1, mask | (1ULL << i));
    };
    for (int k = 1; k <= w.d; k++) rec(0, k, 0);
    std::sort(cans.begin(), cans.end());
    cans.erase(std::unique(cans.begin(), cans.end()), cans.end());
    if ((int)w.qorb.size() != (int)cans.size() || (int)w.forb.size() != (int)cans.size()) {
        err = "orbit coefficient length mismatch: got q=" + std::to_string(w.qorb.size()) +
              " F=" + std::to_string(w.forb.size()) + " expected " + std::to_string(cans.size());
        return false;
    }
    auto find_id = [&](u64 c) {
        return (int)(std::lower_bound(cans.begin(), cans.end(), c) - cans.begin());
    };
    for (u64 m : monomials) {
        int id = find_id(canon(m));
        int qc = w.qorb[id] & 1;
        int fc = w.forb[id] % 3;
        if (fc < 0) fc += 3;
        if (qc) out.qmon.push_back({m, qc});
        if (fc) out.fmon.push_back({m, fc});
    }
    return true;
}

struct CheckResult {
    bool ok = false;
    long long checked = 0;
    long long violations = 0;
    u64 first_bad = 0;
    std::string msg;
};

static CheckResult check_full_cube(const Witness& w) {
    CheckResult r;
    std::string err;
    std::vector<int> qtab, ftab;
    int maxdeg = 0;
    if (!materialize_unrestricted(w, qtab, ftab, maxdeg, err)) {
        r.msg = err;
        return r;
    }
    if (qtab[0] != 0 || ftab[0] != 0) {
        r.msg = "nonzero constant term after materialize";
        return r;
    }
    zeta_f2(qtab, w.N);
    zeta_f3(ftab, w.N);
    size_t M = 1ULL << w.N;
    r.checked = (long long)M - 1;
    for (size_t x = 1; x < M; x++) {
        if ((qtab[x] & 1) == 0 && ftab[x] % 3 == 0) {
            if (r.violations == 0) r.first_bad = x;
            r.violations++;
        }
    }
    r.ok = (r.violations == 0);
    r.msg = r.ok ? "full cube" : "common zeros on full cube";
    return r;
}

static void eval_direct(const Witness& w, u64 x, int& q, int& F) {
    q = 0;
    F = 0;
    for (auto [mask, c] : w.qmon)
        if ((x & mask) == mask) q ^= (c & 1);
    for (auto [mask, c] : w.fmon)
        if ((x & mask) == mask) F += c;
    F %= 3;
}

static bool is_necklace(u64 x, int n, bool dihedral) {
    u64 c = dihedral ? canon_dihedral(x, n) : canon_cyclic(x, n);
    return c == x;
}

static long long binom_ll(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long c = 1;
    for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
    return c;
}

static bool fully_symmetric(const Witness& w, std::vector<int>& qa, std::vector<int>& fa) {
    qa.assign(w.d, -1);
    fa.assign(w.d, -1);
    auto apply = [&](const std::vector<std::pair<u64, int>>& mons, std::vector<int>& a) {
        for (auto [mask, c] : mons) {
            int k = popcnt(mask);
            if (k < 1 || k > w.d) return false;
            if (a[k - 1] < 0) a[k - 1] = c;
            else if (a[k - 1] != c) return false;
        }
        return true;
    };
    // Missing degrees are coefficient 0.
    std::vector<int> qtmp(w.d, -1), ftmp(w.d, -1);
    if (!apply(w.qmon, qtmp) || !apply(w.fmon, ftmp)) return false;
    // Every monomial of each degree must appear with the same coefficient.
    // Count expected monomials per degree.
    std::vector<int> qcnt(w.d, 0), fcnt(w.d, 0);
    for (auto [mask, c] : w.qmon) qcnt[popcnt(mask) - 1]++;
    for (auto [mask, c] : w.fmon) fcnt[popcnt(mask) - 1]++;
    for (int k = 1; k <= w.d; k++) {
        long long need = binom_ll(w.N, k);
        int qv = qtmp[k - 1] < 0 ? 0 : qtmp[k - 1];
        int fv = ftmp[k - 1] < 0 ? 0 : ftmp[k - 1];
        if (qv != 0 && qcnt[k - 1] != need) return false;
        if (fv != 0 && fcnt[k - 1] != need) return false;
        if (qv == 0 && qcnt[k - 1] != 0) return false;
        if (fv == 0 && fcnt[k - 1] != 0) return false;
        qa[k - 1] = qv;
        fa[k - 1] = fv;
    }
    return true;
}

static CheckResult check_symmetric_weights(const Witness& w) {
    CheckResult r;
    std::vector<int> qa, fa;
    if (!fully_symmetric(w, qa, fa)) {
        r.msg = "not fully symmetric";
        return r;
    }
    r.checked = w.N;
    for (int wt = 1; wt <= w.N; wt++) {
        int q = 0, F = 0;
        for (int k = 1; k <= w.d; k++) {
            if (qa[k - 1] && (binom_ll(wt, k) & 1)) q ^= 1;
            F += fa[k - 1] * (int)(binom_ll(wt, k) % 3);
        }
        F %= 3;
        if (q == 0 && F == 0) {
            if (r.violations == 0) r.first_bad = (1ULL << wt) - 1;
            r.violations++;
        }
    }
    r.ok = (r.violations == 0);
    r.msg = r.ok ? "symmetric weight enumeration" : "common zeros on weights";
    return r;
}

static CheckResult check_orbits_enum(const Witness& w) {
    CheckResult r;
    bool dih = (w.group == "dihedral");
    bool pal = (w.group == "palindrome");
    if (w.group != "cyclic" && w.group != "dihedral" && w.group != "palindrome") {
        r.msg = "orbit enumeration requires cyclic/dihedral/palindrome group";
        return r;
    }
    // Direct evaluation of every necklace/bracelet. Independent of zeta.
    u64 M = 1ULL << w.N;
    r.checked = 0;
    for (u64 x = 1; x < M; x++) {
        if (pal) {
            if (x != std::min(x, reflect_n(x, w.N))) continue;
        } else if (!is_necklace(x, w.N, dih)) continue;
        r.checked++;
        int q, F;
        eval_direct(w, x, q, F);
        if (q == 0 && F == 0) {
            if (r.violations == 0) r.first_bad = x;
            r.violations++;
            // For a capture claim we still finish counting a sample of failures,
            // but we can stop after a few for speed when rejecting.
            if (r.violations >= 8) break;
        }
    }
    r.ok = (r.violations == 0);
    r.msg = r.ok ? "orbit enumeration" : "common zeros on orbits";
    return r;
}

static Witness tamper(Witness w) {
    if (w.orbit_mode) {
        if (!w.qorb.empty()) w.qorb[0] ^= 1;
        else if (!w.forb.empty()) w.forb[0] = (w.forb[0] + 1) % 3;
    } else {
        if (!w.qmon.empty()) w.qmon[0].second ^= 1;
        else if (!w.fmon.empty()) w.fmon[0].second = (w.fmon[0].second + 1) % 3;
        else {
            // empty witness: inject a constant-zero pair already invalid? add nothing
            w.qmon.push_back({1, 1});
        }
    }
    return w;
}

static int run_check(const Witness& win, bool tamper_mode) {
    Witness w = win;
    std::string err;
    if (w.orbit_mode) {
        Witness expanded;
        if (!expand_orbits(w, expanded, err)) {
            std::cout << "FAIL " << err << "\n";
            return 1;
        }
        w = expanded;
    }
    CheckResult r;
    if (w.N <= 28) r = check_full_cube(w);
    else {
        CheckResult sym = check_symmetric_weights(w);
        if (sym.msg != "not fully symmetric") r = sym;
        else if (w.group == "cyclic" || w.group == "dihedral" || w.group == "palindrome")
            r = check_orbits_enum(w);
        else {
            std::cout << "FAIL unrestricted N>28 requires 2^N scan which is disabled; "
                         "use cyclic/dihedral/palindrome or N<=28\n";
            return 1;
        }
    }
    if (!r.ok) {
        std::cout << "FAIL violations=" << r.violations << " checked=" << r.checked
                  << " first_bad=" << r.first_bad << " " << r.msg << "\n";
        return 1;
    }
    std::cout << "VERIFIED d=" << w.d << " N=" << w.N << " group=" << w.group
              << " checked=" << r.checked << " method=" << r.msg << "\n";
    if (tamper_mode) {
        Witness t = tamper(win);
        Witness tw = t;
        if (tw.orbit_mode) {
            Witness expanded;
            if (!expand_orbits(tw, expanded, err)) {
                std::cout << "TAMPER_REJECTED expand\n";
                return 0;
            }
            tw = expanded;
        }
        CheckResult tr;
        if (tw.N <= 28) tr = check_full_cube(tw);
        else {
            CheckResult sym = check_symmetric_weights(tw);
            if (sym.msg != "not fully symmetric") tr = sym;
            else {
                // Tamper of a large-N witness: hunt a violation on low-weight
                // inputs and a bounded sample. A found violation rejects.
                tr.msg = "tamper sample";
                u64 lim_sample = 0;
                for (int i = 0; i < tw.N; i++) {
                    int q, F;
                    eval_direct(tw, 1ULL << i, q, F);
                    tr.checked++;
                    if (q == 0 && F == 0) {
                        tr.violations++;
                        tr.first_bad = 1ULL << i;
                        break;
                    }
                }
                if (tr.violations == 0) {
                    u64 full = (tw.N == 64) ? ~0ULL : ((1ULL << tw.N) - 1);
                    int q, F;
                    eval_direct(tw, full, q, F);
                    tr.checked++;
                    if (q == 0 && F == 0) {
                        tr.violations++;
                        tr.first_bad = full;
                    }
                }
                if (tr.violations == 0) {
                    // deterministic sample of higher-weight masks
                    for (u64 x = 1; x < 200000 && tr.violations == 0; x++) {
                        u64 mask = (x * 0x9e3779b97f4a7c15ULL) & ((1ULL << tw.N) - 1);
                        if (!mask) continue;
                        int q, F;
                        eval_direct(tw, mask, q, F);
                        tr.checked++;
                        if (q == 0 && F == 0) {
                            tr.violations++;
                            tr.first_bad = mask;
                        }
                    }
                }
                tr.ok = (tr.violations == 0);
                (void)lim_sample;
            }
        }
        if (tr.ok) {
            std::cout << "TAMPER_FAILED tampered witness still verified\n";
            return 1;
        }
        std::cout << "TAMPER_REJECTED violations=" << tr.violations
                  << " first_bad=" << tr.first_bad << "\n";
    }
    return 0;
}

int main(int argc, char** argv) {
    bool tamper_mode = false;
    std::string path;
    for (int i = 1; i < argc; i++) {
        std::string a = argv[i];
        if (a == "--tamper") tamper_mode = true;
        else path = a;
    }
    if (path.empty()) {
        std::cerr << "usage: verify [--tamper] witness.txt\n";
        return 2;
    }
    Witness w;
    std::string err;
    if (!parse_witness(path, w, err)) {
        std::cout << "FAIL " << err << "\n";
        return 1;
    }
    return run_check(w, tamper_mode);
}
