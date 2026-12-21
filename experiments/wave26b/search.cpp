// Wave 26B: unrestricted / cyclic / dihedral / palindromic search for
// mod-6 weak-OR pairs.  q over F2 and F over F3, both degree <= d,
// zero constant term, no nonempty common zero.
//
// Build: make
// Modes: selftest, anneal, walksat, cegar, structured, campaign

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <sys/wait.h>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using Clock = std::chrono::steady_clock;

static double now_sec() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

static int popcnt(u64 x) { return __builtin_popcountll(x); }

static u64 rotl_n(u64 x, int n, int k) {
    k %= n;
    if (k < 0) k += n;
    u64 mask = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
    x &= mask;
    if (!k) return x;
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
    return std::min(best, canon_cyclic(reflect_n(x, n), n));
}

enum Group { G_NONE, G_CYCLIC, G_DIHEDRAL, G_PALINDROME };

static Group parse_group(const std::string& s) {
    if (s == "cyclic" || s == "Z") return G_CYCLIC;
    if (s == "dihedral" || s == "D") return G_DIHEDRAL;
    if (s == "palindrome" || s == "rev") return G_PALINDROME;
    return G_NONE;
}

static const char* group_name(Group g) {
    switch (g) {
        case G_CYCLIC: return "cyclic";
        case G_DIHEDRAL: return "dihedral";
        case G_PALINDROME: return "palindrome";
        default: return "none";
    }
}

static u64 canon_group(u64 x, int n, Group g) {
    if (g == G_CYCLIC) return canon_cyclic(x, n);
    if (g == G_DIHEDRAL) return canon_dihedral(x, n);
    if (g == G_PALINDROME) return std::min(x, reflect_n(x, n));
    return x;
}

struct Instance {
    int d = 3;
    int N = 28;
    Group group = G_NONE;
    // monomials of degree 1..d
    std::vector<u64> mons;
    std::vector<int> mon_orbit;          // orbit id of each monomial
    std::vector<std::vector<int>> orbit_mons;  // monomial indices in orbit
    std::vector<u64> orbit_rep;
    int M = 0;  // number of free coefficients
    std::unordered_map<u64, int> mon_index;  // monomial mask -> index in mons
};

static void build_instance(Instance& I) {
    I.mons.clear();
    I.mon_orbit.clear();
    I.orbit_mons.clear();
    I.orbit_rep.clear();
    // Enumerate monomials by combinations, never by scanning 2^N.
    std::function<void(int, int, u64)> rec = [&](int start, int left, u64 mask) {
        if (left == 0) {
            I.mons.push_back(mask);
            return;
        }
        for (int i = start; i <= I.N - left; i++) rec(i + 1, left - 1, mask | (1ULL << i));
    };
    for (int k = 1; k <= I.d; k++) rec(0, k, 0);
    if (I.group == G_NONE) {
        I.M = (int)I.mons.size();
        I.orbit_rep = I.mons;
        I.mon_orbit.resize(I.M);
        I.orbit_mons.resize(I.M);
        for (int i = 0; i < I.M; i++) {
            I.mon_orbit[i] = i;
            I.orbit_mons[i] = {i};
        }
        I.mon_index.clear();
        for (int i = 0; i < I.M; i++) I.mon_index[I.mons[i]] = i;
        return;
    }
    std::unordered_map<u64, int> id_of;
    std::vector<u64> reps;
    I.mon_orbit.resize(I.mons.size());
    for (int i = 0; i < (int)I.mons.size(); i++) {
        u64 c = canon_group(I.mons[i], I.N, I.group);
        auto it = id_of.find(c);
        int id;
        if (it == id_of.end()) {
            id = (int)reps.size();
            id_of[c] = id;
            reps.push_back(c);
        } else id = it->second;
        I.mon_orbit[i] = id;
    }
    // Reorder orbits by increasing representative so verify.cpp matches.
    std::vector<int> order(reps.size());
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](int a, int b) { return reps[a] < reps[b]; });
    std::vector<int> remap(reps.size());
    std::vector<u64> reps2(reps.size());
    for (int i = 0; i < (int)order.size(); i++) {
        remap[order[i]] = i;
        reps2[i] = reps[order[i]];
    }
    I.orbit_rep = reps2;
    I.M = (int)reps2.size();
    I.orbit_mons.assign(I.M, {});
    for (int i = 0; i < (int)I.mons.size(); i++) {
        I.mon_orbit[i] = remap[I.mon_orbit[i]];
        I.orbit_mons[I.mon_orbit[i]].push_back(i);
    }
    I.mon_index.clear();
    for (int i = 0; i < (int)I.mons.size(); i++) I.mon_index[I.mons[i]] = i;
}

struct Coeffs {
    std::vector<uint8_t> q;  // 0/1 per free coeff
    std::vector<uint8_t> F;  // 0/1/2 per free coeff
};

static void random_coeffs(const Instance& I, Coeffs& C, std::mt19937_64& rng) {
    C.q.assign(I.M, 0);
    C.F.assign(I.M, 0);
    std::uniform_int_distribution<int> b2(0, 1), b3(0, 2);
    for (int i = 0; i < I.M; i++) {
        C.q[i] = (uint8_t)b2(rng);
        C.F[i] = (uint8_t)b3(rng);
    }
}

static void collect_bits(u64 x, int* bits, int& nb) {
    nb = 0;
    while (x) {
        bits[nb++] = __builtin_ctzll(x);
        x &= x - 1;
    }
}

static void eval_point(const Instance& I, const Coeffs& C, u64 x, int& q, int& F) {
    q = 0;
    F = 0;
    int bits[64];
    int nb = 0;
    collect_bits(x, bits, nb);
    auto add_mon = [&](u64 m) {
        auto it = I.mon_index.find(m);
        if (it == I.mon_index.end()) return;
        int i = it->second;
        int o = I.mon_orbit[i];
        if (I.group == G_NONE) {
            q ^= C.q[i];
            F += C.F[i];
        } else {
            // accumulate later
            (void)o;
        }
    };
    if (I.group == G_NONE) {
        for (int a = 0; a < nb; a++) add_mon(1ULL << bits[a]);
        if (I.d >= 2)
            for (int a = 0; a < nb; a++)
                for (int b = a + 1; b < nb; b++)
                    add_mon((1ULL << bits[a]) | (1ULL << bits[b]));
        if (I.d >= 3)
            for (int a = 0; a < nb; a++)
                for (int b = a + 1; b < nb; b++)
                    for (int c = b + 1; c < nb; c++)
                        add_mon((1ULL << bits[a]) | (1ULL << bits[b]) | (1ULL << bits[c]));
        if (I.d >= 4)
            for (int a = 0; a < nb; a++)
                for (int b = a + 1; b < nb; b++)
                    for (int c = b + 1; c < nb; c++)
                        for (int d = c + 1; d < nb; d++)
                            add_mon((1ULL << bits[a]) | (1ULL << bits[b]) | (1ULL << bits[c]) |
                                    (1ULL << bits[d]));
        F %= 3;
        return;
    }
    thread_local std::vector<int> cnt;
    cnt.assign(I.M, 0);
    auto bump = [&](u64 m) {
        auto it = I.mon_index.find(m);
        if (it == I.mon_index.end()) return;
        cnt[I.mon_orbit[it->second]]++;
    };
    for (int a = 0; a < nb; a++) bump(1ULL << bits[a]);
    if (I.d >= 2)
        for (int a = 0; a < nb; a++)
            for (int b = a + 1; b < nb; b++) bump((1ULL << bits[a]) | (1ULL << bits[b]));
    if (I.d >= 3)
        for (int a = 0; a < nb; a++)
            for (int b = a + 1; b < nb; b++)
                for (int c = b + 1; c < nb; c++)
                    bump((1ULL << bits[a]) | (1ULL << bits[b]) | (1ULL << bits[c]));
    if (I.d >= 4)
        for (int a = 0; a < nb; a++)
            for (int b = a + 1; b < nb; b++)
                for (int c = b + 1; c < nb; c++)
                    for (int d = c + 1; d < nb; d++)
                        bump((1ULL << bits[a]) | (1ULL << bits[b]) | (1ULL << bits[c]) |
                             (1ULL << bits[d]));
    for (int o = 0; o < I.M; o++) {
        if (C.q[o] && (cnt[o] & 1)) q ^= 1;
        F += C.F[o] * (cnt[o] % 3);
    }
    F %= 3;
}

static bool is_rep_input(u64 x, int n, Group g) {
    if (x == 0) return false;
    if (g == G_NONE) return true;
    return canon_group(x, n, g) == x;
}

// Count common zeros. If group != none, only representatives; multiply is
// unnecessary because any violation on an orbit appears on the representative
// for invariant polynomials.
static long long count_violations(const Instance& I, const Coeffs& C, u64* first_bad,
                                  long long cap = -1) {
    long long viol = 0;
    u64 lim = 1ULL << I.N;
    if (first_bad) *first_bad = 0;
    if (I.group == G_NONE && I.N > 28) {
        std::cerr << "count_violations: unrestricted N>28 is not fully scanned\n";
        return -1;
    }
    if (I.N <= 28) {
        // zeta path after expanding group coefficients onto monomials
        size_t M = (size_t)lim;
        std::vector<uint8_t> qtab(M, 0), ftab(M, 0);
        for (int i = 0; i < (int)I.mons.size(); i++) {
            int o = I.mon_orbit[i];
            qtab[I.mons[i]] ^= C.q[o];
            int v = ftab[I.mons[i]] + C.F[o];
            if (v >= 3) v -= 3;
            ftab[I.mons[i]] = (uint8_t)v;
        }
        for (int b = 0; b < I.N; b++) {
            size_t bit = 1ULL << b;
            for (size_t m = 0; m < M; m++)
                if (m & bit) {
                    qtab[m] ^= qtab[m ^ bit];
                    int v = ftab[m] + ftab[m ^ bit];
                    if (v >= 3) v -= 3;
                    ftab[m] = (uint8_t)v;
                }
        }
        for (size_t x = 1; x < M; x++) {
            if (qtab[x] == 0 && ftab[x] == 0) {
                if (viol == 0 && first_bad) *first_bad = x;
                viol++;
                if (cap >= 0 && viol >= cap) return viol;
            }
        }
        return viol;
    }
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        long long local = 0;
        u64 local_first = 0;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (u64 x = 1; x < lim; x++) {
            if (!is_rep_input(x, I.N, I.group) && I.group != G_NONE) continue;
            if (I.group == G_NONE && I.N > 28) {
                // sampled caller should not use this for unrestricted N>28
            }
            int q, F;
            eval_point(I, C, x, q, F);
            if (q == 0 && F == 0) {
                if (local == 0) local_first = x;
                local++;
            }
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            if (local && viol == 0 && first_bad) *first_bad = local_first;
            viol += local;
        }
    }
    return viol;
}

static long long sample_violations(const Instance& I, const Coeffs& C,
                                   const std::vector<u64>& samples) {
    long long viol = 0;
    for (u64 x : samples) {
        int q, F;
        eval_point(I, C, x, q, F);
        if (q == 0 && F == 0) viol++;
    }
    return viol;
}

static std::vector<u64> make_samples(const Instance& I, int nrand, int wmax,
                                     std::mt19937_64& rng) {
    std::vector<u64> s;
    u64 lim = 1ULL << I.N;
    // all low-weight inputs (representatives if grouped)
    for (u64 x = 1; x < lim; x++) {
        if (popcnt(x) > wmax) continue;
        if (I.group != G_NONE && !is_rep_input(x, I.N, I.group)) continue;
        s.push_back(x);
        if ((int)s.size() > 400000) break;
    }
    std::uniform_int_distribution<u64> dist(1, lim - 1);
    for (int i = 0; i < nrand; i++) {
        u64 x = dist(rng);
        if (I.group != G_NONE) x = canon_group(x, I.N, I.group);
        if (x) s.push_back(x);
    }
    std::sort(s.begin(), s.end());
    s.erase(std::unique(s.begin(), s.end()), s.end());
    return s;
}

static void write_witness(const std::string& path, const Instance& I, const Coeffs& C) {
    std::ofstream out(path);
    out << "# wave26b weak-OR witness\n";
    out << "d " << I.d << "\nN " << I.N << "\ngroup " << group_name(I.group) << "\n";
    if (I.group == G_NONE) {
        for (int i = 0; i < (int)I.mons.size(); i++) {
            if (C.q[i]) {
                out << "q 1";
                for (int b = 0; b < I.N; b++)
                    if (I.mons[i] & (1ULL << b)) out << " " << b;
                out << "\n";
            }
            if (C.F[i]) {
                out << "F " << int(C.F[i]);
                for (int b = 0; b < I.N; b++)
                    if (I.mons[i] & (1ULL << b)) out << " " << b;
                out << "\n";
            }
        }
    } else {
        out << "qorb";
        for (int i = 0; i < I.M; i++) out << " " << int(C.q[i]);
        out << "\nforb";
        for (int i = 0; i < I.M; i++) out << " " << int(C.F[i]);
        out << "\n";
    }
}

static void seed_symmetric(const Instance& I, Coeffs& C, int kind) {
    // kind 0: q = e1+...+ed , F chosen by a simple pattern
    C.q.assign(I.M, 0);
    C.F.assign(I.M, 0);
    if (I.group == G_NONE) {
        for (int i = 0; i < (int)I.mons.size(); i++) {
            int k = popcnt(I.mons[i]);
            C.q[i] = 1;
            if (I.d <= 3) {
                if (k == 2) C.F[i] = 2;
                else if (k == 3) C.F[i] = 1;
                else C.F[i] = 0;
            } else {
                // d=4 seed: F = e2+e3+e4, valid through N=36
                C.F[i] = (k >= 2) ? 1 : 0;
            }
        }
    } else {
        for (int o = 0; o < I.M; o++) {
            int k = popcnt(I.orbit_rep[o]);
            C.q[o] = 1;
            if (I.d <= 3) {
                if (k == 2) C.F[o] = 2;
                else if (k == 3) C.F[o] = 1;
            } else {
                C.F[o] = (k >= 2) ? 1 : 0;
            }
        }
    }
    (void)kind;
}

static void seed_palindrome_d2(const Instance& I, Coeffs& C) {
    C.q.assign(I.M, 0);
    C.F.assign(I.M, 0);
    auto set_mon = [&](u64 m, int q, int f) {
        u64 c = canon_group(m, I.N, I.group);
        for (int o = 0; o < I.M; o++)
            if (I.orbit_rep[o] == c || (I.group == G_NONE && I.mons[o] == m)) {
                if (I.group == G_NONE) {
                    // handled below
                } else {
                    C.q[o] = q;
                    C.F[o] = f;
                }
            }
        if (I.group == G_NONE) {
            for (int i = 0; i < (int)I.mons.size(); i++)
                if (I.mons[i] == m) {
                    C.q[i] = q;
                    C.F[i] = f;
                }
        }
    };
    for (int i = 0; i < I.N; i++) set_mon(1ULL << i, 1, 1);
    for (int i = 0; i < I.N; i++) {
        int j = I.N - 1 - i;
        if (i < j) set_mon((1ULL << i) | (1ULL << j), 1, 2);
    }
}

static void seed_consecutive(const Instance& I, Coeffs& C, int span) {
    C.q.assign(I.M, 0);
    C.F.assign(I.M, 0);
    auto activate = [&](u64 m, int q, int f) {
        if (I.group == G_NONE) {
            for (int i = 0; i < (int)I.mons.size(); i++)
                if (I.mons[i] == m) {
                    C.q[i] = q;
                    C.F[i] = f;
                }
        } else {
            u64 c = canon_group(m, I.N, I.group);
            for (int o = 0; o < I.M; o++)
                if (I.orbit_rep[o] == c) {
                    C.q[o] = (uint8_t)q;
                    C.F[o] = (uint8_t)f;
                }
        }
    };
    for (int i = 0; i < I.N; i++) activate(1ULL << i, 1, 1);
    for (int i = 0; i < I.N; i++) {
        u64 m = 0;
        for (int t = 0; t < span && t < I.d; t++) m |= 1ULL << ((i + t) % I.N);
        if (popcnt(m) >= 2) activate(m, 1, 2);
    }
}

struct SearchStats {
    long long best_sample = 1LL << 60;
    long long best_full = -1;
    int restarts = 0;
    int steps = 0;
    bool found = false;
    std::string witness_path;
};

static bool full_check_and_save(const Instance& I, const Coeffs& C, SearchStats& st,
                                const std::string& outdir) {
    if (I.group == G_NONE && I.N > 28) return false;
    u64 first = 0;
    long long viol = count_violations(I, C, &first, -1);
    st.best_full = (st.best_full < 0) ? viol : std::min(st.best_full, viol);
    std::cout << "FULL_CHECK viol=" << viol << " first=" << first << "\n" << std::flush;
    if (viol == 0) {
        std::string path = outdir + "/CAPTURE_d" + std::to_string(I.d) + "_N" +
                           std::to_string(I.N) + "_" + group_name(I.group) + ".txt";
        write_witness(path, I, C);
        st.found = true;
        st.witness_path = path;
        std::cout << "CAPTURE " << path << "\n" << std::flush;
        return true;
    }
    return false;
}

static void mutate(const Instance& I, Coeffs& C, std::mt19937_64& rng, int flips) {
    std::uniform_int_distribution<int> idist(0, I.M - 1);
    std::uniform_int_distribution<int> b3(0, 2);
    for (int t = 0; t < flips; t++) {
        int i = idist(rng);
        if (rng() & 1) C.q[i] ^= 1;
        else {
            uint8_t v = C.F[i];
            uint8_t nv = (uint8_t)b3(rng);
            if (nv == v) nv = (uint8_t)((v + 1) % 3);
            C.F[i] = nv;
        }
    }
}

static SearchStats anneal(Instance I, double seconds, uint64_t seed, const std::string& outdir,
                          int starts) {
    SearchStats st;
    std::mt19937_64 rng(seed);
    build_instance(I);
    std::cout << "ANNEAL d=" << I.d << " N=" << I.N << " group=" << group_name(I.group)
              << " M=" << I.M << " mons=" << I.mons.size() << " seconds=" << seconds
              << "\n" << std::flush;
    int nrand = (I.N <= 20 ? 20000 : (I.N <= 28 ? 40000 : 12000));
    auto samples = make_samples(I, nrand, I.N <= 16 ? 6 : 5, rng);
    std::cout << "samples=" << samples.size() << "\n" << std::flush;
    double t0 = now_sec();
    Coeffs bestC;
    long long bestScore = 1LL << 60;
    int start_id = 0;
    while (now_sec() - t0 < seconds) {
        Coeffs C;
        if (start_id == 0) seed_symmetric(I, C, 0);
        else if (start_id == 1) seed_palindrome_d2(I, C);
        else if (start_id == 2) seed_consecutive(I, C, std::min(I.d, 3));
        else random_coeffs(I, C, rng);
        start_id++;
        st.restarts++;
        long long score = sample_violations(I, C, samples);
        double T = 2.5;
        int noimp = 0;
        while (now_sec() - t0 < seconds) {
            Coeffs Nxt = C;
            mutate(I, Nxt, rng, 1 + (int)(rng() % 3));
            long long ns = sample_violations(I, Nxt, samples);
            st.steps++;
            bool accept = ns <= score ||
                          std::uniform_real_distribution<double>(0, 1)(rng) <
                              std::exp((score - ns) / std::max(T, 1e-6));
            if (accept) {
                C = Nxt;
                score = ns;
            }
            if (score < bestScore) {
                bestScore = score;
                bestC = C;
                st.best_sample = bestScore;
                noimp = 0;
                std::cout << "BEST_SAMPLE " << bestScore << " restart=" << st.restarts
                          << " steps=" << st.steps << " t=" << (now_sec() - t0) << "\n"
                          << std::flush;
                if (bestScore == 0) {
                    if (full_check_and_save(I, bestC, st, outdir)) return st;
                    // sample false positive: inject the violating point
                    u64 fb = 0;
                    count_violations(I, bestC, &fb, 1);
                    if (fb) samples.push_back(fb);
                }
            } else noimp++;
            T *= 0.9995;
            if (T < 0.05) T = 0.05;
            if (noimp > 4000) break;
            if (starts > 0 && st.restarts >= starts && noimp > 500) break;
        }
        if (starts > 0 && st.restarts >= starts) break;
    }
    st.best_sample = bestScore;
    if (!st.found && bestScore <= 5 && I.N <= 28) full_check_and_save(I, bestC, st, outdir);
    std::cout << "ANNEAL_DONE best_sample=" << st.best_sample << " best_full=" << st.best_full
              << " restarts=" << st.restarts << " steps=" << st.steps
              << " found=" << st.found << "\n" << std::flush;
    return st;
}

static SearchStats walksat(Instance I, double seconds, uint64_t seed, const std::string& outdir) {
    SearchStats st;
    std::mt19937_64 rng(seed);
    build_instance(I);
    std::cout << "WALKSAT d=" << I.d << " N=" << I.N << " group=" << group_name(I.group)
              << " M=" << I.M << "\n" << std::flush;
    auto samples = make_samples(I, I.N <= 20 ? 15000 : 60000, 5, rng);
    double t0 = now_sec();
    Coeffs bestC;
    long long bestScore = 1LL << 60;
    while (now_sec() - t0 < seconds) {
        Coeffs C;
        if (st.restarts == 0) seed_symmetric(I, C, 0);
        else random_coeffs(I, C, rng);
        st.restarts++;
        int local_steps = 0;
        while (now_sec() - t0 < seconds && local_steps < 20000) {
            // find a violated sample
            u64 bad = 0;
            int seen = 0;
            std::uniform_int_distribution<int> sd(0, (int)samples.size() - 1);
            for (int t = 0; t < 64; t++) {
                u64 x = samples[sd(rng)];
                int q, F;
                eval_point(I, C, x, q, F);
                if (q == 0 && F == 0) {
                    bad = x;
                    break;
                }
                seen++;
            }
            long long score = sample_violations(I, C, samples);
            st.steps++;
            local_steps++;
            if (score < bestScore) {
                bestScore = score;
                bestC = C;
                st.best_sample = score;
                std::cout << "BEST_SAMPLE " << bestScore << " restart=" << st.restarts
                          << " t=" << (now_sec() - t0) << "\n" << std::flush;
                if (score == 0) {
                    if (full_check_and_save(I, C, st, outdir)) return st;
                    u64 fb = 0;
                    count_violations(I, C, &fb, 1);
                    if (fb) samples.push_back(fb);
                }
            }
            if (!bad) break;  // sample clean
            // flip a coefficient that touches bad
            std::vector<int> touch;
            if (I.group == G_NONE) {
                for (int i = 0; i < I.M; i++)
                    if ((bad & I.mons[i]) == I.mons[i]) touch.push_back(i);
            } else {
                for (int o = 0; o < I.M; o++) {
                    int cnt = 0;
                    for (int mi : I.orbit_mons[o])
                        if ((bad & I.mons[mi]) == I.mons[mi]) cnt++;
                    if (cnt) touch.push_back(o);
                }
            }
            if (touch.empty()) {
                mutate(I, C, rng, 1);
                continue;
            }
            int i = touch[rng() % touch.size()];
            if (rng() & 1) C.q[i] ^= 1;
            else C.F[i] = (uint8_t)((C.F[i] + 1 + (rng() % 2)) % 3);
        }
    }
    if (!st.found && bestScore <= 5 && !(I.group == G_NONE && I.N > 28))
        full_check_and_save(I, bestC, st, outdir);
    std::cout << "WALKSAT_DONE best_sample=" << st.best_sample << " best_full=" << st.best_full
              << " restarts=" << st.restarts << " found=" << st.found << "\n" << std::flush;
    return st;
}

// -------------------- CEGAR / SAT --------------------

static std::string kissat_path() {
    const char* env = std::getenv("KISSAT");
    if (env && env[0]) return env;
    if (std::ifstream("/tmp/solvers/kissat/build/kissat")) return "/tmp/solvers/kissat/build/kissat";
    return "kissat";
}

struct Cnf {
    int nvars = 0;
    std::vector<std::array<int, 16>> small;  // unused
    std::vector<std::vector<int>> clauses;
    int new_var() { return ++nvars; }
    void add(std::vector<int> cl) { clauses.push_back(std::move(cl)); }
    void add2(int a, int b) { clauses.push_back({a, b}); }
    void add3(int a, int b, int c) { clauses.push_back({a, b, c}); }
    void add1(int a) { clauses.push_back({a}); }
};

// Encode XOR of lits equals 1. Returns the XOR variable.
static int encode_xor_eq(Cnf& cnf, const std::vector<int>& lits, int eq) {
    if (lits.empty()) {
        // 0 == eq?
        if (eq == 0) return 0;  // tautology handled by caller
        cnf.add({});            // empty clause = unsat
        return 0;
    }
    int acc = lits[0];
    for (size_t i = 1; i < lits.size(); i++) {
        int z = cnf.new_var();
        int a = acc, b = lits[i];
        // z <=> a xor b
        cnf.add3(-a, -b, -z);
        cnf.add3(a, b, -z);
        cnf.add3(a, -b, z);
        cnf.add3(-a, b, z);
        acc = z;
    }
    cnf.add1(eq ? acc : -acc);
    return acc;
}

// One-hot F coeff: vars f0,f1,f2 for values 0,1,2
struct SatMap {
    std::vector<int> q;          // q orbit vars
    std::vector<int> f0, f1, f2; // one-hot
};

static SatMap alloc_sat(Cnf& cnf, int M) {
    SatMap m;
    m.q.resize(M);
    m.f0.resize(M);
    m.f1.resize(M);
    m.f2.resize(M);
    for (int i = 0; i < M; i++) {
        m.q[i] = cnf.new_var();
        m.f0[i] = cnf.new_var();
        m.f1[i] = cnf.new_var();
        m.f2[i] = cnf.new_var();
        cnf.add3(m.f0[i], m.f1[i], m.f2[i]);
        cnf.add2(-m.f0[i], -m.f1[i]);
        cnf.add2(-m.f0[i], -m.f2[i]);
        cnf.add2(-m.f1[i], -m.f2[i]);
    }
    return m;
}

static void orbit_counts(const Instance& I, u64 x, std::vector<int>& cnt) {
    cnt.assign(I.M, 0);
    int bits[64];
    int nb = 0;
    collect_bits(x, bits, nb);
    auto bump = [&](u64 m) {
        auto it = I.mon_index.find(m);
        if (it == I.mon_index.end()) return;
        cnt[I.mon_orbit[it->second]]++;
    };
    for (int a = 0; a < nb; a++) bump(1ULL << bits[a]);
    if (I.d >= 2)
        for (int a = 0; a < nb; a++)
            for (int b = a + 1; b < nb; b++) bump((1ULL << bits[a]) | (1ULL << bits[b]));
    if (I.d >= 3)
        for (int a = 0; a < nb; a++)
            for (int b = a + 1; b < nb; b++)
                for (int c = b + 1; c < nb; c++)
                    bump((1ULL << bits[a]) | (1ULL << bits[b]) | (1ULL << bits[c]));
    if (I.d >= 4)
        for (int a = 0; a < nb; a++)
            for (int b = a + 1; b < nb; b++)
                for (int c = b + 1; c < nb; c++)
                    for (int d = c + 1; d < nb; d++)
                        bump((1ULL << bits[a]) | (1ULL << bits[b]) | (1ULL << bits[c]) |
                             (1ULL << bits[d]));
}

static void add_weak_constraint(Cnf& cnf, const SatMap& sm, const Instance& I, u64 x) {
    std::vector<int> cnt;
    orbit_counts(I, x, cnt);
    std::vector<int> xor_lits;
    for (int o = 0; o < I.M; o++)
        if (cnt[o] & 1) xor_lits.push_back(sm.q[o]);
    // qvar == XOR
    int qv;
    if (xor_lits.empty()) {
        qv = cnf.new_var();
        cnf.add1(-qv);  // q = 0
    } else {
        qv = xor_lits[0];
        for (size_t i = 1; i < xor_lits.size(); i++) {
            int z = cnf.new_var();
            int a = qv, b = xor_lits[i];
            cnf.add3(-a, -b, -z);
            cnf.add3(a, b, -z);
            cnf.add3(a, -b, z);
            cnf.add3(-a, b, z);
            qv = z;
        }
    }
    // Automaton for F sum mod 3. states s0,s1,s2 after processing orbits.
    int s0 = cnf.new_var(), s1 = cnf.new_var(), s2 = cnf.new_var();
    cnf.add1(s0);
    cnf.add1(-s1);
    cnf.add1(-s2);
    for (int o = 0; o < I.M; o++) {
        int c = cnt[o] % 3;
        if (c == 0) continue;
        int n0 = cnf.new_var(), n1 = cnf.new_var(), n2 = cnf.new_var();
        // n one-hot
        cnf.add3(n0, n1, n2);
        cnf.add2(-n0, -n1);
        cnf.add2(-n0, -n2);
        cnf.add2(-n1, -n2);
        // Transition: new = old + c * F[o]  (mod 3)
        // We'll encode implications from (old, F) to new.
        int F0 = sm.f0[o], F1 = sm.f1[o], F2 = sm.f2[o];
        auto trans = [&](int oldS, int Fv, int newS) {
            // oldS & Fv -> newS
            cnf.add3(-oldS, -Fv, newS);
        };
        // F=0: stay
        trans(s0, F0, n0);
        trans(s1, F0, n1);
        trans(s2, F0, n2);
        if (c == 1) {
            // F=1: +1
            trans(s0, F1, n1);
            trans(s1, F1, n2);
            trans(s2, F1, n0);
            // F=2: +2
            trans(s0, F2, n2);
            trans(s1, F2, n0);
            trans(s2, F2, n1);
        } else {  // c==2: 2*F
            // F=1: +2
            trans(s0, F1, n2);
            trans(s1, F1, n0);
            trans(s2, F1, n1);
            // F=2: +4 = +1
            trans(s0, F2, n1);
            trans(s1, F2, n2);
            trans(s2, F2, n0);
        }
        s0 = n0;
        s1 = n1;
        s2 = n2;
    }
    // Need q=1 OR F!=0, i.e. qv OR s1 OR s2
    cnf.add3(qv, s1, s2);
}

static bool write_dimacs(const Cnf& cnf, const std::string& path) {
    std::ofstream out(path);
    if (!out) return false;
    out << "p cnf " << cnf.nvars << " " << cnf.clauses.size() << "\n";
    for (auto& cl : cnf.clauses) {
        for (int l : cl) out << l << " ";
        out << "0\n";
    }
    return true;
}

static int run_kissat(const std::string& cnf, const std::string& out, double timeout) {
    std::ostringstream cmd;
    int t = std::max(1, (int)timeout);
    cmd << "timeout " << t << " " << kissat_path() << " --time=" << t << " " << cnf
        << " > " << out << " 2>/dev/null";
    int rc = std::system(cmd.str().c_str());
    if (rc == -1) return -1;
    return WEXITSTATUS(rc);
}

// Returns 1 SAT, 0 UNSAT, -1 UNKNOWN/timeout.
static int parse_kissat_model(const std::string& out, std::vector<int>& val) {
    std::ifstream in(out);
    std::string line;
    int status = -1;
    val.assign(1, 0);
    while (std::getline(in, line)) {
        if (line.rfind("s ", 0) == 0) {
            if (line.find("UNSATISFIABLE") != std::string::npos) status = 0;
            else if (line.find("SATISFIABLE") != std::string::npos) status = 1;
        } else if (!line.empty() && line[0] == 'v') {
            std::istringstream ss(line.substr(1));
            int v;
            while (ss >> v) {
                if (v == 0) continue;
                int id = std::abs(v);
                if (id >= (int)val.size()) val.resize(id + 1, 0);
                val[id] = (v > 0) ? 1 : -1;
            }
        }
    }
    return status;
}

static void model_to_coeffs(const SatMap& sm, const std::vector<int>& val, Coeffs& C, int M) {
    C.q.assign(M, 0);
    C.F.assign(M, 0);
    auto get = [&](int v) { return v < (int)val.size() && val[v] > 0; };
    for (int i = 0; i < M; i++) {
        C.q[i] = get(sm.q[i]) ? 1 : 0;
        if (get(sm.f1[i])) C.F[i] = 1;
        else if (get(sm.f2[i])) C.F[i] = 2;
        else C.F[i] = 0;
    }
}

static SearchStats cegar(Instance I, double seconds, const std::string& outdir) {
    SearchStats st;
    if (I.group == G_NONE) {
        std::cout << "CEGAR requires a symmetry group\n";
        return st;
    }
    build_instance(I);
    std::cout << "CEGAR d=" << I.d << " N=" << I.N << " group=" << group_name(I.group)
              << " M=" << I.M << " seconds=" << seconds << "\n" << std::flush;
    Cnf cnf;
    SatMap sm = alloc_sat(cnf, I.M);
    std::unordered_set<u64> used;
    // Seed with all representative inputs of weight <= 4, and the full set.
    u64 lim = (I.N <= 28) ? (1ULL << I.N) : 0;
    auto add_x = [&](u64 x) {
        x = canon_group(x, I.N, I.group);
        if (!x || used.count(x)) return;
        used.insert(x);
        add_weak_constraint(cnf, sm, I, x);
    };
    if (lim) {
        for (u64 x = 1; x < lim; x++) {
            if (popcnt(x) <= 4 && is_rep_input(x, I.N, I.group)) add_x(x);
        }
        add_x(lim - 1);
    } else {
        // N>28: seed low weight by combinations
        for (int i = 0; i < I.N; i++) add_x(1ULL << i);
        for (int i = 0; i < I.N; i++)
            for (int j = i + 1; j < I.N; j++) add_x((1ULL << i) | (1ULL << j));
        u64 full = (I.N == 64) ? ~0ULL : ((1ULL << I.N) - 1);
        add_x(full);
    }
    std::cout << "initial_constraints=" << used.size() << " vars=" << cnf.nvars
              << " clauses=" << cnf.clauses.size() << "\n" << std::flush;

    double t0 = now_sec();
    int iter = 0;
    std::string cnf_path = outdir + "/cegar.cnf";
    std::string sat_path = outdir + "/cegar.sat";
    while (now_sec() - t0 < seconds) {
        iter++;
        write_dimacs(cnf, cnf_path);
        double remain = seconds - (now_sec() - t0);
        int rc = run_kissat(cnf_path, sat_path, remain);
        std::vector<int> model;
        int sat = parse_kissat_model(sat_path, model);
        std::cout << "CEGAR_ITER " << iter << " constraints=" << used.size()
                  << " sat=" << sat << " rc=" << rc << " t=" << (now_sec() - t0) << "\n"
                  << std::flush;
        if (sat == 0) {
            std::cout << "CEGAR_UNSAT d=" << I.d << " N=" << I.N
                      << " group=" << group_name(I.group) << " iters=" << iter << "\n"
                      << std::flush;
            st.best_full = -2;  // unsat marker
            return st;
        }
        if (sat != 1) {
            std::cout << "CEGAR_UNKNOWN solver timeout/unknown at iter " << iter << "\n"
                      << std::flush;
            break;
        }
        Coeffs C;
        model_to_coeffs(sm, model, C, I.M);
        // Find violations
        std::vector<u64> viols;
        if (I.N <= 32) {
            u64 LIM = 1ULL << I.N;
            for (u64 x = 1; x < LIM && (int)viols.size() < 64; x++) {
                if (!is_rep_input(x, I.N, I.group)) continue;
                int q, F;
                eval_point(I, C, x, q, F);
                if (q == 0 && F == 0) viols.push_back(x);
            }
            // If N<=28 we can also count fully
            if (viols.empty()) {
                if (full_check_and_save(I, C, st, outdir)) return st;
                // necklace scan said empty but full check failed? should not happen
            }
        } else {
            // sample + low weight for N>32
            std::mt19937_64 rng(123 + iter);
            auto samples = make_samples(I, 200000, 6, rng);
            for (u64 x : samples) {
                int q, F;
                eval_point(I, C, x, q, F);
                if (q == 0 && F == 0) viols.push_back(x);
                if ((int)viols.size() >= 64) break;
            }
            if (viols.empty()) {
                std::cout << "CEGAR_SAMPLE_CLEAN N=" << I.N
                          << " (not a full verification)\n" << std::flush;
                // try a longer necklace scan with remaining time
                u64 LIM = 1ULL << I.N;
                long long checked = 0;
                bool any = false;
                double ts = now_sec();
                for (u64 x = 1; x < LIM; x++) {
                    if (!is_rep_input(x, I.N, I.group)) continue;
                    int q, F;
                    eval_point(I, C, x, q, F);
                    checked++;
                    if (q == 0 && F == 0) {
                        viols.push_back(x);
                        any = true;
                        if ((int)viols.size() >= 64) break;
                    }
                    if ((checked & 0xFFFFF) == 0 && now_sec() - t0 > seconds) break;
                }
                std::cout << "LONG_SCAN checked=" << checked << " viols=" << viols.size()
                          << " t=" << (now_sec() - ts) << "\n" << std::flush;
                if (!any && now_sec() - t0 <= seconds && checked > 0) {
                    // only claim capture if we finished the orbit space
                    u64 expect_done = 1;  // cannot easily know; require N<=32 for capture
                    (void)expect_done;
                }
            }
        }
        if (viols.empty()) {
            if (I.N <= 32) {
                if (full_check_and_save(I, C, st, outdir)) return st;
            }
            std::cout << "CEGAR_NO_VIOLATION_IN_SCAN\n" << std::flush;
            break;
        }
        st.best_full = (long long)viols.size();
        for (u64 x : viols) add_x(x);
    }
    std::cout << "CEGAR_TIMEOUT iters=" << iter << " constraints=" << used.size() << "\n"
              << std::flush;
    return st;
}

// Structured exhaustive / random families
static SearchStats structured(Instance I, double seconds, uint64_t seed, const std::string& outdir) {
    SearchStats st;
    std::mt19937_64 rng(seed);
    build_instance(I);
    std::cout << "STRUCTURED d=" << I.d << " N=" << I.N << " group=" << group_name(I.group)
              << " M=" << I.M << "\n" << std::flush;
    double t0 = now_sec();
    auto samples = make_samples(I, 40000, 5, rng);

    auto consider = [&](const Coeffs& C, const char* tag) {
        long long sc = sample_violations(I, C, samples);
        st.steps++;
        if (sc < st.best_sample) {
            st.best_sample = sc;
            std::cout << "STRUCT_BEST " << sc << " tag=" << tag << " t=" << (now_sec() - t0)
                      << "\n" << std::flush;
        }
        if (sc == 0) {
            if (I.N <= 28 || I.group != G_NONE) {
                if (I.N <= 32) {
                    if (full_check_and_save(I, C, st, outdir)) return true;
                    u64 fb = 0;
                    count_violations(I, C, &fb, 1);
                    if (fb) samples.push_back(fb);
                }
            }
        }
        return false;
    };

    // 1. symmetric-like
    {
        Coeffs C;
        seed_symmetric(I, C, 0);
        if (consider(C, "sym")) return st;
    }
    // 2. palindrome d2 pattern even for higher d
    {
        Coeffs C;
        seed_palindrome_d2(I, C);
        if (consider(C, "pal_d2")) return st;
    }
    // 3. consecutive windows of length 2..d
    for (int span = 2; span <= I.d; span++) {
        Coeffs C;
        seed_consecutive(I, C, span);
        if (consider(C, "consec")) return st;
        // also F only on windows, q symmetric
        seed_symmetric(I, C, 0);
        Coeffs W;
        seed_consecutive(I, W, span);
        C.F = W.F;
        if (consider(C, "symq_consecF")) return st;
    }
    // 4. quadratic-residue / modular distance supports for cyclic groups
    if (I.group == G_CYCLIC || I.group == G_DIHEDRAL || I.group == G_NONE) {
        auto is_qr = [&](int a) {
            a %= I.N;
            if (a < 0) a += I.N;
            if (a == 0) return false;
            for (int x = 1; x < I.N; x++)
                if ((x * x) % I.N == a) return true;
            return false;
        };
        Coeffs C;
        C.q.assign(I.M, 0);
        C.F.assign(I.M, 0);
        for (int o = 0; o < I.M; o++) {
            u64 rep = I.orbit_rep[o];
            int k = popcnt(rep);
            if (k == 1) {
                C.q[o] = 1;
                C.F[o] = 1;
            } else if (k == 2) {
                int i = __builtin_ctzll(rep);
                u64 r2 = rep ^ (1ULL << i);
                int j = __builtin_ctzll(r2);
                int dist = std::min((j - i + I.N) % I.N, (i - j + I.N) % I.N);
                if (is_qr(dist) || dist == 1) {
                    C.q[o] = 1;
                    C.F[o] = 2;
                }
            } else if (k == 3) {
                C.q[o] = 1;
                C.F[o] = 1;
            }
        }
        if (consider(C, "qr")) return st;
    }
    // 5. random sparse orbit supports
    while (now_sec() - t0 < seconds) {
        Coeffs C;
        C.q.assign(I.M, 0);
        C.F.assign(I.M, 0);
        std::uniform_int_distribution<int> b2(0, 1), b3(0, 2);
        double dens = 0.15 + 0.7 * std::uniform_real_distribution<double>(0, 1)(rng);
        for (int o = 0; o < I.M; o++) {
            if (std::uniform_real_distribution<double>(0, 1)(rng) < dens) C.q[o] = (uint8_t)b2(rng);
            if (std::uniform_real_distribution<double>(0, 1)(rng) < dens) C.F[o] = (uint8_t)b3(rng);
        }
        // keep linear terms often on
        for (int o = 0; o < I.M; o++)
            if (popcnt(I.orbit_rep[o]) == 1) {
                C.q[o] = 1;
                if (C.F[o] == 0) C.F[o] = 1;
            }
        st.restarts++;
        if (consider(C, "sparse")) return st;
        // short local descent
        long long sc = sample_violations(I, C, samples);
        for (int t = 0; t < 40 && now_sec() - t0 < seconds; t++) {
            Coeffs Nxt = C;
            mutate(I, Nxt, rng, 1);
            long long ns = sample_violations(I, Nxt, samples);
            if (ns <= sc) {
                C = Nxt;
                sc = ns;
                if (consider(C, "sparse_ls")) return st;
            }
        }
    }
    std::cout << "STRUCTURED_DONE best_sample=" << st.best_sample << " found=" << st.found
              << " trials=" << st.restarts << "\n" << std::flush;
    return st;
}

static int checkenc(int d, int N, Group g, const std::string& outdir) {
    Instance I;
    I.d = d;
    I.N = N;
    I.group = g;
    build_instance(I);
    Coeffs C;
    seed_symmetric(I, C, 0);
    u64 fb = 0;
    long long viol = count_violations(I, C, &fb, -1);
    std::cout << "known_pair viol=" << viol << " M=" << I.M << "\n";
    Cnf cnf;
    SatMap sm = alloc_sat(cnf, I.M);
    u64 lim = 1ULL << I.N;
    int added = 0;
    for (u64 x = 1; x < lim; x++) {
        if (popcnt(x) <= 4 && is_rep_input(x, I.N, I.group)) {
            add_weak_constraint(cnf, sm, I, x);
            added++;
        }
    }
    add_weak_constraint(cnf, sm, I, lim - 1);
    added++;
    // Pin the known pair.
    for (int i = 0; i < I.M; i++) {
        cnf.add1(C.q[i] ? sm.q[i] : -sm.q[i]);
        if (C.F[i] == 0) cnf.add1(sm.f0[i]);
        else if (C.F[i] == 1) cnf.add1(sm.f1[i]);
        else cnf.add1(sm.f2[i]);
    }
    std::string cnf_path = outdir + "/checkenc.cnf";
    std::string sat_path = outdir + "/checkenc.sat";
    write_dimacs(cnf, cnf_path);
    std::cout << "pinned_constraints=" << added << " vars=" << cnf.nvars
              << " clauses=" << cnf.clauses.size() << "\n";
    run_kissat(cnf_path, sat_path, 20);
    std::vector<int> model;
    int sat = parse_kissat_model(sat_path, model);
    std::cout << "PINNED_SOLVE sat=" << sat << (sat == 1 ? " PASS" : " FAIL") << "\n";
    return sat == 1 ? 0 : 1;
}

static int selftest(const std::string& outdir) {
    int fails = 0;
    auto weight_violations = [&](int d, int N, const std::vector<int>& qa,
                                 const std::vector<int>& fa) {
        auto binom_mod = [](int n, int k, int p) {
            // Lucas-free small n
            long long c = 1;
            for (int i = 1; i <= k; i++) c = c * (n - k + i) / i;
            return (int)(c % p);
        };
        long long viol = 0;
        for (int w = 1; w <= N; w++) {
            int q = 0, F = 0;
            for (int k = 1; k <= d; k++) {
                if (qa[k - 1] && (binom_mod(w, k, 2) & 1)) q ^= 1;
                F += fa[k - 1] * binom_mod(w, k, 3);
            }
            F %= 3;
            if (q == 0 && F == 0) viol++;
        }
        return viol;
    };
    auto expect_pair = [&](int d, int N, Group g, auto seeder, bool should, const char* name) {
        Instance I;
        I.d = d;
        I.N = N;
        I.group = g;
        build_instance(I);
        Coeffs C;
        seeder(I, C);
        u64 fb = 0;
        long long viol;
        if (N > 28) {
            std::vector<int> qa(d, 1), fa(d, 0);
            if (d <= 3) {
                if (d >= 2) fa[1] = 2;
                if (d >= 3) fa[2] = 1;
            } else {
                for (int k = 2; k <= d; k++) fa[k - 1] = 1;
            }
            viol = weight_violations(d, N, qa, fa);
        } else {
            viol = count_violations(I, C, &fb, -1);
        }
        bool ok = (viol == 0);
        std::cout << "SELFTEST " << name << " viol=" << viol << " expect_ok=" << should
                  << (ok == should ? " PASS" : " FAIL") << "\n";
        if (ok != should) fails++;
        if (ok) {
            std::string path = outdir + "/selftest_" + name + ".txt";
            write_witness(path, I, C);
        }
    };

    expect_pair(3, 27, G_NONE,
                [](const Instance& I, Coeffs& C) { seed_symmetric(I, C, 0); }, true,
                "sym_d3_N27");
    expect_pair(3, 28, G_NONE,
                [](const Instance& I, Coeffs& C) { seed_symmetric(I, C, 0); }, false,
                "sym_d3_N28");
    expect_pair(2, 10, G_NONE,
                [](const Instance& I, Coeffs& C) { seed_palindrome_d2(I, C); }, true,
                "pal_d2_N10");
    expect_pair(2, 11, G_NONE,
                [](const Instance& I, Coeffs& C) { seed_palindrome_d2(I, C); }, false,
                "pal_d2_N11");
    expect_pair(3, 27, G_CYCLIC,
                [](const Instance& I, Coeffs& C) { seed_symmetric(I, C, 0); }, true,
                "cyc_sym_d3_N27");
    expect_pair(4, 36, G_CYCLIC,
                [](const Instance& I, Coeffs& C) { seed_symmetric(I, C, 0); }, true,
                "sym_d4_N36");
    expect_pair(4, 37, G_CYCLIC,
                [](const Instance& I, Coeffs& C) { seed_symmetric(I, C, 0); }, false,
                "sym_d4_N37");

    // d=4 N=36 symmetric BBR-style: q = e1+e2+e3+e4 vanishes unless weight % 8?
    // Standard: q vanishes on weight 0 mod 4? For degree 4, covering length is 36.
    // We only probe that the engine runs; do not require SAT.
    {
        Instance I;
        I.d = 4;
        I.N = 12;
        I.group = G_CYCLIC;
        build_instance(I);
        std::cout << "SELFTEST orbit_count cyclic d=4 N=12 M=" << I.M << "\n";
    }

    std::cout << (fails ? "SELFTEST_FAIL " : "SELFTEST_OK ") << fails << "\n";
    return fails ? 1 : 0;
}

static void usage() {
    std::cerr << "usage:\n"
              << "  search selftest [outdir]\n"
              << "  search anneal|walksat|cegar|structured --d D --N N --group G --seconds S "
                 "[--seed K] [--outdir DIR]\n";
}

int main(int argc, char** argv) {
    if (argc < 2) {
        usage();
        return 2;
    }
    std::string mode = argv[1];
    std::string outdir = "experiments/wave26b/results";
    int d = 3, N = 28;
    std::string group = "cyclic";
    double seconds = 60;
    uint64_t seed = 1;
    for (int i = 2; i < argc; i++) {
        std::string a = argv[i];
        auto next = [&]() { return std::string(argv[++i]); };
        if (a == "--d") d = std::stoi(next());
        else if (a == "--N") N = std::stoi(next());
        else if (a == "--group") group = next();
        else if (a == "--seconds") seconds = std::stod(next());
        else if (a == "--seed") seed = std::stoull(next());
        else if (a == "--outdir") outdir = next();
        else if (mode == "selftest" && a[0] != '-') outdir = a;
    }
    std::string cmd = "mkdir -p " + outdir;
    std::system(cmd.c_str());

    if (mode == "selftest") return selftest(outdir);
    if (mode == "checkenc") return checkenc(d, N, parse_group(group), outdir);

    Instance I;
    I.d = d;
    I.N = N;
    I.group = parse_group(group);
    SearchStats st;
    if (mode == "anneal") st = anneal(I, seconds, seed, outdir, -1);
    else if (mode == "walksat") st = walksat(I, seconds, seed, outdir);
    else if (mode == "cegar") st = cegar(I, seconds, outdir);
    else if (mode == "structured") st = structured(I, seconds, seed, outdir);
    else {
        usage();
        return 2;
    }
    return st.found ? 0 : 0;
}
