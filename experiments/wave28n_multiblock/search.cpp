// Exact k-block S_{n1} x ... x S_{nk} search for mod-6 weak-OR pairs.
// q over F2, F over F3, both degree <= d, zero constant term.
// Evaluation depends only on block weights, so bad=0 iff every nonempty
// weight type is a non-zero of q or of F.
//
// Build: g++ -O3 -std=c++17 -fopenmp -o search search.cpp

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <numeric>
#include <random>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using Clock = std::chrono::steady_clock;

static int C2[64][64];
static int C3[64][64];

static void init_choose() {
    for (int n = 0; n < 64; n++) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k <= n; k++) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
        for (int k = n + 1; k < 64; k++) {
            C2[n][k] = 0;
            C3[n][k] = 0;
        }
    }
}

struct Mono {
    std::vector<int> e; // exponent in each block
    int deg;
};

struct Problem {
    int k = 0;
    int d = 0;
    std::vector<int> sizes;
    std::vector<Mono> monos;
    std::vector<std::vector<int>> types; // nonempty weight types
    // contrib[t][m]
    std::vector<std::vector<uint8_t>> qbit;
    std::vector<std::vector<uint8_t>> fval;
};

static void rec_monos(int k, int d, const std::vector<int>& sizes, int idx,
                      std::vector<int>& cur, int used, std::vector<Mono>& out) {
    if (idx == k) {
        if (used >= 1 && used <= d) out.push_back({cur, used});
        return;
    }
    int maxe = std::min(sizes[idx], d - used);
    for (int e = 0; e <= maxe; e++) {
        cur[idx] = e;
        rec_monos(k, d, sizes, idx + 1, cur, used + e, out);
    }
}

static void rec_types(int k, const std::vector<int>& sizes, int idx,
                      std::vector<int>& cur, std::vector<std::vector<int>>& out) {
    if (idx == k) {
        int w = 0;
        for (int x : cur) w += x;
        if (w > 0) out.push_back(cur);
        return;
    }
    for (int v = 0; v <= sizes[idx]; v++) {
        cur[idx] = v;
        rec_types(k, sizes, idx + 1, cur, out);
    }
}

static Problem make_problem(const std::vector<int>& sizes, int d) {
    Problem P;
    P.k = (int)sizes.size();
    P.d = d;
    P.sizes = sizes;
    std::vector<int> cur(P.k, 0);
    rec_monos(P.k, d, sizes, 0, cur, 0, P.monos);
    rec_types(P.k, sizes, 0, cur, P.types);
    int T = (int)P.types.size();
    int M = (int)P.monos.size();
    P.qbit.assign(T, std::vector<uint8_t>(M));
    P.fval.assign(T, std::vector<uint8_t>(M));
    for (int t = 0; t < T; t++) {
        for (int m = 0; m < M; m++) {
            int b2 = 1, b3 = 1;
            for (int i = 0; i < P.k; i++) {
                b2 &= C2[P.types[t][i]][P.monos[m].e[i]];
                b3 = (b3 * C3[P.types[t][i]][P.monos[m].e[i]]) % 3;
            }
            P.qbit[t][m] = (uint8_t)b2;
            P.fval[t][m] = (uint8_t)b3;
        }
    }
    return P;
}

static int eval_q(const Problem& P, int t, const std::vector<uint8_t>& qc) {
    int s = 0;
    int M = (int)P.monos.size();
    for (int m = 0; m < M; m++)
        if (qc[m] && P.qbit[t][m]) s ^= 1;
    return s;
}

static int eval_f(const Problem& P, int t, const std::vector<uint8_t>& fc) {
    int s = 0;
    int M = (int)P.monos.size();
    for (int m = 0; m < M; m++)
        s += fc[m] * P.fval[t][m];
    return s % 3;
}

static int count_bad(const Problem& P, const std::vector<uint8_t>& qc,
                     const std::vector<uint8_t>& fc) {
    int bad = 0;
    for (int t = 0; t < (int)P.types.size(); t++) {
        if (eval_q(P, t, qc) == 0 && eval_f(P, t, fc) == 0) bad++;
    }
    return bad;
}

// Backtrack F coefficients so that F is nonzero on every listed zero type.
struct FSearch {
    const Problem& P;
    const std::vector<int>& zeros;
    int M;
    std::vector<uint8_t> fc;
    std::vector<int> partial; // current F value on each zero, partial assignment
    long long nodes = 0;
    long long node_cap;
    bool found = false;
    std::vector<uint8_t> witness;

    FSearch(const Problem& P_, const std::vector<int>& z, long long cap)
        : P(P_), zeros(z), M((int)P_.monos.size()), fc(M, 0),
          partial(z.size(), 0), node_cap(cap) {}

    bool propagate_ok() {
        // If a constraint has all variables assigned and sums to 0, fail.
        // Also: if every remaining contribution is 0, and current sum is 0, fail.
        for (int zi = 0; zi < (int)zeros.size(); zi++) {
            int t = zeros[zi];
            int s = 0;
            bool live = false;
            for (int m = 0; m < M; m++) {
                if (fc[m] == 255) {
                    if (P.fval[t][m]) live = true;
                } else {
                    s += fc[m] * P.fval[t][m];
                }
            }
            s %= 3;
            if (!live && s == 0) return false;
        }
        return true;
    }

    int choose_var() {
        // Prefer a variable that appears in a currently-zero constraint with few free vars.
        int best = -1, best_score = -1;
        std::vector<int> free_in_zero(M, 0);
        std::vector<int> appear(M, 0);
        for (int zi = 0; zi < (int)zeros.size(); zi++) {
            int t = zeros[zi];
            int s = 0, nfree = 0;
            for (int m = 0; m < M; m++) {
                if (fc[m] == 255) {
                    if (P.fval[t][m]) nfree++;
                } else {
                    s += fc[m] * P.fval[t][m];
                }
            }
            s %= 3;
            if (s == 0) {
                for (int m = 0; m < M; m++)
                    if (fc[m] == 255 && P.fval[t][m]) free_in_zero[m]++;
            }
            for (int m = 0; m < M; m++)
                if (fc[m] == 255 && P.fval[t][m]) appear[m]++;
        }
        for (int m = 0; m < M; m++) {
            if (fc[m] != 255) continue;
            int score = free_in_zero[m] * 1000 + appear[m];
            if (score > best_score) {
                best_score = score;
                best = m;
            }
        }
        if (best < 0) {
            for (int m = 0; m < M; m++)
                if (fc[m] == 255) return m;
        }
        return best;
    }

    bool all_assigned() {
        for (int m = 0; m < M; m++)
            if (fc[m] == 255) return false;
        return true;
    }

    bool check_full() {
        for (int zi = 0; zi < (int)zeros.size(); zi++) {
            if (eval_f(P, zeros[zi], fc) == 0) return false;
        }
        return true;
    }

    void dfs() {
        if (found) return;
        if (++nodes > node_cap) return;
        if (!propagate_ok()) return;
        if (all_assigned()) {
            if (check_full()) {
                found = true;
                witness = fc;
            }
            return;
        }
        int m = choose_var();
        if (m < 0) return;
        // Try 1,2,0 — nonzero coefficients first often find witnesses faster.
        static const uint8_t order[3] = {1, 2, 0};
        for (uint8_t v : order) {
            fc[m] = v;
            dfs();
            if (found || nodes > node_cap) {
                fc[m] = 255;
                return;
            }
        }
        fc[m] = 255;
    }

    bool solve() {
        std::fill(fc.begin(), fc.end(), 255);
        dfs();
        return found;
    }
};

static std::vector<int> zero_types(const Problem& P, const std::vector<uint8_t>& qc) {
    std::vector<int> z;
    for (int t = 0; t < (int)P.types.size(); t++)
        if (eval_q(P, t, qc) == 0) z.push_back(t);
    return z;
}

static void print_poly(const char* name, const Problem& P, const std::vector<uint8_t>& c) {
    std::printf("%s", name);
    for (int m = 0; m < (int)P.monos.size(); m++) {
        if (!c[m]) continue;
        std::printf(" +%u*", (unsigned)c[m]);
        for (int i = 0; i < P.k; i++) {
            if (P.monos[m].e[i]) std::printf("e%d_%d", P.monos[m].e[i], i);
        }
        if (P.monos[m].deg == 0) std::printf("1");
    }
    std::printf("\n");
}

static void dump_witness(const Problem& P, const std::vector<uint8_t>& qc,
                         const std::vector<uint8_t>& fc, const char* tag) {
    std::printf("WITNESS %s d=%d sizes=", tag, P.d);
    for (int s : P.sizes) std::printf("%d,", s);
    std::printf(" bad=0\n");
    print_poly("Q", P, qc);
    print_poly("F", P, fc);
    std::printf("QCOEFF");
    for (auto x : qc) std::printf(" %u", (unsigned)x);
    std::printf("\nFCOEFF");
    for (auto x : fc) std::printf(" %u", (unsigned)x);
    std::printf("\nMONOS");
    for (auto& m : P.monos) {
        std::printf(" ");
        for (int i = 0; i < P.k; i++) std::printf("%d%s", m.e[i], i + 1 == P.k ? "" : ":");
    }
    std::printf("\n");
}

enum SearchStatus { SAT, UNSAT, UNKNOWN };

static SearchStatus exhaustive_both(const Problem& P, std::vector<uint8_t>& qc_out,
                                    std::vector<uint8_t>& fc_out, double time_cap) {
    int M = (int)P.monos.size();
    if (M > 12) return UNKNOWN;
    auto t0 = Clock::now();
    long long nq = 1LL << M;
    long long nf = 1;
    for (int i = 0; i < M; i++) nf *= 3;
    std::vector<uint8_t> qc(M), fc(M);
    for (long long qi = 0; qi < nq; qi++) {
        if (std::chrono::duration<double>(Clock::now() - t0).count() > time_cap)
            return UNKNOWN;
        for (int m = 0; m < M; m++) qc[m] = (qi >> m) & 1;
        auto zeros = zero_types(P, qc);
        if (zeros.empty()) {
            // q never zero on nonempty types: F=0 works, but F must have deg<=d;
            // the zero polynomial is allowed. This is a valid weak-OR pair.
            std::fill(fc.begin(), fc.end(), 0);
            qc_out = qc;
            fc_out = fc;
            return SAT;
        }
        for (long long fi = 0; fi < nf; fi++) {
            long long x = fi;
            for (int m = 0; m < M; m++) {
                fc[m] = (uint8_t)(x % 3);
                x /= 3;
            }
            bool ok = true;
            for (int t : zeros) {
                if (eval_f(P, t, fc) == 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                qc_out = qc;
                fc_out = fc;
                return SAT;
            }
        }
    }
    return UNSAT;
}

static SearchStatus enumerate_q_backtrack_f(const Problem& P, std::vector<uint8_t>& qc_out,
                                            std::vector<uint8_t>& fc_out, double time_cap,
                                            long long node_cap) {
    int M = (int)P.monos.size();
    if (M > 22) return UNKNOWN;
    auto t0 = Clock::now();
    long long nq = 1LL << M;
    SearchStatus global = UNSAT;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        std::vector<uint8_t> qc(M), fc;
        SearchStatus local = UNSAT;
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 64)
#endif
        for (long long qi = 0; qi < nq; qi++) {
            if (local == SAT) continue;
            if (std::chrono::duration<double>(Clock::now() - t0).count() > time_cap) {
                local = UNKNOWN;
                continue;
            }
            for (int m = 0; m < M; m++) qc[m] = (qi >> m) & 1;
            auto zeros = zero_types(P, qc);
            if (zeros.empty()) {
                fc.assign(M, 0);
#ifdef _OPENMP
#pragma omp critical
#endif
                {
                    qc_out = qc;
                    fc_out = fc;
                    global = SAT;
                    local = SAT;
                }
                continue;
            }
            FSearch fs(P, zeros, node_cap);
            if (fs.solve()) {
#ifdef _OPENMP
#pragma omp critical
#endif
                {
                    qc_out = qc;
                    fc_out = fs.witness;
                    global = SAT;
                    local = SAT;
                }
            } else if (fs.nodes > node_cap) {
                local = UNKNOWN;
            }
        }
        if (local == UNKNOWN) {
#ifdef _OPENMP
#pragma omp critical
#endif
            if (global != SAT) global = UNKNOWN;
        }
    }
    return global;
}

static int walksat(const Problem& P, std::vector<uint8_t>& qc, std::vector<uint8_t>& fc,
                   int steps, uint64_t seed) {
    int M = (int)P.monos.size();
    int T = (int)P.types.size();
    std::mt19937_64 rng(seed);
    qc.assign(M, 0);
    fc.assign(M, 0);
    for (int m = 0; m < M; m++) {
        qc[m] = (uint8_t)(rng() & 1);
        fc[m] = (uint8_t)(rng() % 3);
    }
    std::vector<uint8_t> qv(T), fv(T);
    auto recompute = [&]() {
        for (int t = 0; t < T; t++) {
            qv[t] = (uint8_t)eval_q(P, t, qc);
            fv[t] = (uint8_t)eval_f(P, t, fc);
        }
    };
    auto collect_bad = [&](std::vector<int>& bad) {
        bad.clear();
        for (int t = 0; t < T; t++)
            if (qv[t] == 0 && fv[t] == 0) bad.push_back(t);
    };
    auto apply_q = [&](int m) {
        qc[m] ^= 1;
        for (int t = 0; t < T; t++)
            if (P.qbit[t][m]) qv[t] ^= 1;
    };
    auto apply_f = [&](int m, uint8_t val) {
        int delta = (int)val - (int)fc[m];
        fc[m] = val;
        if (delta == 0) return;
        for (int t = 0; t < T; t++) {
            int c = P.fval[t][m];
            if (!c) continue;
            int nv = (int)fv[t] + delta * c;
            nv %= 3;
            if (nv < 0) nv += 3;
            fv[t] = (uint8_t)nv;
        }
    };
    recompute();
    std::vector<int> bad;
    collect_bad(bad);
    int best = (int)bad.size();
    std::vector<uint8_t> bq = qc, bf = fc;
    std::uniform_real_distribution<double> U(0, 1);
    for (int step = 0; step < steps && !bad.empty(); step++) {
        int t = bad[rng() % bad.size()];
        struct Move { int which; int m; uint8_t val; };
        std::vector<Move> moves;
        for (int m = 0; m < M; m++) {
            if (P.qbit[t][m]) moves.push_back({0, m, (uint8_t)(qc[m] ^ 1)});
            if (P.fval[t][m]) {
                for (uint8_t v = 0; v < 3; v++)
                    if (v != fc[m]) moves.push_back({1, m, v});
            }
        }
        if (moves.empty()) break;
        Move chosen = moves[rng() % moves.size()];
        if (U(rng) > 0.25) {
            int best_delta = 1e9;
            std::vector<Move> bests;
            int sample = std::min((int)moves.size(), 16);
            int cur_bad = (int)bad.size();
            for (int s = 0; s < sample; s++) {
                Move mv = moves[rng() % moves.size()];
                uint8_t old = 0;
                if (mv.which == 0) apply_q(mv.m);
                else {
                    old = fc[mv.m];
                    apply_f(mv.m, mv.val);
                }
                int nb = 0;
                for (int u = 0; u < T; u++)
                    if (qv[u] == 0 && fv[u] == 0) nb++;
                int delta = nb - cur_bad;
                if (mv.which == 0) apply_q(mv.m);
                else apply_f(mv.m, old);
                if (delta < best_delta) {
                    best_delta = delta;
                    bests.clear();
                    bests.push_back(mv);
                } else if (delta == best_delta) {
                    bests.push_back(mv);
                }
            }
            chosen = bests[rng() % bests.size()];
        }
        if (chosen.which == 0) apply_q(chosen.m);
        else apply_f(chosen.m, chosen.val);
        collect_bad(bad);
        if ((int)bad.size() < best) {
            best = (int)bad.size();
            bq = qc;
            bf = fc;
            if (best == 0) break;
        }
    }
    qc = bq;
    fc = bf;
    recompute();
    return count_bad(P, qc, fc);
}

static void emit_smt(const Problem& P, const char* path) {
    FILE* f = std::fopen(path, "w");
    int M = (int)P.monos.size();
    std::fprintf(f, "(set-logic QF_LIA)\n");
    for (int m = 0; m < M; m++) {
        std::fprintf(f, "(declare-fun q%d () Bool)\n", m);
        std::fprintf(f, "(declare-fun f%d () Int)\n", m);
        std::fprintf(f, "(assert (and (<= 0 f%d) (<= f%d 2)))\n", m, m);
    }
    for (int t = 0; t < (int)P.types.size(); t++) {
        // q(t) = xor of q_m for m with qbit
        std::vector<int> qms, fms;
        for (int m = 0; m < M; m++) {
            if (P.qbit[t][m]) qms.push_back(m);
            if (P.fval[t][m]) fms.push_back(m);
        }
        std::fprintf(f, "(assert (or ");
        if (qms.empty()) std::fprintf(f, "false");
        else if (qms.size() == 1) std::fprintf(f, "q%d", qms[0]);
        else {
            std::fprintf(f, "(xor");
            for (int m : qms) std::fprintf(f, " q%d", m);
            std::fprintf(f, ")");
        }
        std::fprintf(f, " (not (= 0 (mod (+ 0");
        for (int m : fms) {
            int c = P.fval[t][m];
            if (c == 1) std::fprintf(f, " f%d", m);
            else std::fprintf(f, " (* 2 f%d)", m);
        }
        std::fprintf(f, ") 3)))))\n");
    }
    std::fprintf(f, "(check-sat)\n(get-model)\n");
    std::fclose(f);
}

static std::vector<std::vector<int>> compositions(int n, int k, int min_size) {
    std::vector<std::vector<int>> out;
    std::vector<int> cur(k);
    std::function<void(int, int)> rec = [&](int idx, int left) {
        if (idx == k - 1) {
            if (left >= min_size) {
                cur[idx] = left;
                auto v = cur;
                std::sort(v.begin(), v.end(), std::greater<int>());
                if (v == cur) out.push_back(cur); // only nonincreasing to dedup perms
            }
            return;
        }
        int maxv = left - min_size * (k - 1 - idx);
        for (int v = maxv; v >= min_size; v--) {
            cur[idx] = v;
            rec(idx + 1, left - v);
        }
    };
    rec(0, n);
    return out;
}

static const char* status_str(SearchStatus s) {
    if (s == SAT) return "SAT";
    if (s == UNSAT) return "UNSAT";
    return "UNKNOWN";
}

int main(int argc, char** argv) {
    init_choose();
    if (argc < 2) {
        std::fprintf(stderr,
                     "usage:\n"
                     "  %s scan2 d Nmin Nmax\n"
                     "  %s exact sizes... d\n"
                     "  %s walk sizes... d steps seed restarts\n"
                     "  %s smt sizes... d outfile\n"
                     "  %s maxn k d Nmin Nmax min_size\n",
                     argv[0], argv[0], argv[0], argv[0], argv[0]);
        return 1;
    }
    std::string mode = argv[1];
    auto t0 = Clock::now();

    if (mode == "scan2") {
        int d = std::atoi(argv[2]);
        int Nmin = std::atoi(argv[3]);
        int Nmax = std::atoi(argv[4]);
        for (int N = Nmin; N <= Nmax; N++) {
            bool any = false;
            for (int a = 1; a <= N / 2; a++) {
                int b = N - a;
                auto P = make_problem({a, b}, d);
                std::vector<uint8_t> qc, fc;
                SearchStatus st;
                int M = (int)P.monos.size();
                if (M <= 10)
                    st = exhaustive_both(P, qc, fc, 170.0);
                else
                    st = enumerate_q_backtrack_f(P, qc, fc, 170.0, 2000000);
                std::printf("SCAN2 d=%d N=%d split=%d+%d M=%d types=%d %s\n",
                            d, N, a, b, M, (int)P.types.size(), status_str(st));
                std::fflush(stdout);
                if (st == SAT) {
                    dump_witness(P, qc, fc, "scan2");
                    any = true;
                    break;
                }
            }
            std::printf("SCAN2_SUMMARY d=%d N=%d %s\n", d, N, any ? "SAT" : "NO_SAT");
            std::fflush(stdout);
        }
    } else if (mode == "exact") {
        std::vector<int> sizes;
        for (int i = 2; i < argc - 1; i++) sizes.push_back(std::atoi(argv[i]));
        int d = std::atoi(argv[argc - 1]);
        auto P = make_problem(sizes, d);
        std::vector<uint8_t> qc, fc;
        int M = (int)P.monos.size();
        SearchStatus st;
        if (M <= 10) st = exhaustive_both(P, qc, fc, 170.0);
        else st = enumerate_q_backtrack_f(P, qc, fc, 170.0, 5000000);
        std::printf("EXACT d=%d M=%d types=%d sizes=", d, M, (int)P.types.size());
        for (int s : sizes) std::printf("%d,", s);
        std::printf(" %s\n", status_str(st));
        if (st == SAT) dump_witness(P, qc, fc, "exact");
    } else if (mode == "walk") {
        std::vector<int> sizes;
        for (int i = 2; i < argc - 4; i++) sizes.push_back(std::atoi(argv[i]));
        int d = std::atoi(argv[argc - 4]);
        int steps = std::atoi(argv[argc - 3]);
        uint64_t seed = std::strtoull(argv[argc - 2], nullptr, 10);
        int restarts = std::atoi(argv[argc - 1]);
        auto P = make_problem(sizes, d);
        int best = 1e9;
        std::vector<uint8_t> qc, fc, bq, bf;
        for (int r = 0; r < restarts; r++) {
            int bad = walksat(P, qc, fc, steps, seed + 10007 * r);
            if (bad < best) {
                best = bad;
                bq = qc;
                bf = fc;
            }
            if (best == 0) break;
        }
        std::printf("WALK d=%d M=%d types=%d sizes=", d, (int)P.monos.size(),
                    (int)P.types.size());
        for (int s : sizes) std::printf("%d,", s);
        std::printf(" best_bad=%d\n", best);
        if (best == 0) dump_witness(P, bq, bf, "walk");
        else {
            std::printf("BEST_BAD %d\n", best);
        }
    } else if (mode == "smt") {
        std::vector<int> sizes;
        for (int i = 2; i < argc - 2; i++) sizes.push_back(std::atoi(argv[i]));
        int d = std::atoi(argv[argc - 2]);
        const char* out = argv[argc - 1];
        auto P = make_problem(sizes, d);
        emit_smt(P, out);
        std::printf("SMT d=%d M=%d types=%d wrote %s\n", d, (int)P.monos.size(),
                    (int)P.types.size(), out);
    } else if (mode == "maxn") {
        int k = std::atoi(argv[2]);
        int d = std::atoi(argv[3]);
        int Nmin = std::atoi(argv[4]);
        int Nmax = std::atoi(argv[5]);
        int min_size = std::atoi(argv[6]);
        int bestN = 0;
        for (int N = Nmin; N <= Nmax; N++) {
            auto comps = compositions(N, k, min_size);
            bool sat = false;
            bool unk = false;
            for (auto& sizes : comps) {
                auto P = make_problem(sizes, d);
                std::vector<uint8_t> qc, fc;
                int M = (int)P.monos.size();
                SearchStatus st;
                if (M <= 10) st = exhaustive_both(P, qc, fc, 170.0);
                else if (M <= 20) st = enumerate_q_backtrack_f(P, qc, fc, 170.0, 3000000);
                else {
                    // local search only
                    int best = 1e9;
                    for (int r = 0; r < 40 && best; r++)
                        best = walksat(P, qc, fc, 20000, 12345 + r);
                    st = best == 0 ? SAT : UNKNOWN;
                    std::printf("MAXN_WALK d=%d N=%d sizes=", d, N);
                    for (int s : sizes) std::printf("%d,", s);
                    std::printf(" best_bad=%d\n", best);
                }
                std::printf("MAXN d=%d N=%d sizes=", d, N);
                for (int s : sizes) std::printf("%d,", s);
                std::printf(" M=%d %s\n", M, status_str(st));
                std::fflush(stdout);
                if (st == SAT) {
                    dump_witness(P, qc, fc, "maxn");
                    sat = true;
                    break;
                }
                if (st == UNKNOWN) unk = true;
            }
            if (sat) bestN = N;
            std::printf("MAXN_SUMMARY k=%d d=%d N=%d %s\n", k, d, N,
                        sat ? "SAT" : (unk ? "UNKNOWN" : "UNSAT"));
            std::fflush(stdout);
            if (!sat && !unk) {
                // still continue; larger N might theoretically... no, if all splits
                // UNSAT at N, larger N with same k is harder for covering? Not always
                // monotone, so continue.
            }
        }
        std::printf("MAXN_BEST k=%d d=%d bestN=%d\n", k, d, bestN);
    } else if (mode == "sym") {
        int d = std::atoi(argv[2]);
        int Nmax = std::atoi(argv[3]);
        int best = 0;
        for (int N = 1; N <= Nmax; N++) {
            auto P = make_problem({N}, d);
            std::vector<uint8_t> qc, fc;
            auto st = exhaustive_both(P, qc, fc, 30.0);
            if (st == SAT) best = N;
            std::printf("SYM d=%d N=%d %s\n", d, N, status_str(st));
            if (st == SAT) dump_witness(P, qc, fc, "sym");
        }
        std::printf("SYM_BEST d=%d N=%d\n", d, best);
    } else {
        std::fprintf(stderr, "unknown mode\n");
        return 1;
    }
    double sec = std::chrono::duration<double>(Clock::now() - t0).count();
    std::printf("SECONDS %.3f\n", sec);
    return 0;
}
