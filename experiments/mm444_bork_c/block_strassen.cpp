// Block-Strassen search for <4,4,4> over GF(2).
// Composes outer and inner rank-7 2x2 schemes, including non-uniform inner
// bases drawn from the full sandwich orbit, then cancels duplicate products
// over GF(2) and applies span-restricted local shortening.
//
// Build: g++ -O3 -std=c++20 -fopenmp -o block_strassen block_strassen.cpp

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using Term2 = std::array<uint8_t, 3>;
using Scheme2 = std::array<Term2, 7>;
using Term4 = std::array<uint16_t, 3>;

static uint8_t t2(uint8_t x) {
    uint8_t y = 0;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            if ((x >> (2 * i + j)) & 1) y |= uint8_t(1 << (2 * j + i));
    return y;
}

struct Mat2 {
    uint8_t a[2][2];
};

static Mat2 mat_from_bits2(uint8_t x) {
    Mat2 M{};
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j) M.a[i][j] = (x >> (2 * i + j)) & 1;
    return M;
}

static uint8_t bits_from_mat2(const Mat2 &M) {
    uint8_t x = 0;
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            if (M.a[i][j]) x |= uint8_t(1 << (2 * i + j));
    return x;
}

static Mat2 mul2(const Mat2 &A, const Mat2 &B) {
    Mat2 C{};
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j) {
            uint8_t s = 0;
            for (int k = 0; k < 2; ++k) s ^= A.a[i][k] & B.a[k][j];
            C.a[i][j] = s;
        }
    return C;
}

static Mat2 transpose2(const Mat2 &A) {
    Mat2 T{};
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j) T.a[i][j] = A.a[j][i];
    return T;
}

static bool invert2(const Mat2 &A, Mat2 &Inv) {
    // brute force 16
    for (int bits = 0; bits < 16; ++bits) {
        Mat2 B = mat_from_bits2(uint8_t(bits));
        Mat2 P = mul2(A, B);
        if (P.a[0][0] == 1 && P.a[0][1] == 0 && P.a[1][0] == 0 && P.a[1][1] == 1) {
            Inv = B;
            return true;
        }
    }
    return false;
}

static std::vector<Mat2> gl2() {
    std::vector<Mat2> out;
    for (int bits = 0; bits < 16; ++bits) {
        Mat2 A = mat_from_bits2(uint8_t(bits));
        Mat2 Inv;
        if (invert2(A, Inv)) out.push_back(A);
    }
    return out;
}

static Term2 sandwich2(Term2 t, const Mat2 &P, const Mat2 &Q, const Mat2 &R) {
    Mat2 Pi, Qi, Ri;
    invert2(P, Pi);
    invert2(Q, Qi);
    invert2(R, Ri);
    Mat2 U = mat_from_bits2(t[0]);
    Mat2 V = mat_from_bits2(t[1]);
    Mat2 W = mat_from_bits2(t[2]);
    Mat2 U2 = mul2(mul2(transpose2(P), U), transpose2(Q));
    Mat2 V2 = mul2(mul2(transpose2(Qi), V), transpose2(R));
    Mat2 W2 = mul2(mul2(Pi, W), Ri);
    return {bits_from_mat2(U2), bits_from_mat2(V2), bits_from_mat2(W2)};
}

static Scheme2 strassen2() {
    // Verified Strassen scheme, 4-bit masks.
    return Scheme2{{
        {9, 9, 9},
        {12, 1, 12},
        {1, 10, 10},
        {8, 5, 5},
        {3, 8, 3},
        {5, 3, 8},
        {10, 12, 1},
    }};
}

static bool brent2_ok(const Scheme2 &S) {
    for (int i = 0; i < 2; ++i)
        for (int j = 0; j < 2; ++j)
            for (int k = 0; k < 2; ++k)
                for (int l = 0; l < 2; ++l)
                    for (int a = 0; a < 2; ++a)
                        for (int b = 0; b < 2; ++b) {
                            int s = 0;
                            for (auto t : S) {
                                s ^= ((t[0] >> (2 * i + j)) & 1) & ((t[1] >> (2 * k + l)) & 1) &
                                     ((t[2] >> (2 * a + b)) & 1);
                            }
                            int want = (j == k && i == a && l == b) ? 1 : 0;
                            if (s != want) return false;
                        }
    return true;
}

static std::vector<Scheme2> orbit2() {
    auto GL = gl2();
    Scheme2 base = strassen2();
    std::set<Scheme2> seen;
    for (const auto &P : GL)
        for (const auto &Q : GL)
            for (const auto &R : GL) {
                Scheme2 S{};
                for (int i = 0; i < 7; ++i) S[i] = sandwich2(base[i], P, Q, R);
                std::sort(S.begin(), S.end());
                if (!brent2_ok(S)) {
                    std::fprintf(stderr, "orbit scheme failed Brent\n");
                    std::exit(2);
                }
                seen.insert(S);
            }
    return std::vector<Scheme2>(seen.begin(), seen.end());
}

// Place a 2-bit block form into a 4x4 mask. block_row/col in {0,1}, inner 4-bit mask.
static uint16_t embed_block_form(uint8_t outer_mask, uint8_t inner_mask) {
    uint16_t out = 0;
    for (int br = 0; br < 2; ++br)
        for (int bc = 0; bc < 2; ++bc) {
            if (((outer_mask >> (2 * br + bc)) & 1) == 0) continue;
            for (int i = 0; i < 2; ++i)
                for (int j = 0; j < 2; ++j) {
                    if (((inner_mask >> (2 * i + j)) & 1) == 0) continue;
                    int r = 2 * br + i;
                    int c = 2 * bc + j;
                    out |= uint16_t(1u << (4 * r + c));
                }
        }
    return out;
}

static std::vector<Term4> compose(const Scheme2 &outer, const Scheme2 *const *inners) {
    std::vector<Term4> terms;
    terms.reserve(49);
    for (int o = 0; o < 7; ++o) {
        const Scheme2 &inn = *inners[o];
        for (int k = 0; k < 7; ++k) {
            uint16_t U = embed_block_form(outer[o][0], inn[k][0]);
            uint16_t V = embed_block_form(outer[o][1], inn[k][1]);
            uint16_t W = embed_block_form(outer[o][2], inn[k][2]);
            terms.push_back({U, V, W});
        }
    }
    return terms;
}

static std::vector<Term4> cancel_gf2(const std::vector<Term4> &terms) {
    std::map<Term4, int> parity;
    std::vector<Term4> order;
    for (auto t : terms) {
        if (!t[0] || !t[1] || !t[2]) continue;
        if (!parity.count(t)) order.push_back(t);
        parity[t] ^= 1;
    }
    std::vector<Term4> out;
    for (auto t : order)
        if (parity[t]) out.push_back(t);
    return out;
}

static int brent4_bad(const std::vector<Term4> &terms) {
    // 4096 equations, packed.
    std::array<uint8_t, 4096> got{};
    for (auto t : terms) {
        uint16_t u = t[0], v = t[1], w = t[2];
        for (int ij = 0; ij < 16; ++ij) {
            if (((u >> ij) & 1) == 0) continue;
            for (int kl = 0; kl < 16; ++kl) {
                if (((v >> kl) & 1) == 0) continue;
                int base = (ij << 8) | (kl << 4);
                for (int ab = 0; ab < 16; ++ab)
                    if ((w >> ab) & 1) got[base | ab] ^= 1;
            }
        }
    }
    int bad = 0;
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            int ij = i * 4 + j;
            for (int k = 0; k < 4; ++k)
                for (int l = 0; l < 4; ++l) {
                    int kl = k * 4 + l;
                    for (int a = 0; a < 4; ++a)
                        for (int b = 0; b < 4; ++b) {
                            int ab = a * 4 + b;
                            int idx = (((ij << 4) | kl) << 4) | ab;
                            int want = (j == k && i == a && l == b) ? 1 : 0;
                            if (got[idx] != want) ++bad;
                        }
                }
        }
    return bad;
}

// Span-restricted shortening: try to replace a small subset by fewer terms
// whose factors lie in the GF(2) spans of the subset factors.
static bool tensor_equal_sum(const std::vector<Term4> &a, const std::vector<Term4> &b) {
    // Compare by Brent residual of a XOR b, ignoring the matmul target: residual 0.
    std::array<uint8_t, 4096> got{};
    auto add = [&](const std::vector<Term4> &terms) {
        for (auto t : terms) {
            for (int ij = 0; ij < 16; ++ij) {
                if (((t[0] >> ij) & 1) == 0) continue;
                for (int kl = 0; kl < 16; ++kl) {
                    if (((t[1] >> kl) & 1) == 0) continue;
                    int base = (ij << 8) | (kl << 4);
                    for (int ab = 0; ab < 16; ++ab)
                        if ((t[2] >> ab) & 1) got[base | ab] ^= 1;
                }
            }
        }
    };
    add(a);
    add(b);
    for (auto x : got)
        if (x) return false;
    return true;
}

static std::vector<uint16_t> span_masks(const std::vector<uint16_t> &gens) {
    std::vector<uint16_t> span{0};
    for (uint16_t g : gens) {
        if (!g) continue;
        size_t n = span.size();
        bool present = false;
        for (uint16_t x : span)
            if (x == g) present = true;
        if (present) continue;
        for (size_t i = 0; i < n; ++i) span.push_back(uint16_t(span[i] ^ g));
        // unique
        std::sort(span.begin(), span.end());
        span.erase(std::unique(span.begin(), span.end()), span.end());
    }
    // drop zero for factor choices later
    return span;
}

static bool shorten_subset(const std::vector<Term4> &subset, std::vector<Term4> &replacement) {
    int r = int(subset.size());
    if (r <= 1) return false;
    std::vector<uint16_t> Ug, Vg, Wg;
    for (auto t : subset) {
        Ug.push_back(t[0]);
        Vg.push_back(t[1]);
        Wg.push_back(t[2]);
    }
    auto Us = span_masks(Ug);
    auto Vs = span_masks(Vg);
    auto Ws = span_masks(Wg);
    // Enumerate candidate rank-1 terms with factors in the spans.
    std::vector<Term4> cand;
    for (uint16_t u : Us) {
        if (!u) continue;
        for (uint16_t v : Vs) {
            if (!v) continue;
            for (uint16_t w : Ws) {
                if (!w) continue;
                cand.push_back({u, v, w});
            }
        }
    }
    // Try every combination of k = 1..r-1 distinct candidates? combinations explode.
    // Instead greedy exact cover via DFS limited to k <= r-1 and cand size modest.
    int target_k_max = r - 1;
    // If candidate list is large, skip.
    if (cand.size() > 400) return false;

    std::vector<Term4> chosen;
    bool found = false;
    // DFS
    std::function<void(int, int)> dfs = [&](int start, int left) {
        if (found) return;
        if (left == 0) {
            if (tensor_equal_sum(chosen, subset)) {
                replacement = chosen;
                found = true;
            }
            return;
        }
        for (int i = start; i < int(cand.size()); ++i) {
            chosen.push_back(cand[i]);
            dfs(i + 1, left - 1);
            chosen.pop_back();
            if (found) return;
        }
    };
    for (int k = 1; k <= target_k_max; ++k) {
        dfs(0, k);
        if (found) return true;
    }
    // Also accept the empty replacement if the subset sums to zero.
    if (tensor_equal_sum({}, subset)) {
        replacement.clear();
        return true;
    }
    return false;
}

static std::vector<Term4> local_shorten(std::vector<Term4> terms, int rounds = 2) {
    terms = cancel_gf2(terms);
    for (int round = 0; round < rounds; ++round) {
        bool changed = false;
        int n = int(terms.size());
        // subsets of size 2,3,4
        for (int sz = 2; sz <= 4 && !changed; ++sz) {
            if (sz == 2) {
                for (int i = 0; i < n && !changed; ++i)
                    for (int j = i + 1; j < n && !changed; ++j) {
                        std::vector<Term4> sub{terms[i], terms[j]};
                        std::vector<Term4> rep;
                        if (shorten_subset(sub, rep) && int(rep.size()) < sz) {
                            std::vector<Term4> next;
                            for (int k = 0; k < n; ++k)
                                if (k != i && k != j) next.push_back(terms[k]);
                            next.insert(next.end(), rep.begin(), rep.end());
                            terms = cancel_gf2(next);
                            changed = true;
                        }
                    }
            } else if (sz == 3) {
                for (int i = 0; i < n && !changed; ++i)
                    for (int j = i + 1; j < n && !changed; ++j)
                        for (int k = j + 1; k < n && !changed; ++k) {
                            std::vector<Term4> sub{terms[i], terms[j], terms[k]};
                            std::vector<Term4> rep;
                            if (shorten_subset(sub, rep) && int(rep.size()) < sz) {
                                std::vector<Term4> next;
                                for (int t = 0; t < n; ++t)
                                    if (t != i && t != j && t != k) next.push_back(terms[t]);
                                next.insert(next.end(), rep.begin(), rep.end());
                                terms = cancel_gf2(next);
                                changed = true;
                            }
                        }
            }
        }
        if (!changed) break;
        n = int(terms.size());
    }
    return terms;
}

static void write_scheme(const std::string &path, const std::vector<Term4> &terms, const std::string &name) {
    std::ofstream out(path);
    out << "{\n  \"name\": \"" << name << "\",\n  \"n\": 4,\n  \"m\": 4,\n  \"p\": 4,\n";
    out << "  \"rank\": " << terms.size() << ",\n  \"field\": \"GF2\",\n  \"convention\": \"standard\",\n";
    out << "  \"terms\": [\n";
    for (size_t i = 0; i < terms.size(); ++i) {
        out << "    [" << terms[i][0] << ", " << terms[i][1] << ", " << terms[i][2] << "]";
        out << (i + 1 == terms.size() ? "\n" : ",\n");
    }
    out << "  ]\n}\n";
}

struct Stats {
    long long tried = 0;
    int best = 999;
    int best_raw = 999;
    long long valid = 0;
    long long invalid = 0;
    std::vector<Term4> best_terms;
};

static void consider(Stats &st, std::vector<Term4> terms, bool do_shorten) {
    auto cancelled = cancel_gf2(terms);
    int raw = int(cancelled.size());
    if (do_shorten) cancelled = local_shorten(cancelled, 1);
    st.tried++;
    if (raw < st.best_raw) st.best_raw = raw;
    // Full Brent is reserved for schemes that actually drop below the
    // Strassen^2 rank. Composition preserves Brent when every inner and
    // outer scheme is a verified 2x2 algorithm, which the orbit builder checks.
    if (int(cancelled.size()) < st.best) {
        int bad = brent4_bad(cancelled);
        if (bad != 0) {
            st.invalid++;
            return;
        }
        st.valid++;
        st.best = int(cancelled.size());
        st.best_terms = cancelled;
    } else {
        st.valid++;
        if (st.best_terms.empty()) st.best_terms = cancelled;
    }
}

int main(int argc, char **argv) {
    std::string outdir = "logs";
    int random_trials = 200000;
    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--out" && i + 1 < argc) outdir = argv[++i];
        else if (a == "--random" && i + 1 < argc) random_trials = std::atoi(argv[++i]);
    }

    auto orbit = orbit2();
    std::printf("orbit_size %zu\n", orbit.size());
    std::fflush(stdout);
    if (orbit.empty()) return 2;

    // Baseline uniform Strassen^2
    {
        Scheme2 outer = strassen2();
        std::sort(outer.begin(), outer.end());
        const Scheme2 *inners[7];
        Scheme2 inn = strassen2();
        for (int i = 0; i < 7; ++i) inners[i] = &inn;
        auto terms = cancel_gf2(compose(outer, inners));
        int bad = brent4_bad(terms);
        std::printf("baseline_strassen2 rank %zu brent_bad %d\n", terms.size(), bad);
        std::fflush(stdout);
        write_scheme(outdir + "/strassen2_r49.json", terms, "strassen2");
    }

    Stats uniform, twofam, threefam, rnd;

    // 1. Exhaustive uniform: every outer, every common inner.
    #pragma omp parallel
    {
        Stats local;
        #pragma omp for schedule(dynamic)
        for (int oi = 0; oi < int(orbit.size()); ++oi) {
            for (int ii = 0; ii < int(orbit.size()); ++ii) {
                const Scheme2 *inners[7];
                for (int k = 0; k < 7; ++k) inners[k] = &orbit[ii];
                consider(local, compose(orbit[oi], inners), false);
            }
        }
        #pragma omp critical
        {
            uniform.tried += local.tried;
            uniform.valid += local.valid;
            uniform.invalid += local.invalid;
            if (local.best < uniform.best) {
                uniform.best = local.best;
                uniform.best_raw = local.best_raw;
                uniform.best_terms = local.best_terms;
            }
            if (local.best_raw < uniform.best_raw) uniform.best_raw = local.best_raw;
        }
    }
    std::printf("uniform tried %lld valid %lld best_rank %d best_raw %d\n",
                uniform.tried, uniform.valid, uniform.best, uniform.best_raw);
    std::fflush(stdout);

    // 2. Exhaustive two-family: outer fixed to each orbit member is too much if nested with
    //    two inners and 2^7 assignments. Do all outers, all pairs of inners, all assignments.
    #pragma omp parallel
    {
        Stats local;
        #pragma omp for schedule(dynamic)
        for (int oi = 0; oi < int(orbit.size()); ++oi) {
            for (int a = 0; a < int(orbit.size()); ++a) {
                for (int b = 0; b < int(orbit.size()); ++b) {
                    if (a == b) continue;
                    for (int mask = 1; mask < 127; ++mask) {  // nonempty proper subset uses b
                        const Scheme2 *inners[7];
                        for (int k = 0; k < 7; ++k) inners[k] = ((mask >> k) & 1) ? &orbit[b] : &orbit[a];
                        consider(local, compose(orbit[oi], inners), false);
                    }
                }
            }
        }
        #pragma omp critical
        {
            twofam.tried += local.tried;
            twofam.valid += local.valid;
            twofam.invalid += local.invalid;
            if (local.best < twofam.best) {
                twofam.best = local.best;
                twofam.best_terms = local.best_terms;
            }
            if (local.best_raw < twofam.best_raw) twofam.best_raw = local.best_raw;
        }
    }
    std::printf("two_family tried %lld valid %lld best_rank %d best_raw %d\n",
                twofam.tried, twofam.valid, twofam.best, twofam.best_raw);
    std::fflush(stdout);

    // 3. Exhaustive three-family assignments: every outer scheme, every triple of
    //    inner schemes, every assignment of those three inners to the 7 outer slots
    //    that uses all three labels.
    {
        #pragma omp parallel
        {
            Stats local;
            #pragma omp for schedule(dynamic)
            for (int oi = 0; oi < int(orbit.size()); ++oi) {
                for (int a = 0; a < int(orbit.size()); ++a) {
                    for (int b = a + 1; b < int(orbit.size()); ++b) {
                        for (int c = b + 1; c < int(orbit.size()); ++c) {
                            for (int code = 0; code < 2187; ++code) {  // 3^7
                                int x = code;
                                int used = 0;
                                const Scheme2 *inners[7];
                                int ids[3] = {a, b, c};
                                for (int k = 0; k < 7; ++k) {
                                    int lab = x % 3;
                                    x /= 3;
                                    used |= 1 << lab;
                                    inners[k] = &orbit[ids[lab]];
                                }
                                if (used != 7) continue;
                                consider(local, compose(orbit[oi], inners), false);
                            }
                        }
                    }
                }
            }
            #pragma omp critical
            {
                threefam.tried += local.tried;
                threefam.valid += local.valid;
                threefam.invalid += local.invalid;
                if (local.best < threefam.best) {
                    threefam.best = local.best;
                    threefam.best_terms = local.best_terms;
                }
                if (local.best_raw < threefam.best_raw) threefam.best_raw = local.best_raw;
            }
        }
        std::printf("three_family_all_outers tried %lld valid %lld best_rank %d best_raw %d\n",
                    threefam.tried, threefam.valid, threefam.best, threefam.best_raw);
        std::fflush(stdout);
    }

    // 4. Random non-uniform: independent inner scheme per outer slot, random outer.
    #pragma omp parallel
    {
        Stats local;
        std::mt19937 rng(0xC0FFEEu + 17u * unsigned(omp_get_thread_num()));
        std::uniform_int_distribution<int> dist(0, int(orbit.size()) - 1);
        #pragma omp for schedule(static)
        for (int t = 0; t < random_trials; ++t) {
            int oi = dist(rng);
            const Scheme2 *inners[7];
            for (int k = 0; k < 7; ++k) inners[k] = &orbit[dist(rng)];
            consider(local, compose(orbit[oi], inners), false);
        }
        #pragma omp critical
        {
            rnd.tried += local.tried;
            rnd.valid += local.valid;
            rnd.invalid += local.invalid;
            if (local.best < rnd.best) {
                rnd.best = local.best;
                rnd.best_terms = local.best_terms;
            }
            if (local.best_raw < rnd.best_raw) rnd.best_raw = local.best_raw;
        }
    }
    std::printf("random_nonuniform tried %lld valid %lld best_rank %d best_raw %d\n",
                rnd.tried, rnd.valid, rnd.best, rnd.best_raw);
    std::fflush(stdout);

    // Soundness sample: full Brent check on random composed schemes.
    {
        std::mt19937 rng(12345);
        std::uniform_int_distribution<int> dist(0, int(orbit.size()) - 1);
        int sample_bad = 0;
        const int samples = 200;
        for (int t = 0; t < samples; ++t) {
            const Scheme2 *inners[7];
            for (int k = 0; k < 7; ++k) inners[k] = &orbit[dist(rng)];
            auto terms = cancel_gf2(compose(orbit[dist(rng)], inners));
            if (brent4_bad(terms) != 0 || int(terms.size()) != 49) ++sample_bad;
        }
        std::printf("brent_sample samples %d failures %d\n", samples, sample_bad);
        std::fflush(stdout);
        if (sample_bad) return 3;
    }

    // Pick global best and run local shortening.
    Stats *cands[4] = {&uniform, &twofam, &threefam, &rnd};
    Stats *best = cands[0];
    for (auto *c : cands)
        if (c->best < best->best) best = c;
    std::printf("global_best_before_shorten %d\n", best->best);
    std::fflush(stdout);
    // Pair/triple shortening is attempted only if cancellation already dropped
    // the rank. Otherwise the best scheme is rechecked by the full Brent test.
    auto shortened = best->best_terms;
    if (best->best < 49) shortened = local_shorten(best->best_terms, 1);
    int bad = brent4_bad(shortened.empty() ? best->best_terms : shortened);
    if (shortened.empty()) shortened = best->best_terms;
    std::printf("after_local_shorten rank %zu brent_bad %d\n", shortened.size(), bad);
    write_scheme(outdir + "/block_best.json", bad == 0 ? shortened : best->best_terms, "block_best");

    std::ofstream summary(outdir + "/block_strassen_summary.txt");
    summary << "orbit_size " << orbit.size() << "\n";
    summary << "uniform tried " << uniform.tried << " valid " << uniform.valid << " invalid " << uniform.invalid
            << " best " << uniform.best << "\n";
    summary << "two_family tried " << twofam.tried << " valid " << twofam.valid << " invalid " << twofam.invalid
            << " best " << twofam.best << "\n";
    summary << "three_family tried " << threefam.tried << " valid " << threefam.valid << " invalid " << threefam.invalid
            << " best " << threefam.best << "\n";
    summary << "random tried " << rnd.tried << " valid " << rnd.valid << " invalid " << rnd.invalid
            << " best " << rnd.best << "\n";
    summary << "best_after_shorten " << shortened.size() << " brent_bad " << bad << "\n";
    summary.close();

    return (bad == 0) ? 0 : 1;
}
