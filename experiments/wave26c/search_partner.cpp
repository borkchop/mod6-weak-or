// Given structured binary q, search a low-degree F3 partner by
// (1) degree-d origin separator linear algebra (sufficient),
// (2) local search for F with F(x) != 0 on Z(q) \ {0}.
#include "gf.hpp"
#include "anf.hpp"

#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using Clock = std::chrono::steady_clock;
static Clock::time_point DEADLINE;
static bool timed_out() { return Clock::now() > DEADLINE; }

// Solve M c = 1 over F3. M is rows x cols, row-major.
static bool solve_f3(std::vector<uint8_t> M, int rows, int cols, std::vector<uint8_t>& sol) {
    std::vector<uint8_t> A(rows * (cols + 1));
    for (int r = 0; r < rows; r++) {
        for (int c = 0; c < cols; c++) A[r * (cols + 1) + c] = M[r * cols + c] % 3;
        A[r * (cols + 1) + cols] = 1;
    }
    int rank = 0;
    std::vector<int> where(cols, -1);
    for (int col = 0; col < cols && rank < rows; col++) {
        int sel = -1;
        for (int r = rank; r < rows; r++)
            if (A[r * (cols + 1) + col] % 3) {
                sel = r;
                break;
            }
        if (sel < 0) continue;
        if (sel != rank) {
            for (int c = col; c <= cols; c++)
                std::swap(A[sel * (cols + 1) + c], A[rank * (cols + 1) + c]);
        }
        int inv = A[rank * (cols + 1) + col] % 3; // 1 or 2; inv=itself since 2*2=1
        if (inv == 2) {
            for (int c = col; c <= cols; c++)
                A[rank * (cols + 1) + c] = (uint8_t)((2 * A[rank * (cols + 1) + c]) % 3);
        }
        for (int r = 0; r < rows; r++) {
            if (r == rank) continue;
            int f = A[r * (cols + 1) + col] % 3;
            if (!f) continue;
            for (int c = col; c <= cols; c++) {
                int v = (int)A[r * (cols + 1) + c] - f * (int)A[rank * (cols + 1) + c];
                v %= 3;
                if (v < 0) v += 3;
                A[r * (cols + 1) + c] = (uint8_t)v;
            }
        }
        where[col] = rank;
        rank++;
    }
    for (int r = 0; r < rows; r++) {
        bool zero = true;
        for (int c = 0; c < cols; c++)
            if (A[r * (cols + 1) + c] % 3) zero = false;
        if (zero && A[r * (cols + 1) + cols] % 3) return false;
    }
    sol.assign(cols, 0);
    for (int c = 0; c < cols; c++)
        if (where[c] >= 0) sol[c] = A[where[c] * (cols + 1) + cols] % 3;
    return true;
}

static bool separator_exists(int N, int d, const std::vector<uint8_t>& qv,
                             std::vector<uint8_t>* outF) {
    auto mons = monomials_upto(N, d);
    std::vector<int> S;
    const int LIM = 1 << N;
    for (int x = 1; x < LIM; x++)
        if (qv[x] == 0) S.push_back(x);
    if (S.empty()) {
        if (outF) outF->assign(LIM, 0);
        return true;
    }
    int rows = (int)S.size();
    int cols = (int)mons.size();
    // Cap: if matrix too big, skip exact separator.
    if ((long long)rows * cols > 2500000LL) return false;
    std::vector<uint8_t> M(rows * cols);
    for (int r = 0; r < rows; r++) {
        uint64_t x = (uint64_t)S[r];
        for (int c = 0; c < cols; c++)
            M[r * cols + c] = ((x & mons[c]) == mons[c]) ? 1 : 0;
    }
    std::vector<uint8_t> sol;
    if (!solve_f3(M, rows, cols, sol)) return false;
    if (outF) {
        outF->assign(LIM, 0);
        // P(x) = 1 + sum sol_c mon_c(x)  should vanish on S? We solved M c = 1,
        // so sum c mon = 1 on S. Then P = 1 - sum = 0 on S? Wait.
        // We need a non-constant combination equal to a nonzero constant on S.
        // Solving M c = 1 means sum c mon(x) = 1 for x in S.
        // Then F(x) = sum c mon(x) has F(0)=0 and F=1 on S. Perfect partner.
        for (int x = 0; x < LIM; x++)
            (*outF)[x] = eval_f3_monomials(x, mons, sol);
    }
    return true;
}

static int violations(const std::vector<uint8_t>& qv, const std::vector<uint8_t>& Fv) {
    int bad = 0;
    for (size_t x = 1; x < qv.size(); x++)
        if (qv[x] == 0 && Fv[x] == 0) bad++;
    return bad;
}

static bool local_search_F(int N, int d, const std::vector<uint8_t>& qv,
                           std::vector<uint8_t>& Fv, int restarts, std::mt19937& rng) {
    auto mons = monomials_upto(N, d);
    const int LIM = 1 << N;
    std::vector<int> S;
    for (int x = 1; x < LIM; x++)
        if (qv[x] == 0) S.push_back(x);
    std::uniform_int_distribution<int> C3(0, 2);
    std::uniform_int_distribution<int> CM(0, (int)mons.size() - 1);

    auto eval_all = [&](const std::vector<uint8_t>& coeff, std::vector<uint8_t>& out) {
        out.assign(LIM, 0);
        for (int x = 0; x < LIM; x++) out[x] = eval_f3_monomials(x, mons, coeff);
    };

    int best_bad = LIM;
    std::vector<uint8_t> bestF;
    for (int rs = 0; rs < restarts && !timed_out(); rs++) {
        std::vector<uint8_t> coeff(mons.size());
        for (auto& c : coeff) c = (uint8_t)C3(rng);
        std::vector<uint8_t> cur;
        eval_all(coeff, cur);
        int bad = 0;
        for (int x : S)
            if (cur[x] == 0) bad++;
        int stall = 0;
        while (bad > 0 && stall < 400 && !timed_out()) {
            int mi = CM(rng);
            uint8_t old = coeff[mi];
            uint8_t neu = (uint8_t)((old + 1 + (rng() & 1)) % 3);
            if (neu == old) neu = (uint8_t)((old + 1) % 3);
            coeff[mi] = neu;
            // incremental update: points containing monomial mi
            uint64_t m = mons[mi];
            int delta = (int)neu - (int)old;
            int newbad = 0;
            for (int x = 0; x < LIM; x++) {
                if ((x & (int)m) == (int)m) {
                    int v = (int)cur[x] + delta;
                    v %= 3;
                    if (v < 0) v += 3;
                    cur[x] = (uint8_t)v;
                }
            }
            for (int x : S)
                if (cur[x] == 0) newbad++;
            if (newbad <= bad) {
                if (newbad < bad) stall = 0;
                else stall++;
                bad = newbad;
            } else {
                // revert
                coeff[mi] = old;
                for (int x = 0; x < LIM; x++) {
                    if ((x & (int)m) == (int)m) {
                        int v = (int)cur[x] - delta;
                        v %= 3;
                        if (v < 0) v += 3;
                        cur[x] = (uint8_t)v;
                    }
                }
                stall++;
            }
        }
        if (bad < best_bad) {
            best_bad = bad;
            bestF = cur;
        }
        if (bad == 0) {
            Fv = cur;
            return true;
        }
    }
    if (!bestF.empty()) Fv = bestF;
    return best_bad == 0;
}

struct Cand {
    std::string name;
    int N;
    std::vector<uint8_t> qv;
};

static Cand make_gold(int N, int k, int r) {
    GF2k F(k);
    Cand c;
    c.name = "gold_k" + std::to_string(k) + "_r" + std::to_string(r);
    c.N = N;
    c.qv.assign(1 << N, 0);
    std::vector<uint32_t> alpha(N);
    for (int i = 0; i < N; i++) alpha[i] = F.pow(F.exp[1], i % ((1 << k) - 1));
    for (int x = 0; x < (1 << N); x++) {
        uint32_t s = 0;
        for (int i = 0; i < N; i++)
            if ((x >> i) & 1) s ^= alpha[i];
        c.qv[x] = (uint8_t)F.trace(F.pow(s, r));
    }
    return c;
}

static Cand make_revpair(int N) {
    Cand c;
    c.name = "revpair_f2";
    c.N = N;
    c.qv.assign(1 << N, 0);
    for (int x = 0; x < (1 << N); x++) {
        int s = 0, pr = 0;
        for (int i = 0; i < N; i++) s ^= (x >> i) & 1;
        for (int i = 0; i < N; i++) {
            int j = N - 1 - i;
            if (i < j) pr ^= (((x >> i) & 1) & ((x >> j) & 1));
        }
        c.qv[x] = (uint8_t)(s ^ pr);
    }
    return c;
}

static Cand make_trace_cube(int N, int k) {
    return make_gold(N, k, 7); // wt(7)=3, cubic if it survives
}

static Cand make_f4norm(int pairs) {
    Cand c;
    c.N = 2 * pairs;
    c.name = "f4norm";
    c.qv.assign(1 << c.N, 0);
    for (int x = 0; x < (1 << c.N); x++) {
        int q = 0;
        for (int p = 0; p < pairs; p++) {
            int a = (x >> (2 * p)) & 1;
            int b = (x >> (2 * p + 1)) & 1;
            q ^= (a ^ b ^ (a & b));
        }
        c.qv[x] = (uint8_t)q;
    }
    return c;
}

int main(int argc, char** argv) {
    int seconds = 170;
    if (argc > 1) seconds = std::atoi(argv[1]);
    DEADLINE = Clock::now() + std::chrono::seconds(seconds);
    std::mt19937 rng(20261221);
    std::ofstream out("experiments/wave26c/search_partner.tsv");
    out << "name\tN\tdeg_q\td\tsep\tlocal\tbad_local\tdeg_F\n";

    int bestN[7];
    for (int i = 0; i < 7; i++) bestN[i] = 0;

    auto consider = [&](Cand c, int d) {
        if (timed_out()) return;
        if (c.qv[0] != 0) return;
        int dq = anf_degree_f2(c.qv, c.N);
        if (dq == 0 || dq > d) {
            out << c.name << "\t" << c.N << "\t" << dq << "\t" << d << "\tskip\tskip\t-1\t-1\n";
            return;
        }
        std::vector<uint8_t> Fsep;
        bool sep = separator_exists(c.N, d, c.qv, &Fsep);
        bool loc = false;
        int badloc = -1;
        int dF = -1;
        std::vector<uint8_t> Floc;
        if (sep) {
            dF = anf_degree_f3(Fsep, c.N);
            loc = true;
            Floc = Fsep;
            badloc = 0;
        } else {
            loc = local_search_F(c.N, d, c.qv, Floc, 12, rng);
            if (!Floc.empty()) {
                badloc = violations(c.qv, Floc);
                dF = anf_degree_f3(Floc, c.N);
            }
        }
        out << c.name << "\t" << c.N << "\t" << dq << "\t" << d << "\t" << (sep ? 1 : 0)
            << "\t" << (loc ? 1 : 0) << "\t" << badloc << "\t" << dF << "\n";
        out.flush();
        if ((sep || loc) && badloc == 0 && dF >= 0 && dF <= d) {
            int D = std::max(dq, dF);
            if (c.N > bestN[D]) {
                bestN[D] = c.N;
                std::cout << "PARTNER_BEST d=" << D << " N=" << c.N << " q=" << c.name
                          << " sep=" << sep << "\n";
            }
        }
    };

    // Record walls: d=2 N=11..14, d=3 N=20..28 (N=28 only separator if |S| small)
    for (int N = 8; N <= 14 && !timed_out(); N++) {
        consider(make_revpair(N), 2);
        consider(make_gold(N, 4, 3), 2);
        consider(make_gold(N, 5, 5), 2);
        if (N % 2 == 0) consider(make_f4norm(N / 2), 2);
    }
    for (int N = 12; N <= 20 && !timed_out(); N++) {
        consider(make_gold(N, 4, 7), 3);
        consider(make_gold(N, 5, 7), 3);
        consider(make_trace_cube(N, 6), 3);
        consider(make_revpair(N), 3);
    }
    for (int N = 14; N <= 18 && !timed_out(); N++) {
        consider(make_gold(N, 5, 15), 4);
        consider(make_gold(N, 6, 7), 4);
    }

    std::cout << "PARTNER_TIMEOUT " << (timed_out() ? 1 : 0) << "\n";
    std::cout << "PARTNER_BEST_TABLE";
    for (int d = 1; d <= 6; d++) std::cout << " d" << d << "=" << bestN[d];
    std::cout << "\n";
    return 0;
}
