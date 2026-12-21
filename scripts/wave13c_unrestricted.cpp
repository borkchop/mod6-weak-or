// Unrestricted small-N local search for weak-OR pairs.
// q in F2 of degree <= d, q(0)=0; origin degree over F3 via monomial basis.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using std::vector;

static int N, D, Kdeg, DEGQ;
static int PN;
static vector<int> monoms;       // bitmasks of monomials for P, degree <= K
static vector<int> qmonoms;      // nonempty monomials for q, degree <= DEGQ
static int nq, np;

static uint32_t rng_state = 123456789u;
static uint32_t rnd() {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

static void gen_monoms(int maxdeg, bool nonempty, vector<int>& out) {
    out.clear();
    int lim = 1 << N;
    for (int m = 0; m < lim; ++m) {
        int pc = __builtin_popcount((unsigned)m);
        if (pc <= maxdeg && (!nonempty || m != 0)) out.push_back(m);
    }
}

// Evaluate q truth table from ANF coeffs (bit i set => qmonoms[i] present).
static void eval_q(const vector<uint8_t>& coeff, vector<uint8_t>& qv) {
    qv.assign(PN, 0);
    for (int i = 0; i < nq; ++i) {
        if (!coeff[i]) continue;
        int mono = qmonoms[i];
        // points containing mono
        int free = ((1 << N) - 1) ^ mono;
        // iterate submasks of free
        int sub = free;
        while (true) {
            qv[mono | sub] ^= 1;
            if (sub == 0) break;
            sub = (sub - 1) & free;
        }
    }
}

// Check whether there is P of degree <= K with P(0)=1 and P=0 on Z(q)\{0}.
// Incremental row reduction over F3. Returns true if solvable.
static bool separator_exists(const vector<uint8_t>& qv, vector<int>* sol_out) {
    // basis rows: each is length np+1 (augmented)
    vector<vector<int>> basis;  // reduced rows, pivot col stored separately
    vector<int> pivcol;
    auto reduce_and_add = [&](vector<int> row) -> int {
        // returns 0 consistent/dependent, 1 added, -1 contradiction
        for (size_t b = 0; b < basis.size(); ++b) {
            int c = pivcol[b];
            int f = row[c];
            if (!f) continue;
            for (int j = 0; j <= np; ++j) {
                int v = row[j] - f * basis[b][j];
                v %= 3;
                if (v < 0) v += 3;
                row[j] = v;
            }
        }
        int piv = -1;
        for (int j = 0; j < np; ++j) if (row[j]) { piv = j; break; }
        if (piv < 0) return row[np] ? -1 : 0;
        if (row[piv] == 2) {
            for (int j = 0; j <= np; ++j) row[j] = (row[j] * 2) % 3;
        }
        // eliminate this pivot from previous basis rows
        for (size_t b = 0; b < basis.size(); ++b) {
            int f = basis[b][piv];
            if (!f) continue;
            for (int j = 0; j <= np; ++j) {
                int v = basis[b][j] - f * row[j];
                v %= 3;
                if (v < 0) v += 3;
                basis[b][j] = v;
            }
        }
        basis.push_back(std::move(row));
        pivcol.push_back(piv);
        return 1;
    };

    // P(0)=1: only constant monomial (index of mask 0) is 1 at origin.
    // Find constant column.
    int const_col = -1;
    for (int j = 0; j < np; ++j) if (monoms[j] == 0) const_col = j;
    {
        vector<int> row(np + 1, 0);
        // evaluation of monomial m at 0 is 1 iff m==0
        row[const_col] = 1;
        row[np] = 1;
        if (reduce_and_add(row) < 0) return false;
    }
    for (int x = 1; x < PN; ++x) {
        if (qv[x]) continue;  // q=1, unconstrained
        vector<int> row(np + 1, 0);
        for (int j = 0; j < np; ++j) {
            int m = monoms[j];
            row[j] = ((x & m) == m) ? 1 : 0;
        }
        row[np] = 0;
        if (reduce_and_add(std::move(row)) < 0) return false;
        if ((int)basis.size() == np) {
            // full rank: remaining zero points must be checked still
            // continue, contradictions still possible
        }
    }
    if (sol_out) {
        sol_out->assign(np, 0);
        for (size_t b = 0; b < basis.size(); ++b) {
            (*sol_out)[pivcol[b]] = basis[b][np];
        }
    }
    return true;
}

static int origin_degree(const vector<uint8_t>& qv, int kmax) {
    // caller sets global Kdeg/monoms; here recompute upward
    int savedK = Kdeg;
    auto saved = monoms;
    int savednp = np;
    int ans = kmax + 1;
    for (int k = 0; k <= kmax; ++k) {
        Kdeg = k;
        gen_monoms(k, false, monoms);
        np = (int)monoms.size();
        if (separator_exists(qv, nullptr)) {
            ans = k;
            break;
        }
    }
    Kdeg = savedK;
    monoms = saved;
    np = savednp;
    return ans;
}

int main(int argc, char** argv) {
    if (argc < 6) {
        fprintf(stderr, "usage: %s N d K nsym iters seed\n", argv[0]);
        return 1;
    }
    N = atoi(argv[1]);
    DEGQ = atoi(argv[2]);
    Kdeg = atoi(argv[3]);
    int nsym = atoi(argv[4]);
    int iters = atoi(argv[5]);
    if (argc >= 7) rng_state = (uint32_t)atoi(argv[6]) | 1u;
    PN = 1 << N;
    gen_monoms(DEGQ, true, qmonoms);
    gen_monoms(Kdeg, false, monoms);
    nq = (int)qmonoms.size();
    np = (int)monoms.size();

    vector<uint8_t> coeff(nq, 0), qv;
    int best_od = N + 1;
    vector<uint8_t> best_coeff = coeff;
    bool found = false;
    vector<int> found_sol;

    auto consider = [&](const vector<uint8_t>& c, bool want_sol) -> bool {
        eval_q(c, qv);
        if (qv[0] != 0) return false;
        vector<int> sol;
        bool ok = separator_exists(qv, want_sol ? &sol : nullptr);
        if (ok) {
            found = true;
            best_coeff = c;
            found_sol = sol;
            best_od = Kdeg;  // at most
            return true;
        }
        return false;
    };

    // seed: try empty, then random restarts + bit flips, score by failure of separator
    // Use origin degree only occasionally because it is expensive; primary goal is o<=K.
    if (N > nsym) {
        // local search
        int restarts = std::max(8, iters / 200);
        for (int r = 0; r < restarts && !found; ++r) {
            for (int i = 0; i < nq; ++i) coeff[i] = (rnd() & 1u);
            // force some sparsity
            if (r % 3 == 0) {
                for (int i = 0; i < nq; ++i) if ((rnd() % 5) != 0) coeff[i] = 0;
            }
            consider(coeff, true);
            int steps = iters / restarts;
            for (int s = 0; s < steps && !found; ++s) {
                int i = (int)(rnd() % (uint32_t)nq);
                coeff[i] ^= 1;
                if (consider(coeff, true)) break;
                // also try a second flip sometimes
                if ((rnd() & 3u) == 0) {
                    int j = (int)(rnd() % (uint32_t)nq);
                    coeff[j] ^= 1;
                    if (consider(coeff, true)) break;
                }
            }
        }
    } else {
        // still try to recover a witness at this N for the record
        for (int r = 0; r < 30 && !found; ++r) {
            for (int i = 0; i < nq; ++i) coeff[i] = (rnd() % 7) == 0;
            consider(coeff, true);
        }
    }

    // If not found, estimate best origin degree among a few samples for the report.
    int sample_best = N + 1;
    if (!found) {
        for (int r = 0; r < 12; ++r) {
            for (int i = 0; i < nq; ++i) coeff[i] = (rnd() & 1u);
            eval_q(coeff, qv);
            int od = origin_degree(qv, std::min(N, Kdeg + 3));
            if (od < sample_best) {
                sample_best = od;
                best_coeff = coeff;
            }
        }
        best_od = sample_best;
    }

    printf("{\"N\":%d,\"d\":%d,\"K\":%d,\"nsym\":%d,\"found\":%s,\"best_od_sample\":%d",
           N, DEGQ, Kdeg, nsym, found ? "true" : "false", found ? Kdeg : best_od);
    if (found) {
        printf(",\"q_monomials\":[");
        bool first = true;
        for (int i = 0; i < nq; ++i) if (best_coeff[i]) {
            printf("%s%d", first ? "" : ",", qmonoms[i]);
            first = false;
        }
        printf("],\"p_monomials\":[");
        for (int j = 0; j < np; ++j) printf("%s%d", j ? "," : "", monoms[j]);
        printf("],\"p_coeffs\":[");
        for (int j = 0; j < np; ++j) printf("%s%d", j ? "," : "", found_sol[j]);
        printf("]");
    }
    printf("}\n");
    return 0;
}
