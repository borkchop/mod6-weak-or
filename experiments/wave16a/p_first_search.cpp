// Wave 16A: P-first dual search for weak-OR origin-separator pairs.
//
// Convention (repo OriginSep / CoupledEquiv):
//   q in F2[x1..xN], deg <= d, q(0) = 0
//   P in F3[x1..xN], deg <= K, P(0) = 1
//   for every x != 0: q(x) = 1  OR  P(x) = 0
// Equivalently, given P, q exists iff the F2 system
//   q(x) = 1 for every x in supp(P) \ {0}
// is consistent inside RM(d,N) with no constant term.
//
// Compile:
//   g++ -O3 -std=c++17 experiments/wave16a/p_first_search.cpp -o /tmp/wave16a_search
//
// Usage:
//   /tmp/wave16a_search probe N d K
//   /tmp/wave16a_search search N d K seed millis out.json

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static int N, M, D, K;
static int scan_skip_singles = 0;
static int nQ, nP;                 // monomials of deg 1..D and 0..K
static vector<int> qMon, pMon;     // masks
static vector<int> pDeg;

static int popcnt(int x) { return __builtin_popcount((unsigned)x); }

static void build_monomials() {
    qMon.clear();
    pMon.clear();
    pDeg.clear();
    for (int s = 0; s < M; ++s) {
        int w = popcnt(s);
        if (w >= 1 && w <= D) qMon.push_back(s);
        if (w <= K) {
            pMon.push_back(s);
            pDeg.push_back(w);
        }
    }
    nQ = (int)qMon.size();
    nP = (int)pMon.size();
}

static int anf_degree_f2(vector<int> v) {
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] ^= v[x ^ b];
    int deg = -1;
    for (int s = 0; s < M; ++s)
        if (v[s] & 1) deg = max(deg, popcnt(s));
    return deg;
}

static int anf_degree_f3(vector<int> v) {
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] = (v[x] + 2 * v[x ^ b]) % 3;
    int deg = -1;
    for (int s = 0; s < M; ++s)
        if (v[s] % 3) deg = max(deg, popcnt(s));
    return deg;
}

static void eval_q(const vector<int> &qc, vector<int> &qt) {
    qt.assign(M, 0);
    for (int i = 0; i < nQ; ++i) {
        if (!qc[i]) continue;
        int a = qMon[i];
        for (int x = 0; x < M; ++x)
            if ((x & a) == a) qt[x] ^= 1;
    }
}

static void eval_P(const vector<int> &pc, vector<int> &pt) {
    pt.assign(M, 0);
    for (int i = 0; i < nP; ++i) {
        int c = pc[i] % 3;
        if (!c) continue;
        int a = pMon[i];
        for (int x = 0; x < M; ++x)
            if ((x & a) == a) pt[x] = (pt[x] + c) % 3;
    }
}

static int violations(const vector<int> &qt, const vector<int> &pt) {
    int v = 0;
    for (int x = 1; x < M; ++x)
        if (qt[x] == 0 && pt[x] != 0) ++v;
    return v;
}

// ---------- bit-packed F2 Gaussian elimination ----------
struct F2Solver {
    int cols, words;
    vector<vector<uint64_t>> basis;  // basis[lead] valid if lead_of[lead] >= 0
    vector<int> lead_of;
    int rank = 0;
    int defect = 0;  // number of inconsistent reduced rows
    bool consistent = true;

    explicit F2Solver(int C) : cols(C), words((C + 1 + 63) >> 6),
                               basis(C), lead_of(C, -1) {}

    static int getb(const vector<uint64_t> &r, int i) {
        return int((r[i >> 6] >> (i & 63)) & 1ULL);
    }
    static void xorb(vector<uint64_t> &a, const vector<uint64_t> &b) {
        for (size_t i = 0; i < a.size(); ++i) a[i] ^= b[i];
    }
    int first_coeff(const vector<uint64_t> &r) const {
        for (int w = 0; w < words; ++w) {
            uint64_t bits = r[w];
            if (w == (cols >> 6)) {
                int rem = cols & 63;
                if (rem) bits &= (1ULL << rem) - 1;
                else bits = 0;
            } else if (w > (cols >> 6)) {
                bits = 0;
            }
            if (bits) return w * 64 + __builtin_ctzll(bits);
        }
        return -1;
    }

    void add_row(vector<uint64_t> row) {
        for (int c = 0; c < cols; ++c) {
            if (!getb(row, c)) continue;
            if (lead_of[c] < 0) continue;
            xorb(row, basis[c]);
        }
        int L = first_coeff(row);
        if (L < 0) {
            if (getb(row, cols)) {
                consistent = false;
                ++defect;
            }
            return;
        }
        // Normalize not required over F2. Clear this lead from later use by storing reduced row.
        // Also eliminate L from existing basis rows that have it, to keep RREF optional.
        basis[L] = std::move(row);
        lead_of[L] = rank++;
    }

    // Back-substitute with free variables 0. Requires consistent.
    vector<int> solution() const {
        vector<int> sol(cols, 0);
        // Stored rows are reduced only against leads that already existed.
        // Eliminate every other pivot, then read the right-hand side.
        vector<int> leads;
        for (int c = 0; c < cols; ++c)
            if (lead_of[c] >= 0) leads.push_back(c);
        sort(leads.begin(), leads.end());
        vector<vector<uint64_t>> rows;
        rows.reserve(leads.size());
        for (int L : leads) rows.push_back(basis[L]);
        for (int i = (int)leads.size() - 1; i >= 0; --i) {
            for (int j = i + 1; j < (int)leads.size(); ++j) {
                if (getb(rows[i], leads[j])) xorb(rows[i], rows[j]);
            }
        }
        for (int i = 0; i < (int)leads.size(); ++i) {
            for (int j = 0; j < i; ++j) {
                if (getb(rows[i], leads[j])) xorb(rows[i], rows[j]);
            }
            sol[leads[i]] = getb(rows[i], cols);
        }
        return sol;
    }
};

static void fill_q_row(int x, vector<uint64_t> &row, int cols) {
    fill(row.begin(), row.end(), 0);
    for (int i = 0; i < cols; ++i) {
        int a = qMon[i];
        if ((x & a) == a) row[i >> 6] |= 1ULL << (i & 63);
    }
    // RHS = 1
    row[cols >> 6] |= 1ULL << (cols & 63);
}

struct QOracle {
    bool ok = false;
    int defect = 0;
    int rank = 0;
    int supp = 0;
    vector<int> qc;
};

static QOracle solve_q_given_P(const vector<int> &pt) {
    QOracle out;
    F2Solver sol(nQ);
    vector<uint64_t> row((nQ + 1 + 63) >> 6);
    for (int x = 1; x < M; ++x) {
        if (pt[x] == 0) continue;
        ++out.supp;
        fill_q_row(x, row, nQ);
        sol.add_row(row);
    }
    out.rank = sol.rank;
    out.defect = sol.defect;
    out.ok = sol.consistent;
    if (out.ok) out.qc = sol.solution();
    return out;
}

// Exact rank defect of the homogeneous vs augmented system is 0 or 1.
// `defect` above counts inconsistent rows in insertion order; 0 iff consistent.

// ---------- F3 solver for P given zeros of q ----------
struct F3Solver {
    int cols;
    vector<vector<int>> basis;
    vector<int> lead_of;
    int rank = 0;
    bool consistent = true;
    int defect = 0;

    explicit F3Solver(int C) : cols(C), basis(C), lead_of(C, -1) {}

    void add_eq(vector<int> row, int rhs) {
        row.push_back(rhs % 3);
        for (int c = 0; c < cols; ++c) {
            if (!row[c] || lead_of[c] < 0) continue;
            int f = row[c];  // basis lead is 1
            for (int j = c; j <= cols; ++j) {
                row[j] = (row[j] + (3 - f) * basis[c][j]) % 3;
            }
        }
        int L = -1;
        for (int c = 0; c < cols; ++c)
            if (row[c]) {
                L = c;
                break;
            }
        if (L < 0) {
            if (row[cols]) {
                consistent = false;
                ++defect;
            }
            return;
        }
        int inv = row[L] == 1 ? 1 : 2;
        if (inv != 1)
            for (int j = L; j <= cols; ++j) row[j] = (row[j] * inv) % 3;
        basis[L] = std::move(row);
        lead_of[L] = rank++;
    }

    vector<int> solution() const {
        vector<int> sol(cols, 0);
        vector<int> leads;
        for (int c = 0; c < cols; ++c)
            if (lead_of[c] >= 0) leads.push_back(c);
        sort(leads.begin(), leads.end());
        vector<vector<int>> rows;
        for (int L : leads) rows.push_back(basis[L]);
        for (int i = (int)leads.size() - 1; i >= 0; --i) {
            for (int j = i + 1; j < (int)leads.size(); ++j) {
                int f = rows[i][leads[j]];
                if (!f) continue;
                for (int t = 0; t <= cols; ++t)
                    rows[i][t] = (rows[i][t] + (3 - f) * rows[j][t]) % 3;
            }
        }
        for (int i = 0; i < (int)leads.size(); ++i) {
            for (int j = 0; j < i; ++j) {
                int f = rows[i][leads[j]];
                if (!f) continue;
                for (int t = 0; t <= cols; ++t)
                    rows[i][t] = (rows[i][t] + (3 - f) * rows[j][t]) % 3;
            }
            sol[leads[i]] = rows[i][cols];
        }
        return sol;
    }
};

struct POracle {
    bool ok = false;
    int defect = 0;
    int rank = 0;
    int zeros = 0;
    vector<int> pc;  // length nP, pc[0] = 1 for the constant monomial
};

static POracle solve_P_given_q(const vector<int> &qt) {
    POracle out;
    // Free coefficients: all pMon except the constant (index of mask 0).
    vector<int> free_idx;
    int const_idx = -1;
    for (int i = 0; i < nP; ++i) {
        if (pMon[i] == 0) const_idx = i;
        else free_idx.push_back(i);
    }
    int cols = (int)free_idx.size();
    F3Solver sol(cols);
    vector<int> row(cols);
    for (int x = 1; x < M; ++x) {
        if (qt[x] != 0) continue;
        ++out.zeros;
        for (int j = 0; j < cols; ++j) {
            int a = pMon[free_idx[j]];
            row[j] = ((x & a) == a) ? 1 : 0;
        }
        // 1 + sum c_a = 0  =>  sum c_a = 2
        sol.add_eq(row, 2);
    }
    out.rank = sol.rank;
    out.defect = sol.defect;
    out.ok = sol.consistent;
    if (out.ok) {
        auto s = sol.solution();
        out.pc.assign(nP, 0);
        if (const_idx >= 0) out.pc[const_idx] = 1;
        for (int j = 0; j < cols; ++j) out.pc[free_idx[j]] = s[j];
    }
    return out;
}

static vector<int> anf_q_from_table(const vector<int> &qt) {
    vector<int> v = qt;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] ^= v[x ^ b];
    return v;
}

static vector<int> anf_P_from_table(const vector<int> &pt) {
    vector<int> v(M);
    for (int x = 0; x < M; ++x) v[x] = pt[x] % 3;
    for (int b = 1; b < M; b <<= 1)
        for (int x = 0; x < M; ++x)
            if (x & b) v[x] = (v[x] + 2 * v[x ^ b]) % 3;
    return v;
}

static void write_json(const string &path, const vector<int> &qt, const vector<int> &pt,
                       const string &method) {
    auto qa = anf_q_from_table(qt);
    auto pa = anf_P_from_table(pt);
    ofstream out(path);
    out << "{\n";
    out << "  \"N\": " << N << ",\n";
    out << "  \"d\": " << D << ",\n";
    out << "  \"K\": " << K << ",\n";
    out << "  \"method\": \"" << method << "\",\n";
    out << "  \"q_degree\": " << anf_degree_f2(qt) << ",\n";
    out << "  \"P_degree\": " << anf_degree_f3(pt) << ",\n";
    out << "  \"q_anf\": [";
    bool first = true;
    for (int s = 0; s < M; ++s)
        if (qa[s] & 1) {
            if (!first) out << ", ";
            first = false;
            out << s;
        }
    out << "],\n";
    out << "  \"P_anf\": [";
    first = true;
    for (int s = 0; s < M; ++s)
        if (pa[s] % 3) {
            if (!first) out << ", ";
            first = false;
            out << "[" << s << ", " << (pa[s] % 3) << "]";
        }
    out << "],\n";
    out << "  \"violations\": " << violations(qt, pt) << "\n";
    out << "}\n";
}

static vector<int> table_sym_e1e4() {
    vector<int> q(M);
    for (int x = 0; x < M; ++x) {
        int w = popcnt(x);
        int e1 = w & 1;
        int e4 = 0;
        // C(w,4) mod 2 via Lucas: bit 2 of w
        e4 = (w >> 2) & 1;
        q[x] = e1 ^ e4;
    }
    return q;
}

static vector<int> table_sym_sep() {
    // P = 1 + 2*e1 + e2 over F3, evaluated by weight.
    vector<int> C3w1(N + 1), C3w2(N + 1);
    for (int w = 0; w <= N; ++w) {
        C3w1[w] = w % 3;
        long long c2 = 1LL * w * (w - 1) / 2;
        C3w2[w] = int(c2 % 3);
    }
    vector<int> pt(M);
    for (int x = 0; x < M; ++x) {
        int w = popcnt(x);
        pt[x] = (1 + 2 * C3w1[w] + C3w2[w]) % 3;
    }
    return pt;
}

static vector<int> table_sym_cubic() {
    vector<int> q(M);
    for (int x = 0; x < M; ++x) {
        int w = popcnt(x);
        auto C2 = [&](int k) -> int {
            if (k < 0 || k > w) return 0;
            // Lucas mod 2
            int ww = w, kk = k, r = 1;
            while (kk) {
                if ((kk & 1) && !(ww & 1)) r = 0;
                ww >>= 1;
                kk >>= 1;
            }
            return r;
        };
        q[x] = C2(1) ^ C2(2) ^ C2(3);
    }
    return q;
}

static int local_q(vector<int> &qc, vector<int> &qt, const vector<int> &pt,
                   mt19937 &rng, int sweeps) {
    int best = violations(qt, pt);
    vector<int> order(nQ);
    iota(order.begin(), order.end(), 0);
    for (int s = 0; s < sweeps && best > 0; ++s) {
        shuffle(order.begin(), order.end(), rng);
        bool improved = false;
        for (int idx : order) {
            int a = qMon[idx];
            int delta = 0;
            for (int x = 1; x < M; ++x) {
                if ((x & a) != a || pt[x] == 0) continue;
                // flipping q[x]: if currently violating (q==0), violation drops; else rises
                delta += (qt[x] == 0) ? -1 : 1;
            }
            if (delta < 0) {
                qc[idx] ^= 1;
                for (int x = 0; x < M; ++x)
                    if ((x & a) == a) qt[x] ^= 1;
                best += delta;
                improved = true;
                if (best == 0) return 0;
            }
        }
        if (!improved) break;
    }
    return best;
}

static int local_P(vector<int> &pc, vector<int> &pt, const vector<int> &qt,
                   mt19937 &rng, int sweeps) {
    int best = violations(qt, pt);
    vector<int> order;
    for (int i = 0; i < nP; ++i)
        if (pMon[i] != 0) order.push_back(i);
    for (int s = 0; s < sweeps && best > 0; ++s) {
        shuffle(order.begin(), order.end(), rng);
        bool improved = false;
        for (int idx : order) {
            int a = pMon[idx];
            int old = pc[idx];
            int best_c = old, best_delta = 0;
            for (int nc = 0; nc < 3; ++nc) {
                if (nc == old) continue;
                int add = (nc - old + 3) % 3;
                int delta = 0;
                for (int x = 1; x < M; ++x) {
                    if ((x & a) != a || qt[x] != 0) continue;
                    int before = pt[x];
                    int after = (before + add) % 3;
                    if (before != 0 && after == 0) --delta;
                    else if (before == 0 && after != 0) ++delta;
                }
                if (delta < best_delta) {
                    best_delta = delta;
                    best_c = nc;
                }
            }
            if (best_delta < 0) {
                int add = (best_c - old + 3) % 3;
                pc[idx] = best_c;
                for (int x = 0; x < M; ++x)
                    if ((x & a) == a) pt[x] = (pt[x] + add) % 3;
                best += best_delta;
                improved = true;
                if (best == 0) return 0;
            }
        }
        if (!improved) break;
    }
    return best;
}

static bool check_pair(const vector<int> &qt, const vector<int> &pt, string &why) {
    if (qt[0] != 0) {
        why = "q(0) != 0";
        return false;
    }
    if (pt[0] % 3 != 1) {
        why = "P(0) != 1";
        return false;
    }
    int v = violations(qt, pt);
    if (v) {
        why = "violations=" + to_string(v);
        return false;
    }
    int dq = anf_degree_f2(qt);
    int dp = anf_degree_f3(pt);
    if (dq > D) {
        why = "deg q too big";
        return false;
    }
    if (dp > K) {
        why = "deg P too big";
        return false;
    }
    why = "ok";
    return true;
}

static void cmd_dump(const string &out_path) {
    auto qt = table_sym_e1e4();
    auto pt = table_sym_sep();
    string why;
    if (!check_pair(qt, pt, why)) {
        cout << "DUMP_INVALID " << why << "\n";
        return;
    }
    write_json(out_path, qt, pt, "sym_e1e4_explicit_sep");
    cout << "WROTE " << out_path << "\n";
}

static void cmd_probe() {
    cout << "PROBE N=" << N << " d=" << D << " K=" << K
         << " nQ=" << nQ << " nP=" << nP << "\n";

    auto q14 = table_sym_e1e4();
    auto psep = table_sym_sep();
    string why;
    bool known = check_pair(q14, psep, why);
    cout << "sym_e1e4_with_1+2e1+e2: " << (known ? "VALID" : "INVALID")
         << " (" << why << ") degq=" << anf_degree_f2(q14)
         << " degP=" << anf_degree_f3(psep)
         << " viol=" << violations(q14, psep) << "\n";

    auto por = solve_P_given_q(q14);
    cout << "F3_oracle_given_e1e4: ok=" << por.ok
         << " zeros=" << por.zeros << " rank=" << por.rank
         << " defect=" << por.defect << "\n";
    if (por.ok) {
        vector<int> pt;
        eval_P(por.pc, pt);
        cout << "  recovered P deg=" << anf_degree_f3(pt)
             << " viol=" << violations(q14, pt) << " P(0)=" << pt[0] << "\n";
    }

    auto qor = solve_q_given_P(psep);
    cout << "F2_oracle_given_symsep: ok=" << qor.ok
         << " supp=" << qor.supp << " rank=" << qor.rank
         << " defect=" << qor.defect << "\n";
    if (qor.ok) {
        vector<int> qt;
        eval_q(qor.qc, qt);
        cout << "  recovered q deg=" << anf_degree_f2(qt)
             << " viol=" << violations(qt, psep) << " q(0)=" << qt[0] << "\n";
    }

    auto qc = table_sym_cubic();
    auto pcub = solve_P_given_q(qc);
    cout << "F3_oracle_given_e1e2e3: ok=" << pcub.ok
         << " zeros=" << pcub.zeros << " rank=" << pcub.rank
         << " defect=" << pcub.defect
         << " degq=" << anf_degree_f2(qc) << "\n";
}

static long long now_ms() {
    using namespace chrono;
    return duration_cast<milliseconds>(steady_clock::now().time_since_epoch()).count();
}

static void cmd_search(uint64_t seed, int millis, const string &out_path) {
    mt19937 rng((uint32_t)seed);
    long long t0 = now_ms();
    auto timed_out = [&]() { return now_ms() - t0 >= millis; };

    vector<int> best_qt, best_pt;
    int best_viol = M;
    string best_method = "none";
    int trials = 0, exact_hits = 0;

    auto consider = [&](const vector<int> &qt, const vector<int> &pt, const string &method) {
        string why;
        if (!check_pair(qt, pt, why)) return false;
        best_qt = qt;
        best_pt = pt;
        best_viol = 0;
        best_method = method;
        ++exact_hits;
        return true;
    };

    // Seed 0: known symmetric quartic separator, then ask the F2 oracle for a
    // possibly lower-degree q on the same support.
    {
        auto pt = table_sym_sep();
        auto q14 = table_sym_e1e4();
        consider(q14, pt, "sym_e1e4_explicit_sep");
        auto qo = solve_q_given_P(pt);
        cout << "seed_symsep F2 ok=" << qo.ok << " supp=" << qo.supp
             << " defect=" << qo.defect << "\n";
        if (qo.ok) {
            vector<int> qt;
            eval_q(qo.qc, qt);
            consider(qt, pt, "p_first_on_symsep");
        }
        auto po = solve_P_given_q(q14);
        cout << "seed_e1e4 F3 ok=" << po.ok << " zeros=" << po.zeros
             << " defect=" << po.defect << "\n";
        if (po.ok) {
            vector<int> pt2;
            eval_P(po.pc, pt2);
            consider(q14, pt2, "q_first_on_e1e4");
            auto qo2 = solve_q_given_P(pt2);
            if (qo2.ok) {
                vector<int> qt2;
                eval_q(qo2.qc, qt2);
                consider(qt2, pt2, "joint_e1e4_then_p_first");
            }
        }
    }

    // Seed 1: symmetric cubic, F3 oracle.
    if (best_viol > 0) {
        auto qt = table_sym_cubic();
        auto po = solve_P_given_q(qt);
        cout << "seed_cubic F3 ok=" << po.ok << " defect=" << po.defect << "\n";
        if (po.ok) {
            vector<int> pt;
            eval_P(po.pc, pt);
            consider(qt, pt, "q_first_on_cubic");
        }
    }

    // P-first simulated annealing / tabu on ternary coefficients of P,
    // with an exact F2 oracle and a closest-q local search.
    vector<int> pc(nP, 0), pt, qc(nQ, 0), qt;
    pc[0] = 1;
    // start from the symmetric separator coefficients when K>=2
    if (K >= 2) {
        auto seedP = table_sym_sep();
        auto anf = anf_P_from_table(seedP);
        for (int i = 0; i < nP; ++i) pc[i] = anf[pMon[i]] % 3;
        pc[0] = 1;
    }
    eval_P(pc, pt);

    auto score_P = [&](const vector<int> &ptab) -> pair<int, int> {
        // returns (exact_inconsistency_flag_or_viol, supp)
        auto qo = solve_q_given_P(ptab);
        if (qo.ok) return {0, qo.supp};
        // heuristic closest degree-d q
        vector<int> qcoef(nQ, 0), qtab;
        eval_q(qcoef, qtab);
        int v = local_q(qcoef, qtab, ptab, rng, 2);
        // also try the exact-oracle defect as a tie: always >= 1 here
        return {max(1, v), qo.supp};
    };

    auto cur = score_P(pt);
    int cur_score = cur.first;
    cout << "sa_start score=" << cur_score << " supp=" << cur.second << "\n";
    if (cur_score == 0) {
        auto qo = solve_q_given_P(pt);
        vector<int> qtab;
        eval_q(qo.qc, qtab);
        consider(qtab, pt, "p_first_sa_seed");
    }

    vector<int> tabu_until(nP, 0);
    int step = 0;
    double temp = 2.0;
    int freeP = nP - 1;

    while (!timed_out() && best_viol > 0) {
        ++step;
        ++trials;
        // propose: change 1 or 2 free coefficients
        int nchg = (rng() % 5 == 0) ? 2 : 1;
        vector<int> idxs, olds;
        for (int t = 0; t < nchg; ++t) {
            int idx = 1 + (int)(rng() % freeP);
            if (tabu_until[idx] > step && (rng() % 8)) continue;
            idxs.push_back(idx);
            olds.push_back(pc[idx]);
            pc[idx] = (pc[idx] + 1 + (int)(rng() % 2)) % 3;
        }
        if (idxs.empty()) continue;
        eval_P(pc, pt);
        auto sc = score_P(pt);
        int neu = sc.first;
        bool accept = neu <= cur_score;
        if (!accept) {
            double p = exp((cur_score - neu) / max(0.05, temp));
            accept = (rng() / double(rng.max())) < p;
        }
        if (accept) {
            cur_score = neu;
            for (int idx : idxs) tabu_until[idx] = step + 3 + (int)(rng() % 7);
            if (neu < best_viol) {
                best_viol = neu;
                cout << "sa step=" << step << " best_viol=" << best_viol
                     << " supp=" << sc.second << " t_ms=" << (now_ms() - t0) << "\n";
            }
            if (neu == 0) {
                auto qo = solve_q_given_P(pt);
                if (qo.ok) {
                    vector<int> qtab;
                    eval_q(qo.qc, qtab);
                    if (consider(qtab, pt, "p_first_sa")) break;
                }
            }
        } else {
            for (size_t i = 0; i < idxs.size(); ++i) pc[idxs[i]] = olds[i];
        }
        temp *= 0.9995;
        if (temp < 0.05) temp = 0.8;  // reheat

        // occasional joint polish: fix P, improve q, then improve P, then exact oracles
        if (step % 25 == 0 && best_viol > 0) {
            eval_P(pc, pt);
            qc.assign(nQ, 0);
            eval_q(qc, qt);
            local_q(qc, qt, pt, rng, 4);
            local_P(pc, pt, qt, rng, 3);
            local_q(qc, qt, pt, rng, 3);
            int v = violations(qt, pt);
            if (v < best_viol) {
                best_viol = v;
                cout << "joint step=" << step << " viol=" << v
                     << " t_ms=" << (now_ms() - t0) << "\n";
            }
            if (v == 0) consider(qt, pt, "joint_alternating");
            auto po = solve_P_given_q(qt);
            if (po.ok) {
                vector<int> pt2;
                eval_P(po.pc, pt2);
                consider(qt, pt2, "joint_then_f3_oracle");
            }
            auto qo = solve_q_given_P(pt);
            if (qo.ok) {
                vector<int> qt2;
                eval_q(qo.qc, qt2);
                consider(qt2, pt, "joint_then_f2_oracle");
            }
            cur_score = score_P(pt).first;
        }

        // random restart from a low-weight quadratic
        if (step % 400 == 0) {
            pc.assign(nP, 0);
            pc[0] = 1;
            int flips = 3 + (int)(rng() % 12);
            for (int f = 0; f < flips; ++f) pc[1 + rng() % freeP] = 1 + rng() % 2;
            eval_P(pc, pt);
            cur_score = score_P(pt).first;
            temp = 1.5;
        }
    }

    // Final exact attempts from the best heuristic tables if we stored none.
    cout << "SEARCH_DONE trials=" << trials << " best_viol=" << best_viol
         << " hits=" << exact_hits << " method=" << best_method
         << " t_ms=" << (now_ms() - t0) << "\n";
    if (best_viol == 0 && !best_qt.empty()) {
        write_json(out_path, best_qt, best_pt, best_method);
        cout << "WROTE " << out_path << "\n";
    } else {
        cout << "NO_WITNESS\n";
    }
}

static vector<int> monomials_upto(int deg) {
    vector<int> out;
    for (int s = 1; s < M; ++s)
        if (popcnt(s) <= deg) out.push_back(s);
    return out;
}

static void flip_monomial(vector<int> &qt, int a) {
    for (int x = 0; x < M; ++x)
        if ((x & a) == a) qt[x] ^= 1;
}

static bool try_q_table(const vector<int> &qt, const string &tag, const string &out_path) {
    if (qt[0] != 0) return false;
    if (anf_degree_f2(qt) > D) return false;
    auto po = solve_P_given_q(qt);
    if (!po.ok) return false;
    vector<int> pt;
    eval_P(po.pc, pt);
    string why;
    if (!check_pair(qt, pt, why)) return false;
    cout << "HIT " << tag << " degq=" << anf_degree_f2(qt)
         << " degP=" << anf_degree_f3(pt) << "\n";
    write_json(out_path, qt, pt, tag);
    return true;
}

static void cmd_scan(uint64_t seed, int millis, const string &out_path) {
    mt19937 rng((uint32_t)seed);
    long long t0 = now_ms();
    auto timed_out = [&]() { return now_ms() - t0 >= millis; };

    vector<int> base = (D <= 3) ? table_sym_cubic() : table_sym_e1e4();
    cout << "SCAN base deg=" << anf_degree_f2(base)
         << " zeros=" << solve_P_given_q(base).zeros
         << " defect=" << solve_P_given_q(base).defect << "\n";
    if (try_q_table(base, "base", out_path)) return;

    // Every symmetric polynomial of degree <= D (coefficients depend only on weight).
    int sym_checked = 0;
    int sym_mask_count = 1 << D;
    for (int mask = 1; mask < sym_mask_count && !timed_out(); ++mask) {
        vector<int> qt(M, 0);
        for (int x = 0; x < M; ++x) {
            int w = popcnt(x);
            int bit = 0;
            int ww = w, val = 0;
            // Lucas: C(w,k) mod 2 for k=1..D, summed over bits of mask
            for (int k = 1; k <= D; ++k) {
                int ww2 = w, kk = k, r = 1;
                while (kk) {
                    if ((kk & 1) && !(ww2 & 1)) r = 0;
                    ww2 >>= 1;
                    kk >>= 1;
                }
                if ((mask & (1 << (k - 1))) && r) val ^= 1;
                (void)ww;
                (void)bit;
            }
            qt[x] = val;
        }
        ++sym_checked;
        if (try_q_table(qt, "symmetric_mask_" + to_string(mask), out_path)) return;
    }
    cout << "symmetric_checked=" << sym_checked << " t_ms=" << (now_ms() - t0) << "\n";

    auto mons = monomials_upto(D);
    int hits_checked = 0;
    // All single monomial flips.
    int skipped = 0;
    for (int a : mons) {
        if (skipped < scan_skip_singles) {
            ++skipped;
            continue;
        }
        if (timed_out()) break;
        auto qt = base;
        flip_monomial(qt, a);
        ++hits_checked;
        if (try_q_table(qt, "single_flip_" + to_string(a), out_path)) return;
    }
    cout << "single_flips_checked=" << hits_checked << " t_ms=" << (now_ms() - t0) << "\n";

    // Random double and triple flips, plus a few coefficient resets.
    int trials = 0;
    while (!timed_out()) {
        auto qt = base;
        int k = 2 + (int)(rng() % 3);
        vector<int> used;
        for (int t = 0; t < k; ++t) {
            int a = mons[rng() % mons.size()];
            flip_monomial(qt, a);
            used.push_back(a);
        }
        ++trials;
        if (try_q_table(qt, "rand_flip_k" + to_string(k), out_path)) return;
        // Occasionally start from a random low-weight seed rather than the base.
        if (trials % 200 == 0) {
            qt.assign(M, 0);
            int terms = 4 + (int)(rng() % 20);
            for (int t = 0; t < terms; ++t) flip_monomial(qt, mons[rng() % mons.size()]);
            if (try_q_table(qt, "rand_sparse", out_path)) return;
        }
    }
    cout << "SCAN_DONE trials=" << trials << " checked=" << hits_checked
         << " t_ms=" << (now_ms() - t0) << " NO_WITNESS\n";
}

int main(int argc, char **argv) {
    if (argc < 5) {
        cerr << "usage: probe|search N d K ...\n";
        return 2;
    }
    string mode = argv[1];
    N = atoi(argv[2]);
    D = atoi(argv[3]);
    K = atoi(argv[4]);
    if (N < 1 || N > 16) {
        cerr << "N must be in 1..16\n";
        return 2;
    }
    M = 1 << N;
    build_monomials();
    if (mode == "probe") {
        cmd_probe();
        return 0;
    }
    if (mode == "dump") {
        if (argc < 6) {
            cerr << "dump N d K out.json\n";
            return 2;
        }
        cmd_dump(argv[5]);
        return 0;
    }
    if (mode == "search") {
        if (argc < 8) {
            cerr << "search N d K seed millis out.json\n";
            return 2;
        }
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        int millis = atoi(argv[6]);
        cmd_search(seed, millis, argv[7]);
        return 0;
    }
    if (mode == "scan") {
        if (argc < 8) {
            cerr << "scan N d K seed millis out.json\n";
            return 2;
        }
        uint64_t seed = strtoull(argv[5], nullptr, 10);
        int millis = atoi(argv[6]);
        if (argc >= 9) scan_skip_singles = atoi(argv[8]);
        cmd_scan(seed, millis, argv[7]);
        return 0;
    }
    cerr << "unknown mode\n";
    return 2;
}
