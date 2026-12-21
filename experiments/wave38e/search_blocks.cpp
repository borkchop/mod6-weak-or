// Exact multi-block searches for mod-6 weak-OR pairs.
// Block-symmetric polynomials are evaluated on the weight lattice.
// A hit is written to witness.txt only after a lattice check; the independent
// verifier still has to confirm the full cube.
//
// Compile: g++ -O3 -std=c++17 -fopenmp -o /tmp/wave38e_blocks experiments/wave38e/search_blocks.cpp

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <functional>
#include <iostream>
#include <string>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

static int C2[48][8], C3[48][8];

static void init_binom() {
    for (int n = 0; n < 48; ++n) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k < 8; ++k) {
            if (k > n) {
                C2[n][k] = C3[n][k] = 0;
            } else {
                C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
                C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
            }
        }
    }
}

struct Mono {
    int deg;
    int take[4]; // multiplicity from each block
};

static vector<Mono> monomials_upto(int nblocks, int d) {
    vector<Mono> out;
    Mono cur{};
    auto rec = [&](auto &&self, int b, int left) -> void {
        if (b == nblocks) {
            int deg = 0;
            for (int i = 0; i < nblocks; ++i) deg += cur.take[i];
            if (deg >= 1 && deg <= d) out.push_back(cur);
            return;
        }
        for (int t = 0; t <= left; ++t) {
            cur.take[b] = t;
            self(self, b + 1, left - t);
        }
        cur.take[b] = 0;
    };
    rec(rec, 0, d);
    return out;
}

static int count_mod(const Mono &m, const int *w, int p) {
    int r = 1;
    for (int b = 0; b < 4; ++b) {
        if (!m.take[b]) continue;
        int c = (p == 2 ? C2[w[b]][m.take[b]] : C3[w[b]][m.take[b]]);
        r *= c;
        if (p == 2) r &= 1;
        else r %= 3;
        if (!r) return 0;
    }
    return r;
}

struct Lattice {
    int nblocks = 0;
    int npts = 0;
    vector<int> w; // npts * nblocks
};

static Lattice make_lattice(const vector<int> &sz) {
    Lattice L;
    L.nblocks = (int)sz.size();
    vector<int> cur(L.nblocks, 0);
    auto rec = [&](auto &&self, int b) -> void {
        if (b == L.nblocks) {
            for (int i = 0; i < L.nblocks; ++i) L.w.push_back(cur[i]);
            ++L.npts;
            return;
        }
        for (int t = 0; t <= sz[b]; ++t) {
            cur[b] = t;
            self(self, b + 1);
        }
    };
    rec(rec, 0);
    return L;
}

static int eval_q(const vector<Mono> &mons, const vector<uint8_t> &qc, const int *w) {
    int s = 0;
    for (int i = 0; i < (int)mons.size(); ++i)
        if (qc[i] && count_mod(mons[i], w, 2)) s ^= 1;
    return s;
}
static int eval_F(const vector<Mono> &mons, const vector<uint8_t> &Fc, const int *w) {
    int s = 0;
    for (int i = 0; i < (int)mons.size(); ++i)
        if (Fc[i]) s += Fc[i] * count_mod(mons[i], w, 3);
    return s % 3;
}

static bool lattice_ok(const Lattice &L, const vector<Mono> &mons, const vector<uint8_t> &qc,
                       const vector<uint8_t> &Fc, int *fail_at) {
    for (int p = 0; p < L.npts; ++p) {
        const int *w = &L.w[p * L.nblocks];
        bool origin = true;
        for (int b = 0; b < L.nblocks; ++b) origin = origin && w[b] == 0;
        if (origin) continue;
        if (eval_q(mons, qc, w) == 0 && eval_F(mons, Fc, w) == 0) {
            if (fail_at) *fail_at = p;
            return false;
        }
    }
    return true;
}

// Search F so that F(z) != 0 on every lattice point where q vanishes.
struct FSearch {
    int M = 0;
    vector<vector<uint8_t>> V; // V[z][c]
    vector<int> Z;
    vector<uint8_t> Fc, best;
    vector<int> order;
    vector<char> assigned;
    vector<int> remain; // remaining nonzero unassigned coeffs per Z point
    vector<int> partial;
    long long nodes = 0;
    long long node_cap = 0;
    bool timed_out = false;

    bool dfs(int k) {
        if (node_cap && nodes >= node_cap) {
            timed_out = true;
            return false;
        }
        ++nodes;
        if (k == M) {
            best = Fc;
            return true;
        }
        int c = order[k];
        for (uint8_t v = 0; v < 3; ++v) {
            Fc[c] = v;
            assigned[c] = 1;
            bool ok = true;
            vector<int> touched;
            for (int zi = 0; zi < (int)Z.size(); ++zi) {
                if (!V[zi][c]) continue;
                remain[zi]--;
                partial[zi] = (partial[zi] + v * V[zi][c]) % 3;
                touched.push_back(zi);
                if (remain[zi] == 0 && partial[zi] == 0) ok = false;
            }
            if (ok && dfs(k + 1)) return true;
            for (int zi : touched) {
                remain[zi]++;
                partial[zi] = (partial[zi] - v * V[zi][c] % 3 + 3) % 3;
            }
            assigned[c] = 0;
            if (timed_out) return false;
        }
        Fc[c] = 0;
        return false;
    }

    bool solve() {
        Fc.assign(M, 0);
        // Order coefficients by how many zero-points they touch.
        vector<int> score(M, 0);
        for (int z : Z)
            for (int c = 0; c < M; ++c)
                if (V[z][c]) ++score[c];
        order.resize(M);
        for (int i = 0; i < M; ++i) order[i] = i;
        sort(order.begin(), order.end(), [&](int a, int b) { return score[a] > score[b]; });
        assigned.assign(M, 0);
        remain.assign(Z.size(), 0);
        partial.assign(Z.size(), 0);
        for (int zi = 0; zi < (int)Z.size(); ++zi) {
            for (int c = 0; c < M; ++c)
                if (V[zi][c]) ++remain[zi];
            if (!remain[zi]) return false;
        }
        return dfs(0);
    }
};

static void write_block_witness(const string &path, int N, int d, const vector<int> &sz,
                                const vector<Mono> &mons, const vector<uint8_t> &qc,
                                const vector<uint8_t> &Fc) {
    ofstream out(path);
    out << "N " << N << "\n";
    out << "d " << d << "\n";
    out << "# block sizes";
    for (int s : sz) out << " " << s;
    out << "\n";
    vector<int> start(sz.size());
    for (int i = 1; i < (int)sz.size(); ++i) start[i] = start[i - 1] + sz[i - 1];
    auto emit = [&](const char *tag, const vector<uint8_t> &coeff) {
        // Expand block-type coefficients onto concrete monomials.
        function<void(int, int, uint64_t, vector<int> &)> rec;
        rec = [&](int b, int left, uint64_t mask, vector<int> &need) {
            if (b == (int)sz.size()) {
                if (left == 0 && coeff.size()) {
                    // find matching mono
                    for (int i = 0; i < (int)mons.size(); ++i) {
                        bool eq = true;
                        for (int t = 0; t < (int)sz.size(); ++t)
                            eq = eq && mons[i].take[t] == need[t];
                        if (eq && coeff[i]) out << tag << " " << mask << " " << int(coeff[i]) << "\n";
                    }
                }
                return;
            }
            // choose `need[b]` coordinates from block b; handled outside
        };
        (void)rec;
        // Enumerate concrete monomials of degree <= d.
        uint64_t lim = 1ULL << N;
        for (uint64_t mask = 1; mask < lim; ++mask) {
            int pc = __builtin_popcountll(mask);
            if (pc < 1 || pc > d) continue;
            vector<int> take(sz.size(), 0);
            for (int i = 0; i < N; ++i)
                if (mask >> i & 1) {
                    int b = 0;
                    while (b + 1 < (int)sz.size() && i >= start[b + 1]) ++b;
                    ++take[b];
                }
            for (int i = 0; i < (int)mons.size(); ++i) {
                bool eq = true;
                for (int t = 0; t < (int)sz.size(); ++t) eq = eq && mons[i].take[t] == take[t];
                if (eq && coeff[i]) {
                    out << tag << " " << mask << " " << int(coeff[i]) << "\n";
                    break;
                }
            }
        }
    };
    emit("q", qc);
    emit("F", Fc);
}

struct ShapeResult {
    string status; // SAT, UNSAT, UNKNOWN
    long long q_tried = 0;
    vector<uint8_t> qc, Fc;
};

static ShapeResult search_shape_qfirst(const vector<int> &sz, int d, long long node_cap_per_q) {
    ShapeResult R;
    R.status = "UNSAT";
    Lattice L = make_lattice(sz);
    auto mons = monomials_upto((int)sz.size(), d);
    int M = (int)mons.size();
    if (M > 20) {
        R.status = "UNKNOWN";
        return R;
    }
    // Precompute count tables.
    vector<vector<uint8_t>> V2(L.npts, vector<uint8_t>(M)), V3(L.npts, vector<uint8_t>(M));
    for (int p = 0; p < L.npts; ++p) {
        const int *w = &L.w[p * L.nblocks];
        for (int c = 0; c < M; ++c) {
            V2[p][c] = (uint8_t)count_mod(mons[c], w, 2);
            V3[p][c] = (uint8_t)count_mod(mons[c], w, 3);
        }
    }
    uint32_t qlim = 1u << M;
    bool found = false;
    bool unknown = false;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        vector<uint8_t> qc(M), Fc;
#ifdef _OPENMP
#pragma omp for schedule(dynamic, 64)
#endif
        for (int qi = 0; qi < (int)qlim; ++qi) {
            if (found || unknown) continue;
            for (int c = 0; c < M; ++c) qc[c] = (qi >> c) & 1;
            FSearch fs;
            fs.M = M;
            fs.node_cap = node_cap_per_q;
            fs.V.resize(0);
            fs.Z.clear();
            vector<vector<uint8_t>> Vz;
            for (int p = 0; p < L.npts; ++p) {
                const int *w = &L.w[p * L.nblocks];
                bool origin = true;
                for (int b = 0; b < L.nblocks; ++b) origin = origin && w[b] == 0;
                if (origin) continue;
                int qv = 0;
                for (int c = 0; c < M; ++c)
                    if (qc[c] && V2[p][c]) qv ^= 1;
                if (qv == 0) {
                    fs.Z.push_back((int)Vz.size());
                    Vz.push_back(V3[p]);
                }
            }
            fs.V = move(Vz);
            bool ok = fs.Z.empty() ? true : fs.solve();
            if (fs.Z.empty()) {
                Fc.assign(M, 0);
                ok = true;
            } else if (ok) {
                Fc = fs.best;
            }
#ifdef _OPENMP
#pragma omp critical
#endif
            {
                ++R.q_tried;
                if (ok && !found) {
                    found = true;
                    R.status = "SAT";
                    R.qc = qc;
                    R.Fc = Fc;
                } else if (fs.timed_out) {
                    unknown = true;
                }
            }
        }
    }
    if (!found && unknown) R.status = "UNKNOWN";
    if (found) {
        int fail = -1;
        if (!lattice_ok(L, mons, R.qc, R.Fc, &fail)) R.status = "UNKNOWN";
    }
    return R;
}

static vector<vector<int>> compositions_exact(int N, int k, int min_sz) {
    vector<vector<int>> out;
    vector<int> cur(k);
    auto rec = [&](auto &&self, int i, int left) -> void {
        if (i == k) {
            if (left == 0) out.push_back(cur);
            return;
        }
        int maxv = left - min_sz * (k - i - 1);
        for (int v = min_sz; v <= maxv; ++v) {
            cur[i] = v;
            self(self, i + 1, left - v);
        }
    };
    rec(rec, 0, N);
    return out;
}

static vector<vector<int>> partitions_exact(int N, int k, int min_sz) {
    vector<vector<int>> out;
    vector<int> cur;
    auto rec = [&](auto &&self, int left, int minv) -> void {
        if ((int)cur.size() == k) {
            if (left == 0) out.push_back(cur);
            return;
        }
        int remain_slots = k - (int)cur.size();
        for (int v = minv; v * remain_slots <= left && v <= left; ++v) {
            cur.push_back(v);
            self(self, left - v, v);
            cur.pop_back();
        }
    };
    rec(rec, N, min_sz);
    return out;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    init_binom();
    string mode = argc >= 2 ? argv[1] : "all";
    string outdir = argc >= 3 ? argv[2] : "experiments/wave38e";
    ofstream log(outdir + "/blocks_" + mode + ".tsv");
    log << "mode\tshape\td\tN\tM\tstatus\tq_tried\n";

    auto run_list = [&](const string &tag, int d, int N, const vector<vector<int>> &shapes,
                        long long node_cap) {
        int sat = 0, unsat = 0, unk = 0;
        for (auto sz : shapes) {
            auto mons = monomials_upto((int)sz.size(), d);
            int M = (int)mons.size();
            ShapeResult R = search_shape_qfirst(sz, d, node_cap);
            string shape;
            for (int i = 0; i < (int)sz.size(); ++i) {
                if (i) shape += "+";
                shape += to_string(sz[i]);
            }
            log << tag << "\t" << shape << "\t" << d << "\t" << N << "\t" << M << "\t" << R.status
                << "\t" << R.q_tried << "\n";
            cout << tag << " " << shape << " d=" << d << " M=" << M << " " << R.status
                 << " q_tried=" << R.q_tried << "\n";
            if (R.status == "SAT") {
                ++sat;
                int NN = 0;
                for (int s : sz) NN += s;
                write_block_witness(outdir + "/witness.txt", NN, d, sz, mons, R.qc, R.Fc);
                cout << "WITNESS_WRITTEN " << outdir << "/witness.txt\n";
            } else if (R.status == "UNSAT") ++unsat;
            else ++unk;
        }
        cout << "SUMMARY " << tag << " SAT=" << sat << " UNSAT=" << unsat << " UNKNOWN=" << unk
             << "\n";
    };

    if (mode == "calib2" || mode == "all") {
        // Recover a two-block pair at the standing d=3 length, as a solver check.
        run_list("calib2_d3", 3, 27, partitions_exact(27, 2, 1), 2000000);
    }
    if (mode == "d3n28_2" || mode == "all") {
        run_list("d3n28_2block", 3, 28, partitions_exact(28, 2, 1), 2000000);
    }
    if (mode == "d3n28_3" || mode == "all") {
        run_list("d3n28_3block", 3, 28, partitions_exact(28, 3, 1), 400000);
    }
    if (mode == "d4n37_2" || mode == "all") {
        run_list("d4n37_2block", 4, 37, partitions_exact(37, 2, 1), 2000000);
    }
    if (mode == "d4n37_3" || mode == "all") {
        // 3-block degree 4 has more than 20 monomial types for most shapes, so
        // this mode reports UNKNOWN unless a shape happens to fit the cap.
        run_list("d4n37_3block", 4, 37, partitions_exact(37, 3, 8), 200000);
    }
    (void)compositions_exact;
    return 0;
}
