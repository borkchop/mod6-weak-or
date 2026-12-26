// Wave 14B local / exhaustive search for Q(x) ≢ 0 (mod M) on nonempty subsets.
// Families: cut  Q = Σ a_i x_i + Σ w_ij (x_i XOR x_j)
//           even Q = Σ a_i x_i + 2 Σ c_ij x_i x_j
//
// Usage:
//   wave14b_search exhaustive-m6
//   wave14b_search walk <seconds>
//
// Prints JSON lines to stdout.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;

static uint64_t now_ms() {
    using namespace chrono;
    return duration_cast<milliseconds>(steady_clock::now().time_since_epoch()).count();
}

struct BlockEval {
    vector<int> sizes;
    vector<vector<int>> states;  // nonzero lattice points
    vector<int> mult;
    int M = 0;
    int family = 0;  // 0 cut, 1 even
    int nb = 0;
    int nparam = 0;
    vector<vector<int>> coeff;  // coeff[state][param]

    void build(int M_, const vector<int>& sizes_, int family_) {
        M = M_;
        sizes = sizes_;
        family = family_;
        nb = (int)sizes.size();
        nparam = 2 * nb + nb * (nb - 1) / 2;
        states.clear();
        mult.clear();
        coeff.clear();
        vector<int> g(nb);
        function_build(0, g);
    }

    void function_build(int u, vector<int>& g) {
        if (u == nb) {
            bool nz = false;
            int m = 1;
            for (int i = 0; i < nb; i++) {
                if (g[i]) nz = true;
                m *= comb(sizes[i], g[i]);
            }
            if (!nz) return;
            vector<int> c(nparam, 0);
            // layout: a[0..nb), within/cuu[nb..2nb), cross[2nb..)
            int cross0 = 2 * nb;
            int cidx = 0;
            for (int i = 0; i < nb; i++) {
                c[i] = g[i];
                if (family == 0)
                    c[nb + i] = g[i] * (sizes[i] - g[i]);
                else
                    c[nb + i] = g[i] * (g[i] - 1);  // 2*C(k,2)
            }
            for (int i = 0; i < nb; i++) {
                for (int j = i + 1; j < nb; j++) {
                    if (family == 0)
                        c[cross0 + cidx] = g[i] * (sizes[j] - g[j]) + g[j] * (sizes[i] - g[i]);
                    else
                        c[cross0 + cidx] = 2 * g[i] * g[j];
                    cidx++;
                }
            }
            states.push_back(g);
            mult.push_back(m);
            coeff.push_back(std::move(c));
            return;
        }
        for (int k = 0; k <= sizes[u]; k++) {
            g[u] = k;
            function_build(u + 1, g);
        }
    }

    static int comb(int n, int k) {
        if (k < 0 || k > n) return 0;
        if (k == 0 || k == n) return 1;
        long long r = 1;
        for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
        return (int)r;
    }

    int eval_one(const vector<int>& p, int s) const {
        long long q = 0;
        const auto& c = coeff[s];
        for (int i = 0; i < nparam; i++) q += (long long)c[i] * p[i];
        int r = (int)(q % M);
        if (r < 0) r += M;
        return r;
    }

    int bad_states(const vector<int>& p, int* bad_inputs = nullptr) const {
        int bs = 0, bi = 0;
        for (int s = 0; s < (int)states.size(); s++) {
            if (eval_one(p, s) == 0) {
                bs++;
                bi += mult[s];
            }
        }
        if (bad_inputs) *bad_inputs = bi;
        return bs;
    }
};

static void print_vec(const vector<int>& v) {
    cout << "[";
    for (int i = 0; i < (int)v.size(); i++) {
        if (i) cout << ",";
        cout << v[i];
    }
    cout << "]";
}

static void emit_block(int M, int N, const vector<int>& sizes, int family, const vector<int>& p, int bs, int bi, const string& source) {
    int nb = (int)sizes.size();
    cout << "{\"M\":" << M << ",\"N\":" << N << ",\"family\":\"" << (family ? "even_cross" : "cut")
         << "\",\"symmetry\":\"" << nb << "-block\",\"sizes\":";
    print_vec(sizes);
    cout << ",\"a\":";
    vector<int> a(p.begin(), p.begin() + nb);
    print_vec(a);
    cout << ",\"" << (family ? "cuu" : "win") << "\":";
    vector<int> w(p.begin() + nb, p.begin() + 2 * nb);
    print_vec(w);
    cout << ",\"" << (family ? "cuv" : "cr") << "\":";
    vector<int> c(p.begin() + 2 * nb, p.end());
    print_vec(c);
    cout << ",\"bad_lattice_states\":" << bs << ",\"bad_inputs\":" << bi << ",\"source\":\"" << source << "\"}\n";
}

static bool walk_block(BlockEval& ev, vector<int>& p, uint64_t deadline_ms, mt19937& rng, int& best_bs) {
    int bi = 0;
    int bs = ev.bad_states(p, &bi);
    best_bs = min(best_bs, bs);
    if (bs == 0) return true;
    uniform_int_distribution<int> pickp(0, ev.nparam - 1);
    uniform_int_distribution<int> pickm(0, ev.M - 1);
    int stall = 0;
    while (now_ms() < deadline_ms) {
        // pick a bad state
        vector<int> bad;
        bad.reserve(bs);
        for (int s = 0; s < (int)ev.states.size(); s++)
            if (ev.eval_one(p, s) == 0) bad.push_back(s);
        if (bad.empty()) return true;
        int s = bad[uniform_int_distribution<int>(0, (int)bad.size() - 1)(rng)];
        int best_local = bs;
        int best_i = -1, best_v = -1;
        // try each influencing parameter
        for (int i = 0; i < ev.nparam; i++) {
            if (ev.coeff[s][i] % ev.M == 0) continue;
            int old = p[i];
            for (int v = 0; v < ev.M; v++) {
                if (v == old) continue;
                p[i] = v;
                int nbi = 0;
                int nbs = ev.bad_states(p, &nbi);
                if (nbs < best_local) {
                    best_local = nbs;
                    best_i = i;
                    best_v = v;
                    if (nbs == 0) {
                        best_bs = 0;
                        return true;
                    }
                }
            }
            p[i] = old;
        }
        if (best_i >= 0) {
            p[best_i] = best_v;
            bs = best_local;
            best_bs = min(best_bs, bs);
            stall = 0;
        } else {
            // random kick
            int kicks = 1 + (stall > 20 ? 3 : 1);
            for (int k = 0; k < kicks; k++) p[pickp(rng)] = pickm(rng);
            bs = ev.bad_states(p);
            best_bs = min(best_bs, bs);
            stall++;
            if (stall > 200) return false;
        }
    }
    return bs == 0;
}

// Unrestricted walk on N <= 16.
struct Unres {
    int M, N, family;
    int nparam;
    vector<uint16_t> masks;  // which params contribute to each x, stored differently
    // param layout: a[0..N), then pairs in order (i<j)
    vector<int> pair_i, pair_j, pair_idx;  // pair_idx[i*N+j]
    vector<vector<int>> contrib;           // contrib[x] = param indices
    vector<vector<int>> cmult;             // multiplier (1 or 2)

    void build(int M_, int N_, int family_) {
        M = M_;
        N = N_;
        family = family_;
        int npairs = N * (N - 1) / 2;
        nparam = N + npairs;
        pair_idx.assign(N * N, -1);
        pair_i.clear();
        pair_j.clear();
        int t = 0;
        for (int i = 0; i < N; i++)
            for (int j = i + 1; j < N; j++) {
                pair_idx[i * N + j] = pair_idx[j * N + i] = t;
                pair_i.push_back(i);
                pair_j.push_back(j);
                t++;
            }
        contrib.assign(1 << N, {});
        cmult.assign(1 << N, {});
        for (int x = 1; x < (1 << N); x++) {
            for (int i = 0; i < N; i++)
                if (x & (1 << i)) {
                    contrib[x].push_back(i);
                    cmult[x].push_back(1);
                }
            for (int p = 0; p < npairs; p++) {
                int i = pair_i[p], j = pair_j[p];
                bool bi = x & (1 << i), bj = x & (1 << j);
                if (family == 0) {
                    if (bi ^ bj) {
                        contrib[x].push_back(N + p);
                        cmult[x].push_back(1);
                    }
                } else if (bi && bj) {
                    contrib[x].push_back(N + p);
                    cmult[x].push_back(2);
                }
            }
        }
    }

    int eval_x(const vector<int>& p, int x) const {
        long long q = 0;
        const auto& c = contrib[x];
        const auto& m = cmult[x];
        for (int k = 0; k < (int)c.size(); k++) q += (long long)m[k] * p[c[k]];
        int r = (int)(q % M);
        if (r < 0) r += M;
        return r;
    }

    int bad_count(const vector<int>& p, vector<int>* bad = nullptr) const {
        int b = 0;
        if (bad) bad->clear();
        for (int x = 1; x < (1 << N); x++)
            if (eval_x(p, x) == 0) {
                b++;
                if (bad) bad->push_back(x);
            }
        return b;
    }
};

static void emit_unres(const Unres& U, const vector<int>& p, int bad, const string& source) {
    cout << "{\"M\":" << U.M << ",\"N\":" << U.N << ",\"family\":\"" << (U.family ? "even_cross" : "cut")
         << "\",\"symmetry\":\"unrestricted\",\"a\":";
    vector<int> a(p.begin(), p.begin() + U.N);
    print_vec(a);
    cout << ",\"mat\":[";
    vector<vector<int>> mat(U.N, vector<int>(U.N, 0));
    int t = 0;
    for (int i = 0; i < U.N; i++)
        for (int j = i + 1; j < U.N; j++) {
            mat[i][j] = mat[j][i] = p[U.N + t];
            t++;
        }
    for (int i = 0; i < U.N; i++) {
        if (i) cout << ",";
        print_vec(mat[i]);
    }
    cout << "],\"bad_inputs\":" << bad << ",\"source\":\"" << source << "\"}\n";
}

static bool walk_unres(Unres& U, vector<int>& p, uint64_t deadline_ms, mt19937& rng, int& best) {
    vector<int> bad;
    int bs = U.bad_count(p, &bad);
    best = min(best, bs);
    if (bs == 0) return true;
    uniform_int_distribution<int> pickp(0, U.nparam - 1);
    uniform_int_distribution<int> pickm(0, U.M - 1);
    int stall = 0;
    int steps = 0;
    while (now_ms() < deadline_ms) {
        steps++;
        if (bad.empty()) return true;
        int x = bad[uniform_int_distribution<int>(0, (int)bad.size() - 1)(rng)];
        int best_local = bs;
        int best_i = -1, best_v = 0;
        const auto& cidx = U.contrib[x];
        // sample up to 12 influencing params fully, rest one random value, to stay fast
        int limit = (int)cidx.size();
        for (int t = 0; t < limit; t++) {
            int i = cidx[t];
            int old = p[i];
            for (int v = 0; v < U.M; v++) {
                if (v == old) continue;
                p[i] = v;
                // incremental-ish full recount (N<=16)
                vector<int> nbadv;
                int nbs = U.bad_count(p, &nbadv);
                if (nbs < best_local) {
                    best_local = nbs;
                    best_i = i;
                    best_v = v;
                    bad.swap(nbadv);
                    if (nbs == 0) {
                        best = 0;
                        return true;
                    }
                }
            }
            p[i] = old;
            // restore bad if we mutated via swap only on improvement; if no improvement bad unchanged
        }
        if (best_i >= 0) {
            p[best_i] = best_v;
            bs = best_local;
            best = min(best, bs);
            U.bad_count(p, &bad);
            stall = 0;
        } else {
            int kicks = 1 + (stall / 30);
            for (int k = 0; k < kicks; k++) p[pickp(rng)] = pickm(rng);
            bs = U.bad_count(p, &bad);
            best = min(best, bs);
            stall++;
            if (stall > 400) return false;
        }
        if (steps % 2000 == 0 && best > 0) {
            // progress heartbeat on stderr
        }
    }
    return bs == 0;
}

static void exhaustive_m6_blocks() {
    // 2-block and 3-block exhaustive at M=6, N=7,8,9 for both families.
    vector<int> Ns = {7, 8, 9};
    for (int N : Ns) {
        for (int nb : {2, 3}) {
            // compositions nondecreasing
            vector<vector<int>> parts;
            function<void(int, int, int, vector<int>&)> rec = [&](int remain, int left, int minv, vector<int>& acc) {
                if (left == 1) {
                    if (remain >= minv) {
                        acc.push_back(remain);
                        parts.push_back(acc);
                        acc.pop_back();
                    }
                    return;
                }
                for (int v = minv; v <= remain - minv * (left - 1); v++) {
                    acc.push_back(v);
                    rec(remain - v, left - 1, v, acc);
                    acc.pop_back();
                }
            };
            vector<int> acc;
            rec(N, nb, 1, acc);
            for (int family = 0; family <= 1; family++) {
                int best = 1e9;
                vector<int> bestp, bestsz;
                uint64_t tried = 0;
                for (auto sz : parts) {
                    BlockEval ev;
                    ev.build(6, sz, family);
                    int np = ev.nparam;
                    vector<int> p(np, 0);
                    uint64_t total = 1;
                    for (int i = 0; i < np; i++) total *= 6;
                    for (uint64_t code = 0; code < total; code++) {
                        uint64_t t = code;
                        for (int i = 0; i < np; i++) {
                            p[i] = (int)(t % 6);
                            t /= 6;
                        }
                        int bi = 0;
                        int bs = ev.bad_states(p, &bi);
                        tried++;
                        if (bs < best) {
                            best = bs;
                            bestp = p;
                            bestsz = sz;
                            if (best == 0) break;
                        }
                    }
                    if (best == 0) break;
                }
                cout << "{\"exhaustive\":true,\"M\":6,\"N\":" << N << ",\"nb\":" << nb
                     << ",\"family\":\"" << (family ? "even_cross" : "cut") << "\",\"best_bad_lattice\":" << best
                     << ",\"tried\":" << tried;
                if (best == 0) {
                    cout << ",\"sizes\":";
                    print_vec(bestsz);
                    cout << ",\"params\":";
                    print_vec(bestp);
                }
                cout << "}\n";
                cerr << "exhaustive M=6 N=" << N << " nb=" << nb << " fam=" << family << " best=" << best
                     << " tried=" << tried << "\n";
                if (best == 0) {
                    BlockEval ev;
                    ev.build(6, bestsz, family);
                    int bi = 0;
                    int bs = ev.bad_states(bestp, &bi);
                    emit_block(6, N, bestsz, family, bestp, bs, bi, "cpp_exhaustive");
                }
            }
        }
    }
}

static void walk_campaign(double seconds) {
    uint64_t t0 = now_ms();
    uint64_t end = t0 + (uint64_t)(seconds * 1000);
    mt19937 rng(14);

    struct Seed {
        int M, N, family;
        vector<int> sizes;
        vector<int> p;
    };
    // Embed 3-block seeds as 4-block splits.
    struct S3 {
        int M, N;
        vector<int> sizes, a, win, cr;
    };
    vector<S3> seeds = {
        {6, 8, {1, 3, 4}, {4, 4, 3}, {3, 4, 5}, {3, 1, 2}},
        {12, 14, {4, 4, 6}, {6, 11, 11}, {1, 8, 8}, {5, 7, 9}},
        {12, 15, {2, 2, 11}, {2, 7, 5}, {0, 7, 1}, {10, 9, 1}},
        {24, 26, {1, 6, 19}, {23, 11, 0}, {5, 8, 13}, {2, 17, 2}},
    };

    auto make_split = [](const S3& s, int b, int left) -> Seed {
        Seed o;
        o.M = s.M;
        o.N = s.N;
        o.family = 0;
        int right = s.sizes[b] - left;
        for (int i = 0; i < (int)s.sizes.size(); i++) {
            if (i == b) {
                o.sizes.push_back(left);
                o.sizes.push_back(right);
            } else
                o.sizes.push_back(s.sizes[i]);
        }
        int nb = (int)o.sizes.size();
        o.p.assign(2 * nb + nb * (nb - 1) / 2, 0);
        auto owner = [&](int nu) {
            if (nu < b) return nu;
            if (nu == b || nu == b + 1) return b;
            return nu - 1;
        };
        for (int nu = 0; nu < nb; nu++) {
            int ou = owner(nu);
            o.p[nu] = s.a[ou];
            o.p[nb + nu] = s.win[ou];
        }
        int cidx = 0;
        for (int i = 0; i < nb; i++)
            for (int j = i + 1; j < nb; j++) {
                int oi = owner(i), oj = owner(j);
                if (oi == oj)
                    o.p[2 * nb + cidx] = s.win[oi];
                else {
                    int a = min(oi, oj), c = max(oi, oj);
                    // cr index in original pairs
                    int nb0 = (int)s.sizes.size();
                    int k = 0, val = 0;
                    for (int u = 0; u < nb0; u++)
                        for (int v = u + 1; v < nb0; v++) {
                            if (u == a && v == c) val = s.cr[k];
                            k++;
                        }
                    o.p[2 * nb + cidx] = val;
                }
                cidx++;
            }
        return o;
    };

    vector<Seed> jobs;
    for (auto& s : seeds) {
        for (int b = 0; b < (int)s.sizes.size(); b++)
            for (int left = 1; left < s.sizes[b]; left++) jobs.push_back(make_split(s, b, left));
    }

    cerr << "walk seeds " << jobs.size() << "\n";
    for (auto& job : jobs) {
        if (now_ms() >= end) break;
        BlockEval ev;
        ev.build(job.M, job.sizes, 0);
        int bi0 = 0;
        int bs0 = ev.bad_states(job.p, &bi0);
        cerr << "seed M=" << job.M << " sizes=";
        for (int x : job.sizes) cerr << x << ",";
        cerr << " start_bad_states=" << bs0 << " bad_inputs=" << bi0 << " states=" << ev.states.size() << "\n";
        uint64_t slice = min<uint64_t>(end, now_ms() + 8000);
        int best = bs0;
        mt19937 rr(rng());
        vector<int> p = job.p;
        bool ok = false;
        int restarts = 0;
        while (now_ms() < slice && !ok) {
            restarts++;
            vector<int> q = job.p;
            // small random kick off the seed
            uniform_int_distribution<int> pickp(0, ev.nparam - 1);
            uniform_int_distribution<int> pickm(0, job.M - 1);
            int kicks = restarts == 1 ? 0 : 2;
            for (int k = 0; k < kicks; k++) q[pickp(rr)] = pickm(rr);
            ok = walk_block(ev, q, min(slice, (uint64_t)(now_ms() + 1500)), rr, best);
            if (ok) {
                int bi = 0;
                int bs = ev.bad_states(q, &bi);
                emit_block(job.M, job.N, job.sizes, 0, q, bs, bi, "cpp_walk_split");
                cerr << "CAPTURE cut M=" << job.M << " N=" << job.N << "\n";
                break;
            }
            p = q;
        }
        cerr << "  best_bad_states=" << best << " restarts=" << restarts << "\n";
        // even-cross random from same sizes
        if (now_ms() < end) {
            BlockEval eve;
            eve.build(job.M, job.sizes, 1);
            uint64_t slice2 = min<uint64_t>(end, now_ms() + 4000);
            int best2 = 1e9;
            int restarts2 = 0;
            uniform_int_distribution<int> pickm(0, job.M - 1);
            while (now_ms() < slice2) {
                restarts2++;
                vector<int> q(eve.nparam);
                for (int i = 0; i < eve.nparam; i++) q[i] = pickm(rr);
                bool ok2 = walk_block(eve, q, min(slice2, (uint64_t)(now_ms() + 800)), rr, best2);
                if (ok2) {
                    int bi = 0;
                    int bs = eve.bad_states(q, &bi);
                    emit_block(job.M, job.N, job.sizes, 1, q, bs, bi, "cpp_walk_even");
                    cerr << "CAPTURE even M=" << job.M << " N=" << job.N << "\n";
                    break;
                }
            }
            cerr << "  even best_bad_states=" << best2 << " restarts=" << restarts2 << "\n";
        }
    }

    // Unrestricted walks at M=6 N=8,9,10 and M=12 N=14.
    vector<tuple<int, int>> targets = {{6, 8}, {6, 9}, {6, 10}, {12, 14}};
    for (auto [M, N] : targets) {
        if (now_ms() >= end) break;
        for (int family = 0; family <= 1; family++) {
            if (now_ms() >= end) break;
            Unres U;
            U.build(M, N, family);
            uint64_t slice = min<uint64_t>(end, now_ms() + (N <= 8 ? 12000ull : (N <= 10 ? 10000ull : 8000ull)));
            int best = 1e9;
            int restarts = 0;
            uniform_int_distribution<int> pickm(0, M - 1);
            mt19937 rr(rng());
            cerr << "unres M=" << M << " N=" << N << " fam=" << family << " params=" << U.nparam << "\n";
            while (now_ms() < slice) {
                restarts++;
                vector<int> p(U.nparam);
                for (int i = 0; i < U.nparam; i++) p[i] = pickm(rr);
                bool ok = walk_unres(U, p, min(slice, (uint64_t)(now_ms() + (N <= 8 ? 2000 : 2500))), rr, best);
                if (ok) {
                    emit_unres(U, p, 0, "cpp_walk_unrestricted");
                    cerr << "CAPTURE unres M=" << M << " N=" << N << " fam=" << family << "\n";
                    break;
                }
                if (restarts % 5 == 0) cerr << "  best_bad_inputs=" << best << " restarts=" << restarts << "\n";
            }
            cerr << "  done best_bad_inputs=" << best << " restarts=" << restarts << "\n";
        }
    }
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string mode = argc > 1 ? argv[1] : "walk";
    if (mode == "exhaustive-m6") {
        exhaustive_m6_blocks();
        return 0;
    }
    double seconds = argc > 2 ? atof(argv[2]) : 90.0;
    walk_campaign(seconds);
    return 0;
}
