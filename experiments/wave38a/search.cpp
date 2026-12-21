// Wave 38A: multi-block tensor, projective CRT incidence, punctured
// Reed-Muller / Goppa / quadratic-form constructions for Z/6Z matching vectors.
//
// A family is a list of pairs (u_i, v_i) in (Z/6Z)^m with
//   <u_i, v_i> = 0 (mod 6) and <u_i, v_j> != 0 (mod 6) for i != j.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static const int MOD = 6;

struct Family {
    int m = 0;
    vector<vector<int>> u, v;
    string name;
};

static int ip_mod(const vector<int>& a, const vector<int>& b) {
    int s = 0;
    const int n = (int)a.size();
    const int* pa = a.data();
    const int* pb = b.data();
    for (int i = 0; i < n; ++i) s += pa[i] * pb[i];
    return s % MOD;
}

static bool check_mv(const Family& f, string* err = nullptr) {
    int M = (int)f.u.size();
    if (M == 0 || (int)f.v.size() != M) {
        if (err) *err = "empty or mismatched";
        return false;
    }
    for (int i = 0; i < M; ++i) {
        if ((int)f.u[i].size() != f.m || (int)f.v[i].size() != f.m) {
            if (err) *err = "ragged";
            return false;
        }
    }
    const int m = f.m;
    for (int i = 0; i < M; ++i) {
        const int* ui = f.u[i].data();
        int diag = 0;
        const int* vi = f.v[i].data();
        for (int k = 0; k < m; ++k) diag += ui[k] * vi[k];
        if (diag % MOD != 0) {
            if (err) *err = "diagonal";
            return false;
        }
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            const int* vj = f.v[j].data();
            int s = 0;
            for (int k = 0; k < m; ++k) s += ui[k] * vj[k];
            if (s % MOD == 0) {
                if (err) *err = "off-diagonal";
                return false;
            }
        }
    }
    return true;
}

static bool load_family(const string& path, Family& f) {
    ifstream in(path);
    if (!in) return false;
    int M;
    in >> f.m >> M;
    f.u.assign(M, vector<int>(f.m));
    f.v.assign(M, vector<int>(f.m));
    for (int i = 0; i < M; ++i) {
        for (int k = 0; k < f.m; ++k) in >> f.u[i][k];
        for (int k = 0; k < f.m; ++k) in >> f.v[i][k];
    }
    return (bool)in || M == 0;
}

static void save_family(const string& path, const Family& f) {
    ofstream out(path);
    out << f.m << " " << f.u.size() << "\n";
    for (size_t i = 0; i < f.u.size(); ++i) {
        for (int k = 0; k < f.m; ++k) out << f.u[i][k] << (k + 1 == f.m ? "" : " ");
        out << " ";
        for (int k = 0; k < f.m; ++k) out << f.v[i][k] << (k + 1 == f.m ? "" : " ");
        out << "\n";
    }
}

static uint64_t pack_vec(const vector<int>& a) {
    uint64_t x = 0;
    for (int v : a) x = x * 6 + (uint64_t)v;
    return x;
}

// ---------- translated orbits ----------
struct Mark {
    int dx, dy;
};
struct Pattern {
    int a, b;
    vector<Mark> marks;
};

static void gen_orbit(int m, const Pattern& p, Family& f, set<pair<uint64_t, uint64_t>>& seen) {
    int t = (int)p.marks.size();
    vector<int> idx(t);
    iota(idx.begin(), idx.end(), 0);
    vector<Mark> marks = p.marks;
    sort(marks.begin(), marks.end(), [](const Mark& x, const Mark& y) {
        return x.dx < y.dx || (x.dx == y.dx && x.dy < y.dy);
    });
    set<vector<pair<int, int>>> orders;
    do {
        vector<pair<int, int>> ord;
        for (auto& mk : marks) ord.push_back({mk.dx, mk.dy});
        orders.insert(ord);
    } while (next_permutation(marks.begin(), marks.end(), [](const Mark& x, const Mark& y) {
        return x.dx < y.dx || (x.dx == y.dx && x.dy < y.dy);
    }));

    vector<int> pos(t);
    function<void(int, int)> rec = [&](int start, int filled) {
        if (filled == t) {
            for (const auto& ord : orders) {
                vector<int> x(m, p.a), y(m, p.b);
                for (int i = 0; i < t; ++i) {
                    x[pos[i]] = (p.a + ord[i].first) % 6;
                    y[pos[i]] = (p.b + ord[i].second) % 6;
                }
                auto key = make_pair(pack_vec(x), pack_vec(y));
                if (seen.insert(key).second) {
                    f.u.push_back(move(x));
                    f.v.push_back(move(y));
                }
            }
            return;
        }
        for (int i = start; i <= m - (t - filled); ++i) {
            pos[filled] = i;
            rec(i + 1, filled + 1);
        }
    };
    rec(0, 0);
}

static Family orbit_union(int m, const vector<Pattern>& pats, const string& name) {
    Family f;
    f.m = m;
    f.name = name;
    set<pair<uint64_t, uint64_t>> seen;
    for (const auto& p : pats) gen_orbit(m, p, f, seen);
    return f;
}

static Pattern P(int a, int b, initializer_list<pair<int, int>> marks) {
    Pattern p;
    p.a = a;
    p.b = b;
    for (auto mk : marks) p.marks.push_back({mk.first, mk.second});
    return p;
}

static Family standing_family(int m) {
    // Muse / Wave 24D translated-orbit records used as finite comparison families.
    if (m == 8) return orbit_union(8, {P(0, 3, {{1, 1}, {1, 1}, {5, 5}}), P(2, 3, {{1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(2, 2, {{1, 1}, {1, 1}})}, "stand-m8");
    if (m == 9) return orbit_union(9, {P(0, 3, {{1, 1}, {1, 1}, {5, 5}}), P(2, 3, {{1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(1, 1, {{3, 3}})}, "stand-m9");
    if (m == 10) return orbit_union(10, {P(0, 5, {{1, 1}, {1, 1}, {3, 3}}), P(2, 2, {{1, 1}, {3, 3}}), P(3, 2, {{1, 1}, {4, 4}}), P(1, 3, {{2, 2}, {2, 2}}), P(2, 5, {{1, 1}}), P(5, 2, {{1, 1}})}, "stand-m10");
    if (m == 11) return orbit_union(11, {P(0, 3, {{1, 1}, {1, 1}, {5, 5}}), P(3, 2, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}})}, "stand-m11");
    if (m == 12) return orbit_union(12, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(2, 5, {{1, 1}, {1, 1}, {1, 1}}), P(3, 2, {{1, 1}, {4, 4}}), P(1, 5, {{1, 2}, {1, 2}}), P(1, 1, {})}, "stand-m12");
    if (m == 13) return orbit_union(13, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(1, 4, {{1, 1}, {1, 1}, {5, 5}}), P(2, 1, {{1, 3}})}, "stand-m13");
    if (m == 14) return orbit_union(14, {P(2, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(3, 0, {{1, 1}, {1, 1}, {5, 5}}), P(3, 1, {{1, 2}, {1, 2}})}, "stand-m14");
    if (m == 15) return orbit_union(15, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(5, 4, {{1, 1}, {1, 1}, {5, 5}}), P(1, 1, {{3, 3}})}, "stand-m15");
    if (m == 16) return orbit_union(16, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(5, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}})}, "stand-m16");
    if (m == 17) return orbit_union(17, {P(1, 2, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(2, 5, {{1, 1}, {1, 1}, {5, 5}})}, "stand-m17");
    if (m == 18) return orbit_union(18, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(2, 5, {{1, 1}, {1, 1}, {1, 1}}), P(3, 2, {{1, 1}, {4, 4}}), P(1, 5, {{1, 2}, {1, 2}}), P(1, 1, {})}, "stand-m18");
    if (m == 19) return orbit_union(19, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(1, 4, {{1, 1}, {1, 1}, {5, 5}}), P(2, 1, {{1, 3}})}, "stand-m19");
    if (m == 20) return orbit_union(20, {P(2, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(3, 0, {{1, 1}, {1, 1}, {5, 5}}), P(3, 1, {{1, 2}, {1, 2}})}, "stand-m20");
    if (m == 21) return orbit_union(21, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(5, 4, {{1, 1}, {1, 1}, {5, 5}}), P(1, 1, {{3, 3}})}, "stand-m21");
    if (m == 22) return orbit_union(22, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(5, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}})}, "stand-m22");
    if (m == 23) return orbit_union(23, {P(1, 2, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(2, 5, {{1, 1}, {1, 1}, {5, 5}})}, "stand-m23");
    if (m == 24) return orbit_union(24, {P(0, 5, {{1, 1}, {1, 1}, {1, 1}, {1, 1}, {1, 1}}), P(2, 5, {{1, 1}, {1, 1}, {1, 1}}), P(3, 2, {{1, 1}, {4, 4}}), P(1, 5, {{1, 2}, {1, 2}}), P(1, 1, {})}, "stand-m24");
    return Family{};
}

static int standing_M(int m) {
    switch (m) {
        case 6: return 124;
        case 17: return 8228;
        case 18: return 9844;
        case 19: return 14554;
        case 20: return 19114;
        case 21: return 24360;
        case 22: return 33649;
        case 23: return 38962;
        case 24: return 45357;
        default: return 0;
    }
}

static array<int, 6> residue_hist(const Family& f, bool offdiag) {
    array<int, 6> h{};
    int M = (int)f.u.size();
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            if (offdiag && i == j) continue;
            if (!offdiag && i != j) continue;
            h[ip_mod(f.u[i], f.v[j])]++;
        }
    }
    return h;
}

static bool residues_cancel(const array<int, 6>& ha, const array<int, 6>& hb) {
    for (int a = 1; a < 6; ++a) if (ha[a])
        for (int b = 1; b < 6; ++b) if (hb[b])
            if ((a + b) % 6 == 0) return true;
    return false;
}

static Family concat_pair(const Family& A, const Family& B, int ia, int ib, int scale_u, int scale_v) {
    Family f;
    f.m = A.m + B.m;
    f.u.resize(1);
    f.v.resize(1);
    f.u[0] = A.u[ia];
    f.v[0] = A.v[ia];
    for (int k = 0; k < B.m; ++k) {
        f.u[0].push_back((scale_u * B.u[ib][k]) % 6);
        f.v[0].push_back((scale_v * B.v[ib][k]) % 6);
    }
    return f;
}

static Family direct_sum_product(const Family& A, const Family& B, int scale_u, int scale_v, const string& name) {
    Family f;
    f.m = A.m + B.m;
    f.name = name;
    int MA = (int)A.u.size(), MB = (int)B.u.size();
    f.u.reserve((size_t)MA * MB);
    f.v.reserve((size_t)MA * MB);
    for (int i = 0; i < MA; ++i) {
        for (int j = 0; j < MB; ++j) {
            vector<int> uu = A.u[i], vv = A.v[i];
            for (int k = 0; k < B.m; ++k) {
                uu.push_back((scale_u * B.u[j][k]) % 6);
                vv.push_back((scale_v * B.v[j][k]) % 6);
            }
            f.u.push_back(move(uu));
            f.v.push_back(move(vv));
        }
    }
    return f;
}

static Family greedy_subfamily(const Family& cand, int limit_pairs, mt19937& rng) {
    int M = (int)cand.u.size();
    vector<int> order(M);
    iota(order.begin(), order.end(), 0);
    shuffle(order.begin(), order.end(), rng);
    Family out;
    out.m = cand.m;
    out.name = cand.name + "-greedy";
    const int m = cand.m;
    int checked = 0;
    for (int idx : order) {
        if (limit_pairs > 0 && checked >= limit_pairs) break;
        ++checked;
        const int* cu = cand.u[idx].data();
        const int* cv = cand.v[idx].data();
        int diag = 0;
        for (int k = 0; k < m; ++k) diag += cu[k] * cv[k];
        if (diag % MOD != 0) continue;
        bool ok = true;
        for (size_t t = 0; t < out.u.size(); ++t) {
            const int* ov = out.v[t].data();
            const int* ou = out.u[t].data();
            int s1 = 0, s2 = 0;
            for (int k = 0; k < m; ++k) {
                s1 += cu[k] * ov[k];
                s2 += ou[k] * cv[k];
            }
            if (s1 % MOD == 0 || s2 % MOD == 0) {
                ok = false;
                break;
            }
        }
        if (ok) {
            out.u.push_back(cand.u[idx]);
            out.v.push_back(cand.v[idx]);
        }
    }
    return out;
}

static void product_pair(const Family& A, const Family& B, int ia, int ib,
                         vector<int>& uu, vector<int>& vv) {
    uu = A.u[ia];
    vv = A.v[ia];
    uu.insert(uu.end(), B.u[ib].begin(), B.u[ib].end());
    vv.insert(vv.end(), B.v[ib].begin(), B.v[ib].end());
}

static Family slice_expand_product(const Family& A, const Family& B, mt19937& rng) {
    // Each fixed left index gives a slice isomorphic to B. Start from one
    // slice, then greedily add product pairs from the other slices.
    int MA = (int)A.u.size(), MB = (int)B.u.size();
    Family out;
    out.m = A.m + B.m;
    out.name = "slice-expand";
    vector<int> uu, vv;
    for (int j = 0; j < MB; ++j) {
        product_pair(A, B, 0, j, uu, vv);
        out.u.push_back(uu);
        out.v.push_back(vv);
    }
    vector<pair<int, int>> order;
    order.reserve((size_t)(MA - 1) * MB);
    for (int i = 1; i < MA; ++i) for (int j = 0; j < MB; ++j) order.push_back({i, j});
    shuffle(order.begin(), order.end(), rng);
    const int m = out.m;
    int added = 0;
    int trials = 0;
    const int trial_cap = MB > 2000 ? 2500 : 12000;
    for (auto [ia, ib] : order) {
        if (trials++ >= trial_cap) break;
        product_pair(A, B, ia, ib, uu, vv);
        const int* cu = uu.data();
        const int* cv = vv.data();
        bool ok = true;
        for (size_t t = 0; t < out.u.size(); ++t) {
            const int* ov = out.v[t].data();
            const int* ou = out.u[t].data();
            int s1 = 0, s2 = 0;
            for (int k = 0; k < m; ++k) {
                s1 += cu[k] * ov[k];
                s2 += ou[k] * cv[k];
            }
            if (s1 % MOD == 0 || s2 % MOD == 0) {
                ok = false;
                break;
            }
        }
        if (ok) {
            out.u.push_back(uu);
            out.v.push_back(vv);
            ++added;
        }
        if (added > 20000) break;
    }
    return out;
}

static Family pad_family(const Family& f, int m) {
    Family g = f;
    g.m = m;
    for (auto& row : g.u) row.resize(m, 0);
    for (auto& row : g.v) row.resize(m, 0);
    return g;
}

// ---------- projective geometry ----------
static vector<vector<int>> pg_points(int r, int q) {
    // Points of PG(r,q): nonzero vectors in F_q^{r+1} with first nonzero coord = 1.
    vector<vector<int>> pts;
    int dim = r + 1;
    vector<int> x(dim, 0);
    function<void(int, bool)> rec = [&](int i, bool started) {
        if (i == dim) {
            if (started) pts.push_back(x);
            return;
        }
        for (int a = 0; a < q; ++a) {
            if (!started && a == 0) {
                x[i] = 0;
                rec(i + 1, false);
            } else if (!started && a != 1) {
                continue;
            } else {
                x[i] = a;
                rec(i + 1, true);
            }
        }
    };
    rec(0, false);
    return pts;
}

static int mod_q(int x, int q) {
    x %= q;
    if (x < 0) x += q;
    return x;
}

static vector<vector<int>> pg_hyperplanes(int r, int q, const vector<vector<int>>& pts) {
    // Hyperplanes as kernels of nonzero linear forms, normalized like points.
    auto forms = pg_points(r, q);
    vector<vector<int>> incs;
    for (const auto& f : forms) {
        vector<int> inc(pts.size(), 0);
        for (size_t i = 0; i < pts.size(); ++i) {
            int s = 0;
            for (size_t k = 0; k < f.size(); ++k) s += f[k] * pts[i][k];
            if (mod_q(s, q) == 0) inc[i] = 1;
        }
        incs.push_back(move(inc));
    }
    return incs;
}

static int lift_crt(int a2, int a3) {
    // Unique x mod 6 with x ≡ a2 (mod 2), x ≡ a3 (mod 3).
    for (int x = 0; x < 6; ++x) if (x % 2 == (a2 & 1) && x % 3 == mod_q(a3, 3)) return x;
    return 0;
}

static Family projective_lines_family(int r, int q, int lift_mode) {
    auto pts = pg_points(r, q);
    auto hyps = pg_hyperplanes(r, q, pts);
    Family f;
    f.m = (int)pts.size();
    f.name = "pg-" + to_string(r) + "-" + to_string(q);
    for (const auto& inc : hyps) {
        vector<int> uu(f.m), vv(f.m);
        for (int i = 0; i < f.m; ++i) {
            if (lift_mode == 0) {
                uu[i] = inc[i];
                vv[i] = inc[i];
            } else if (lift_mode == 1) {
                uu[i] = inc[i] ? 3 : 0;
                vv[i] = inc[i] ? 2 : 0;
            } else {
                uu[i] = lift_crt(inc[i], inc[i] % 3);
                vv[i] = lift_crt(inc[i], (2 * inc[i]) % 3);
            }
        }
        f.u.push_back(uu);
        f.v.push_back(vv);
    }
    return f;
}

static Family projective_product_crt(int r2, int s3, int puncture_to) {
    auto p2 = pg_points(r2, 2);
    auto p3 = pg_points(s3, 3);
    auto h2 = pg_hyperplanes(r2, 2, p2);
    auto h3 = pg_hyperplanes(s3, 3, p3);
    int n2 = (int)p2.size(), n3 = (int)p3.size();
    int m = n2 * n3;
    Family raw;
    raw.m = m;
    raw.name = "pgprod";
    for (const auto& a : h2) {
        for (const auto& b : h3) {
            vector<int> uu(m), vv(m);
            for (int i = 0; i < n2; ++i) {
                for (int j = 0; j < n3; ++j) {
                    int idx = i * n3 + j;
                    int bit = a[i];
                    int trit = b[j];
                    uu[idx] = lift_crt(bit, trit);
                    vv[idx] = lift_crt(bit, (trit == 0 ? 0 : (3 - trit) % 3));
                }
            }
            raw.u.push_back(move(uu));
            raw.v.push_back(move(vv));
        }
    }
    if (puncture_to > 0 && puncture_to < m) {
        for (auto& row : raw.u) row.resize(puncture_to);
        for (auto& row : raw.v) row.resize(puncture_to);
        raw.m = puncture_to;
    }
    return raw;
}

// ---------- quadratic forms ----------
static Family quadratic_eval_family(int nvar, int field, int lift) {
    // Coordinates indexed by a subset of F_field^{nvar}. For finite m we use all vectors.
    int q = field;
    int m = 1;
    for (int i = 0; i < nvar; ++i) m *= q;
    Family f;
    f.m = m;
    f.name = "quad";
    vector<vector<int>> pts(m, vector<int>(nvar));
    for (int x = 0; x < m; ++x) {
        int t = x;
        for (int k = 0; k < nvar; ++k) {
            pts[x][k] = t % q;
            t /= q;
        }
    }
    // One pair per point a: u_a(x) = lift( <a,x> ), v_a(x) = lift( Q(x) + <a,x> )
    for (int ai = 0; ai < m; ++ai) {
        vector<int> uu(m), vv(m);
        for (int x = 0; x < m; ++x) {
            int dot = 0, quad = 0;
            for (int k = 0; k < nvar; ++k) {
                dot += pts[ai][k] * pts[x][k];
                quad += pts[x][k] * pts[x][k];
            }
            dot = mod_q(dot, q);
            quad = mod_q(quad, q);
            int left = dot;
            int right = mod_q(quad + dot, q);
            if (lift == 0) {
                uu[x] = left % 6;
                vv[x] = right % 6;
            } else if (q == 2) {
                uu[x] = left ? 3 : 0;
                vv[x] = right ? 3 : 1;
            } else {
                uu[x] = lift_crt(left & 1, left);
                vv[x] = lift_crt(right & 1, right);
            }
        }
        f.u.push_back(move(uu));
        f.v.push_back(move(vv));
    }
    return f;
}

// ---------- Reed-Muller ----------
static int binom_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return (int)r;
}

static vector<vector<int>> rm_generators(int rdeg, int nvar) {
    int n = 1 << nvar;
    vector<vector<int>> rows;
    // monomials of degree <= rdeg on F_2^{nvar}
    for (int mask = 0; mask < n; ++mask) {
        if (__builtin_popcount(mask) > rdeg) continue;
        vector<int> row(n);
        for (int x = 0; x < n; ++x) row[x] = ((x & mask) == mask) ? 1 : 0;
        rows.push_back(move(row));
    }
    return rows;
}

static vector<vector<int>> rm_codewords(int rdeg, int nvar, int max_words) {
    auto gens = rm_generators(rdeg, nvar);
    int k = (int)gens.size();
    int n = 1 << nvar;
    vector<vector<int>> words;
    int limit = 1 << min(k, 16);
    for (int msg = 0; msg < limit && (int)words.size() < max_words; ++msg) {
        vector<int> w(n, 0);
        for (int i = 0; i < k && i < 16; ++i) if (msg & (1 << i)) {
            for (int x = 0; x < n; ++x) w[x] ^= gens[i][x];
        }
        words.push_back(move(w));
    }
    return words;
}

static Family rm_lift_family(int rdeg, int nvar, int lift, int puncture) {
    auto words = rm_codewords(rdeg, nvar, 4096);
    int n = 1 << nvar;
    int m = puncture > 0 ? min(puncture, n) : n;
    Family f;
    f.m = m;
    f.name = "rm";
    for (const auto& w : words) {
        vector<int> uu(m), vv(m);
        int wt = 0;
        for (int i = 0; i < m; ++i) wt += w[i];
        for (int i = 0; i < m; ++i) {
            if (lift == 0) {
                uu[i] = w[i];
                vv[i] = w[i];
            } else if (lift == 1) {
                uu[i] = w[i] ? 1 : 0;
                vv[i] = w[i] ? 5 : 1;  // try to make diagonal vanish after puncture
            } else {
                uu[i] = w[i] ? 3 : 0;
                vv[i] = w[i] ? 2 : 0;
            }
        }
        f.u.push_back(move(uu));
        f.v.push_back(move(vv));
    }
    return f;
}

// ---------- binary Goppa (small) ----------
static int gf_mul(int a, int b, int modpoly, int nvar) {
    int res = 0;
    int mod = modpoly;
    while (b) {
        if (b & 1) res ^= a;
        b >>= 1;
        a <<= 1;
        if (a & (1 << nvar)) a ^= mod;
    }
    return res;
}

static int gf_pow(int a, int e, int modpoly, int nvar) {
    int r = 1;
    while (e) {
        if (e & 1) r = gf_mul(r, a, modpoly, nvar);
        a = gf_mul(a, a, modpoly, nvar);
        e >>= 1;
    }
    return r;
}

static int gf_inv(int a, int modpoly, int nvar) {
    if (a == 0) return 0;
    return gf_pow(a, (1 << nvar) - 2, modpoly, nvar);
}

static Family goppa_family(int nvar, int tdeg, int puncture) {
    // Narrow-sense binary Goppa code with g(z) = z^tdeg + z + 1 over F_{2^nvar},
    // length 2^nvar, using a random-looking but deterministic generator sample.
    int modpoly = 0;
    if (nvar == 4) modpoly = 0b10011;       // x^4 + x + 1
    else if (nvar == 5) modpoly = 0b100101;  // x^5 + x^2 + 1
    else return Family{};
    int n = 1 << nvar;
    auto g_eval = [&](int z) {
        int zz = gf_pow(z, tdeg, modpoly, nvar);
        return zz ^ z ^ 1;
    };
    // Build parity rows: for each support point L, contribution of coordinate L is
    // 1/g(L) * (L^0, L^1, ..., L^{t-1}) in F_q, expanded to bits. We only need
    // codewords, so enumerate low-weight messages via systematic sampling of RM-like
    // evaluations f(L) = Tr( a / g(L) ) style words, plus the zero word.
    vector<vector<int>> words;
    words.push_back(vector<int>(n, 0));
    for (int a = 1; a < n; ++a) {
        vector<int> w(n);
        for (int L = 0; L < n; ++L) {
            int gL = g_eval(L);
            if (gL == 0) {
                w[L] = 0;
                continue;
            }
            int val = gf_mul(a, gf_inv(gL, modpoly, nvar), modpoly, nvar);
            // absolute trace
            int tr = 0, x = val;
            for (int i = 0; i < nvar; ++i) {
                tr ^= x;
                x = gf_mul(x, x, modpoly, nvar);
            }
            w[L] = tr & 1;
        }
        words.push_back(move(w));
    }
    int m = puncture > 0 ? min(puncture, n) : n;
    Family f;
    f.m = m;
    f.name = "goppa";
    for (const auto& w : words) {
        vector<int> uu(m), vv(m);
        for (int i = 0; i < m; ++i) {
            uu[i] = w[i] ? 1 : 0;
            vv[i] = w[i] ? 1 : 0;
        }
        f.u.push_back(uu);
        f.v.push_back(vv);
        // second lift
        for (int i = 0; i < m; ++i) {
            uu[i] = w[i] ? 3 : 2;
            vv[i] = w[i] ? 2 : 3;
        }
        f.u.push_back(uu);
        f.v.push_back(vv);
    }
    return f;
}

// ---------- Grolmusz / BBR linearization ----------
static int crt6(int a2, int a3) { return lift_crt(a2, a3); }

static pair<int, int> bbr_exponents(int h) {
    int best_d = h, best_a = 0, best_b = 0;
    for (int a = 0; a <= 8; ++a) {
        for (int b = 0; b <= 6; ++b) {
            long long mod = 1;
            for (int i = 0; i < a; ++i) mod *= 2;
            for (int i = 0; i < b; ++i) mod *= 3;
            if (mod <= h) continue;
            int deg = 0;
            if (a > 0) deg = max(deg, (1 << a) - 1);
            if (b > 0) {
                int p = 1;
                for (int i = 0; i < b; ++i) p *= 3;
                deg = max(deg, p - 1);
            }
            if (deg < best_d) {
                best_d = deg;
                best_a = a;
                best_b = b;
            }
        }
    }
    return {best_a, best_b};
}

static int bbr_eval_weight(int w, int a, int b) {
    int f2 = 1, f3 = 1;
    if (a > 0) f2 = (w % (1 << a) == 0) ? 0 : 1;
    else f2 = (w == 0) ? 0 : 1;
    if (b > 0) {
        int mod = 1;
        for (int i = 0; i < b; ++i) mod *= 3;
        f3 = (w % mod == 0) ? 0 : 1;
    } else f3 = (w == 0) ? 0 : 1;
    if (w == 0) return 0;
    return crt6(f2, f3);
}

static vector<int> monomials_upto(int h, int d) {
    int n = 1 << h;
    vector<int> masks;
    for (int mask = 0; mask < n; ++mask) if (__builtin_popcount(mask) <= d) masks.push_back(mask);
    return masks;
}

static vector<int> multilinear_coeffs(const vector<int>& truth, int h) {
    int n = 1 << h;
    vector<int> coef(n, 0);
    for (int mask = 0; mask < n; ++mask) {
        int s = 0;
        int sub = mask;
        while (true) {
            int bits = __builtin_popcount(mask ^ sub);
            int term = truth[sub];
            if (bits & 1) s -= term;
            else s += term;
            if (sub == 0) break;
            sub = (sub - 1) & mask;
        }
        s %= 6;
        if (s < 0) s += 6;
        coef[mask] = s;
    }
    return coef;
}

static Family grolmusz_family(int h, bool puncture_zero_cols) {
    auto [a, b] = bbr_exponents(h);
    int deg = 0;
    if (a) deg = max(deg, (1 << a) - 1);
    if (b) {
        int p = 1;
        for (int i = 0; i < b; ++i) p *= 3;
        deg = max(deg, p - 1);
    }
    int n = 1 << h;
    vector<int> truth(n);
    for (int x = 0; x < n; ++x) truth[x] = bbr_eval_weight(__builtin_popcount(x), a, b);
    auto masks = monomials_upto(h, deg);
    Family f;
    f.name = "grolmusz-h" + to_string(h);
    vector<vector<int>> U, V;
    for (int pt = 0; pt < n; ++pt) {
        vector<int> uu(masks.size());
        for (size_t i = 0; i < masks.size(); ++i) uu[i] = ((pt & masks[i]) == masks[i]) ? 1 : 0;
        U.push_back(move(uu));
    }
    for (int bt = 0; bt < n; ++bt) {
        vector<int> gtruth(n);
        for (int x = 0; x < n; ++x) gtruth[x] = truth[x ^ bt];
        auto coef = multilinear_coeffs(gtruth, h);
        vector<int> vv(masks.size());
        for (size_t i = 0; i < masks.size(); ++i) vv[i] = coef[masks[i]];
        V.push_back(move(vv));
    }
    // Optional puncture: drop coordinates that are identically zero on every right vector.
    vector<int> keep;
    for (size_t c = 0; c < masks.size(); ++c) {
        bool used = !puncture_zero_cols;
        if (puncture_zero_cols) {
            for (int i = 0; i < n; ++i) if (V[i][c] != 0) { used = true; break; }
        } else used = true;
        if (used) keep.push_back((int)c);
    }
    f.m = (int)keep.size();
    f.u.resize(n);
    f.v.resize(n);
    for (int i = 0; i < n; ++i) {
        f.u[i].resize(f.m);
        f.v[i].resize(f.m);
        for (int k = 0; k < f.m; ++k) {
            f.u[i][k] = U[i][keep[k]];
            f.v[i][k] = V[i][keep[k]];
        }
    }
    return f;
}

static double asymptotic_c(long long M, int m) {
    if (M <= 1 || m <= 2) return 0;
    double lm = log((double)m);
    double llm = log(lm);
    if (llm <= 0) return 0;
    return log((double)M) * llm / (lm * lm);
}

// ---------- greedy insertion of isotropic pairs ----------
static bool compatible_with(const Family& f, const vector<int>& u, const vector<int>& v) {
    if (ip_mod(u, v) != 0) return false;
    for (size_t i = 0; i < f.u.size(); ++i) {
        if (ip_mod(u, f.v[i]) == 0) return false;
        if (ip_mod(f.u[i], v) == 0) return false;
    }
    return true;
}

static int try_insert(Family& f, int trials, mt19937& rng) {
    uniform_int_distribution<int> coord(0, 5);
    int added = 0;
    for (int t = 0; t < trials; ++t) {
        vector<int> u(f.m), v(f.m);
        for (int k = 0; k < f.m; ++k) {
            u[k] = coord(rng);
            v[k] = coord(rng);
        }
        // repair last coordinate to force diagonal 0 if possible
        int s = 0;
        for (int k = 0; k < f.m - 1; ++k) s += u[k] * v[k];
        bool found = false;
        for (int a = 0; a < 6 && !found; ++a) {
            for (int b = 0; b < 6; ++b) {
                if ((s + a * b) % 6 == 0) {
                    u[f.m - 1] = a;
                    v[f.m - 1] = b;
                    found = true;
                    break;
                }
            }
        }
        if (compatible_with(f, u, v)) {
            f.u.push_back(u);
            f.v.push_back(v);
            ++added;
        }
    }
    return added;
}

static Family kronecker_product(const Family& A, const Family& B) {
    Family f;
    f.m = A.m * B.m;
    f.name = "kronecker";
    for (size_t i = 0; i < A.u.size(); ++i) {
        for (size_t j = 0; j < B.u.size(); ++j) {
            vector<int> uu, vv;
            uu.reserve(f.m);
            vv.reserve(f.m);
            for (int x = 0; x < A.m; ++x) {
                for (int y = 0; y < B.m; ++y) {
                    uu.push_back((A.u[i][x] * B.u[j][y]) % 6);
                    vv.push_back((A.v[i][x] * B.v[j][y]) % 6);
                }
            }
            f.u.push_back(move(uu));
            f.v.push_back(move(vv));
        }
    }
    return f;
}

static bool unit_residues(const Family& f) {
    int M = (int)f.u.size();
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            if (i == j) continue;
            int r = ip_mod(f.u[i], f.v[j]);
            if (r != 1 && r != 5) return false;
        }
    }
    return M > 0;
}

static Family random_restricted_search(int m, int target, const set<int>& allowed, int trials, mt19937& rng) {
    Family f;
    f.m = m;
    f.name = "restricted";
    uniform_int_distribution<int> coord(0, 5);
    for (int t = 0; t < trials && (int)f.u.size() < target; ++t) {
        vector<int> u(m), v(m);
        for (int k = 0; k < m; ++k) {
            u[k] = coord(rng);
            v[k] = coord(rng);
        }
        int s = 0;
        for (int k = 0; k < m - 1; ++k) s += u[k] * v[k];
        bool placed = false;
        for (int a = 0; a < 6 && !placed; ++a) for (int b = 0; b < 6 && !placed; ++b) {
            if ((s + a * b) % 6) continue;
            u[m - 1] = a;
            v[m - 1] = b;
            bool ok = true;
            for (size_t i = 0; i < f.u.size(); ++i) {
                int r1 = ip_mod(u, f.v[i]);
                int r2 = ip_mod(f.u[i], v);
                if (r1 == 0 || r2 == 0 || (!allowed.empty() && (!allowed.count(r1) || !allowed.count(r2)))) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                f.u.push_back(u);
                f.v.push_back(v);
                placed = true;
            }
        }
    }
    return f;
}

struct Best {
    Family fam;
    string tag;
};

static void consider(Best& best, const Family& f, const string& tag, map<int, Best>& by_m) {
    string err;
    if (!check_mv(f, &err)) {
        cout << "REJECT " << tag << " m=" << f.m << " M=" << f.u.size() << " reason=" << err << "\n";
        return;
    }
    int M = (int)f.u.size();
    double c = asymptotic_c(M, f.m);
    int avg_wt = 0;
    for (const auto& row : f.u) for (int x : row) if (x) ++avg_wt;
    if (!f.u.empty()) avg_wt /= (int)f.u.size();
    cout << "OK " << tag << " m=" << f.m << " M=" << M << " c_hat=" << c
         << " avg_support=" << avg_wt << " standing=" << standing_M(f.m) << "\n";
    if (M > (int)best.fam.u.size() && f.m == best.fam.m) {
        best.fam = f;
        best.tag = tag;
    }
    if (!by_m.count(f.m) || M > (int)by_m[f.m].fam.u.size()) {
        by_m[f.m] = Best{f, tag};
    }
}

static void consider_greedy(Best& best, Family cand, const string& tag, map<int, Best>& by_m, mt19937& rng, int passes) {
    Family g = greedy_subfamily(cand, 0, rng);
    consider(best, g, tag + "-greedy", by_m);
    for (int p = 1; p < passes; ++p) {
        Family h = greedy_subfamily(cand, 0, rng);
        if (h.u.size() > g.u.size()) g = h;
    }
    if (g.u.size() > 0) consider(best, g, tag + "-greedy-best", by_m);
}

int main(int argc, char** argv) {
    string mode = argc > 1 ? argv[1] : "all";
    string outdir = argc > 2 ? argv[2] : "experiments/wave38a/out";
    mt19937 rng(38);
    map<int, Best> by_m;
    Best dummy;
    dummy.fam.m = -1;

    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    };

    if (mode == "standing" || mode == "all") {
        for (int m : {8, 9, 10, 12, 16, 17, 18, 20, 24}) {
            Family f = standing_family(m);
            consider(dummy, f, f.name, by_m);
            auto h = residue_hist(f, true);
            cout << "RESIDUES m=" << m;
            for (int r = 0; r < 6; ++r) cout << " " << r << ":" << h[r];
            cout << "\n";
        }
        // m=6 seed from file if present
        Family m6;
        if (load_family(outdir + "/seeds/m6.txt", m6)) {
            m6.name = "seed-m6";
            consider(dummy, m6, "seed-m6", by_m);
        }
    }

    if (mode == "tensor" || mode == "all") {
        vector<int> dims = {8, 9, 10, 11, 12};
        map<int, Family> base;
        for (int m : {6, 8, 9, 10, 11, 12, 13, 14, 15, 16}) {
            Family f;
            if (m == 6) {
                if (!load_family(outdir + "/seeds/m6.txt", f)) continue;
            } else f = standing_family(m);
            if (f.u.empty()) continue;
            base[m] = f;
        }
        for (auto& [m1, A] : base) {
            for (auto& [m2, B] : base) {
                int m = m1 + m2;
                if (m < 17 || m > 24) continue;
                for (int su : {1, 5}) {
                    for (int sv : {1}) {
                        Family scaledB = B;
                        for (auto& row : scaledB.u) for (int& x : row) x = (su * x) % 6;
                        for (auto& row : scaledB.v) for (int& x : row) x = (sv * x) % 6;
                        string tag = "tensor-m" + to_string(m1) + "+" + to_string(m2) + "-s" + to_string(su) + to_string(sv);
                        Family slice = slice_expand_product(A, scaledB, rng);
                        consider(dummy, slice, tag + "-slice", by_m);
                        if (elapsed() > 150) break;
                    }
                    if (elapsed() > 150) break;
                }
                if (elapsed() > 150) break;
            }
            if (elapsed() > 150) break;
        }

        // Restricted-residue local families, then direct-sum if residues permit.
        for (int mloc : {4, 5, 6, 7, 8}) {
            set<int> allow12{1, 2};
            set<int> allow45{4, 5};
            Family r12 = random_restricted_search(mloc, 80, allow12, 20000, rng);
            Family r45 = random_restricted_search(mloc, 80, allow45, 20000, rng);
            cout << "RESTRICT m=" << mloc << " M12=" << r12.u.size() << " M45=" << r45.u.size() << "\n";
            if (check_mv(r12)) consider(dummy, r12, "restrict12-m" + to_string(mloc), by_m);
            if (r12.u.size() >= 2) {
                Family p2 = direct_sum_product(r12, r12, 1, 1, "restrict-square");
                auto h = residue_hist(r12, true);
                if (!residues_cancel(h, h) && check_mv(p2)) {
                    consider(dummy, p2, "restrict-square-m" + to_string(2 * mloc), by_m);
                    if (2 * mloc >= 8) {
                        Family p3 = direct_sum_product(p2, r12, 1, 1, "restrict-cube");
                        if ((int)p3.u.size() < 200000) consider(dummy, p3, "restrict-cube", by_m);
                    }
                } else if (p2.u.size() <= 20000) {
                    consider_greedy(dummy, p2, "restrict-square", by_m, rng, 2);
                }
            }
            if (elapsed() > 160) break;
        }

        // Unit-residue families, then Kronecker products. Products of residues
        // in {1,5} stay in {1,5}, so a unit family would tensor without cancellation.
        for (int mloc : {3, 4, 5, 6}) {
            set<int> units{1, 5};
            Family ru = random_restricted_search(mloc, 40, units, 30000, rng);
            cout << "UNIT m=" << mloc << " M=" << ru.u.size()
                 << " mv=" << check_mv(ru) << " units=" << unit_residues(ru) << "\n";
            if (check_mv(ru) && unit_residues(ru) && ru.u.size() >= 2) {
                consider(dummy, ru, "unit-m" + to_string(mloc), by_m);
                Family k2 = kronecker_product(ru, ru);
                consider(dummy, k2, "kronecker-square-m" + to_string(mloc * mloc), by_m);
            }
        }
    }

    if (mode == "projective" || mode == "all") {
        for (int r = 1; r <= 4; ++r) {
            for (int q : {2, 3, 5}) {
                if (q == 5 && r > 2) continue;
                for (int lift = 0; lift < 3; ++lift) {
                    Family raw = projective_lines_family(r, q, lift);
                    consider_greedy(dummy, raw, raw.name + "-lift" + to_string(lift), by_m, rng, 3);
                    // pad/puncture into 17..24
                    for (int m = 17; m <= 24; ++m) {
                        Family g = raw;
                        if (g.m < m) g = pad_family(g, m);
                        else if (g.m > m) {
                            for (auto& row : g.u) row.resize(m);
                            for (auto& row : g.v) row.resize(m);
                            g.m = m;
                        }
                        consider_greedy(dummy, g, raw.name + "-fit" + to_string(m), by_m, rng, 2);
                    }
                }
            }
        }
        vector<tuple<int, int, int>> prods = {
            {1, 1, 0}, {2, 1, 0}, {1, 2, 0}, {2, 1, 17}, {2, 1, 18}, {2, 1, 20}, {2, 1, 24},
            {1, 2, 17}, {1, 2, 20}, {3, 1, 17}, {3, 1, 24}
        };
        for (auto [r2, s3, punct] : prods) {
            Family raw = projective_product_crt(r2, s3, punct);
            consider_greedy(dummy, raw, "pgcrt-" + to_string(r2) + "x" + to_string(s3) + "-p" + to_string(punct), by_m, rng, 4);
            if (elapsed() > 160) break;
        }
    }

    if (mode == "codes" || mode == "all") {
        for (int nvar = 3; nvar <= 5; ++nvar) {
            for (int deg = 1; deg <= 2; ++deg) {
                for (int lift = 0; lift < 3; ++lift) {
                    for (int punct : {0, 17, 18, 20, 24}) {
                        if (punct > (1 << nvar)) continue;
                        Family raw = rm_lift_family(deg, nvar, lift, punct);
                        consider_greedy(dummy, raw, "rm-d" + to_string(deg) + "-n" + to_string(nvar) + "-l" + to_string(lift) + "-p" + to_string(punct), by_m, rng, 3);
                    }
                }
            }
        }
        for (int nvar : {4, 5}) {
            for (int t = 2; t <= 3; ++t) {
                for (int punct : {0, 17, 18, 20, 24}) {
                    if (punct > (1 << nvar)) continue;
                    Family raw = goppa_family(nvar, t, punct);
                    if (!raw.u.empty()) consider_greedy(dummy, raw, "goppa-n" + to_string(nvar) + "-t" + to_string(t) + "-p" + to_string(punct), by_m, rng, 3);
                }
            }
        }
        for (int nvar = 2; nvar <= 4; ++nvar) {
            for (int field : {2, 3}) {
                int m = 1;
                for (int i = 0; i < nvar; ++i) m *= field;
                if (m > 81) continue;
                for (int lift = 0; lift < 2; ++lift) {
                    Family raw = quadratic_eval_family(nvar, field, lift);
                    consider_greedy(dummy, raw, "quad-f" + to_string(field) + "-n" + to_string(nvar) + "-l" + to_string(lift), by_m, rng, 3);
                    for (int mm = 17; mm <= 24; ++mm) {
                        Family g = raw;
                        if (g.m < mm) g = pad_family(g, mm);
                        else if (g.m > mm) {
                            for (auto& row : g.u) row.resize(mm);
                            for (auto& row : g.v) row.resize(mm);
                            g.m = mm;
                        }
                        consider_greedy(dummy, g, "quad-fit", by_m, rng, 1);
                    }
                }
            }
        }
    }

    if (mode == "grolmusz" || mode == "all") {
        ofstream scale(outdir + "/grolmusz_scale.tsv");
        scale << "h\tdeg\tm\tM\tc_hat\tpunctured\n";
        for (int h = 4; h <= 9; ++h) {
            auto [a, b] = bbr_exponents(h);
            int deg = 0;
            if (a) deg = max(deg, (1 << a) - 1);
            if (b) {
                int p = 1;
                for (int i = 0; i < b; ++i) p *= 3;
                deg = max(deg, p - 1);
            }
            for (int punct : {0, 1}) {
                Family f = grolmusz_family(h, punct == 1);
                string err;
                bool ok = check_mv(f, &err);
                double c = asymptotic_c((long long)f.u.size(), f.m);
                cout << (ok ? "OK" : "REJECT") << " grolmusz h=" << h << " deg=" << deg
                     << " m=" << f.m << " M=" << f.u.size() << " c_hat=" << c
                     << " punct=" << punct << (ok ? "" : (" " + err)) << "\n";
                scale << h << "\t" << deg << "\t" << f.m << "\t" << f.u.size() << "\t" << c << "\t" << punct << "\n";
                if (ok) consider(dummy, f, f.name + (punct ? "-punct" : ""), by_m);
            }
            if (elapsed() > 160) break;
        }
    }

    if (mode == "insert" || mode == "all") {
        for (int m = 17; m <= 24; ++m) {
            Family f = standing_family(m);
            int before = (int)f.u.size();
            int added = try_insert(f, m >= 22 ? 1500 : 4000, rng);
            cout << "INSERT m=" << m << " before=" << before << " added=" << added << " after=" << f.u.size() << "\n";
            if (added > 0) consider(dummy, f, "insert-m" + to_string(m), by_m);
            // multi-block random pairs: split m = floor(m/2) + rest, sample blockwise
            Family g = standing_family(m);
            int mid = m / 2;
            uniform_int_distribution<int> coord(0, 5);
            int block_added = 0;
            for (int t = 0; t < (m >= 22 ? 1500 : 4000); ++t) {
                vector<int> u(m), v(m);
                for (int k = 0; k < m; ++k) {
                    if (k < mid) {
                        u[k] = coord(rng) % 2 ? 1 : 0;
                        v[k] = coord(rng) % 2 ? 5 : 0;
                    } else {
                        u[k] = coord(rng) % 2 ? 3 : 0;
                        v[k] = coord(rng) % 2 ? 2 : 0;
                    }
                }
                int s = 0;
                for (int k = 0; k < m; ++k) s += u[k] * v[k];
                if (s % 6) continue;
                if (compatible_with(g, u, v)) {
                    g.u.push_back(u);
                    g.v.push_back(v);
                    ++block_added;
                }
            }
            cout << "BLOCKINSERT m=" << m << " added=" << block_added << " after=" << g.u.size() << "\n";
            if (block_added > 0) consider(dummy, g, "blockinsert-m" + to_string(m), by_m);
            if (elapsed() > 170) break;
        }
    }

    // Write best family per dimension and a summary.
    ofstream summary(outdir + "/summary.tsv");
    summary << "m\tM\ttag\tstanding\tbeat\tc_hat\n";
    bool capture = false;
    for (auto& [m, b] : by_m) {
        int M = (int)b.fam.u.size();
        int st = standing_M(m);
        bool beat = st > 0 && M > st;
        if (beat) capture = true;
        double c = asymptotic_c(M, m);
        summary << m << "\t" << M << "\t" << b.tag << "\t" << st << "\t" << (beat ? 1 : 0) << "\t" << c << "\n";
        save_family(outdir + "/best_m" + to_string(m) + ".txt", b.fam);
        save_family(outdir + "/" + mode + "_m" + to_string(m) + ".txt", b.fam);
        cout << "BEST m=" << m << " M=" << M << " tag=" << b.tag << " standing=" << st << " beat=" << beat << "\n";
    }
    cout << "ELAPSED " << elapsed() << "\n";
    cout << (capture ? "SEARCH_CAPTURE" : "SEARCH_NO_CAPTURE") << "\n";
    return 0;
}
