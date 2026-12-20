// Direct joint coefficient search over F2 and F3 on Boolean inputs.
#include "sat.hpp"
#include <iostream>
#include <map>
#include <set>

using Mask = __uint128_t;
using std::string;
using std::cout;

static Mask site(int i) { return Mask(1) << (i - 1); }
static Mask low(int n) { return (Mask(1) << n) - 1; }
static int pop(Mask x) { return __builtin_popcountll(x) + __builtin_popcountll(x >> 64); }
static int choose(int n, int k, int p) {
    long long c = 1;
    for (int i = 1; i <= k; ++i) c = c * (n + 1 - i) / i;
    return c % p;
}

// A zero mask means an elementary-symmetric product on the two blocks.
// Otherwise the term is one literal squarefree monomial.
struct Term {
    int p, i, j;
    Mask mask;
    int eval(int a, int b, Mask x) const {
        if (mask) return (x & mask) == mask;
        return choose(a, i, p) * choose(b, j, p) % p;
    }
};
struct Pair {
    int n, d, split;
    vector<std::pair<Term, int>> terms;

    int eval(int p, Mask x) const {
        int a = pop(x & low(split)), b = pop(x) - a, v = 0;
        for (auto [t, c] : terms)
            if (t.p == p) v += c * t.eval(a, b, x);
        return v % p;
    }
    void save(const string& path) const {
        std::ofstream f(path);
        f << n << ' ' << d << ' ' << split << '\n';
        for (auto [t, c] : terms) {
            char name = t.p == 2 ? 'q' : 'b';
            if (!t.mask) f << name << ' ' << t.i << ' ' << t.j << ' ' << c;
            else {
                f << '+' << name << ' ' << c;
                for (int i = 1; i <= n; ++i)
                    if (site(i) & t.mask) f << ' ' << i;
            }
            f << '\n';
        }
        if (!f) throw std::runtime_error("cannot write " + path);
    }
};

// Exhaust all 128 binary and 2187 ternary coefficient vectors separately.
// At N=71 the weights 9,18,...,63 force q, and 8,16,...,64 force b.
static Pair symmetric() {
    Pair seed{71, 7, 0, {}};
    for (int p : {2, 3}) {
        int limit = 1, valid = 0;
        for (int i = 1; i <= 7; ++i) limit *= p;
        vector<int> best;
        for (int code = 0; code < limit; ++code) {
            Pair f{72, 7, 0, {}};
            int v = code;
            for (int j = 1; j <= 7; ++j, v /= p)
                if (v % p) f.terms.push_back({{p, 0, j, 0}, v % p});
            if (f.eval(p, low(72))) throw std::logic_error("period");
            bool ok = true;
            for (int w = p == 2 ? 9 : 8; w <= 71; w += p == 2 ? 9 : 8)
                if (!f.eval(p, low(w))) ok = false;
            if (!ok) continue;
            ++valid;
            // Prefer a seed admitting the affine shift 1+w on a face.
            vector<int> values;
            for (int w = 0; w < 9; ++w) {
                int z = f.eval(p, low(w));
                values.push_back(z);
                if (p == 3 && (z + 1 + w) % p == 0) ok = false;
            }
            if (!ok || (!best.empty() && best <= values)) continue;
            best = values;
            while (!seed.terms.empty() && seed.terms.back().first.p == p)
                seed.terms.pop_back();
            seed.terms.insert(seed.terms.end(), f.terms.begin(), f.terms.end());
        }
        if (best.empty()) throw std::logic_error("missing seed");
        cout << "F" << p << ": " << valid << '/' << limit << " admissible on 71\n";
    }
    for (int w = 1; w <= 71; ++w)
        if (!seed.eval(2, low(w)) && !seed.eval(3, low(w)))
            throw std::logic_error("invalid seed");
    return seed;
}

// Each coefficient is a free binary or ternary digit. A column may tie
// several monomials. The budget counts the expanded list, not the columns.
struct Column {
    vector<Term> terms;
    Digit coef;
};
struct Master {
    Sat sat;
    Pair seed;
    vector<Column> columns;
    int radius;
    vector<int> cost;

    explicit Master(Pair base, int k) : seed(base), radius(k) {}
    void variable(const vector<Term>& terms) {
        int p = terms.front().p;
        Digit v = sat.digit(p);
        for (int i = 0; i < p; ++i) sat.solver.freeze(v[i]);
        sat.solver.phase(v[0]);
        columns.push_back({terms, v});
        if (terms.front().mask) cost.insert(cost.end(), terms.size(), -v[0]);
    }
    void calibration() {
        for (int p : {2, 3})
            for (int i = 0; i <= seed.split; ++i)
                for (int j = 0; j <= seed.n - seed.split && i + j <= seed.d; ++j)
                    if (i + j) variable({{p, i, j, 0}});
    }
    void activate(int r, bool tied) {
        // Core = sites 1,...,r-1 and 72. Independently vary every core
        // monomial, all singletons, all core stars and nested higher fans.
        Mask core = low(r - 1) | site(seed.n);
        for (int p : {2, 3}) {
            for (Mask s = core; s; s = (s - 1) & core)
                variable({{p, 0, 0, s}});
            std::set<Mask> roots{0, site(seed.n)};
            for (int i = 1; i < r; ++i) {
                roots.insert(site(i));
                roots.insert(low(i));
                roots.insert(low(i) | site(seed.n));
            }
            for (Mask root : roots) {
                vector<Term> group;
                for (int i = r; i < seed.n; ++i) {
                    Term t{p, 0, 0, root | site(i)};
                    if (tied) group.push_back(t);
                    else variable({t});
                }
                if (tied) variable(group);
            }
        }
        sat.budget(cost, radius);
    }
    void cover(Mask x) {
        int a = pop(x & low(seed.split)), b = pop(x) - a;
        Digit sums[4];
        for (int p : {2, 3}) sums[p] = sat.constant(seed.eval(p, x));
        for (const Column& col : columns) {
            int p = col.terms.front().p, v = 0;
            for (auto t : col.terms) v += t.eval(a, b, x);
            if (v % p == 0) continue;
            Digit z = col.coef;
            if (v % p == 2) std::swap(z[1], z[2]);
            sums[p] = sat.add(p, sums[p], z);
        }
        sat.clause({-sums[2][0], -sums[3][0]});
    }
    bool propose(Pair& candidate) {
        if (!sat.solve()) return false;
        candidate = seed;
        int flips = 0;
        for (const Column& col : columns)
            for (int c = 1; c < col.terms.front().p; ++c)
                if (sat.value(col.coef[c]))
                    for (auto t : col.terms) {
                        candidate.terms.push_back({t, c});
                        if (t.mask) ++flips;
                    }
        if (flips > radius) throw std::logic_error("budget violated");
        return true;
    }
};

// No symmetry assumptions in the oracle. Count both blocks, then evaluate
// every individual correction as a conjunction on the original input bits.
static vector<Mask> query(const Pair& f, const string& path, int batch, int core) {
    Sat sat(true);
    vector<int> xs(f.n), left, right;
    for (int& x : xs) x = sat.bit();
    sat.clause(xs);
    if (core) right.push_back(xs.back());
    for (int i = 0; i < f.n - (core != 0); ++i)
        (i < f.split ? left : right).push_back(xs[i]);
    auto a = sat.count(left), b = sat.count(right);
    for (int p : {2, 3}) {
        Digit z = sat.digit(p);
        for (int i = 0; i <= f.split; ++i)
            for (int j = 0; j <= f.n - f.split; ++j) {
                int w = 0;
                for (auto [t, c] : f.terms)
                    if (t.p == p && !t.mask) w += c * t.eval(i, j, 0);
                sat.clause({-a[i], -b[j], z[w % p]});
            }
        vector<std::pair<Mask, int>> sparse;
        for (auto [t, c] : f.terms)
            if (t.p == p && t.mask) sparse.push_back({t.mask, c});
        std::sort(sparse.begin(), sparse.end(), [&](auto x, auto y) {
            return (x.first & low(f.n - 1)) < (y.first & low(f.n - 1));
        });
        for (auto [mask, c] : sparse) {
            vector<int> factors;
            for (int i = 1; i <= f.n; ++i)
                if (mask & site(i)) factors.push_back(xs[i-1]);
            int on = sat.conjunction(factors);
            Digit v = sat.constant(0);
            v[0] = -on;
            v[c] = on;
            z = sat.add(p, z, v);
        }
        sat.clause({z[0]});
    }
    vector<Mask> result;
    while (int(result.size()) < batch && sat.solve()) {
        Mask x = 0;
        for (int i = 1; i <= f.n; ++i)
            if (sat.value(xs[i-1])) x |= site(i);
        if (!x || f.eval(2, x) || f.eval(3, x)) throw std::logic_error("bad oracle model");
        result.push_back(x);
        int i = pop(x & low(f.split));
        vector<int> block{-a[i], -b[pop(x)-i]};
        for (int j = 1; j <= f.n; ++j)
            if (j < core || (core && j == f.n))
                block.push_back((x & site(j)) ? -xs[j-1] : xs[j-1]);
        sat.clause(block);
    }
    // Only a fresh, unblocked UNSAT query proves validity.
    if (result.empty()) sat.write(path + ".cnf");
    return result;
}

static void run(Master& m, const string& path, int core) {
    Pair f = m.seed;
    cout << path << " columns=" << m.columns.size() << " active=" << m.cost.size() << '\n';
    std::set<Mask> rows;
    for (int round = 0; ; ++round) {
        auto bad = query(f, path, 24, core);
        cout << "round=" << round << " changes=" << f.terms.size() - m.seed.terms.size()
             << " batch=" << bad.size() << " previous=" << rows.size() << std::endl;
        if (bad.empty()) {
            f.save(path + ".pair");
            cout << "oracle UNSAT, independent verification required\n";
            return;
        }
        for (Mask x : bad) {
            if (!rows.insert(x).second) throw std::logic_error("repeated counterexample");
            m.cover(x);
        }
        if (!m.propose(f)) {
            cout << "master UNSAT on this active set at k=" << m.radius << '\n';
            return;
        }
        for (Mask x : rows)
            if (!f.eval(2, x) && !f.eval(3, x)) throw std::logic_error("bad master model");
    }
}

int main(int argc, char** argv) try {
    if (argc < 3) throw std::runtime_error("usage: search PREFIX seed|calibrate|joint|target [k r tied|free]");
    string path = argv[1], mode = argv[2];
    if (mode == "calibrate") {
        Master m({66, 6, 4, {}}, 0);
        m.calibration();
        run(m, path, 0);
    } else if (mode == "seed") {
        Master m(symmetric(), 0);
        run(m, path, 0);
    } else if (mode == "joint") {
        Pair f = symmetric();
        f.n = 72;
        // q correction x1*x2, b correction x1*x2*sum_{i>=3} x_i.
        f.terms.push_back({{2, 0, 0, low(2)}, 1});
        for (int i = 3; i <= 72; ++i)
            f.terms.push_back({{3, 0, 0, low(2) | site(i)}, 1});
        if (!query(f, path, 1, 0).empty()) throw std::logic_error("invalid joint repair");
        f.save(path + ".pair");
    } else if (mode == "target" && argc == 6) {
        int k = std::stoi(argv[3]), r = std::stoi(argv[4]);
        string kind = argv[5];
        if (k < 0 || r < 3 || r > 6 || (kind != "tied" && kind != "free"))
            throw std::runtime_error("invalid target parameters");
        Pair f = symmetric();
        f.n = 72;
        Master m(f, k);
        m.activate(r, kind == "tied");
        run(m, path, kind == "tied" ? r : f.n);
    } else throw std::runtime_error("unknown mode");
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
