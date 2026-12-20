#pragma once
#include <cadical.hpp>

#include <algorithm>
#include <array>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

using std::vector;
using Digit = std::array<int, 3>;  // Literal for each possible residue.

struct Sat {
    CaDiCaL::Solver solver;
    int vars = 0;
    const int yes;
    bool record;
    vector<vector<int>> clauses;

    explicit Sat(bool record = false) : yes(bit()), record(record) {
        solver.set("quiet", 1);
        clause({yes});
    }
    int bit() { return ++vars; }
    void clause(const vector<int>& c) {
        solver.clause(c);
        if (record) clauses.push_back(c);
    }
    void write(const std::string& path) const {
        std::ofstream f(path);
        f << "p cnf " << vars << " " << clauses.size() << "\n";
        for (const auto& row : clauses) {
            for (int lit : row) f << lit << ' ';
            f << "0\n";
        }
        if (!f) throw std::runtime_error("cannot write " + path);
    }
    bool solve() {
        int res = solver.solve();
        if (res != 10 && res != 20) throw std::runtime_error("SAT solver returned UNKNOWN");
        return res == 10;
    }
    bool value(int lit) { return solver.val(lit) == lit; }

    Digit digit(int p) {
        if (p == 2) {
            int x = bit();
            return {-x, x, 0};
        }
        int x = bit(), y = bit(), z = bit();
        clause({x, y, z});
        clause({-x, -y});
        clause({-x, -z});
        clause({-y, -z});
        return {x, y, z};
    }
    Digit constant(int k) const {
        Digit r = {-yes, -yes, -yes};
        r[k] = yes;
        return r;
    }
    Digit add(int p, Digit a, Digit b) {
        if (a[0] == yes) return b;
        if (b[0] == yes) return a;
        Digit c = digit(p);
        for (int i = 0; i < p; ++i)
            for (int j = 0; j < p; ++j)
                clause({-a[i], -b[j], c[(i + j) % p]});
        return c;
    }

    // A balanced tree of binary adders. Repeated literals charge the size
    // of a monomial orbit, including any coefficient changed from 1 to 2.
    vector<int> sum(const vector<int>& xs, int l, int r) {
        if (r == l + 1) return {xs[l]};
        int m = (l + r) / 2;
        auto a = sum(xs, l, m), b = sum(xs, m, r);
        a.resize(b.size(), -yes);
        vector<int> out;
        int carry = -yes;
        for (size_t i = 0; i < b.size(); ++i) {
            int s = bit(), c = bit();
            for (int u : {-1, 1})
                for (int v : {-1, 1})
                    for (int w : {-1, 1}) {
                        clause({-u*a[i], -v*b[i], -w*carry, u*v*w*s});
                        clause({-u*a[i], -v*b[i], -w*carry, (u+v+w > 0 ? c : -c)});
                    }
            out.push_back(s);
            carry = c;
        }
        out.push_back(carry);
        return out;
    }
    void budget(const vector<int>& xs, int k) {
        if (k >= int(xs.size())) return;
        auto bits = sum(xs, 0, int(xs.size()));
        for (int i = 0; i < int(bits.size()); ++i) {
            if ((k >> i) & 1) continue;
            vector<int> row{-bits[i]};
            for (int j = i + 1; j < int(bits.size()); ++j)
                if ((k >> j) & 1) row.push_back(-bits[j]);
            clause(row);
        }
    }
    int conjunction(const vector<int>& xs) {
        if (xs.size() == 1) return xs.front();
        int y = bit();
        vector<int> row{y};
        for (int x : xs) {
            row.push_back(-x);
            clause({-y, x});
        }
        clause(row);
        return y;
    }
    // One-hot prefix count. Each transition forces the correct state.
    vector<int> count(const vector<int>& xs) {
        vector<int> prev{yes};
        for (int x : xs) {
            vector<int> next(prev.size() + 1);
            for (int& t : next) t = bit();
            for (size_t i = 0; i < prev.size(); ++i) {
                clause({-prev[i], x, next[i]});
                clause({-prev[i], -x, next[i + 1]});
                clause({-next[i], x, prev[i]});
                clause({-next[i + 1], -x, prev[i]});
            }
            clause({-x, -next.front()});
            clause({x, -next.back()});
            prev = next;
        }
        return prev;
    }
};
