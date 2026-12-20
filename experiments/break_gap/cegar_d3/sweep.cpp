// Evaluate 64 points per word. The low six coordinates are evaluated
// directly, the middle bits by subset zeta, and the top bits by slicing.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <thread>
#include <vector>

using Word = uint64_t;
struct Value {
    Word q = 0, one = 0, two = 0;
    void add(const Value &v) {
        q ^= v.q;
        Word zero = ~(one | two), z = ~(v.one | v.two);
        Word a = (zero & v.one) | (one & z) | (two & v.two);
        two = (zero & v.two) | (two & z) | (one & v.one);
        one = a;
    }
};

struct Term { unsigned mask, q, b; };
struct Result {
    unsigned count = 0;
    std::array<std::vector<unsigned>, 31> samples;
};

static void slice(int n, int d, unsigned part, unsigned parts,
                  const std::vector<Term>& terms, Result& result) {
    const unsigned size = (1u << (n-6)) / parts;
    const unsigned top = (part * size) << 6;
    std::vector<Value> a(size);
    Word contains[64] = {}, weights[7] = {};
    for (unsigned i = 0; i < 64; ++i) {
        weights[__builtin_popcount(i)] |= Word(1) << i;
        for (unsigned s = 0; s < 64; ++s)
            if ((i & s) == s) contains[s] |= Word(1) << i;
    }
    for (auto t : terms) {
        if (t.mask & ~(top | ((size << 6) - 1))) continue;
        Word w = contains[t.mask & 63];
        a[(t.mask >> 6) & (size-1)].add({t.q ? w : 0, t.b == 1 ? w : 0, t.b == 2 ? w : 0});
    }
    for (unsigned step = 1; step < size; step *= 2) {
        for (unsigned base = 0; base < size; base += 2*step) {
            // Higher coordinates have not been transformed yet.
            if (__builtin_popcount(base) > d) continue;
            for (unsigned i = base; i < base + step; ++i)
                a[i+step].add(a[i]);
        }
    }
    // Count every violation. Keep a bounded, weight-stratified sample,
    // visiting the middle masks in an odd-stride permutation.
    for (unsigned j = 0; j < size; ++j) {
        unsigned i = (j * 2654435761u) & (size-1);
        unsigned prefix = top | (i << 6);
        Word bad = ~(a[i].q | a[i].one | a[i].two);
        if (!prefix) bad &= ~Word(1);
        if (!bad) continue;
        result.count += __builtin_popcountll(bad);
        int w = __builtin_popcount(prefix);
        for (int r = 0; r <= 6; ++r) {
            auto& out = result.samples[w+r];
            Word hits = bad & weights[r];
            while (hits && out.size() < 64) {
                out.push_back(prefix | __builtin_ctzll(hits));
                hits &= hits-1;
            }
        }
    }
}

int main() {
    int n, d, m;
    if (!(std::cin >> n >> d >> m) || n < 6 || n > 30 || d < 1 || d > 3 || m < 0)
        return 2;
    std::vector<Term> terms(m);
    for (auto& t : terms)
        if (!(std::cin >> t.mask >> t.q >> t.b) || !t.mask || t.mask >= (1u<<n)
            || __builtin_popcount(t.mask) > d || t.q > 1 || t.b > 2) return 2;
    unsigned parts = n >= 20 ? 4 : 1;
    Result result[4];
    std::vector<std::thread> threads;
    for (unsigned p = 0; p < parts; ++p)
        threads.emplace_back([&,p] { slice(n, d, p, parts, terms, result[p]); });
    for (auto& t : threads) t.join();
    unsigned total = 0;
    for (auto& r : result) total += r.count;
    std::cout << total << '\n';
    for (auto& r : result)
        for (auto& samples : r.samples)
            for (auto x : samples) std::cout << x << ' ';
    std::cout << '\n';
}
