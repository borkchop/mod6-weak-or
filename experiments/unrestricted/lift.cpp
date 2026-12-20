// Lift a complete list of degree-four separator candidates on ten inputs.
// A packet represents a quadratic on cuts. Vertex colors are singleton values.
#include <array>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using U = unsigned long long;
struct Form {
    int a[12] = {}, c = 0;
    void edge(int i, int j) {
        a[i] ^= 1 << j;
        a[j] ^= 1 << i;
    }
    void color(int i) { c ^= 1 << i; }
    int at(int i) const { return (c >> i) & 1; }
    int adj(int i, int j) const { return (a[i] >> j) & 1; }

    // Complete the reference vertex so all degrees are even and Q(1)=0.
    static Form read(U code, int labels) {
        Form g;
        g.c = labels;
        int k = 0;
        for (int j = 0; j < 10; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if (code >> k & 1)
                    g.edge(i, j);
        for (int i = 0; i < 10; ++i)
            if (__builtin_parity(g.a[i]))
                g.edge(i, 10);
        if (__builtin_parity(labels) ^ __builtin_parityll(code))
            g.color(10);
        return g;
    }
    // In the split, edges from 11 to the other ten vertices and
    // the new singleton color are free. All remaining bits are forced.
    Form split(int v, int choice) const {
        Form h = *this;
        int edges = choice & 1023;
        int s = (edges & ((1 << v) - 1)) | ((edges >> v) << (v + 1));
        for (int r = s; r; r &= r - 1) {
            int i = __builtin_ctz(r);
            h.edge(v, i);
            h.edge(11, i);
        }
        if (__builtin_parity(s)) {
            h.edge(11, v);
            h.color(v);
        }
        if (choice & 1024) {
            h.color(11);
            h.color(v);
        }
        return h;
    }
    Form merge(int i, int j) const {
        Form h = *this;
        int other = ~((1 << i) | (1 << j));
        h.a[i] = (a[i] ^ a[j]) & other;
        h.a[j] = 0;
        for (int r = a[j] & other; r; r &= r - 1)
            h.a[__builtin_ctz(r)] ^= (1 << i) | (1 << j);
        if (at(j) ^ adj(i, j))
            h.color(i);
        h.c &= ~(1 << j);
        return h;
    }
    // Collisions only keep extra candidates. The missing vertex is isolated.
    U signature() const {
        U s = 0;
        for (int i = 0; i < 12; ++i) {
            int deg = __builtin_popcount(a[i]);
            int colored = __builtin_popcount(a[i] & c);
            U t = 1 + deg * 32 + colored * 2 + at(i);
            t *= 0x9e3779b97f4a7c15ULL;
            s += (t ^ (t >> 27)) * t;
        }
        return s;
    }
    void dump() const {
        U code = 0;
        int k = 0;
        for (int j = 0; j < 11; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if (adj(i, j))
                    code |= 1ULL << k;
        printf("%llu %d\n", code, c & 2047);
    }
};
int main() {
    vector<Form> list;
    unordered_set<U> known;
    U code;
    int labels;
    while (scanf("%llu%d", &code, &labels) == 2) {
        auto g = Form::read(code, labels);
        list.push_back(g);
        known.insert(g.signature());
    }
    U tried = 0, kept = 0;
    for (const auto &g : list)
        for (int v = 0; v < 11; ++v) {
            for (int choice = 0; choice < 2048; ++choice) {
                auto h = g.split(v, choice);
                Form restored = h.merge(v, 11);
                if (restored.c != g.c)
                    abort();
                for (int k = 0; k < 12; ++k)
                    if (restored.a[k] != g.a[k])
                        abort();
                ++tried;
                for (int j = 11; j > 0; --j)
                    for (int i = 0; i < j; ++i) {
                        if (!known.count(h.merge(i, j).signature()))
                            goto fail;
                    }
                ++kept;
                h.dump();
            fail:;
            }
        }
    fprintf(stderr, "%zu seeds, %zu signatures, %llu splits, %llu retained\n", list.size(),
            known.size(), tried, kept);
}
