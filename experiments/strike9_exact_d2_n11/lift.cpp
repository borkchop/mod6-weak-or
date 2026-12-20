// Lift every N=10 degree-4 candidate to N=11 by adjoining one input bit.
// A candidate survives only if every one-bit restriction is isomorphic to a
// stored N=10 candidate. Extra signature collisions are retained.
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;

struct Form {
    int adj[12] = {}, col = 0;
    void edge(int i, int j) { adj[i] ^= 1 << j; adj[j] ^= 1 << i; }
    void flip_col(int i) { col ^= 1 << i; }
    int color(int i) const { return (col >> i) & 1; }
    int has(int i, int j) const { return (adj[i] >> j) & 1; }

    static Form from_n10(U code, int labels) {
        Form g;
        g.col = labels;
        int k = 0;
        for (int j = 0; j < 10; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if ((code >> k) & 1) g.edge(i, j);
        for (int i = 0; i < 10; ++i)
            if (__builtin_parity(g.adj[i])) g.edge(i, 10);
        if (__builtin_parity(labels) ^ __builtin_parityll(code)) g.flip_col(10);
        return g;
    }

    Form split_vertex(int v, int choice) const {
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
            h.flip_col(v);
        }
        if (choice & 1024) {
            h.flip_col(11);
            h.flip_col(v);
        }
        return h;
    }

    Form merge_pair(int i, int j) const {
        Form h = *this;
        int other = ~((1 << i) | (1 << j));
        h.adj[i] = (adj[i] ^ adj[j]) & other;
        h.adj[j] = 0;
        for (int r = adj[j] & other; r; r &= r - 1)
            h.adj[__builtin_ctz(r)] ^= (1 << i) | (1 << j);
        if (color(j) ^ has(i, j)) h.flip_col(i);
        h.col &= ~(1 << j);
        return h;
    }

    U signature() const {
        U s = 0;
        for (int i = 0; i < 12; ++i) {
            int deg = __builtin_popcount(adj[i]);
            int colored = __builtin_popcount(adj[i] & col);
            U t = 1 + deg * 32 + colored * 2 + color(i);
            t *= 0x9e3779b97f4a7c15ULL;
            s += (t ^ (t >> 27)) * t;
        }
        return s;
    }

    void dump_n11() const {
        U code = 0;
        int k = 0;
        for (int j = 0; j < 11; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if (has(i, j)) code |= 1ULL << k;
        printf("%llu %d\n", (unsigned long long)code, col & 2047);
    }
};

int main() {
    vector<Form> seeds;
    unordered_set<U> known;
    unsigned long long code;
    int labels;
    while (scanf("%llu%d", &code, &labels) == 2) {
        Form g = Form::from_n10(code, labels);
        seeds.push_back(g);
        known.insert(g.signature());
    }
    U tried = 0, kept = 0;
    for (const Form& g : seeds) {
        for (int v = 0; v < 11; ++v) {
            for (int choice = 0; choice < 2048; ++choice) {
                Form h = g.split_vertex(v, choice);
                Form back = h.merge_pair(v, 11);
                if (back.col != g.col) return 2;
                for (int k = 0; k < 12; ++k)
                    if (back.adj[k] != g.adj[k]) return 2;
                ++tried;
                bool ok = true;
                for (int j = 11; j > 0 && ok; --j)
                    for (int i = 0; i < j; ++i)
                        if (!known.count(h.merge_pair(i, j).signature())) {
                            ok = false;
                            break;
                        }
                if (!ok) continue;
                ++kept;
                h.dump_n11();
            }
        }
    }
    fprintf(stderr, "seeds=%zu signatures=%zu splits=%llu kept=%llu\n",
            seeds.size(), known.size(), (unsigned long long)tried, (unsigned long long)kept);
    return 0;
}
