// Exact unrestricted F3 origin degree. Input: n and the binary value table.
// Output: minimum degree, one separator table, one complementary gate table.
// Adapted from experiments/origin_interpolate.cpp; arity cap raised to 16.
// c++ -O3 -std=c++17 experiments/trace_cubic_gate/origin_f3.cpp -o /tmp/origin_f3
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using Word = uint64_t;
using Vec = vector<int>;
int wt(int x) { return __builtin_popcount(x); }
int choose3[17][17];

struct Block { Word one, two; };
using Row = vector<Block>;

int read_cell(const Row &a, int i) {
    const Block b = a[i >> 6];
    return (b.one >> (i & 63) & 1) + 2 * (b.two >> (i & 63) & 1);
}

void write_cell(Row &a, int i, int v) {
    Word bit = Word(1) << (i & 63);
    if (v == 1) a[i >> 6].one |= bit;
    if (v == 2) a[i >> 6].two |= bit;
}

// Subtract a multiple of an echelon row, in parallel over 64 entries.
template<bool flip>
void eliminate(Block *__restrict a, const Block *__restrict b, int len) {
    for (int j = 0; j < len; ++j) {
        Word p = a[j].one, m = a[j].two;
        Word s = flip ? b[j].one : b[j].two;
        Word t = flip ? b[j].two : b[j].one;
        Word z = ~(p | m), w = ~(s | t);
        a[j] = {(p & w) | (m & t) | (z & s), (m & w) | (p & s) | (z & t)};
    }
}

void transform(Vec &v, int sign) {
    for (int b = 1; b < (int)v.size(); b *= 2)
        for (int x = 0; x < (int)v.size(); ++x)
            if (x & b) v[x] = (v[x] + sign * v[x ^ b]) % 3;
}

// Solve using values on allowed low-weight points, with origin last.
// Enforce zero on the other color at each weight > k.
Vec solve(int n, const string &q, int k, char allowed) {
    const int M = 1 << n;
    Vec index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && q[u] == allowed) {
                index[u] = col.size();
                col.push_back(u);
            }
    int last = col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    Vec leading(last);
    for (int w = k+1; w <= n; ++w) {
        int coeff[17] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w-i-1][k-i] * (1 + ((k-i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt(x) != w || q[x] == allowed) continue;
            Row row(len);
            for (int u = x; u; u = (u-1) & x)
                if (index[u] >= 0) write_cell(row, index[u], coeff[wt(u)]);
            write_cell(row, last, coeff[0]);
            int b = 0;
            while (true) {
                while (b < len && !(row[b].one | row[b].two)) ++b;
                if (b == len) break;
                int i = b * 64 + __builtin_ctzll(row[b].one | row[b].two);
                if (i == last) return {};
                int v = read_cell(row, i);
                if (!leading[i]) {
                    leading[i] = v;
                    pivot[i] = std::move(row);
                    break;
                }
                if (leading[i] == v)
                    eliminate<false>(row.data()+b, pivot[i].data()+b, len-b);
                else
                    eliminate<true>(row.data()+b, pivot[i].data()+b, len-b);
            }
        }
    }
    Vec values(M);
    values[0] = 1;
    // Unit columns are last. If one is free, activate it. If none is
    // free their values depend only on the fixed origin, hence are forced.
    if (allowed == '1') for (int i = last-1; i >= 0 && wt(col[i]) == 1; --i) {
        if (!leading[i]) { values[col[i]] = 1; break; }
    }
    for (int i = last-1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i+1; j < last; ++j)
            s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3-leading[i]) % 3;
    }
    transform(values, 2);
    for (int x = 0; x < M; ++x) if (wt(x) > k) values[x] = 0;
    transform(values, 1);
    assert(values[0] == 1);
    for (int x = 1; x < M; ++x) assert(q[x] == allowed || !values[x]);
    return values;
}

int main() {
    for (int n = 0; n <= 16; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n-1][i] + choose3[n-1][i-1]) % 3;
    }
    int n;
    string q;
    while (cin >> n >> q) {
        assert(n >= 1 && n <= 16 && q.size() == (1u << n) && q[0] == '0');
        int k = n / 2;
        Vec p = solve(n, q, k, '1'), g;
        if (p.empty()) {
            do { ++k; p = solve(n, q, k, '1'); } while (p.empty());
            g = solve(n, q, n-k, '0');
        } else {
            while ((g = solve(n, q, n-k, '0')).empty()) {
                --k;
                p = solve(n, q, k, '1');
                assert(!p.empty());
            }
        }
        assert(!p.empty() && !g.empty());
        cout << k << ' ';
        for (int c : p) cout << c;
        cout << ' ';
        for (int c : g) cout << c;
        cout << endl;
    }
}
