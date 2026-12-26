// Unrestricted F3 origin-degree and separator tests, N <= 16.
// Reuses the exact interpolator from experiments/origin_interpolate.cpp.
// Build: g++ -O3 -std=c++17 origin_tool.cpp -o origin_tool
//
// Commands, q given as a 0/1 string of length 2^N:
//   degree N q
//   sep N K q          -> 1/0 and optional separator table
//   hard N K q         -> unrestricted S masks, one per line, with o(Da)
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

Vec solve(int n, const string &q, int k, char allowed) {
    const int M = 1 << n;
    if (k < 0) return {};
    if (k >= n) {
        Vec values(M);
        values[0] = 1;
        for (int x = 1; x < M; ++x) values[x] = (q[x] == allowed) ? 0 : 0;
        // degree N always interpolates the origin indicator on the cube
        // after Möbius inversion of the punctured table with origin 1.
        Vec table(M, 0);
        table[0] = 1;
        for (int x = 1; x < M; ++x)
            table[x] = (q[x] == allowed) ? 0 : 1;
        transform(table, 2);
        transform(table, 1);
        (void)values;
        return table;
    }
    Vec index(M, -1), col;
    for (int j = k; j > 0; --j)
        for (int u = 1; u < M; ++u)
            if (wt(u) == j && q[u] == allowed) {
                index[u] = col.size();
                col.push_back(u);
            }
    int last = (int)col.size(), len = 1 + (last >> 6);
    index[0] = last;
    vector<Row> pivot(last);
    Vec leading(last);
    for (int w = k + 1; w <= n; ++w) {
        int coeff[17] = {};
        for (int i = 0; i <= k; ++i)
            coeff[i] = choose3[w - i - 1][k - i] * (1 + ((k - i) & 1)) % 3;
        for (int x = 1; x < M; ++x) {
            if (wt(x) != w || q[x] == allowed) continue;
            Row row(len);
            for (int u = x; u; u = (u - 1) & x)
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
                    eliminate<false>(row.data() + b, pivot[i].data() + b, len - b);
                else
                    eliminate<true>(row.data() + b, pivot[i].data() + b, len - b);
            }
        }
    }
    Vec values(M);
    values[0] = 1;
    if (allowed == '1')
        for (int i = last - 1; i >= 0 && wt(col[i]) == 1; --i) {
            if (!leading[i]) {
                values[col[i]] = 1;
                break;
            }
        }
    for (int i = last - 1; i >= 0; --i) {
        if (!leading[i]) continue;
        int s = read_cell(pivot[i], last);
        for (int j = i + 1; j < last; ++j)
            s += read_cell(pivot[i], j) * values[col[j]];
        values[col[i]] = s * (3 - leading[i]) % 3;
    }
    transform(values, 2);
    for (int x = 0; x < M; ++x)
        if (wt(x) > k) values[x] = 0;
    transform(values, 1);
    if (values[0] != 1) return {};
    for (int x = 1; x < M; ++x)
        if (q[x] != allowed && values[x]) return {};
    return values;
}

bool has_sep(int n, const string &q, int k) {
    if (k >= n) return true;
    return !solve(n, q, k, '1').empty();
}

int origin_degree(int n, const string &q, Vec *sep_out = nullptr) {
    int lo = 0, hi = n;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (has_sep(n, q, mid)) hi = mid;
        else lo = mid + 1;
    }
    if (sep_out) *sep_out = solve(n, q, lo, '1');
    return lo;
}

string derivative(const string &q, int a) {
    int M = (int)q.size();
    string d(M, '0');
    int qa = q[a] - '0';
    for (int x = 0; x < M; ++x) {
        int v = (q[x ^ a] - '0') ^ (q[x] - '0') ^ qa;
        d[x] = char('0' + v);
    }
    d[0] = '0';
    return d;
}

void init_choose() {
    for (int n = 0; n <= 16; ++n) {
        choose3[n][0] = 1;
        for (int i = 1; i <= n; ++i)
            choose3[n][i] = (choose3[n - 1][i] + choose3[n - 1][i - 1]) % 3;
    }
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_choose();
    if (argc < 2) {
        cerr << "usage: origin_tool degree|sep|hard|thresh ...\n";
        return 1;
    }
    string cmd = argv[1];
    if (cmd == "degree") {
        int n;
        string q;
        if (!(cin >> n >> q)) return 1;
        assert(n >= 1 && n <= 16 && (int)q.size() == (1 << n) && q[0] == '0');
        Vec sep;
        int k = origin_degree(n, q, &sep);
        cout << k << " ";
        for (int c : sep) cout << c;
        cout << "\n";
        return 0;
    }
    if (cmd == "sep") {
        int n, k;
        string q;
        if (!(cin >> n >> k >> q)) return 1;
        assert(n >= 1 && n <= 16 && (int)q.size() == (1 << n) && q[0] == '0');
        Vec sep = (k >= n) ? solve(n, q, n, '1') : solve(n, q, k, '1');
        cout << (sep.empty() ? 0 : 1);
        if (!sep.empty()) {
            cout << " ";
            for (int c : sep) cout << c;
        }
        cout << "\n";
        return 0;
    }
    if (cmd == "hard") {
        int n, K;
        string q;
        if (!(cin >> n >> K >> q)) return 1;
        assert(n >= 1 && n <= 16 && (int)q.size() == (1 << n) && q[0] == '0');
        int thresh = 2 * K + 1;
        int M = 1 << n;
        cout << "S";
        for (int a = 1; a < M; ++a) {
            if (q[a] != '1') continue;
            string Da = derivative(q, a);
            int oa = origin_degree(n, Da);
            if (oa >= thresh + 1) cout << " " << a << ":" << oa;
        }
        cout << "\n";
        return 0;
    }
    if (cmd == "thresh") {
        int n, K;
        string q;
        if (!(cin >> n >> K >> q)) return 1;
        assert(n >= 1 && n <= 16 && (int)q.size() == (1 << n) && q[0] == '0');
        int deg = 2 * K + 1;
        int M = 1 << n;
        cout << "S";
        for (int a = 1; a < M; ++a) {
            if (q[a] != '1') continue;
            string Da = derivative(q, a);
            if (!has_sep(n, Da, deg)) cout << " " << a;
        }
        cout << "\n";
        return 0;
    }
    cerr << "unknown command\n";
    return 1;
}
