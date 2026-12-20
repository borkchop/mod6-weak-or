// Necessary conditions for a three-block solution at M=24,w=4.
// Restrict first to each pair of blocks, then join compatible projections.
// This relaxation lets the ternary low-digit offset vary arbitrarily.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
const int L = 192;
int add3[27][27], neg3[27];
U color[27][3];
int unary[L][8], crossTerm[16][8][8];
int bin2(int i) { return i * (i - 1) / 2; }

void init() {
    for (int a = 0; a < 27; ++a) {
        for (int b = 0; b < 27; ++b) {
            int v = 0, d = 0;
            for (int k : {1, 3, 9}) {
                v += ((a / k + b / k) % 3) * k;
                d += (a / k % 3) * (b / k % 3);
            }
            add3[a][b] = v;
            color[a][d % 3] |= 1u << b;
        }
        neg3[a] = add3[a][a];
    }
    for (int i = 0; i < 8; ++i) {
        for (int a = 0; a < L; ++a)
            unary[a][i] = ((a & 7) * i + 2 * (a >> 3 & 3) * bin2(i) +
                           4 * (a >> 5 & 1) * bin2(i) * (i - 2) / 3) &
                          7;
        for (int j = 0; j < 8; ++j)
            for (int e = 0; e < 16; ++e)
                crossTerm[e][i][j] = (2 * (e & 3) * i * j + 4 * (e >> 2 & 1) * bin2(i) * j +
                                      4 * (e >> 3) * i * bin2(j)) &
                                     7;
    }
}

// An axis type indexes a binary shape and one constant high-digit slope.
struct Pair {
    unsigned short ok[L][L]{};
    Pair(int n, int m) {
        for (int a = 0; a < 64; ++a)
            for (int b = 0; b < 64; ++b)
                for (int e = 0; e < 16; ++e) {
                    // Remove coefficients multiplying identically zero binomials.
                    if ((n < 3 && (a & 32)) || (m < 3 && (b & 32)) ||
                        (n < 2 && ((a & 24) || (e & 4))) || (m < 2 && ((b & 24) || (e & 8))))
                        continue;
                    U mask[9]{};
                    for (int i = 0; i <= n; ++i)
                        for (int j = 0; j <= m; ++j)
                            if ((i + j) && !((unary[a][i & 7] + unary[b][j & 7] +
                                              crossTerm[e][i & 7][j & 7]) &
                                             7))
                                mask[i % 3 + 3 * (j % 3)] |= 1u
                                                             << (i / 3 % 3 + 3 * (j / 3 % 3));
                    if (mask[0] & 1)
                        continue;
                    bool valid[9][9];
                    for (int r = 1; r < 9; ++r)
                        for (int h = 0; h < 9; ++h)
                            valid[r][h] = !(mask[r] & color[h][0]) ||
                                          !(mask[r] & color[h][1]) || !(mask[r] & color[h][2]);
                    for (int c = 0; c < 9; ++c)
                        if (!(mask[0] & color[c][0])) {
                            if ((n < 3 && c % 3) || (m < 3 && c / 3))
                                continue;
                            bool found = false;
                            for (int x = 0; x < 9 && !found; ++x)
                                for (int y = 0; y < 9; ++y) {
                                    int v[3] = {0, x, neg3[x]}, w[3] = {0, y, neg3[y]};
                                    int r = 1;
                                    for (; r < 9; ++r)
                                        if (!valid[r][add3[c][add3[v[r % 3]][w[r / 3]]]])
                                            break;
                                    if (r == 9) {
                                        found = true;
                                        break;
                                    }
                                }
                            if (found)
                                ok[a + 64 * (c % 3)][b + 64 * (c / 3)] |= 1 << e;
                        }
                }
    }
};

struct Join {
    int a, b, c;                                         // sizes
    int p = 0, q = 0, r = 0, x = 0, y = 0, z = 0, h = 0; // axis, pair and triple coefficients
    long long tried = 0, zeros = 0;
    U blocked(int u) {
        U mask = 0;
        for (int i = u % 3; i <= a; i += 3)
            for (int j = u / 3 % 3; j <= b; j += 3) {
                int s = unary[p][i & 7] + unary[q][j & 7] + crossTerm[x][i & 7][j & 7];
                for (int k = u / 9; k <= c; k += 3) {
                    int t = s + unary[r][k & 7] + crossTerm[y][i & 7][k & 7] +
                            crossTerm[z][j & 7][k & 7] + 4 * h * i * j * k;
                    if ((i + j + k) && !(t & 7))
                        mask |= 1u << (i / 3 % 3 + 3 * (j / 3 % 3) + 9 * (k / 3 % 3));
                }
            }
        return mask;
    }
    bool viable() {
        ++tried;
        int d = p / 64 + 3 * (q / 64) + 9 * (r / 64);
        if (blocked(0) & color[d][0])
            return false;
        ++zeros;
        bool ok[27][27];
        vector<int> domain[3];
        for (int u : {1,  2,  3,  6,  9,  18, 4,  5,  7,  8,  10, 11, 19,
                      20, 12, 15, 21, 24, 13, 14, 16, 17, 22, 23, 25, 26}) {
            U m = blocked(u);
            for (int i = 0; i < 27; ++i)
                ok[u][i] = !(m & color[i][0]) || !(m & color[i][1]) || !(m & color[i][2]);
            if (u == 2 || u == 6 || u == 18) {
                auto &ds = domain[u == 2 ? 0 : (u == 6 ? 1 : 2)];
                for (int i = 0; i < 27; ++i)
                    if (ok[u / 2][add3[d][i]] && ok[u][add3[d][neg3[i]]])
                        ds.push_back(i);
                if (ds.empty())
                    return false;
            }
        }
        for (int l : domain[0])
            for (int m : domain[1])
                for (int n : domain[2]) {
                    int xx[3] = {0, l, neg3[l]}, yy[3] = {0, m, neg3[m]},
                        zz[3] = {0, n, neg3[n]};
                    int u = 1;
                    for (; u < 27; ++u)
                        if (!ok[u][add3[add3[d][xx[u % 3]]][add3[yy[u / 3 % 3]][zz[u / 9]]]])
                            break;
                    if (u == 27)
                        return true;
                }
        return false;
    }
    bool run() {
        Pair ab(a, b), ac(a, c), bc(b, c);
        // Normalize odd coefficients by an odd unit mod 8, and slopes by sign.
        for (p = 0; p < L; ++p)
            for (q = 0; q < L; ++q)
                if (ab.ok[p][q])
                    for (r = 0; r < L; ++r) {
                        if (!ac.ok[p][r] || !bc.ok[q][r])
                            continue;
                        int first = (p & 1) ? p : (q & 1) ? q : (r & 1) ? r : 1;
                        if ((first & 7) != 1 || (p / 64   ? p / 64
                                                 : q / 64 ? q / 64
                                                          : r / 64) == 2)
                            continue;
                        for (U i = ab.ok[p][q]; i; i &= i - 1)
                            for (U j = ac.ok[p][r]; j; j &= j - 1)
                                for (U k = bc.ok[q][r]; k; k &= k - 1)
                                    for (h = 0; h < 2; ++h) {
                                        x = __builtin_ctz(i);
                                        y = __builtin_ctz(j);
                                        z = __builtin_ctz(k);
                                        if (viable())
                                            return true;
                                    }
                    }
        return false;
    }
};
int main(int argc, char **argv) {
    if (argc != 4)
        return 2;
    init();
    Join J{stoi(argv[1]), stoi(argv[2]), stoi(argv[3])};
    if (J.a < 1 || J.b < 1 || J.c < 1 || J.a > 64 || J.b > 64 || J.c > 64)
        return 2;
    bool result = J.run();
    cout << J.a << " " << J.b << " " << J.c << " " << J.tried << " " << J.zeros << " "
         << (result ? "survives" : "excluded") << "\n";
}
