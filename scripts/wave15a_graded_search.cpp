// Wave 15A: 2-adic / 3-adic graded block polynomials Q mod M.
// Searches 1-, 2-, and 3-block forms and records witnesses with
// Q(x) != 0 (mod M) off the origin, together with exact F2 / F3
// indicator degrees of "2^k | Q" and "3^r | Q".
//
// Build: g++ -O3 -std=c++17 -o /tmp/wave15a_graded scripts/wave15a_graded_search.cpp

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

static int BIN[48][48];

static void init_binom() {
    for (int n = 0; n < 48; n++) {
        BIN[n][0] = 1;
        for (int k = 1; k <= n; k++) BIN[n][k] = BIN[n - 1][k - 1] + BIN[n - 1][k];
    }
}

static int sgn_mod(int e, int mod) {
    if ((e & 1) == 0) return 1;
    return mod - 1;
}

// Degree of a 1-block symmetric function g[0..n] over F_mod.
static int deg1(const int *g, int n, int mod) {
    int deg = 0;
    for (int k = 0; k <= n; k++) {
        int s = 0;
        for (int j = 0; j <= k; j++) {
            int c = BIN[k][j] % mod;
            s = (s + c * sgn_mod(k - j, mod) * (g[j] % mod)) % mod;
        }
        if (s) deg = k;
    }
    return deg;
}

// Degree of a 2-block symmetric function g[w1][w2], 0<=wi<=ni.
static int deg2(const vector<vector<int>> &g, int n1, int n2, int mod) {
    vector<vector<int>> b(n1 + 1, vector<int>(n2 + 1, 0));
    for (int k = 0; k <= n1; k++) {
        for (int w2 = 0; w2 <= n2; w2++) {
            int s = 0;
            for (int j = 0; j <= k; j++) {
                int c = BIN[k][j] % mod;
                s = (s + c * sgn_mod(k - j, mod) * g[j][w2]) % mod;
            }
            b[k][w2] = s;
        }
    }
    int deg = 0;
    for (int k1 = 0; k1 <= n1; k1++) {
        for (int k2 = 0; k2 <= n2; k2++) {
            int s = 0;
            for (int j = 0; j <= k2; j++) {
                int c = BIN[k2][j] % mod;
                s = (s + c * sgn_mod(k2 - j, mod) * b[k1][j]) % mod;
            }
            if (s) deg = max(deg, k1 + k2);
        }
    }
    return deg;
}

static int deg3(const vector<int> &g, int n1, int n2, int n3, int mod) {
    auto idx = [&](int a, int b, int c) { return (a * (n2 + 1) + b) * (n3 + 1) + c; };
    vector<int> cur = g;
    auto transform_axis = [&](int axis) {
        vector<int> nxt(cur.size(), 0);
        int A = n1 + 1, B = n2 + 1, C = n3 + 1;
        for (int a = 0; a < A; a++)
            for (int b = 0; b < B; b++)
                for (int c = 0; c < C; c++) {
                    int len = axis == 0 ? n1 : axis == 1 ? n2 : n3;
                    int s = 0;
                    for (int j = 0; j <= (axis == 0 ? a : axis == 1 ? b : c); j++) {
                        int kk = axis == 0 ? a : axis == 1 ? b : c;
                        int coef = (BIN[kk][j] % mod) * sgn_mod(kk - j, mod) % mod;
                        int aa = axis == 0 ? j : a;
                        int bb = axis == 1 ? j : b;
                        int cc = axis == 2 ? j : c;
                        s = (s + coef * cur[idx(aa, bb, cc)]) % mod;
                    }
                    nxt[idx(a, b, c)] = s;
                    (void)len;
                }
        cur.swap(nxt);
    };
    transform_axis(0);
    transform_axis(1);
    transform_axis(2);
    int deg = 0;
    for (int a = 0; a <= n1; a++)
        for (int b = 0; b <= n2; b++)
            for (int c = 0; c <= n3; c++)
                if (cur[((a * (n2 + 1) + b) * (n3 + 1) + c)] % mod) deg = max(deg, a + b + c);
    return deg;
}

struct Hit {
    string id;
    int M, twok, threer, N, d, K;
    vector<int> blocks;
    // terms: coeff * product C(w_block, power)
    struct Term {
        int coeff;
        vector<pair<int, int>> factors;  // (block, power)
    };
    vector<Term> terms;
    double ratio;
};

static void emit(const Hit &h) {
    cout << "{\"id\":\"" << h.id << "\",\"family\":\"modM_blocks\",\"M\":" << h.M
         << ",\"twok\":" << h.twok << ",\"threer\":" << h.threer << ",\"N\":" << h.N
         << ",\"d\":" << h.d << ",\"K\":" << h.K << ",\"ratio\":" << h.ratio << ",\"blocks\":[";
    for (size_t i = 0; i < h.blocks.size(); i++) {
        if (i) cout << ",";
        cout << h.blocks[i];
    }
    cout << "],\"terms\":[";
    for (size_t t = 0; t < h.terms.size(); t++) {
        if (t) cout << ",";
        cout << "{\"coeff\":" << h.terms[t].coeff << ",\"factors\":[";
        for (size_t f = 0; f < h.terms[t].factors.size(); f++) {
            if (f) cout << ",";
            cout << "[" << h.terms[t].factors[f].first << "," << h.terms[t].factors[f].second << "]";
        }
        cout << "]}";
    }
    cout << "]}\n";
}

static int q_eval_1(const vector<Hit::Term> &terms, int w) {
    long long s = 0;
    for (auto &t : terms) {
        long long v = t.coeff;
        for (auto [b, p] : t.factors) {
            (void)b;
            v *= BIN[w][p];
        }
        s += v;
    }
    return (int)s;
}

static int q_eval_2(const vector<Hit::Term> &terms, int w1, int w2) {
    long long s = 0;
    int w[2] = {w1, w2};
    for (auto &t : terms) {
        long long v = t.coeff;
        for (auto [b, p] : t.factors) v *= BIN[w[b]][p];
        s += v;
    }
    return (int)s;
}

static int q_eval_3(const vector<Hit::Term> &terms, int w1, int w2, int w3) {
    long long s = 0;
    int w[3] = {w1, w2, w3};
    for (auto &t : terms) {
        long long v = t.coeff;
        for (auto [b, p] : t.factors) v *= BIN[w[b]][p];
        s += v;
    }
    return (int)s;
}

// Merge a mod-2^k polynomial and a mod-3^r polynomial by CRT.
static int crt(int q2, int mod2, int q3, int mod3) {
    // q = q2 + mod2 * t, t = (q3 - q2) * inv(mod2) mod mod3
    int a = mod2 % mod3;
    int inv = 0;
    for (int i = 0; i < mod3; i++)
        if ((a * i) % mod3 == 1) inv = i;
    int t = ((q3 - q2) % mod3 + mod3) % mod3;
    t = (t * inv) % mod3;
    return q2 + mod2 * t;  // in 0..mod2*mod3-1 if q2,q3 reduced
}

static Hit::Term T(int coeff, initializer_list<pair<int, int>> fs) {
    Hit::Term t;
    t.coeff = coeff;
    t.factors.assign(fs.begin(), fs.end());
    return t;
}

static void consider(Hit &bestN, Hit &bestR, Hit &bestC, Hit h, int capD, int capK) {
    if (h.d <= 0 || h.K <= 0) return;
    h.ratio = (double)h.N / (double)(h.d * h.K);
    bool newN = h.N > bestN.N || (h.N == bestN.N && h.ratio > bestN.ratio);
    bool newR = bestR.N < 0 || h.ratio > bestR.ratio + 1e-12 ||
                (fabs(h.ratio - bestR.ratio) <= 1e-12 && h.N > bestR.N);
    if (newN) {
        h.id = "maxN_M" + to_string(h.M);
        bestN = h;
    }
    if (newR) {
        h.id = "bestRatio_M" + to_string(h.M);
        bestR = h;
    }
    if (h.d <= capD && h.K <= capK) {
        bool newC = bestC.N < 0 || h.N > bestC.N || (h.N == bestC.N && h.ratio > bestC.ratio);
        if (newC) {
            h.id = "capped_M" + to_string(h.M);
            bestC = h;
        }
    }
}

// 1-block: Q(w) = c1*w + c2*C(w,2) + c3*C(w,3) + c4*C(w,4), graded.
static void search_1block(int twok, int threer, int W) {
    int mod2 = 1 << twok;
    int mod3 = 1;
    for (int i = 0; i < threer; i++) mod3 *= 3;
    int M = mod2 * mod3;
    Hit bestN{ "", M, twok, threer, 0, 0, 0, {}, {}, 0};
    Hit bestR = bestN;
    bestR.N = -1;
    Hit bestC = bestN;
    bestC.N = -1;
    int capD = mod2 - 1;
    int capK = 2 * (mod3 - 1);
    // Graded multipliers: deg j coefficient divisible by p^{j-1} on each side,
    // then CRT. Search small multiplier ranges.
    // 2-side multipliers m1 in 0..mod2-1, m2 in 0..(mod2/2)-1 so 2*m2, etc.
    // Multipliers so that 2*a2, 4*a3, 8*a4 and 3*b2, 9*b3 cover the graded residues.
    int maxm2 = mod2;
    int maxm3 = mod2;
    int maxm4 = mod2;
    int maxn2 = mod3;
    int maxn3 = mod3;
    long long tried = 0;
    for (int a1 = 0; a1 < mod2; a1++)
        for (int a2 = 0; a2 < maxm2; a2++)
            for (int a3 = 0; a3 < maxm3; a3++)
                for (int a4 = 0; a4 < maxm4; a4++)
                    for (int b1 = 0; b1 < mod3; b1++)
                        for (int b2 = 0; b2 < maxn2; b2++)
                            for (int b3 = 0; b3 < maxn3; b3++) {
                                tried++;
                                int c1 = crt(a1, mod2, b1, mod3);
                                int c2 = crt((2 * a2) % mod2, mod2, (3 * b2) % mod3, mod3);
                                int c3 = crt((4 * a3) % mod2, mod2, 0, mod3);
                                int c4 = crt((8 * a4) % mod2, mod2, 0, mod3);
                                if (c1 == 0 && c2 == 0 && c3 == 0 && c4 == 0) continue;
                                vector<Hit::Term> terms;
                                if (c1) terms.push_back(T(c1, {{0, 1}}));
                                if (c2) terms.push_back(T(c2, {{0, 2}}));
                                if (c3) terms.push_back(T(c3, {{0, 3}}));
                                if (c4) terms.push_back(T(c4, {{0, 4}}));
                                int q2v[48], q3v[48];
                                int g2[48], g3[48];
                                int maxN = 0;
                                bool alive = true;
                                for (int w = 0; w <= W && alive; w++) {
                                    int q = q_eval_1(terms, w);
                                    q2v[w] = ((q % mod2) + mod2) % mod2;
                                    q3v[w] = ((q % mod3) + mod3) % mod3;
                                    if (w == 0) continue;
                                    if (q2v[w] == 0 && q3v[w] == 0) alive = false;
                                    else maxN = w;
                                }
                                if (maxN <= 0) continue;
                                for (int w = 0; w <= maxN; w++) {
                                    g2[w] = q2v[w] == 0 ? 0 : 1;
                                    g3[w] = q3v[w] == 0 ? 0 : 1;
                                }
                                int d = deg1(g2, maxN, 2);
                                int K = deg1(g3, maxN, 3);
                                Hit h;
                                h.M = M;
                                h.twok = twok;
                                h.threer = threer;
                                h.N = maxN;
                                h.d = d;
                                h.K = K;
                                h.blocks = {maxN};
                                h.terms = terms;
                                consider(bestN, bestR, bestC, h, capD, capK);
                            }
    if (bestN.N > 0) emit(bestN);
    if (bestR.N > 0) emit(bestR);
    if (bestC.N > 0) emit(bestC);
    cerr << "1block M=" << M << " tried=" << tried << " maxN=" << bestN.N
         << " bestRatio=" << (bestR.N > 0 ? bestR.ratio : 0)
         << " cappedN=" << bestC.N << " capped_dK=" << bestC.d << "," << bestC.K << "\n";
}

// 2-block graded. mod2 side: deg1 free, deg2 *2, deg3 *4, deg4 *8.
// mod3 side: deg <= 3 free in a reduced range, or graded *3 on quadrics.
static void search_2block(int twok, int threer, int W) {
    int mod2 = 1 << twok;
    int mod3 = 1;
    for (int i = 0; i < threer; i++) mod3 *= 3;
    int M = mod2 * mod3;
    Hit bestN{"", M, twok, threer, 0, 0, 0, {}, {}, 0};
    Hit bestR = bestN;
    bestR.N = -1;
    Hit bestC = bestN;
    bestC.N = -1;
    int capD = mod2 - 1;
    int capK = 2 * (mod3 - 1);

    // Reduced coefficient menus so the product stays searchable.
    vector<int> lin2, quad2, cub2, lin3, quad3, cub3;
    for (int v = 0; v < mod2; v++) lin2.push_back(v);
    for (int v = 0; v < mod2; v += 2) quad2.push_back(v);
    for (int v = 0; v < mod2; v += 4) cub2.push_back(v);
    for (int v = 0; v < mod3; v++) lin3.push_back(v);
    if (threer == 1) {
        for (int v = 0; v < 3; v++) quad3.push_back(v);
        for (int v = 0; v < 3; v++) cub3.push_back(v);
    } else {
        for (int v = 0; v < mod3; v += 3) quad3.push_back(v);
        cub3.push_back(0);
    }
    // Shrink 2-side if huge.
    if ((int)lin2.size() > 8) lin2 = {0, 1, 2, 3, 4, 5, 6, 7};
    if ((int)quad2.size() > 4) {
        quad2.clear();
        for (int v = 0; v < mod2; v += max(2, mod2 / 4)) quad2.push_back(v % mod2);
    }
    if ((int)cub2.size() > 2) cub2 = {0, 4 % mod2};
    if (mod2 >= 8) {
        cub2 = {0, 4 % mod2};
        cub3 = {0};
    }

    auto stamp = chrono::steady_clock::now();
    long long tried = 0, hits = 0, deg_evals = 0;
    int WW = min(W, 16);
    int G2[20][20], G3[20][20];
    for (int a1 : lin2)
        for (int a2 : lin2)
            for (int b1 : quad2)
                for (int b2 : quad2)
                    for (int c12 : quad2)
                        for (int d1 : cub2)
                            for (int e12 : cub2) {
                                for (int u1 : lin3)
                                    for (int u2 : lin3)
                                        for (int v1 : quad3)
                                            for (int v2 : quad3)
                                                for (int v12 : quad3)
                                                    for (int w1c : cub3)
                                                        for (int z12 : cub3) {
                                                            if ((tried & 4095) == 0 &&
                                                                chrono::steady_clock::now() - stamp >
                                                                    chrono::seconds(22))
                                                                goto done;
                                                            tried++;
                                                            if (!(a1 | a2 | b1 | b2 | c12 | d1 | e12 | u1 | u2 | v1 | v2 | v12 | w1c | z12))
                                                                continue;
                                                            for (int i = 0; i <= WW; i++)
                                                                for (int j = 0; j <= WW; j++) {
                                                                    int q2 = a1 * i + a2 * j + b1 * BIN[i][2] + b2 * BIN[j][2] +
                                                                             c12 * i * j + d1 * BIN[i][3] + e12 * BIN[i][2] * j;
                                                                    int q3 = u1 * i + u2 * j + v1 * BIN[i][2] + v2 * BIN[j][2] +
                                                                             v12 * i * j + w1c * BIN[i][3] + z12 * BIN[i][2] * j;
                                                                    G2[i][j] = ((q2 % mod2) + mod2) % mod2;
                                                                    G3[i][j] = ((q3 % mod3) + mod3) % mod3;
                                                                }
                                                            int cap = WW;
                                                            int best_local = 0, bn1 = 0, bn2 = 0;
                                                            for (int n1 = 0; n1 <= WW; n1++) {
                                                                for (int j = 0; j <= cap; j++) {
                                                                    if ((n1 || j) && G2[n1][j] == 0 && G3[n1][j] == 0) {
                                                                        cap = j - 1;
                                                                        break;
                                                                    }
                                                                }
                                                                if (cap < 0) break;
                                                                int N = n1 + cap;
                                                                if (N > best_local) {
                                                                    best_local = N;
                                                                    bn1 = n1;
                                                                    bn2 = cap;
                                                                }
                                                            }
                                                            if (best_local <= 0) continue;
                                                            hits++;
                                                            deg_evals++;
                                                            vector<vector<int>> ind2(bn1 + 1, vector<int>(bn2 + 1));
                                                            vector<vector<int>> ind3(bn1 + 1, vector<int>(bn2 + 1));
                                                            for (int i = 0; i <= bn1; i++)
                                                                for (int j = 0; j <= bn2; j++) {
                                                                    ind2[i][j] = G2[i][j] == 0 ? 0 : 1;
                                                                    ind3[i][j] = G3[i][j] == 0 ? 0 : 1;
                                                                }
                                                            int d = deg2(ind2, bn1, bn2, 2);
                                                            int K = deg2(ind3, bn1, bn2, 3);
                                                            vector<Hit::Term> terms;
                                                            auto push_crt = [&](int c2, int c3, initializer_list<pair<int, int>> fs) {
                                                                int c = crt(((c2 % mod2) + mod2) % mod2, mod2,
                                                                            ((c3 % mod3) + mod3) % mod3, mod3);
                                                                if (c) terms.push_back(T(c, fs));
                                                            };
                                                            push_crt(a1, u1, {{0, 1}});
                                                            push_crt(a2, u2, {{1, 1}});
                                                            push_crt(b1, v1, {{0, 2}});
                                                            push_crt(b2, v2, {{1, 2}});
                                                            push_crt(c12, v12, {{0, 1}, {1, 1}});
                                                            push_crt(d1, w1c, {{0, 3}});
                                                            push_crt(e12, z12, {{0, 2}, {1, 1}});
                                                            Hit h;
                                                            h.M = M;
                                                            h.twok = twok;
                                                            h.threer = threer;
                                                            h.N = best_local;
                                                            h.d = d;
                                                            h.K = K;
                                                            h.blocks = {bn1, bn2};
                                                            h.terms = terms;
                                                            consider(bestN, bestR, bestC, h, capD, capK);
                                                        }
                            }
done:
    if (bestN.N > 0) emit(bestN);
    if (bestR.N > 0) emit(bestR);
    if (bestC.N > 0) emit(bestC);
    cerr << "2block M=" << M << " tried=" << tried << " hits=" << hits << " deg_evals=" << deg_evals
         << " maxN=" << bestN.N << " bestRatio=" << (bestR.N > 0 ? bestR.ratio : 0)
         << " cappedN=" << bestC.N << " capped_dK=" << bestC.d << "," << bestC.K << "\n";
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    init_binom();
    // JSONL on stdout.
    search_1block(1, 1, 40);  // M=6
    search_1block(2, 1, 40);  // M=12
    search_1block(1, 2, 40);  // M=18
    search_1block(3, 1, 30);  // M=24
    search_1block(2, 2, 30);  // M=36
    search_2block(2, 1, 16);  // M=12
    search_2block(1, 2, 16);  // M=18
    search_2block(3, 1, 14);  // M=24
    search_2block(2, 2, 12);  // M=36
    return 0;
}
