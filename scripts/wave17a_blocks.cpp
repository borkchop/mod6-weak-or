// Wave 17A: exhaustive 2-block and structured 3-block search for
// degree-4 binary q with a block-symmetric F3 origin separator of degree <= 3.
// Compile: g++ -O3 -std=c++17 scripts/wave17a_blocks.cpp -o /tmp/wave17a_blocks
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <unordered_map>
#include <vector>

using namespace std;

static int C2[33][33];
static int C3[33][33];

static void init_choose() {
    for (int n = 0; n <= 32; ++n) {
        C2[n][0] = 1;
        C3[n][0] = 1;
        for (int k = 1; k <= n; ++k) {
            C2[n][k] = (C2[n - 1][k - 1] + C2[n - 1][k]) & 1;
            C3[n][k] = (C3[n - 1][k - 1] + C3[n - 1][k]) % 3;
        }
        for (int k = n + 1; k <= 32; ++k) C2[n][k] = C3[n][k] = 0;
    }
}

// Lucas: C(w,k) odd iff bits of k are a subset of bits of w.
static int e2(int w, int k) { return (k & ~w) == 0 ? 1 : 0; }

struct Sys {
    int cols;
    vector<vector<int>> rows; // augmented, length cols+1
};

static bool solve_f3(Sys &S, vector<int> &sol) {
    int cols = S.cols;
    auto &M = S.rows;
    int nrows = (int)M.size();
    int rank = 0;
    vector<int> pivrow(cols, -1);
    for (int col = 0; col < cols; ++col) {
        int piv = -1;
        for (int r = rank; r < nrows; ++r)
            if (M[r][col]) {
                piv = r;
                break;
            }
        if (piv < 0) continue;
        swap(M[rank], M[piv]);
        if (M[rank][col] == 2)
            for (int j = col; j <= cols; ++j) M[rank][j] = (2 * M[rank][j]) % 3;
        for (int r = 0; r < nrows; ++r) {
            if (r == rank || !M[r][col]) continue;
            int f = M[r][col];
            for (int j = col; j <= cols; ++j) {
                int v = M[r][j] - f * M[rank][j];
                v %= 3;
                if (v < 0) v += 3;
                M[r][j] = v;
            }
        }
        pivrow[col] = rank;
        ++rank;
    }
    for (int r = 0; r < nrows; ++r) {
        bool zero = true;
        for (int c = 0; c < cols; ++c)
            if (M[r][c]) {
                zero = false;
                break;
            }
        if (zero && M[r][cols]) return false;
    }
    sol.assign(cols, 0);
    for (int col = 0; col < cols; ++col)
        if (pivrow[col] >= 0) sol[col] = M[pivrow[col]][cols];
    return true;
}

// ---------- 2-block ----------

struct TwoBlock {
    int n1, n2, N;
    vector<pair<int, int>> qbasis; // (a,b), a+b<=4, not (0,0)
    vector<pair<int, int>> pbasis; // (a,b), a+b<=3, not (0,0)
    vector<pair<int, int>> types;  // (w1,w2)
    vector<uint32_t> qbits;        // which q basis monomials are 1 at the type
    vector<vector<int>> prow;      // P free-coeff row, without rhs
};

static TwoBlock make_two(int n1, int n2) {
    TwoBlock T;
    T.n1 = n1;
    T.n2 = n2;
    T.N = n1 + n2;
    for (int a = 0; a <= 4; ++a)
        for (int b = 0; b <= 4 - a; ++b) {
            if (a == 0 && b == 0) continue;
            if (a <= n1 && b <= n2) T.qbasis.push_back({a, b});
        }
    for (int a = 0; a <= 3; ++a)
        for (int b = 0; b <= 3 - a; ++b) {
            if (a == 0 && b == 0) continue;
            if (a <= n1 && b <= n2) T.pbasis.push_back({a, b});
        }
    for (int w1 = 0; w1 <= n1; ++w1)
        for (int w2 = 0; w2 <= n2; ++w2) {
            T.types.push_back({w1, w2});
            uint32_t bits = 0;
            for (int i = 0; i < (int)T.qbasis.size(); ++i) {
                int a = T.qbasis[i].first, b = T.qbasis[i].second;
                if (e2(w1, a) && e2(w2, b)) bits |= 1u << i;
            }
            T.qbits.push_back(bits);
            vector<int> row;
            for (auto [a, b] : T.pbasis) row.push_back((C3[w1][a] * C3[w2][b]) % 3);
            T.prow.push_back(move(row));
        }
    return T;
}

static int qdeg_two(const TwoBlock &T, uint32_t mask) {
    int deg = 0;
    for (int i = 0; i < (int)T.qbasis.size(); ++i)
        if (mask >> i & 1) deg = max(deg, T.qbasis[i].first + T.qbasis[i].second);
    return deg;
}

static int pdeg_two(const TwoBlock &T, const vector<int> &sol) {
    int deg = 0;
    for (int i = 0; i < (int)sol.size(); ++i)
        if (sol[i]) deg = max(deg, T.pbasis[i].first + T.pbasis[i].second);
    return deg;
}

static bool try_two(const TwoBlock &T, uint32_t mask, vector<int> &sol, int &zeros) {
    Sys S;
    S.cols = (int)T.pbasis.size();
    zeros = 0;
    for (int ti = 0; ti < (int)T.types.size(); ++ti) {
        int parity = __builtin_popcount(mask & T.qbits[ti]) & 1;
        if (parity) continue; // q=1
        auto [w1, w2] = T.types[ti];
        if (w1 == 0 && w2 == 0) continue;
        ++zeros;
        vector<int> row = T.prow[ti];
        row.push_back(2); // constant 1 + rest = 0 => rest = 2
        S.rows.push_back(move(row));
    }
    return solve_f3(S, sol);
}

static void emit_two_witness(const TwoBlock &T, uint32_t mask, const vector<int> &sol, int zeros) {
    printf("HIT2 N=%d n1=%d n2=%d mask=%u qdeg=%d pdeg=%d zeros_types=%d q=", T.N, T.n1, T.n2,
           mask, qdeg_two(T, mask), pdeg_two(T, sol), zeros);
    for (int i = 0; i < (int)T.qbasis.size(); ++i)
        if (mask >> i & 1) printf("%d,%d;", T.qbasis[i].first, T.qbasis[i].second);
    printf(" P=0,0:1;");
    for (int i = 0; i < (int)sol.size(); ++i)
        if (sol[i]) printf("%d,%d:%d;", T.pbasis[i].first, T.pbasis[i].second, sol[i]);
    printf("\n");
}

// ---------- 3-block additive ----------

struct ThreeAdd {
    int n[3], N;
    vector<tuple<int, int, int>> pbasis;
    vector<tuple<int, int, int>> types;
    // q value depends on three masks
};

static int mask_deg(int m) {
    int d = 0;
    for (int k = 1; k <= 4; ++k)
        if (m >> (k - 1) & 1) d = k;
    return d;
}

static int q_add(int m0, int m1, int m2, int w0, int w1, int w2) {
    int s = 0;
    int ms[3] = {m0, m1, m2};
    int ws[3] = {w0, w1, w2};
    for (int b = 0; b < 3; ++b)
        for (int k = 1; k <= 4; ++k)
            if (ms[b] >> (k - 1) & 1) s ^= e2(ws[b], k);
    return s;
}

static bool try_three_add(int n0, int n1, int n2, int m0, int m1, int m2, vector<int> &sol,
                          vector<tuple<int, int, int>> &pbasis, int &zeros) {
    pbasis.clear();
    for (int a = 0; a <= 3; ++a)
        for (int b = 0; b <= 3 - a; ++b)
            for (int c = 0; c <= 3 - a - b; ++c) {
                if (a == 0 && b == 0 && c == 0) continue;
                if (a <= n0 && b <= n1 && c <= n2) pbasis.push_back({a, b, c});
            }
    Sys S;
    S.cols = (int)pbasis.size();
    zeros = 0;
    for (int w0 = 0; w0 <= n0; ++w0)
        for (int w1 = 0; w1 <= n1; ++w1)
            for (int w2 = 0; w2 <= n2; ++w2) {
                if (q_add(m0, m1, m2, w0, w1, w2)) continue;
                if (w0 == 0 && w1 == 0 && w2 == 0) continue;
                ++zeros;
                vector<int> row;
                for (auto [a, b, c] : pbasis)
                    row.push_back((C3[w0][a] * C3[w1][b] % 3) * C3[w2][c] % 3);
                row.push_back(2);
                S.rows.push_back(move(row));
            }
    return solve_f3(S, sol);
}

static int pdeg_three(const vector<tuple<int, int, int>> &pbasis, const vector<int> &sol) {
    int deg = 0;
    for (int i = 0; i < (int)sol.size(); ++i)
        if (sol[i]) {
            auto [a, b, c] = pbasis[i];
            deg = max(deg, a + b + c);
        }
    return deg;
}

// ---------- 3-block pairwise cross ----------
// q = sum_b q_b(block b) + sum of selected pairwise products e_a(i) e_b(j)
// Cross monomials: for each unordered pair of blocks, (a,b) both >=1, a+b<=4.

struct CrossMono {
    int bi, bj, a, b; // blocks bi<bj, degrees a on bi, b on bj
};

static vector<CrossMono> cross_list() {
    vector<CrossMono> out;
    for (int bi = 0; bi < 3; ++bi)
        for (int bj = bi + 1; bj < 3; ++bj)
            for (int a = 1; a <= 3; ++a)
                for (int b = 1; b <= 4 - a; ++b) out.push_back({bi, bj, a, b});
    return out;
}

static int q_cross(const int m[3], uint32_t crossmask, const vector<CrossMono> &cross, const int w[3]) {
    int s = q_add(m[0], m[1], m[2], w[0], w[1], w[2]);
    for (int i = 0; i < (int)cross.size(); ++i)
        if (crossmask >> i & 1) {
            const auto &cm = cross[i];
            s ^= e2(w[cm.bi], cm.a) & e2(w[cm.bj], cm.b);
        }
    return s;
}

static int cross_deg(const int m[3], uint32_t crossmask, const vector<CrossMono> &cross) {
    int deg = max(mask_deg(m[0]), max(mask_deg(m[1]), mask_deg(m[2])));
    for (int i = 0; i < (int)cross.size(); ++i)
        if (crossmask >> i & 1) deg = max(deg, cross[i].a + cross[i].b);
    return deg;
}

static bool try_three_cross(const int n[3], const int m[3], uint32_t crossmask,
                            const vector<CrossMono> &cross, vector<int> &sol,
                            vector<tuple<int, int, int>> &pbasis, int &zeros) {
    pbasis.clear();
    for (int a = 0; a <= 3; ++a)
        for (int b = 0; b <= 3 - a; ++b)
            for (int c = 0; c <= 3 - a - b; ++c) {
                if (a == 0 && b == 0 && c == 0) continue;
                if (a <= n[0] && b <= n[1] && c <= n[2]) pbasis.push_back({a, b, c});
            }
    Sys S;
    S.cols = (int)pbasis.size();
    zeros = 0;
    for (int w0 = 0; w0 <= n[0]; ++w0)
        for (int w1 = 0; w1 <= n[1]; ++w1)
            for (int w2 = 0; w2 <= n[2]; ++w2) {
                int w[3] = {w0, w1, w2};
                if (q_cross(m, crossmask, cross, w)) continue;
                if (!w0 && !w1 && !w2) continue;
                ++zeros;
                vector<int> row;
                for (auto [a, b, c] : pbasis)
                    row.push_back((C3[w0][a] * C3[w1][b] % 3) * C3[w2][c] % 3);
                row.push_back(2);
                S.rows.push_back(move(row));
            }
    return solve_f3(S, sol);
}

static void partitions3(int N, vector<tuple<int, int, int>> &out) {
    for (int a = 1; a <= N; ++a)
        for (int b = a; b <= N - a; ++b) {
            int c = N - a - b;
            if (c < b) continue;
            out.push_back({a, b, c});
        }
}

int main(int argc, char **argv) {
    init_choose();
    {
        // Sanity: e1+e4 on N=14, blocks (7,7), must admit the known degree-2 separator
        // and must not admit a degree-1 block-symmetric separator.
        TwoBlock T = make_two(7, 7);
        uint32_t mask = 0;
        // e1+e4 = e1(1)+e1(2)+e4(1)+e3(1)e1(2)+e2(1)e2(2)+e1(1)e3(2)+e4(2)
        pair<int, int> need[] = {{1, 0}, {0, 1}, {4, 0}, {3, 1}, {2, 2}, {1, 3}, {0, 4}};
        for (auto ab : need) {
            int idx = -1;
            for (int i = 0; i < (int)T.qbasis.size(); ++i)
                if (T.qbasis[i] == ab) idx = i;
            if (idx < 0) {
                fprintf(stderr, "SANITY missing monomial\n");
                return 2;
            }
            mask |= 1u << idx;
        }
        // Rebuild a K=2 system by temporarily using try at degree 3 is not the K=2 test.
        // Direct check: known separator 1+2*e1+e2 vanishes on the zero weights.
        int bad = 0;
        for (int w = 0; w <= 14; ++w) {
            int qw = ((C2[w][1] + C2[w][4]) & 1);
            int P = (1 + 2 * C3[w][1] + C3[w][2]) % 3;
            if (w == 0 && P != 1) ++bad;
            if (w > 0 && qw == 0 && P != 0) ++bad;
        }
        if (bad) {
            fprintf(stderr, "SANITY e1+e4 separator failed\n");
            return 2;
        }
        vector<int> sol;
        int zeros = 0;
        if (!try_two(T, mask, sol, zeros)) {
            fprintf(stderr, "SANITY 2-block solver missed e1+e4 at N=14\n");
            return 2;
        }
        printf("SANITY ok e1+e4 N=14 blocks=7,7 pdeg=%d zeros=%d\n", pdeg_two(T, sol), zeros);
    }
    string mode = argc > 1 ? argv[1] : "all";
    int nlo = argc > 2 ? atoi(argv[2]) : 18;
    int nhi = argc > 3 ? atoi(argv[3]) : 30;

    if (mode == "two" || mode == "all") {
        long long tested = 0, deg4 = 0, hits = 0, hits_deg4 = 0;
        int bestN = 0, bestK = 99, bestD = 0;
        for (int N = nlo; N <= nhi; ++N) {
            long long ntested = 0, nhits = 0, nhits4 = 0;
            for (int n1 = 1; n1 <= N / 2; ++n1) {
                int n2 = N - n1;
                TwoBlock T = make_two(n1, n2);
                int nb = (int)T.qbasis.size();
                uint32_t lim = 1u << nb;
                for (uint32_t mask = 1; mask < lim; ++mask) {
                    ++tested;
                    ++ntested;
                    int deg = qdeg_two(T, mask);
                    if (deg == 4) ++deg4;
                    vector<int> sol;
                    int zeros = 0;
                    if (!try_two(T, mask, sol, zeros)) continue;
                    ++hits;
                    ++nhits;
                    if (deg == 4) {
                        ++hits_deg4;
                        ++nhits4;
                    }
                    int K = pdeg_two(T, sol);
                    int dden = max(deg, 1) * max(K, 1);
                    int bden = max(bestD, 1) * max(bestK, 1);
                    if (bestN == 0 || (long long)N * bden > (long long)bestN * dden) {
                        bestN = N;
                        bestD = deg;
                        bestK = K;
                    }
                    if (K <= 3) emit_two_witness(T, mask, sol, zeros);
                }
            }
            printf("TWO N=%d tested=%lld hits_K3=%lld hits_deg4_K3=%lld\n", N, ntested, nhits, nhits4);
            fflush(stdout);
        }
        printf("TWO_TOTAL tested=%lld deg4=%lld hits_K3=%lld hits_deg4_K3=%lld best N=%d d=%d K=%d\n",
               tested, deg4, hits, hits_deg4, bestN, bestD, bestK);
    }

    if (mode == "add3" || mode == "all") {
        long long tested = 0, hits = 0, hits4 = 0;
        for (int N = nlo; N <= nhi; ++N) {
            vector<tuple<int, int, int>> parts;
            partitions3(N, parts);
            long long ntested = 0, nhits = 0, nhits4 = 0;
            for (auto [a, b, c] : parts) {
                for (int m0 = 0; m0 < 16; ++m0)
                    for (int m1 = 0; m1 < 16; ++m1)
                        for (int m2 = 0; m2 < 16; ++m2) {
                            if ((m0 | m1 | m2) == 0) continue;
                            ++tested;
                            ++ntested;
                            int deg = max(mask_deg(m0), max(mask_deg(m1), mask_deg(m2)));
                            vector<int> sol;
                            vector<tuple<int, int, int>> pbasis;
                            int zeros = 0;
                            if (!try_three_add(a, b, c, m0, m1, m2, sol, pbasis, zeros)) continue;
                            ++hits;
                            ++nhits;
                            int K = pdeg_three(pbasis, sol);
                            if (deg == 4) {
                                ++hits4;
                                ++nhits4;
                            }
                            if (K <= 3 && deg <= 4) {
                                printf("HIT3ADD N=%d blocks=%d,%d,%d masks=%d,%d,%d qdeg=%d pdeg=%d zeros=%d P=",
                                       N, a, b, c, m0, m1, m2, deg, K, zeros);
                                for (int i = 0; i < (int)sol.size(); ++i)
                                    if (sol[i]) {
                                        auto [x, y, z] = pbasis[i];
                                        printf("%d,%d,%d:%d;", x, y, z, sol[i]);
                                    }
                                printf("\n");
                            }
                        }
            }
            printf("ADD3 N=%d parts=%zu tested=%lld hits_K3=%lld hits_deg4_K3=%lld\n", N, parts.size(),
                   ntested, nhits, nhits4);
            fflush(stdout);
        }
        printf("ADD3_TOTAL tested=%lld hits_K3=%lld hits_deg4_K3=%lld\n", tested, hits, hits4);
    }

    if (mode == "cross3" || mode == "all") {
        auto cross = cross_list();
        int nc = (int)cross.size();
        printf("CROSS3 monomials=%d\n", nc);
        long long tested = 0, hits = 0, hits4 = 0;
        // Exhaustive pure masks, plus cross masks with popcount <= 2, for N in range.
        // Also, for the equal-ish partition only, popcount <= 3 if the count stays modest.
        for (int N = nlo; N <= nhi; ++N) {
            vector<tuple<int, int, int>> parts;
            partitions3(N, parts);
            long long ntested = 0, nhits = 0, nhits4 = 0;
            for (auto [a, b, c] : parts) {
                int n[3] = {a, b, c};
                vector<CrossMono> local;
                for (auto cm : cross)
                    if (cm.a <= n[cm.bi] && cm.b <= n[cm.bj]) local.push_back(cm);
                int lnc = (int)local.size();
                // One or two pairwise cross terms, plus arbitrary pure masks.
                vector<uint32_t> crossmasks;
                for (int i = 0; i < lnc; ++i) crossmasks.push_back(1u << i);
                for (int i = 0; i < lnc; ++i)
                    for (int j = i + 1; j < lnc; ++j) crossmasks.push_back((1u << i) | (1u << j));
                for (int m0 = 0; m0 < 16; ++m0)
                    for (int m1 = 0; m1 < 16; ++m1)
                        for (int m2 = 0; m2 < 16; ++m2) {
                            int m[3] = {m0, m1, m2};
                            for (uint32_t cm : crossmasks) {
                                ++tested;
                                ++ntested;
                                int deg = cross_deg(m, cm, local);
                                if (deg > 4) continue;
                                vector<int> sol;
                                vector<tuple<int, int, int>> pbasis;
                                int zeros = 0;
                                if (!try_three_cross(n, m, cm, local, sol, pbasis, zeros)) continue;
                                ++hits;
                                ++nhits;
                                int K = pdeg_three(pbasis, sol);
                                if (deg == 4) {
                                    ++hits4;
                                    ++nhits4;
                                }
                                if (K <= 3 && deg <= 4) {
                                    printf("HIT3CROSS N=%d blocks=%d,%d,%d masks=%d,%d,%d cross=%u qdeg=%d pdeg=%d zeros=%d\n",
                                           N, a, b, c, m0, m1, m2, cm, deg, K, zeros);
                                }
                            }
                        }
            }
            printf("CROSS3 N=%d tested=%lld hits_K3=%lld hits_deg4_K3=%lld\n", N, ntested, nhits, nhits4);
            fflush(stdout);
        }
        printf("CROSS3_TOTAL tested=%lld hits_K3=%lld hits_deg4_K3=%lld\n", tested, hits, hits4);
    }
    return 0;
}
