// Wave 43B: mixed-characteristic CRT polynomial kernels for Z/6Z matching vectors.
// Builds candidate kernels P(x,y), computes exact F2 and F3 ranks of the
// evaluation matrices, lifts rank factorizations to (Z/6Z)^m, and writes
// raw vector families for the standalone verifier.

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using std::vector;

static int mod6(int x) {
    x %= 6;
    if (x < 0) x += 6;
    return x;
}

static int binom_int(int n, int k) {
    if (k < 0 || n < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) {
        r = r * (n - k + i) / i;
    }
    return (int)r;
}

// ---------------------------------------------------------------------------
// Field ranks and factorizations
// ---------------------------------------------------------------------------

struct Factor {
    int rank = 0;
    // left[i][t], right[j][t], length rank
    vector<vector<uint8_t>> left;
    vector<vector<uint8_t>> right;
};

static int rank_f2(const vector<vector<uint8_t>>& K) {
    const int n = (int)K.size();
    if (n == 0) return 0;
    const int m = (int)K[0].size();
    const int words = (m + 63) / 64;
    vector<vector<uint64_t>> A(n, vector<uint64_t>(words, 0));
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            if (K[i][j] & 1) A[i][j >> 6] |= 1ULL << (j & 63);
        }
    }
    int rank = 0;
    int row = 0;
    for (int col = 0; col < m && row < n; ++col) {
        int piv = -1;
        for (int i = row; i < n; ++i) {
            if ((A[i][col >> 6] >> (col & 63)) & 1ULL) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        std::swap(A[piv], A[row]);
        for (int i = 0; i < n; ++i) {
            if (i == row) continue;
            if ((A[i][col >> 6] >> (col & 63)) & 1ULL) {
                for (int w = 0; w < words; ++w) A[i][w] ^= A[row][w];
            }
        }
        ++rank;
        ++row;
    }
    return rank;
}

static int rank_f3(const vector<vector<uint8_t>>& K) {
    const int n = (int)K.size();
    if (n == 0) return 0;
    const int m = (int)K[0].size();
    vector<vector<uint8_t>> A = K;
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < m; ++j) A[i][j] %= 3;
    int rank = 0;
    int row = 0;
    for (int col = 0; col < m && row < n; ++col) {
        int piv = -1;
        for (int i = row; i < n; ++i) {
            if (A[i][col] != 0) {
                piv = i;
                break;
            }
        }
        if (piv < 0) continue;
        std::swap(A[piv], A[row]);
        if (A[row][col] == 2) {
            for (int j = col; j < m; ++j) A[row][j] = (uint8_t)((2 * A[row][j]) % 3);
        }
        for (int i = 0; i < n; ++i) {
            if (i == row || A[i][col] == 0) continue;
            uint8_t f = A[i][col];
            for (int j = col; j < m; ++j) {
                int v = (int)A[i][j] - (int)f * (int)A[row][j];
                v %= 3;
                if (v < 0) v += 3;
                A[i][j] = (uint8_t)v;
            }
        }
        ++rank;
        ++row;
    }
    return rank;
}

// Invertible factorization over F2: K = L R^T, L is n x rank, R is m x rank.
static Factor factor_f2(const vector<vector<uint8_t>>& K) {
    Factor F;
    const int n = (int)K.size();
    const int m = n ? (int)K[0].size() : 0;
    // Column basis via elimination on columns: track original columns.
    vector<vector<uint8_t>> cols(m, vector<uint8_t>(n));
    for (int j = 0; j < m; ++j)
        for (int i = 0; i < n; ++i) cols[j][i] = K[i][j] & 1;

    vector<int> pivots;
    vector<vector<uint8_t>> basis;
    vector<vector<uint8_t>> work;
    for (int j = 0; j < m; ++j) {
        vector<uint8_t> v = cols[j];
        for (size_t b = 0; b < basis.size(); ++b) {
            // find pivot row of basis[b]
            int pr = -1;
            for (int i = 0; i < n; ++i) if (basis[b][i]) { pr = i; break; }
            if (pr >= 0 && v[pr]) {
                for (int i = 0; i < n; ++i) v[i] ^= basis[b][i];
            }
        }
        int pr = -1;
        for (int i = 0; i < n; ++i) if (v[i]) { pr = i; break; }
        if (pr < 0) continue;
        // normalize not required over F2
        // eliminate this pivot from previous basis vectors
        for (size_t b = 0; b < basis.size(); ++b) {
            if (basis[b][pr]) {
                for (int i = 0; i < n; ++i) basis[b][i] ^= v[i];
            }
        }
        basis.push_back(v);
        pivots.push_back(j);
    }
    const int r = (int)basis.size();
    F.rank = r;
    F.left.assign(n, vector<uint8_t>(r, 0));
    F.right.assign(m, vector<uint8_t>(r, 0));
    if (r == 0) return F;

    // left columns = original pivot columns
    for (int t = 0; t < r; ++t) {
        int j = pivots[t];
        for (int i = 0; i < n; ++i) F.left[i][t] = K[i][j] & 1;
    }
    // Solve left * right[j]^T = column j, using Gaussian elimination on left.
    // Build augmented system from left (n x r).
    vector<vector<uint8_t>> L = F.left;
    vector<int> row_of_piv(r, -1);
    int row = 0;
    vector<int> order(n);
    std::iota(order.begin(), order.end(), 0);
    for (int col = 0; col < r; ++col) {
        int piv = -1;
        for (int i = row; i < n; ++i) if (L[i][col]) { piv = i; break; }
        if (piv < 0) {
            std::cerr << "factor_f2: left matrix rank drop\n";
            std::exit(2);
        }
        std::swap(L[piv], L[row]);
        std::swap(order[piv], order[row]);
        for (int i = 0; i < n; ++i) {
            if (i != row && L[i][col]) {
                for (int c = col; c < r; ++c) L[i][c] ^= L[row][c];
            }
        }
        row_of_piv[col] = row;
        ++row;
    }
    for (int j = 0; j < m; ++j) {
        vector<uint8_t> rhs(n);
        for (int i = 0; i < n; ++i) rhs[i] = K[i][j] & 1;
        // apply same elimination: redo with stored transformed L is messy;
        // solve by re-elimination on a copy.
        vector<vector<uint8_t>> A = F.left;
        vector<uint8_t> b(n);
        for (int i = 0; i < n; ++i) b[i] = K[i][j] & 1;
        int rr = 0;
        vector<int> pivrow(r, -1);
        for (int col = 0; col < r; ++col) {
            int piv = -1;
            for (int i = rr; i < n; ++i) if (A[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(A[piv], A[rr]);
            std::swap(b[piv], b[rr]);
            for (int i = 0; i < n; ++i) {
                if (i != rr && A[i][col]) {
                    for (int c = col; c < r; ++c) A[i][c] ^= A[rr][c];
                    b[i] ^= b[rr];
                }
            }
            pivrow[col] = rr;
            ++rr;
        }
        vector<uint8_t> sol(r, 0);
        for (int col = r - 1; col >= 0; --col) {
            int pr = pivrow[col];
            uint8_t s = b[pr];
            for (int c = col + 1; c < r; ++c) s ^= (uint8_t)(A[pr][c] & sol[c]);
            sol[col] = s;
        }
        F.right[j] = sol;
    }
    // Verify factorization.
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            uint8_t s = 0;
            for (int t = 0; t < r; ++t) s ^= (uint8_t)(F.left[i][t] & F.right[j][t]);
            if (s != (K[i][j] & 1)) {
                std::cerr << "factor_f2: reconstruction failure\n";
                std::exit(2);
            }
        }
    }
    return F;
}

static Factor factor_f3(const vector<vector<uint8_t>>& K) {
    Factor F;
    const int n = (int)K.size();
    const int m = n ? (int)K[0].size() : 0;
    vector<vector<uint8_t>> basis;
    vector<int> pivots;
    for (int j = 0; j < m; ++j) {
        vector<uint8_t> v(n);
        for (int i = 0; i < n; ++i) v[i] = K[i][j] % 3;
        for (size_t b = 0; b < basis.size(); ++b) {
            int pr = -1;
            for (int i = 0; i < n; ++i) if (basis[b][i]) { pr = i; break; }
            if (pr >= 0 && v[pr]) {
                uint8_t f = v[pr]; // basis pivot is 1
                for (int i = 0; i < n; ++i) {
                    int val = (int)v[i] - (int)f * (int)basis[b][i];
                    val %= 3;
                    if (val < 0) val += 3;
                    v[i] = (uint8_t)val;
                }
            }
        }
        int pr = -1;
        for (int i = 0; i < n; ++i) if (v[i]) { pr = i; break; }
        if (pr < 0) continue;
        if (v[pr] == 2) {
            for (int i = 0; i < n; ++i) v[i] = (uint8_t)((2 * v[i]) % 3);
        }
        for (size_t b = 0; b < basis.size(); ++b) {
            if (basis[b][pr]) {
                uint8_t f = basis[b][pr];
                for (int i = 0; i < n; ++i) {
                    int val = (int)basis[b][i] - (int)f * (int)v[i];
                    val %= 3;
                    if (val < 0) val += 3;
                    basis[b][i] = (uint8_t)val;
                }
            }
        }
        basis.push_back(v);
        pivots.push_back(j);
    }
    const int r = (int)basis.size();
    F.rank = r;
    F.left.assign(n, vector<uint8_t>(r, 0));
    F.right.assign(m, vector<uint8_t>(r, 0));
    if (r == 0) return F;
    for (int t = 0; t < r; ++t) {
        int j = pivots[t];
        for (int i = 0; i < n; ++i) F.left[i][t] = K[i][j] % 3;
    }
    for (int j = 0; j < m; ++j) {
        vector<vector<uint8_t>> A = F.left;
        vector<uint8_t> b(n);
        for (int i = 0; i < n; ++i) b[i] = K[i][j] % 3;
        int rr = 0;
        vector<int> pivrow(r, -1);
        for (int col = 0; col < r; ++col) {
            int piv = -1;
            for (int i = rr; i < n; ++i) if (A[i][col]) { piv = i; break; }
            if (piv < 0) continue;
            std::swap(A[piv], A[rr]);
            std::swap(b[piv], b[rr]);
            if (A[rr][col] == 2) {
                for (int c = col; c < r; ++c) A[rr][c] = (uint8_t)((2 * A[rr][c]) % 3);
                b[rr] = (uint8_t)((2 * b[rr]) % 3);
            }
            for (int i = 0; i < n; ++i) {
                if (i == rr || A[i][col] == 0) continue;
                uint8_t f = A[i][col];
                for (int c = col; c < r; ++c) {
                    int val = (int)A[i][c] - (int)f * (int)A[rr][c];
                    val %= 3;
                    if (val < 0) val += 3;
                    A[i][c] = (uint8_t)val;
                }
                int val = (int)b[i] - (int)f * (int)b[rr];
                val %= 3;
                if (val < 0) val += 3;
                b[i] = (uint8_t)val;
            }
            pivrow[col] = rr;
            ++rr;
        }
        vector<uint8_t> sol(r, 0);
        for (int col = r - 1; col >= 0; --col) {
            int pr = pivrow[col];
            int s = b[pr];
            for (int c = col + 1; c < r; ++c) s -= (int)A[pr][c] * (int)sol[c];
            s %= 3;
            if (s < 0) s += 3;
            sol[col] = (uint8_t)s;
        }
        F.right[j] = sol;
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < m; ++j) {
            int s = 0;
            for (int t = 0; t < r; ++t) s += (int)F.left[i][t] * (int)F.right[j][t];
            if ((s % 3) != (K[i][j] % 3)) {
                std::cerr << "factor_f3: reconstruction failure\n";
                std::exit(2);
            }
        }
    }
    return F;
}

// ---------------------------------------------------------------------------
// Covering polynomials
// ---------------------------------------------------------------------------

struct CoverPoly {
    int degree = 0;
    vector<int> coeff; // coeff[k] of binom(w,k), k=0..degree, values mod 6
    vector<int> value; // value[w] mod 6
    int W = 0;
};

static int eval_elem(const vector<int>& coeff, int w) {
    int s = 0;
    for (int k = 0; k < (int)coeff.size(); ++k) {
        s += coeff[k] * binom_int(w, k);
    }
    return mod6(s);
}

// Search a symmetric multilinear polynomial of degree <= dmax that vanishes
// at weight 0 and is nonzero mod 6 on weights 1..W, maximizing W, then
// minimizing degree.
static CoverPoly search_cover(int Wtarget, int dmax) {
    CoverPoly best;
    best.W = -1;
    best.degree = dmax + 1;
    // Enumerate coefficient tuples for degree d = 1..dmax. Constant term 0.
    for (int d = 1; d <= dmax; ++d) {
        long long total = 1;
        for (int k = 0; k < d; ++k) {
            total *= 6;
            if (total > 20000000LL) break;
        }
        if (total > 20000000LL) {
            // Randomized + structured search for larger degree.
            vector<int> coeff(d + 1, 0);
            // Try the identity-like and CRT seeds, then random.
            auto consider = [&](const vector<int>& c) {
                if (eval_elem(c, 0) != 0) return;
                int W = 0;
                for (int w = 1; w <= Wtarget; ++w) {
                    if (eval_elem(c, w) == 0) break;
                    W = w;
                }
                if (W > best.W || (W == best.W && d < best.degree)) {
                    best.degree = d;
                    best.coeff = c;
                    best.W = W;
                    best.value.resize(Wtarget + 1);
                    for (int w = 0; w <= Wtarget; ++w) best.value[w] = eval_elem(c, w);
                }
            };
            // seed: c_1 = 1
            coeff.assign(d + 1, 0);
            coeff[1] = 1;
            consider(coeff);
            // seed: alternating
            for (int k = 1; k <= d; ++k) coeff[k] = (k & 1) ? 1 : 5;
            consider(coeff);
            uint64_t rng = 0x9e3779b97f4a7c15ULL ^ (uint64_t)d * 0x100000001b3ULL;
            int trials = 400000;
            for (int t = 0; t < trials; ++t) {
                coeff[0] = 0;
                for (int k = 1; k <= d; ++k) {
                    rng = rng * 6364136223846793005ULL + 1;
                    coeff[k] = (int)((rng >> 33) % 6);
                }
                consider(coeff);
                if (best.W >= Wtarget) break;
            }
            if (best.W >= Wtarget) return best;
            continue;
        }
        vector<int> coeff(d + 1, 0);
        bool found_full = false;
        for (long long mask = 0; mask < total; ++mask) {
            long long x = mask;
            bool all_zero = true;
            for (int k = 1; k <= d; ++k) {
                coeff[k] = (int)(x % 6);
                x /= 6;
                if (coeff[k]) all_zero = false;
            }
            if (all_zero) continue;
            int W = 0;
            for (int w = 1; w <= Wtarget; ++w) {
                if (eval_elem(coeff, w) == 0) break;
                W = w;
            }
            if (W > best.W || (W == best.W && d < best.degree)) {
                best.W = W;
                best.degree = d;
                best.coeff = coeff;
                best.value.assign(Wtarget + 1, 0);
                for (int w = 0; w <= Wtarget; ++w) best.value[w] = eval_elem(coeff, w);
            }
            if (W >= Wtarget) {
                found_full = true;
                break; // lowest degree first, first full cover is enough
            }
        }
        if (found_full) return best;
    }
    return best;
}

// CRT pair: f2 degree <= d2 over the elementary basis reduced mod 2,
// f3 similarly mod 3. Combined value 3*f2+2*f3 is not required; we only
// need a single Z/6Z polynomial. The pair search is used to build
// asymmetric kernels whose mod-2 and mod-3 parts have different supports.
struct PairCover {
    int d2 = 0, d3 = 0;
    vector<int> c2, c3; // coefficients mod 2 and mod 3
    int W = 0;
};

static int eval_elem_mod(const vector<int>& coeff, int w, int p) {
    int s = 0;
    for (int k = 0; k < (int)coeff.size(); ++k) s += coeff[k] * binom_int(w, k);
    s %= p;
    if (s < 0) s += p;
    return s;
}

static PairCover search_pair_cover(int Wtarget, int d2max, int d3max) {
    PairCover best;
    best.W = -1;
    // Prefer small d2+d3, then small max degree.
    for (int d2 = 0; d2 <= d2max; ++d2) {
        for (int d3 = 0; d3 <= d3max; ++d3) {
            if (d2 + d3 == 0) continue;
            long long n2 = 1, n3 = 1;
            for (int i = 0; i < d2; ++i) n2 *= 2;
            for (int i = 0; i < d3; ++i) n3 *= 3;
            if (n2 * n3 > 5000000LL) continue;
            vector<int> c2(d2 + 1, 0), c3(d3 + 1, 0);
            for (long long m2 = 0; m2 < n2; ++m2) {
                long long x = m2;
                for (int k = 1; k <= d2; ++k) { c2[k] = (int)(x % 2); x /= 2; }
                for (long long m3 = 0; m3 < n3; ++m3) {
                    long long y = m3;
                    for (int k = 1; k <= d3; ++k) { c3[k] = (int)(y % 3); y /= 3; }
                    int W = 0;
                    for (int w = 1; w <= Wtarget; ++w) {
                        int a = d2 ? eval_elem_mod(c2, w, 2) : 0;
                        int b = d3 ? eval_elem_mod(c3, w, 3) : 0;
                        // CRT combination nonzero mod 6 iff a!=0 or b!=0
                        if (a == 0 && b == 0) break;
                        W = w;
                    }
                    if (W > best.W) {
                        best.W = W;
                        best.d2 = d2;
                        best.d3 = d3;
                        best.c2 = c2;
                        best.c3 = c3;
                    }
                    if (best.W >= Wtarget) return best;
                }
            }
        }
    }
    return best;
}

static int crt_combine(int a2, int a3) {
    // unique z mod 6 with z%2==a2, z%3==a3
    for (int z = 0; z < 6; ++z) if (z % 2 == a2 && z % 3 == a3) return z;
    return 0;
}

// ---------------------------------------------------------------------------
// Point sets and kernels
// ---------------------------------------------------------------------------

struct FamilyOut {
    std::string name;
    int m = 0;
    int M = 0;
    int rank2 = 0;
    int rank3 = 0;
    int mono = 0;
    vector<vector<int>> U;
    vector<vector<int>> V;
    bool matching_kernel = false;
};

static bool kernel_is_matching(const vector<vector<uint8_t>>& K) {
    const int n = (int)K.size();
    for (int i = 0; i < n; ++i) {
        if (K[i][i] % 6 != 0) return false;
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            if (K[i][j] % 6 == 0) return false;
        }
    }
    return n > 0;
}

static FamilyOut lift_kernel(const std::string& name,
                             const vector<vector<uint8_t>>& K,
                             int mono) {
    FamilyOut out;
    out.name = name;
    out.M = (int)K.size();
    out.mono = mono;
    out.matching_kernel = kernel_is_matching(K);
    if (!out.matching_kernel) {
        out.rank2 = rank_f2(K);
        out.rank3 = rank_f3(K);
        out.m = out.rank2 + out.rank3;
        return out;
    }
    Factor f2 = factor_f2(K);
    Factor f3 = factor_f3(K);
    out.rank2 = f2.rank;
    out.rank3 = f3.rank;
    out.m = f2.rank + f3.rank;
    out.U.assign(out.M, vector<int>(out.m, 0));
    out.V.assign(out.M, vector<int>(out.m, 0));
    for (int i = 0; i < out.M; ++i) {
        for (int t = 0; t < f2.rank; ++t) {
            out.U[i][t] = 3 * (f2.left[i][t] & 1);
            out.V[i][t] = 3 * (f2.right[i][t] & 1);
        }
        for (int t = 0; t < f3.rank; ++t) {
            out.U[i][f2.rank + t] = 2 * (f3.left[i][t] % 3);
            out.V[i][f2.rank + t] = 2 * (f3.right[i][t] % 3);
        }
    }
    // Check lifted inner products reproduce the kernel.
    for (int i = 0; i < out.M; ++i) {
        for (int j = 0; j < out.M; ++j) {
            int ip = 0;
            for (int t = 0; t < out.m; ++t) ip += out.U[i][t] * out.V[j][t];
            if (mod6(ip) != (K[i][j] % 6)) {
                std::cerr << name << ": CRT lift mismatch at " << i << "," << j
                          << " ip=" << mod6(ip) << " K=" << (int)K[i][j] << "\n";
                std::exit(2);
            }
        }
    }
    return out;
}

static void write_family(const std::string& path, const FamilyOut& F) {
    std::ofstream out(path);
    out << F.m << " " << F.M << "\n";
    for (int i = 0; i < F.M; ++i) {
        for (int t = 0; t < F.m; ++t) {
            if (t) out << " ";
            out << F.U[i][t];
        }
        out << "\n";
        for (int t = 0; t < F.m; ++t) {
            if (t) out << " ";
            out << F.V[i][t];
        }
        out << "\n";
    }
}

static int hamming_weight_bits(int x) {
    return __builtin_popcount((unsigned)x);
}

// Boolean Grolmusz kernel: P(x,y) = Q(wt(x XOR y)).
static FamilyOut build_boolean_xor(int h, const CoverPoly& Q, const std::string& tag) {
    const int M = 1 << h;
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int x = 0; x < M; ++x) {
        for (int y = 0; y < M; ++y) {
            int w = hamming_weight_bits(x ^ y);
            K[x][y] = (uint8_t)Q.value[w];
        }
    }
    int mono = 0;
    for (int k = 0; k <= Q.degree; ++k) mono += binom_int(h, k);
    return lift_kernel(tag, K, mono);
}

// Johnson slice of weight w, kernel Q(wt(x XOR y)).
static FamilyOut build_johnson(int h, int wt, const CoverPoly& Q, const std::string& tag) {
    vector<int> pts;
    const int Mfull = 1 << h;
    for (int x = 0; x < Mfull; ++x) if (hamming_weight_bits(x) == wt) pts.push_back(x);
    const int M = (int)pts.size();
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int w = hamming_weight_bits(pts[i] ^ pts[j]);
            K[i][j] = (uint8_t)Q.value[w];
        }
    }
    int mono = 0;
    for (int k = 0; k <= Q.degree; ++k) mono += binom_int(h, k);
    return lift_kernel(tag, K, mono);
}

// Non-Boolean alphabet {0,1,2}^r. Difference count uses mixed radix digits.
// Kernel Q(number of unequal coordinates). Non-multilinear because the
// local inequality indicator on {0,1,2} is 1 - (1 - (x-y)^2) over F3, but
// the builder evaluates the kernel directly.
static void decode_ternary(int idx, int r, vector<int>& dig) {
    for (int i = 0; i < r; ++i) {
        dig[i] = idx % 3;
        idx /= 3;
    }
}

static FamilyOut build_ternary(int r, const CoverPoly& Q, const std::string& tag) {
    int M = 1;
    for (int i = 0; i < r; ++i) M *= 3;
    vector<vector<int>> pts(M, vector<int>(r));
    for (int i = 0; i < M; ++i) decode_ternary(i, r, pts[i]);
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < r; ++t) if (pts[i][t] != pts[j][t]) ++d;
            K[i][j] = (uint8_t)Q.value[d];
        }
    }
    // Reduced monomial count in F3[x]/(x^3-x): 3^r functions, but the
    // degree-d elementary expansion uses sum binom * 2^something. Report
    // the ambient function-space dimension min(M, 3^r) as a crude cap and
    // the per-variable degree-2 monomial count C.
    int mono = 1;
    for (int t = 0; t < r; ++t) mono *= 3; // 1, x, x^2 per variable, one side
    return lift_kernel(tag, K, mono);
}

// Mixed alphabet {0,1}^a x {0,1,2}^b.
static FamilyOut build_mixed(int a, int b, const CoverPoly& Q, const std::string& tag) {
    int Mb = 1;
    for (int i = 0; i < b; ++i) Mb *= 3;
    const int M = (1 << a) * Mb;
    vector<vector<int>> pts(M, vector<int>(a + b));
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < a; ++t) {
            pts[i][t] = x & 1;
            x >>= 1;
        }
        for (int t = 0; t < b; ++t) {
            pts[i][a + t] = x % 3;
            x /= 3;
        }
    }
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d = 0;
            for (int t = 0; t < a + b; ++t) if (pts[i][t] != pts[j][t]) ++d;
            int arg = d;
            if (arg >= (int)Q.value.size()) arg = (int)Q.value.size() - 1;
            K[i][j] = (uint8_t)Q.value[arg];
        }
    }
    int mono = 1;
    for (int t = 0; t < a; ++t) mono *= 2;
    for (int t = 0; t < b; ++t) mono *= 3;
    return lift_kernel(tag, K, mono);
}

// Asymmetric CRT kernel: mod-2 part sees only the Boolean block, mod-3 part
// sees only the ternary block, with a shared selector coordinate.
// P = 3*P2 + 2*P3, with
//   P2 = OR_poly_2 on Boolean differences, gated by a shared bit,
//   P3 = OR_poly_3 on ternary differences.
static FamilyOut build_asymmetric_crt(int a, int b, const PairCover& PC, const std::string& tag) {
    int Mb = 1;
    for (int i = 0; i < b; ++i) Mb *= 3;
    const int M = (1 << a) * Mb;
    vector<vector<int>> pts(M, vector<int>(a + b));
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < a; ++t) {
            pts[i][t] = x & 1;
            x >>= 1;
        }
        for (int t = 0; t < b; ++t) {
            pts[i][a + t] = x % 3;
            x /= 3;
        }
    }
    auto eval2 = [&](int w) {
        if (w == 0) return 0;
        return eval_elem_mod(PC.c2, w, 2);
    };
    auto eval3 = [&](int w) {
        if (w == 0) return 0;
        return eval_elem_mod(PC.c3, w, 3);
    };
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d2 = 0, d3 = 0;
            for (int t = 0; t < a; ++t) if (pts[i][t] != pts[j][t]) ++d2;
            for (int t = 0; t < b; ++t) if (pts[i][a + t] != pts[j][a + t]) ++d3;
            int p2 = 0, p3 = 0;
            if (d2 + d3 == 0) {
                p2 = 0;
                p3 = 0;
            } else {
                // If the Boolean block differs, use the mod-2 cover of d2,
                // otherwise the mod-2 part is 0 and the mod-3 cover must fire.
                // If the ternary block differs and the Boolean block does not,
                // force a mod-3 detection. If both differ, either part may fire.
                if (d2 > 0) p2 = eval2(d2);
                if (d3 > 0) p3 = eval3(d3);
                if (d2 > 0 && p2 == 0 && d3 == 0) {
                    // Boolean difference not detected mod 2: use mod 3 on d2.
                    p3 = eval3(std::min(d2, (int)PC.c3.size() ? d2 : d2));
                    // eval3 uses c3 elementary polynomial; d2 may exceed designed W.
                    p3 = eval_elem_mod(PC.c3, d2, 3);
                }
                if (d3 > 0 && p3 == 0 && p2 == 0) {
                    p2 = eval_elem_mod(PC.c2, d3, 2);
                }
            }
            K[i][j] = (uint8_t)crt_combine(p2, p3);
        }
    }
    int mono = (1 << a) + 1;
    int tmono = 1;
    for (int t = 0; t < b; ++t) tmono *= 3;
    mono += tmono;
    return lift_kernel(tag, K, mono);
}

// Block-sparse kernel: split Boolean coordinates into two blocks.
// P = Q(wt xor on block 1) if block 2 is equal, else Q(wt xor on block 2)
// plus a mixed term. This is not a direct sum: the active block is selected
// by equality of the other block, so off-diagonal cancellation of a raw sum
// is avoided when the selector is exact.
static FamilyOut build_block_sparse(int h1, int h2, const CoverPoly& Q, const std::string& tag) {
    const int h = h1 + h2;
    const int M = 1 << h;
    const int mask1 = (1 << h1) - 1;
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int x = 0; x < M; ++x) {
        for (int y = 0; y < M; ++y) {
            int z = x ^ y;
            int w1 = hamming_weight_bits(z & mask1);
            int w2 = hamming_weight_bits(z >> h1);
            int val;
            if (w1 + w2 == 0) val = 0;
            else if (w2 == 0) val = Q.value[w1];
            else if (w1 == 0) val = Q.value[w2];
            else {
                // Both blocks differ: combine the two cover values by CRT
                // so the result stays nonzero whenever either cover is nonzero.
                int a = Q.value[w1];
                int b = Q.value[w2];
                val = crt_combine(a % 2, b % 3);
                if (val == 0) val = crt_combine(b % 2, a % 3);
                if (val == 0) val = (a ? a : b);
            }
            K[x][y] = (uint8_t)val;
        }
    }
    int mono = 0;
    for (int k = 0; k <= Q.degree; ++k) {
        mono += binom_int(h1, k);
        mono += binom_int(h2, k);
    }
    return lift_kernel(tag, K, mono);
}

// Quotient-ring kernel: points are Boolean strings satisfying a parity
// quotient x_h = x_1 + ... (even weight), reducing the ambient cube.
// The kernel remains Q(wt(x XOR y)), now on the even-weight subcube.
static FamilyOut build_even_quotient(int h, const CoverPoly& Q, const std::string& tag) {
    vector<int> pts;
    const int Mfull = 1 << h;
    for (int x = 0; x < Mfull; ++x) if ((hamming_weight_bits(x) & 1) == 0) pts.push_back(x);
    const int M = (int)pts.size();
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int w = hamming_weight_bits(pts[i] ^ pts[j]);
            K[i][j] = (uint8_t)Q.value[w];
        }
    }
    int mono = 0;
    for (int k = 0; k <= Q.degree; ++k) mono += binom_int(h, k);
    return lift_kernel(tag, K, mono);
}

// Non-symmetric tensor kernel: rows indexed by Boolean x, columns by a
// ternary image. Use a rectangular set only when it is square; here both
// sides use the same mixed points, but the polynomial is asymmetric:
// P(x,y) = Q(d_bool) + 2 * 1_{d_tern > 0} * (1 + (x_0 XOR y_0)), reduced.
static FamilyOut build_nonsymmetric(int a, int b, const CoverPoly& Q, const std::string& tag) {
    int Mb = 1;
    for (int i = 0; i < b; ++i) Mb *= 3;
    const int M = (1 << a) * Mb;
    vector<vector<int>> pts(M, vector<int>(a + b));
    for (int i = 0; i < M; ++i) {
        int x = i;
        for (int t = 0; t < a; ++t) {
            pts[i][t] = x & 1;
            x >>= 1;
        }
        for (int t = 0; t < b; ++t) {
            pts[i][a + t] = x % 3;
            x /= 3;
        }
    }
    vector<vector<uint8_t>> K(M, vector<uint8_t>(M, 0));
    for (int i = 0; i < M; ++i) {
        for (int j = 0; j < M; ++j) {
            int d2 = 0, d3 = 0;
            for (int t = 0; t < a; ++t) if (pts[i][t] != pts[j][t]) ++d2;
            for (int t = 0; t < b; ++t) if (pts[i][a + t] != pts[j][a + t]) ++d3;
            int val = 0;
            if (d2 + d3 == 0) val = 0;
            else if (d3 == 0) val = Q.value[d2];
            else if (d2 == 0) {
                val = Q.value[d3];
            } else {
                // Asymmetric mix: Boolean cover shifted by the first ternary digit difference.
                int shift = (pts[i][a] - pts[j][a] + 3) % 3;
                val = mod6(Q.value[d2] + 2 * (shift + 1) + Q.value[d3]);
                if (val == 0) val = Q.value[d2 + d3 <= (int)Q.W ? d2 : d3];
                if (val == 0) val = 1;
            }
            K[i][j] = (uint8_t)val;
        }
    }
    int mono = 0;
    for (int k = 0; k <= Q.degree; ++k) mono += binom_int(a, k);
    int tmono = 1;
    for (int t = 0; t < b; ++t) tmono *= 3;
    mono += tmono;
    return lift_kernel(tag, K, mono);
}

static const int STANDING[][2] = {
    {6, 124}, {16, 6188}, {17, 8244}, {18, 9846},
    {20, 19114}, {21, 21679}, {22, 33649}, {23, 33925}, {24, 44853},
};

static int standing_of(int m) {
    for (auto& e : STANDING) if (e[0] == m) return e[1];
    return -1;
}

static void report_family(const FamilyOut& F, std::ostream& log) {
    double log2M = F.M > 0 ? std::log2((double)F.M) : 0.0;
    double csqrt = (F.m > 0) ? log2M / std::sqrt((double)F.m) : 0.0;
    double ratio = (log2M > 0) ? (double)F.m / (log2M * log2M) : 0.0;
    int st = standing_of(F.m);
    log << "FAMILY " << F.name
        << " matching_kernel=" << (F.matching_kernel ? "yes" : "no")
        << " M=" << F.M
        << " rank2=" << F.rank2
        << " rank3=" << F.rank3
        << " m=" << F.m
        << " mono=" << F.mono
        << " c_sqrt=" << csqrt
        << " m_over_log2M_sq=" << ratio
        << " standing=" << st
        << "\n";
}

int main(int argc, char** argv) {
    std::string outdir = "data/wave43b";
    if (argc >= 2) outdir = argv[1];
    std::string logpath = outdir + "/search_log.txt";
    std::ofstream log(logpath);
    auto both = [&](const std::string& s) {
        std::cout << s;
        log << s;
    };

    both("WAVE43B kernel search\n");

    // Covering polynomials for ranges needed below.
    vector<CoverPoly> covers(17);
    for (int W = 1; W <= 16; ++W) {
        covers[W] = search_cover(W, std::min(W, 8));
        char buf[256];
        std::snprintf(buf, sizeof(buf),
                      "COVER Wtarget=%d gotW=%d degree=%d values=",
                      W, covers[W].W, covers[W].degree);
        std::string line = buf;
        for (int w = 0; w <= std::min(W, covers[W].W); ++w) {
            line += std::to_string(covers[W].value[w]);
            line += (w == std::min(W, covers[W].W) ? "\n" : ",");
        }
        both(line);
    }

    PairCover pc = search_pair_cover(8, 4, 4);
    {
        char buf[256];
        std::snprintf(buf, sizeof(buf), "PAIR_COVER W=%d d2=%d d3=%d\n", pc.W, pc.d2, pc.d3);
        both(buf);
    }

    vector<FamilyOut> kept;
    auto consider = [&](FamilyOut F, bool save) {
        report_family(F, log);
        std::cout << "FAMILY " << F.name
                  << " matching=" << (F.matching_kernel ? "yes" : "no")
                  << " M=" << F.M << " m=" << F.m
                  << " rank2=" << F.rank2 << " rank3=" << F.rank3
                  << " mono=" << F.mono << "\n";
        if (F.matching_kernel && save) {
            write_family(outdir + "/" + F.name + ".txt", F);
            kept.push_back(std::move(F));
        }
    };

    // Boolean XOR kernels, full cube.
    for (int h = 2; h <= 11; ++h) {
        if (covers[h].W < h) {
            both("SKIP boolean_h" + std::to_string(h) + " cover incomplete\n");
            continue;
        }
        consider(build_boolean_xor(h, covers[h], "boolean_xor_h" + std::to_string(h)), h <= 10);
    }

    // Johnson slices.
    for (int h = 6; h <= 12; ++h) {
        int wt = h / 2;
        int need = 2 * std::min(wt, h - wt); // max xor weight on the slice
        if (need > 16 || covers[need].W < need) continue;
        FamilyOut F = build_johnson(h, wt, covers[need],
                                    "johnson_h" + std::to_string(h) + "_w" + std::to_string(wt));
        consider(std::move(F), true);
    }

    // Even-weight quotient.
    for (int h = 4; h <= 11; ++h) {
        if (covers[h].W < h) continue;
        consider(build_even_quotient(h, covers[h], "even_quot_h" + std::to_string(h)), h <= 10);
    }

    // Ternary alphabet.
    for (int r = 2; r <= 7; ++r) {
        if (covers[r].W < r) continue;
        consider(build_ternary(r, covers[r], "ternary_r" + std::to_string(r)), true);
    }

    // Mixed radix.
    for (int a = 2; a <= 6; ++a) {
        for (int b = 1; b <= 4; ++b) {
            int W = a + b;
            int M = (1 << a);
            for (int i = 0; i < b; ++i) M *= 3;
            if (M > 2500 || W > 16 || covers[W].W < W) continue;
            consider(build_mixed(a, b, covers[W],
                                 "mixed_a" + std::to_string(a) + "_b" + std::to_string(b)),
                     true);
        }
    }

    // Asymmetric CRT, block-sparse, non-symmetric tensor.
    if (pc.W >= 4) {
        for (int a = 2; a <= 5; ++a) {
            for (int b = 1; b <= 3; ++b) {
                int M = (1 << a);
                for (int i = 0; i < b; ++i) M *= 3;
                if (M > 2000) continue;
                consider(build_asymmetric_crt(a, b, pc,
                    "asym_crt_a" + std::to_string(a) + "_b" + std::to_string(b)), true);
                if (covers[std::max(a, b)].W >= std::max(a, b) && a + b <= 16) {
                    consider(build_nonsymmetric(a, b, covers[std::min(16, a + b)],
                        "nonsym_a" + std::to_string(a) + "_b" + std::to_string(b)), true);
                }
            }
        }
    }
    for (int h1 = 2; h1 <= 5; ++h1) {
        for (int h2 = 2; h2 <= 5; ++h2) {
            int need = std::max(h1, h2);
            if (covers[need].W < need) continue;
            if ((1 << (h1 + h2)) > 2048) continue;
            consider(build_block_sparse(h1, h2, covers[need],
                "blocksparse_h" + std::to_string(h1) + "_" + std::to_string(h2)), true);
        }
    }

    // Summary
    both("KEPT " + std::to_string(kept.size()) + "\n");
    int best_capture = 0;
    for (const auto& F : kept) {
        int st = standing_of(F.m);
        if (st > 0 && F.M > st) {
            best_capture = 1;
            both("CAPTURE m=" + std::to_string(F.m) + " M=" + std::to_string(F.M) +
                 " standing=" + std::to_string(st) + " name=" + F.name + "\n");
        }
    }
    if (!best_capture) both("NO_FINITE_CAPTURE\n");
    both("BUILD_DONE\n");
    return 0;
}
