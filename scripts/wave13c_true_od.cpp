// True F_3 origin degree of a union of Hamming shells.
// od <= K iff some (not necessarily symmetric) P of degree <= K
// satisfies P(0)=1 and P=0 on every nonzero zero-weight point.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

using std::vector;

static int N, PN;
static vector<int> popc;

static void init_pop() {
    PN = 1 << N;
    popc.resize(PN);
    for (int x = 0; x < PN; ++x) popc[x] = __builtin_popcount((unsigned)x);
}

// Returns true iff origin degree <= K.
static bool od_leq(const vector<char>& zero_w, int K) {
    // monomials of degree <= K
    vector<int> monoms;
    monoms.push_back(0);
    for (int m = 1; m < PN; ++m) {
        if (popc[m] <= K) monoms.push_back(m);
    }
    int np = (int)monoms.size();
    vector<vector<int>> basis;
    vector<int> piv;
    basis.reserve(np);
    piv.reserve(np);

    auto add_row = [&](vector<int>& row) -> bool {
        for (size_t b = 0; b < basis.size(); ++b) {
            int c = piv[b];
            int f = row[c];
            if (!f) continue;
            const vector<int>& br = basis[b];
            if (f == 1) {
                for (int j = c; j <= np; ++j) {
                    int v = row[j] - br[j];
                    if (v < 0) v += 3;
                    row[j] = v;
                }
            } else {
                for (int j = c; j <= np; ++j) {
                    int v = row[j] - 2 * br[j];
                    v %= 3;
                    if (v < 0) v += 3;
                    row[j] = v;
                }
            }
        }
        int p = -1;
        for (int j = 0; j < np; ++j) if (row[j]) { p = j; break; }
        if (p < 0) return row[np] == 0;
        if (row[p] == 2) {
            for (int j = p; j <= np; ++j) row[j] = (row[j] * 2) % 3;
        }
        for (size_t b = 0; b < basis.size(); ++b) {
            int f = basis[b][p];
            if (!f) continue;
            if (f == 1) {
                for (int j = 0; j <= np; ++j) {
                    int v = basis[b][j] - row[j];
                    if (v < 0) v += 3;
                    basis[b][j] = v;
                }
            } else {
                for (int j = 0; j <= np; ++j) {
                    int v = basis[b][j] - 2 * row[j];
                    v %= 3;
                    if (v < 0) v += 3;
                    basis[b][j] = v;
                }
            }
        }
        basis.push_back(row);
        piv.push_back(p);
        return true;
    };

    vector<int> row(np + 1, 0);
    row[0] = 1;
    row[np] = 1;  // constant monomial is index 0, value 1 at origin
    if (!add_row(row)) return false;

    for (int x = 1; x < PN; ++x) {
        if (!zero_w[popc[x]]) continue;
        row.assign(np + 1, 0);
        for (int j = 0; j < np; ++j) {
            int m = monoms[j];
            row[j] = ((x & m) == m) ? 1 : 0;
        }
        if (!add_row(row)) return false;
        if ((int)basis.size() == np) {
            // remaining points can still contradict; continue
        }
    }
    return true;
}

static int origin_degree(const vector<char>& zero_w, int kmax) {
    for (int K = 0; K <= kmax; ++K) {
        if (od_leq(zero_w, K)) return K;
    }
    return kmax + 1;
}

static int binom2(int n, int k) {
    if (k < 0 || k > n) return 0;
    // Lucas mod 2
    return ((n & k) == k) ? 1 : 0;
}

static void usage() {
    fprintf(stderr, "usage:\n  %s od N Kmax w0 w1 ... wN     (zero flags)\n  %s scan d K Nmax\n", "x", "x");
}

int main(int argc, char** argv) {
    if (argc >= 4 && std::string(argv[1]) == "od") {
        N = atoi(argv[2]);
        int kmax = atoi(argv[3]);
        init_pop();
        vector<char> zw(N + 1, 0);
        for (int i = 0; i < argc - 4 && i <= N; ++i) zw[i] = atoi(argv[4 + i]) ? 1 : 0;
        int od = origin_degree(zw, std::min(kmax, N));
        printf("%d\n", od);
        return 0;
    }
    if (argc >= 5 && std::string(argv[1]) == "scan") {
        int d = atoi(argv[2]);
        int K = atoi(argv[3]);
        int nmax = atoi(argv[4]);
        int bestN = 0;
        int bestMask = -1;
        vector<int> bestZeros;
        // For each N ascending; downward closure lets us stop a q when it fails,
        // but different masks fail at different N. Track alive masks.
        int d_eff_cap = d;
        vector<int> alive;
        for (int Ncur = 1; Ncur <= nmax; ++Ncur) {
            N = Ncur;
            init_pop();
            int de = std::min(d, N);
            int nmask = 1 << de;
            bool any = false;
            for (int mask = 0; mask < nmask; ++mask) {
                vector<char> zw(N + 1, 0);
                for (int w = 0; w <= N; ++w) {
                    int q = 0;
                    for (int j = 1; j <= de; ++j) if ((mask >> (j - 1)) & 1) q ^= binom2(w, j);
                    zw[w] = (q == 0);
                }
                if (od_leq(zw, K)) {
                    any = true;
                    bestN = N;
                    bestMask = mask;
                    bestZeros.clear();
                    for (int w = 0; w <= N; ++w) if (zw[w]) bestZeros.push_back(w);
                    break;  // one witness suffices for the ceiling at this N
                }
            }
            if (!any) {
                printf("{\"d\":%d,\"K\":%d,\"N_sym\":%d,\"fail_at\":%d,\"mask\":%d,\"zeros\":[",
                       d, K, bestN, N, bestMask);
                for (size_t i = 0; i < bestZeros.size(); ++i)
                    printf("%s%d", i ? "," : "", bestZeros[i]);
                printf("]}\n");
                return 0;
            }
            fprintf(stderr, "ok d=%d K=%d N=%d mask=%d\n", d, K, N, bestMask);
        }
        printf("{\"d\":%d,\"K\":%d,\"N_sym\":%d,\"fail_at\":null,\"mask\":%d,\"hit_nmax\":true}\n",
               d, K, bestN, bestMask);
        return 0;
    }
    usage();
    return 1;
}
