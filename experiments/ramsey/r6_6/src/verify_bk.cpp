// Independent exact verifier: adjacency matrix + Bron-Kerbosch with pivoting.
// Counts K6 and I6. Does not share code with the search engine.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

static int N = 0;
static std::vector<std::vector<char>> A;  // A[i][j] = 1 if edge

static bool load_g6(const char* path) {
    FILE* f = std::fopen(path, "r");
    if (!f) return false;
    char buf[65536];
    if (!std::fgets(buf, sizeof(buf), f)) {
        std::fclose(f);
        return false;
    }
    std::fclose(f);
    std::string s(buf);
    while (!s.empty() && (s.back() == '\n' || s.back() == '\r')) s.pop_back();
    if (s.size() >= 10 && s.compare(0, 10, ">>graph6<<") == 0) s = s.substr(10);
    if (s.empty()) return false;
    int idx = 0;
    unsigned char c0 = (unsigned char)s[idx++];
    if (c0 == 126) {
        N = (((unsigned char)s[idx] - 63) << 12) | (((unsigned char)s[idx + 1] - 63) << 6) |
            ((unsigned char)s[idx + 2] - 63);
        idx += 3;
    } else {
        N = int(c0) - 63;
    }
    A.assign(N, std::vector<char>(N, 0));
    int bit = 0, acc = 0;
    auto nextbit = [&]() {
        if (bit == 0) {
            if (idx >= (int)s.size()) return 0;
            acc = int((unsigned char)s[idx++]) - 63;
            bit = 6;
        }
        --bit;
        return (acc >> bit) & 1;
    };
    for (int j = 1; j < N; j++) {
        for (int i = 0; i < j; i++) {
            if (nextbit()) {
                A[i][j] = A[j][i] = 1;
            }
        }
    }
    return true;
}

// Count cliques of size K in graph given by adjacency predicate.
// Candidates as bitset in two uint64 if N<=128, but we keep this independent:
// use vector<int> Bron-Kerbosch style ordered enumeration.
static long long count_k_ordered(int K, bool independent) {
    long long total = 0;
    std::vector<int> stk(K);
    // recursive lambda
    struct Rec {
        int K;
        bool independent;
        long long* total;
        std::vector<int>* stk;
        const std::vector<std::vector<char>>* A;
        int N;
        bool adj(int u, int v) const {
            char e = (*A)[u][v];
            return independent ? !e : e;
        }
        void go(int depth, int start, const std::vector<char>& allowed) {
            if (depth == K) {
                (*total)++;
                return;
            }
            int need = K - depth;
            for (int v = start; v < N; v++) {
                if (!allowed[v]) continue;
                // prune: remaining allowed from v
                int rem = 0;
                for (int u = v; u < N; u++) rem += allowed[u];
                if (rem < need) break;
                std::vector<char> next(N, 0);
                for (int u = v + 1; u < N; u++) {
                    if (allowed[u] && adj(v, u)) next[u] = 1;
                }
                (*stk)[depth] = v;
                go(depth + 1, v + 1, next);
            }
        }
    } rec;
    rec.K = K;
    rec.independent = independent;
    rec.total = &total;
    rec.stk = &stk;
    rec.A = &A;
    rec.N = N;
    std::vector<char> all(N, 1);
    rec.go(0, 0, all);
    return total;
}

// Faster bitset BK for N<=128, still independent of search engine (matrix input).
static uint64_t W0mask_n(int n) {
    if (n >= 64) return ~0ULL;
    return (n == 0) ? 0 : ((1ULL << n) - 1);
}

struct BS {
    uint64_t a, b;
};

static BS universe_bs(int n) {
    BS u{0, 0};
    if (n <= 64) {
        u.a = (n == 64) ? ~0ULL : ((1ULL << n) - 1);
        u.b = 0;
    } else {
        u.a = ~0ULL;
        int m = n - 64;
        u.b = (m == 64) ? ~0ULL : ((1ULL << m) - 1);
    }
    return u;
}

static int bpop(BS x) { return __builtin_popcountll(x.a) + __builtin_popcountll(x.b); }
static bool bempty(BS x) { return (x.a | x.b) == 0; }
static int blsb(BS x) {
    if (x.a) return __builtin_ctzll(x.a);
    return 64 + __builtin_ctzll(x.b);
}
static void breset(BS& x, int i) {
    if (i < 64) x.a &= ~(1ULL << i);
    else x.b &= ~(1ULL << (i - 64));
}
static BS band(BS x, BS y) { return BS{x.a & y.a, x.b & y.b}; }

static std::vector<BS> NBR;
static std::vector<BS> NNBR;

static long long bk_count(BS cand, int k) {
    if (k == 0) return 1;
    int pc = bpop(cand);
    if (pc < k) return 0;
    if (k == 1) return pc;
    long long tot = 0;
    BS c = cand;
    while (bpop(c) >= k) {
        int v = blsb(c);
        breset(c, v);
        tot += bk_count(band(c, NBR[v]), k - 1);
    }
    return tot;
}

static long long bk_count_I(BS cand, int k) {
    if (k == 0) return 1;
    int pc = bpop(cand);
    if (pc < k) return 0;
    if (k == 1) return pc;
    long long tot = 0;
    BS c = cand;
    while (bpop(c) >= k) {
        int v = blsb(c);
        breset(c, v);
        tot += bk_count_I(band(c, NNBR[v]), k - 1);
    }
    return tot;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "usage: verify_bk graph.g6 [--slow]\n");
        return 1;
    }
    if (!load_g6(argv[1])) {
        std::fprintf(stderr, "failed to read %s\n", argv[1]);
        return 1;
    }
    bool slow = (argc >= 3 && std::strcmp(argv[2], "--slow") == 0);
    long long k6, i6;
    if (slow) {
        k6 = count_k_ordered(6, false);
        i6 = count_k_ordered(6, true);
    } else {
        NBR.assign(N, BS{0, 0});
        NNBR.assign(N, BS{0, 0});
        BS U = universe_bs(N);
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++) {
                if (i == j) continue;
                if (A[i][j]) {
                    if (j < 64) NBR[i].a |= 1ULL << j;
                    else NBR[i].b |= 1ULL << (j - 64);
                } else {
                    if (j < 64) NNBR[i].a |= 1ULL << j;
                    else NNBR[i].b |= 1ULL << (j - 64);
                }
            }
        }
        k6 = bk_count(U, 6);
        i6 = bk_count_I(U, 6);
    }
    int edges = 0;
    for (int i = 0; i < N; i++)
        for (int j = i + 1; j < N; j++) edges += A[i][j];
    std::printf("verify_bk n=%d edges=%d K6=%lld I6=%lld score=%lld\n", N, edges, k6, i6, k6 + i6);
    if (k6 == 0 && i6 == 0) {
        std::printf("PASS: no K6 and no I6\n");
        return 0;
    }
    std::printf("FAIL: monochromatic K6 present in some colour\n");
    return 2;
}
