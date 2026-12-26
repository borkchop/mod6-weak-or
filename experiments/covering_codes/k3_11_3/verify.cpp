// Independent C++ covering-code verifier for ternary length 11 radius 3.
// Uses a different ball enumeration (odometer over changed positions) than solver.cpp.
//
// Build: g++ -O3 -march=native -std=c++17 verify.cpp -o verify

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int Q = 3;
static constexpr int N = 11;
static constexpr int R = 3;
static constexpr int SPACE = 177147;

static int POW3[N + 1];

static int encode_str(const std::string& s) {
    if (static_cast<int>(s.size()) != N) return -1;
    int x = 0;
    for (int i = 0; i < N; ++i) {
        if (s[i] < '0' || s[i] > '2') return -1;
        x += (s[i] - '0') * POW3[i];
    }
    return x;
}

static void decode(int x, int* d) {
    for (int i = 0; i < N; ++i) {
        d[i] = x % Q;
        x /= Q;
    }
}

static int encode_d(const int* d) {
    int x = 0;
    for (int i = 0; i < N; ++i) x += d[i] * POW3[i];
    return x;
}

static void bump(int x, std::vector<uint16_t>& cov, int* holes_tracker, bool counting_up) {
    if (counting_up) {
        if (cov[x] == 0 && holes_tracker) --*holes_tracker;
        ++cov[x];
    } else {
        --cov[x];
        if (cov[x] == 0 && holes_tracker) ++*holes_tracker;
    }
}

// Enumerate combinations of exactly `left` changed positions starting at `start`.
static void rec_weight(int start, int left, int* cur, std::vector<uint16_t>& cov,
                       int* holes_tracker, bool counting_up) {
    if (left == 0) {
        bump(encode_d(cur), cov, holes_tracker, counting_up);
        return;
    }
    for (int p = start; p <= N - left; ++p) {
        int orig = cur[p];
        for (int delta = 1; delta <= 2; ++delta) {
            cur[p] = (orig + delta) % Q;
            rec_weight(p + 1, left - 1, cur, cov, holes_tracker, counting_up);
        }
        cur[p] = orig;
    }
}

static void mark_ball(int center, std::vector<uint16_t>& cov, int* holes_tracker,
                      bool counting_up) {
    bump(center, cov, holes_tracker, counting_up);
    for (int w = 1; w <= R; ++w) {
        int cur[N];
        decode(center, cur);
        rec_weight(0, w, cur, cov, holes_tracker, counting_up);
    }
}

int main(int argc, char** argv) {
    POW3[0] = 1;
    for (int i = 1; i <= N; ++i) POW3[i] = POW3[i - 1] * Q;
    if (argc < 2) {
        std::fprintf(stderr, "Usage: verify code.txt [expected_M]\n");
        return 1;
    }
    std::ifstream in(argv[1]);
    if (!in) {
        std::fprintf(stderr, "cannot open %s\n", argv[1]);
        return 1;
    }
    std::vector<int> code;
    std::unordered_set<int> seen;
    std::string line;
    int lineno = 0;
    while (std::getline(in, line)) {
        ++lineno;
        if (line.empty()) continue;
        std::string tok;
        auto flush = [&]() {
            if (tok.empty()) return;
            int w = encode_str(tok);
            if (w < 0) {
                std::fprintf(stderr, "bad word at line %d: %s\n", lineno, tok.c_str());
                std::exit(1);
            }
            if (!seen.insert(w).second) {
                std::fprintf(stderr, "duplicate word %s\n", tok.c_str());
                std::exit(1);
            }
            code.push_back(w);
            tok.clear();
        };
        for (char ch : line) {
            if (ch == ' ' || ch == '\t' || ch == ',' || ch == '\r')
                flush();
            else
                tok.push_back(ch);
        }
        flush();
    }
    int M = static_cast<int>(code.size());
    if (argc >= 3) {
        int exp = std::atoi(argv[2]);
        if (M != exp) {
            std::fprintf(stderr, "size %d != expected %d\n", M, exp);
            return 1;
        }
    }

    std::vector<uint16_t> cov(SPACE, 0);
    int holes_tracker = SPACE;
    for (int c : code) mark_ball(c, cov, &holes_tracker, true);

    int holes = 0, mincov = 1e9, maxcov = 0;
    for (int x = 0; x < SPACE; ++x) {
        if (cov[x] == 0) ++holes;
        mincov = std::min(mincov, static_cast<int>(cov[x]));
        maxcov = std::max(maxcov, static_cast<int>(cov[x]));
    }

    // Exact covering radius via multi-source BFS using coordinate flips.
    std::vector<int> dist(SPACE, -1);
    std::vector<int> q;
    q.reserve(SPACE);
    for (int c : code) {
        dist[c] = 0;
        q.push_back(c);
    }
    size_t qh = 0;
    int maxd = 0;
    while (qh < q.size()) {
        int u = q[qh++];
        int du = dist[u];
        maxd = std::max(maxd, du);
        int d[N];
        decode(u, d);
        for (int p = 0; p < N; ++p) {
            int orig = d[p];
            for (int nd = 0; nd < Q; ++nd) {
                if (nd == orig) continue;
                d[p] = nd;
                int v = encode_d(d);
                if (dist[v] < 0) {
                    dist[v] = du + 1;
                    q.push_back(v);
                }
            }
            d[p] = orig;
        }
    }
    int unreached = 0;
    for (int x = 0; x < SPACE; ++x)
        if (dist[x] < 0) ++unreached;

    // 1-word deletion sensitivity
    int redundant = 0;
    int min_delete_holes = 1e9;
    for (int i = 0; i < M; ++i) {
        std::vector<uint16_t> cov2(SPACE, 0);
        for (int j = 0; j < M; ++j) {
            if (j == i) continue;
            mark_ball(code[j], cov2, nullptr, true);
        }
        int h = 0;
        for (int x = 0; x < SPACE; ++x) h += cov2[x] == 0;
        if (h == 0) ++redundant;
        min_delete_holes = std::min(min_delete_holes, h);
    }

    std::printf("M=%d holes=%d covering_radius=%d unreached=%d mincov=%d maxcov=%d\n", M,
                holes, maxd, unreached, mincov, maxcov);
    std::printf("deletion_redundant_words=%d min_holes_after_one_deletion=%d\n", redundant,
                min_delete_holes);
    bool ok = (holes == 0 && maxd <= R && unreached == 0);
    std::printf("VERDICT %s\n", ok ? "COVERING" : "NOT_COVERING");
    return ok ? 0 : 2;
}
