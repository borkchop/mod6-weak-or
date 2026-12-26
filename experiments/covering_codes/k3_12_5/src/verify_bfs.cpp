// Independent exhaustive verifier for a ternary covering code of length 12
// and radius 5. Does not share ball-offset tables with the search engine.
// Marks coverage by nested loops over weight, positions, and symbols.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

static constexpr int N = 12;
static constexpr int R = 5;
static constexpr int SPACE = 531441;

static int POW3[N + 1];
static uint8_t DIG[SPACE][N];

static void init() {
    POW3[0] = 1;
    for (int i = 0; i < N; ++i) POW3[i + 1] = POW3[i] * 3;
    for (int x = 0; x < SPACE; ++x) {
        int t = x;
        for (int i = 0; i < N; ++i) {
            DIG[x][i] = static_cast<uint8_t>(t % 3);
            t /= 3;
        }
    }
}

static uint32_t parse_word(const std::string& s) {
    if ((int)s.size() != N) {
        std::cerr << "VERIFY_FAIL bad word length: " << s << "\n";
        std::exit(2);
    }
    uint32_t x = 0;
    for (int i = N - 1; i >= 0; --i) {
        if (s[i] < '0' || s[i] > '2') {
            std::cerr << "VERIFY_FAIL bad digit: " << s << "\n";
            std::exit(2);
        }
        x = x * 3u + static_cast<uint32_t>(s[i] - '0');
    }
    return x;
}

static int hamming(uint32_t a, uint32_t b) {
    int d = 0;
    for (int i = 0; i < N; ++i) d += DIG[a][i] != DIG[b][i];
    return d;
}

// Recursively walk every error of weight <= R and mark the neighbour.
static void mark_ball(uint32_t center, std::vector<uint8_t>& cov) {
    uint8_t base[N];
    for (int i = 0; i < N; ++i) base[i] = DIG[center][i];
    uint8_t cur[N];
    for (int i = 0; i < N; ++i) cur[i] = base[i];

    struct Walker {
        std::vector<uint8_t>& cov;
        uint8_t* base;
        uint8_t* cur;
        void rec(int pos, int left) {
            if (pos == N) {
                uint32_t idx = 0;
                for (int i = 0; i < N; ++i) idx += cur[i] * POW3[i];
                cov[idx] = 1;
                return;
            }
            cur[pos] = base[pos];
            rec(pos + 1, left);
            if (left > 0) {
                cur[pos] = static_cast<uint8_t>((base[pos] + 1) % 3);
                rec(pos + 1, left - 1);
                cur[pos] = static_cast<uint8_t>((base[pos] + 2) % 3);
                rec(pos + 1, left - 1);
            }
            cur[pos] = base[pos];
        }
    } w{cov, base, cur};
    w.rec(0, R);
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: verify_bfs <code.txt> [expected_M]\n";
        return 2;
    }
    init();
    std::ifstream in(argv[1]);
    if (!in) {
        std::cerr << "VERIFY_FAIL cannot open " << argv[1] << "\n";
        return 2;
    }
    std::vector<uint32_t> code;
    std::string tok;
    while (in >> tok) {
        if (!tok.empty() && tok[0] == '#') {
            std::string rest;
            std::getline(in, rest);
            continue;
        }
        code.push_back(parse_word(tok));
    }
    std::sort(code.begin(), code.end());
    auto uniq_end = std::unique(code.begin(), code.end());
    int dup = (int)(code.end() - uniq_end);
    code.erase(uniq_end, code.end());
    int M = (int)code.size();
    if (argc >= 3) {
        int expect = std::atoi(argv[2]);
        if (M != expect) {
            std::cerr << "VERIFY_FAIL M=" << M << " expected " << expect << "\n";
            return 1;
        }
    }

    std::vector<uint8_t> cov(SPACE, 0);
    for (auto c : code) mark_ball(c, cov);

    int uncovered = 0;
    int first_hole = -1;
    for (int x = 0; x < SPACE; ++x) {
        if (!cov[x]) {
            ++uncovered;
            if (first_hole < 0) first_hole = x;
        }
    }

    // Cross-check a sample of words by direct distance, including any hole.
    int sample_mismatch = 0;
    auto check_word = [&](int x) {
        int md = 99;
        for (auto c : code) md = std::min(md, hamming((uint32_t)x, c));
        bool covered_by_dist = md <= R;
        bool covered_by_ball = cov[x] != 0;
        if (covered_by_dist != covered_by_ball) ++sample_mismatch;
        if (x == first_hole && covered_by_dist) ++sample_mismatch;
    };
    for (int x = 0; x < SPACE; x += 97) check_word(x);
    if (first_hole >= 0) check_word(first_hole);
    check_word(0);
    check_word(SPACE - 1);

    int max_min_dist = 0;
    for (int x = 0; x < SPACE; x += 211) {
        int md = 99;
        for (auto c : code) md = std::min(md, hamming((uint32_t)x, c));
        max_min_dist = std::max(max_min_dist, md);
    }

    std::cout << "checker=verify_bfs\n";
    std::cout << "n=12 q=3 R=5\n";
    std::cout << "M=" << M << "\n";
    std::cout << "duplicates_removed=" << dup << "\n";
    std::cout << "space=" << SPACE << "\n";
    std::cout << "uncovered=" << uncovered << "\n";
    std::cout << "sample_mismatch=" << sample_mismatch << "\n";
    std::cout << "sampled_max_min_dist=" << max_min_dist << "\n";
    if (uncovered == 0 && sample_mismatch == 0 && dup == 0) {
        std::cout << "VERIFY_OK\n";
        return 0;
    }
    std::cout << "VERIFY_FAIL\n";
    return 1;
}
