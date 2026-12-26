// Independent C++ verifier for quaternary length-8 covering codes.
// Method 1: radius-R ball marking.
// Method 2: multi-source BFS covering radius.
// Shares no code with verify.py or engine.cpp.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int N = 8;
static constexpr int Q = 4;
static constexpr int SPACE = 1 << 16;

static inline int get_sym(int w, int i) { return (w >> (2 * i)) & 3; }
static inline int set_sym(int w, int i, int s) {
    return (w & ~(3 << (2 * i))) | (s << (2 * i));
}

static int parse_token(const std::string& tok) {
    if (tok.size() == 8) {
        int w = 0;
        for (char ch : tok) {
            if (ch < '0' || ch > '3') throw std::runtime_error("bad digit");
            w = (w << 2) | (ch - '0');
        }
        return w;
    }
    throw std::runtime_error("bad token " + tok);
}

static std::vector<int> load_code(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    std::vector<int> code;
    std::string line;
    std::vector<int> digit_stream;
    while (std::getline(in, line)) {
        auto hash = line.find('#');
        if (hash != std::string::npos) line = line.substr(0, hash);
        std::istringstream ss(line);
        std::vector<std::string> parts;
        std::string p;
        while (ss >> p) parts.push_back(p);
        if (parts.empty()) continue;
        if (parts.size() == 1 && parts[0].size() == 8) {
            code.push_back(parse_token(parts[0]));
        } else if (parts.size() == 8) {
            int w = 0;
            for (const auto& d : parts) {
                if (d.size() != 1 || d[0] < '0' || d[0] > '3')
                    throw std::runtime_error("bad spaced word");
                w = (w << 2) | (d[0] - '0');
            }
            code.push_back(w);
        } else {
            for (const auto& d : parts) {
                if (d.size() != 1 || d[0] < '0' || d[0] > '3')
                    throw std::runtime_error("bad stream");
                digit_stream.push_back(d[0] - '0');
            }
        }
    }
    if (!digit_stream.empty()) {
        if (digit_stream.size() % 8) throw std::runtime_error("stream not multiple of 8");
        for (size_t i = 0; i < digit_stream.size(); i += 8) {
            int w = 0;
            for (int k = 0; k < 8; ++k) w = (w << 2) | digit_stream[i + k];
            code.push_back(w);
        }
    }
    if (code.empty()) throw std::runtime_error("empty code");
    std::unordered_set<int> uniq(code.begin(), code.end());
    if (uniq.size() != code.size()) throw std::runtime_error("duplicate codewords");
    return code;
}

template <class F>
static void for_ball(int c, int R, F f) {
    f(c);
    if (R >= 1) {
        for (int i = 0; i < N; ++i) {
            int oi = get_sym(c, i);
            for (int s = 0; s < Q; ++s) if (s != oi) f(set_sym(c, i, s));
        }
    }
    if (R >= 2) {
        for (int i = 0; i < N; ++i) {
            int oi = get_sym(c, i);
            for (int j = i + 1; j < N; ++j) {
                int oj = get_sym(c, j);
                for (int si = 0; si < Q; ++si) if (si != oi)
                    for (int sj = 0; sj < Q; ++sj) if (sj != oj)
                        f(set_sym(set_sym(c, i, si), j, sj));
            }
        }
    }
    if (R >= 3) {
        for (int i = 0; i < N; ++i) {
            int oi = get_sym(c, i);
            for (int j = i + 1; j < N; ++j) {
                int oj = get_sym(c, j);
                for (int k = j + 1; k < N; ++k) {
                    int ok = get_sym(c, k);
                    for (int si = 0; si < Q; ++si) if (si != oi)
                        for (int sj = 0; sj < Q; ++sj) if (sj != oj)
                            for (int sk = 0; sk < Q; ++sk) if (sk != ok)
                                f(set_sym(set_sym(set_sym(c, i, si), j, sj), k, sk));
                }
            }
        }
    }
}

static int ball_uncovered(const std::vector<int>& code, int R) {
    std::vector<uint8_t> mark(SPACE, 0);
    for (int c : code) for_ball(c, R, [&](int y) { mark[y] = 1; });
    int unc = 0;
    for (int y = 0; y < SPACE; ++y) if (!mark[y]) ++unc;
    return unc;
}

static std::pair<int, int> bfs_stats(const std::vector<int>& code, int R) {
    std::vector<uint8_t> dist(SPACE, 255);
    std::queue<int> q;
    for (int c : code) {
        if (dist[c] != 0) {
            dist[c] = 0;
            q.push(c);
        }
    }
    while (!q.empty()) {
        int x = q.front();
        q.pop();
        uint8_t nd = static_cast<uint8_t>(dist[x] + 1);
        for (int i = 0; i < N; ++i) {
            int oi = get_sym(x, i);
            for (int s = 0; s < Q; ++s) if (s != oi) {
                int y = set_sym(x, i, s);
                if (dist[y] == 255) {
                    dist[y] = nd;
                    q.push(y);
                }
            }
        }
    }
    int unc = 0, cov = 0;
    for (int y = 0; y < SPACE; ++y) {
        if (dist[y] == 255) throw std::runtime_error("BFS missed a word");
        if (dist[y] > R) ++unc;
        if (dist[y] > cov) cov = dist[y];
    }
    return {unc, cov};
}

static std::vector<int> octacode() {
    int A[4][4] = {{1, 3, 1, 2}, {1, 2, 3, 1}, {1, 1, 2, 3}, {2, 3, 3, 3}};
    std::vector<int> words;
    for (int msg = 0; msg < 256; ++msg) {
        int m[4] = {(msg >> 6) & 3, (msg >> 4) & 3, (msg >> 2) & 3, msg & 3};
        int p[4] = {0, 0, 0, 0};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                p[j] = (p[j] + m[i] * A[i][j]) & 3;
        int w = 0;
        for (int i = 0; i < 4; ++i) w = (w << 2) | m[i];
        for (int j = 0; j < 4; ++j) w = (w << 2) | p[j];
        words.push_back(w);
    }
    return words;
}

static int self_test() {
    auto octa = octacode();
    std::unordered_set<int> uniq(octa.begin(), octa.end());
    if (uniq.size() != 256) {
        std::cerr << "FAIL octacode size " << uniq.size() << "\n";
        return 1;
    }
    int unc = ball_uncovered(octa, 2);
    auto bfs = bfs_stats(octa, 2);
    std::cout << "octacode ball_uncovered=" << unc
              << " bfs_uncovered=" << bfs.first
              << " covering_radius=" << bfs.second << "\n";
    if (unc != 0 || bfs.first != 0 || bfs.second != 2) {
        std::cerr << "FAIL octacode\n";
        return 1;
    }
    std::vector<int> one{0};
    int unc1 = ball_uncovered(one, 3);
    auto bfs1 = bfs_stats(one, 3);
    if (unc1 == 0 || bfs1.first == 0) {
        std::cerr << "FAIL one-word control\n";
        return 1;
    }
    std::cout << "one-word control uncovered=" << unc1
              << " covering_radius=" << bfs1.second << "\n";
    std::cout << "SELF-TEST PASSED\n";
    return 0;
}

int main(int argc, char** argv) {
    try {
        bool self = false, neg = false;
        int R = 3, expect_m = -1;
        std::string path;
        for (int i = 1; i < argc; ++i) {
            std::string a = argv[i];
            if (a == "--self-test") self = true;
            else if (a == "--negative-control") neg = true;
            else if (a == "--radius" && i + 1 < argc) R = std::stoi(argv[++i]);
            else if (a == "--expect-m" && i + 1 < argc) expect_m = std::stoi(argv[++i]);
            else if (a[0] != '-') path = a;
            else throw std::runtime_error("unknown arg " + a);
        }
        if (self) return self_test();
        if (path.empty()) throw std::runtime_error("code file required");
        auto code = load_code(path);
        if (expect_m >= 0 && (int)code.size() != expect_m) {
            std::cerr << "FAIL expected M=" << expect_m << " got " << code.size() << "\n";
            return 1;
        }
        int unc_ball = ball_uncovered(code, R);
        auto bfs = bfs_stats(code, R);
        std::cout << "n=8 q=4 R=" << R << " M=" << code.size() << " space=" << SPACE << "\n";
        std::cout << "ball-marking: uncovered=" << unc_ball << "\n";
        std::cout << "bfs: uncovered=" << bfs.first << " covering_radius=" << bfs.second << "\n";
        if (unc_ball != bfs.first) {
            std::cerr << "FAIL ball-marking and BFS disagree\n";
            return 1;
        }
        if (unc_ball != 0 || bfs.second > R) {
            std::cerr << "FAIL not a covering\n";
            return 1;
        }
        std::cout << "PASS: covering radius " << bfs.second << " <= " << R
                  << " with M=" << code.size() << "\n";
        if (neg) {
            for (size_t i = 0; i < code.size(); ++i) {
                std::vector<int> red;
                red.reserve(code.size() - 1);
                for (size_t j = 0; j < code.size(); ++j) if (j != i) red.push_back(code[j]);
                if (ball_uncovered(red, R) == 0) {
                    std::cerr << "FAIL deletion " << i << " still covers\n";
                    return 1;
                }
            }
            std::cout << "PASS: negative control; every single-word deletion leaves uncovered words\n";
        }
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
