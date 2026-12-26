// Independent C++ BFS verifier for binary covering codes of length 14.
// Distances are computed by breadth-first search on the 14-cube, not by
// enumerating balls or by pairwise Hamming popcounts.

#include <cstdint>
#include <fstream>
#include <iostream>
#include <queue>
#include <string>
#include <vector>

static constexpr int NCOORD = 14;
static constexpr int SPACE = 1 << NCOORD;
static constexpr int RADIUS = 2;

static bool parse_word(const std::string& s, int& out) {
    if (s.size() == NCOORD && s.find_first_not_of("01") == std::string::npos) {
        int v = 0;
        for (char c : s) v = (v << 1) | (c - '0');
        out = v;
        return true;
    }
    try {
        size_t idx = 0;
        int v = std::stoi(s, &idx, 0);
        if (idx != s.size() || v < 0 || v >= SPACE) return false;
        out = v;
        return true;
    } catch (...) {
        return false;
    }
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: verify_bfs <codefile>\n";
        return 2;
    }
    std::ifstream in(argv[1]);
    if (!in) {
        std::cerr << "cannot open " << argv[1] << "\n";
        return 2;
    }

    std::vector<int> code;
    std::vector<char> seen(SPACE, 0);
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        // trim
        while (!line.empty() && (line.back() == '\r' || line.back() == ' ')) line.pop_back();
        if (line.empty()) continue;
        int w = -1;
        if (!parse_word(line, w)) {
            std::cerr << "bad codeword: " << line << "\n";
            return 1;
        }
        if (seen[w]) {
            std::cerr << "duplicate codeword: " << line << "\n";
            return 1;
        }
        seen[w] = 1;
        code.push_back(w);
    }

    std::vector<int> dist(SPACE, -1);
    std::queue<int> q;
    for (int c : code) {
        dist[c] = 0;
        q.push(c);
    }
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        int du = dist[u];
        for (int i = 0; i < NCOORD; ++i) {
            int v = u ^ (1 << i);
            if (dist[v] < 0) {
                dist[v] = du + 1;
                q.push(v);
            }
        }
    }

    int uncovered = 0;
    int maxd = 0;
    int hist[NCOORD + 1] = {0};
    std::vector<int> holes;
    for (int x = 0; x < SPACE; ++x) {
        int d = dist[x];
        if (d < 0) d = NCOORD + 1;
        if (d <= NCOORD) hist[d]++;
        if (d > maxd) maxd = d;
        if (d > RADIUS) {
            uncovered++;
            if ((int)holes.size() < 16) holes.push_back(x);
        }
    }

    std::cout << "verifier: cpp-bfs-hypercube\n";
    std::cout << "file: " << argv[1] << "\n";
    std::cout << "size: " << code.size() << "\n";
    std::cout << "covering_radius: " << maxd << "\n";
    std::cout << "uncovered: " << uncovered << "\n";
    std::cout << "distance_histogram:";
    for (int d = 0; d <= NCOORD; ++d) std::cout << " " << hist[d];
    std::cout << "\n";
    if (!holes.empty()) {
        std::cout << "first_holes:";
        for (int h : holes) {
            std::cout << " ";
            for (int i = NCOORD - 1; i >= 0; --i) std::cout << ((h >> i) & 1);
        }
        std::cout << "\n";
    }
    bool ok = uncovered == 0 && maxd <= RADIUS;
    std::cout << (ok ? "PASS" : "FAIL") << "\n";
    return ok ? 0 : 1;
}
