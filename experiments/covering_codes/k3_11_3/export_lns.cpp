// Export a local set-cover instance after freeing k codewords.
// Output format:
//   need_count cand_count free_k
//   need_point indices (one per line)  [optional, not required by solver]
//   for each candidate: word_index cover_count cover_ids...
// Build: g++ -O3 -march=native -std=c++17 export_lns.cpp -o export_lns

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>
#include <unordered_set>
#include <vector>

static constexpr int Q = 3, N = 11, R = 3, SPACE = 177147, BALL = 1563;
static uint8_t DIG[SPACE][N];
static int POW3[N];

static inline int add_coord(int center, int p, int delta) {
    int nd = DIG[center][p] + delta;
    if (nd >= Q) nd -= Q;
    return center + (nd - DIG[center][p]) * POW3[p];
}
static void fill_ball(int center, int* out) {
    int n = 0;
    out[n++] = center;
    for (int p = 0; p < N; ++p)
        for (int d1 = 1; d1 <= 2; ++d1) out[n++] = add_coord(center, p, d1);
    for (int p = 0; p < N; ++p)
        for (int q = p + 1; q < N; ++q)
            for (int d1 = 1; d1 <= 2; ++d1)
                for (int d2 = 1; d2 <= 2; ++d2)
                    out[n++] = add_coord(add_coord(center, p, d1), q, d2);
    for (int p = 0; p < N; ++p)
        for (int q = p + 1; q < N; ++q)
            for (int r = q + 1; r < N; ++r)
                for (int d1 = 1; d1 <= 2; ++d1)
                    for (int d2 = 1; d2 <= 2; ++d2)
                        for (int d3 = 1; d3 <= 2; ++d3)
                            out[n++] =
                                add_coord(add_coord(add_coord(center, p, d1), q, d2), r, d3);
}
static int parse_word(const std::string& s) {
    int x = 0;
    for (int i = 0; i < N; ++i) x += (s[i] - '0') * POW3[i];
    return x;
}

int main(int argc, char** argv) {
    POW3[0] = 1;
    for (int i = 1; i < N; ++i) POW3[i] = POW3[i - 1] * Q;
    for (int x = 0; x < SPACE; ++x) {
        int t = x;
        for (int i = 0; i < N; ++i) {
            DIG[x][i] = (uint8_t)(t % Q);
            t /= Q;
        }
    }
    if (argc < 4) {
        std::fprintf(stderr, "Usage: export_lns code.txt free_k out.txt [min_cover] [mode]\n"
                         "  mode 0 = lowest unique (default), 1 = highest unique, 2 = first k\n");
        return 1;
    }
    int free_k = std::atoi(argv[2]);
    int min_cover = argc >= 5 ? std::atoi(argv[4]) : 1;
    int mode = argc >= 6 ? std::atoi(argv[5]) : 0;
    std::vector<int> code;
    {
        std::ifstream in(argv[1]);
        std::string line;
        while (std::getline(in, line))
            if (line.size() >= (size_t)N) code.push_back(parse_word(line));
    }
    int M = (int)code.size();
    std::vector<uint16_t> cov(SPACE, 0);
    int buf[BALL];
    std::vector<std::vector<int>> balls(M);
    for (int i = 0; i < M; ++i) {
        fill_ball(code[i], buf);
        balls[i].assign(buf, buf + BALL);
        for (int x : balls[i]) ++cov[x];
    }
    std::vector<std::pair<int, int>> uniq;
    for (int i = 0; i < M; ++i) {
        int u = 0;
        for (int x : balls[i]) u += cov[x] == 1;
        uniq.push_back({u, i});
    }
    std::sort(uniq.begin(), uniq.end());
    if (mode == 1) std::reverse(uniq.begin(), uniq.end());
    std::vector<char> freed(M, 0);
    if (mode == 2) {
        for (int t = 0; t < free_k && t < M; ++t) freed[t] = 1;
    } else {
        for (int t = 0; t < free_k && t < M; ++t) freed[uniq[t].second] = 1;
    }

    std::vector<uint16_t> covf(SPACE, 0);
    std::unordered_set<int> fixed;
    for (int i = 0; i < M; ++i)
        if (!freed[i]) {
            fixed.insert(code[i]);
            for (int x : balls[i]) ++covf[x];
        }
    std::vector<int> need, need_id(SPACE, -1);
    for (int x = 0; x < SPACE; ++x)
        if (covf[x] == 0) {
            need_id[x] = (int)need.size();
            need.push_back(x);
        }

    std::unordered_set<int> candset;
    for (int i = 0; i < M; ++i)
        if (freed[i]) candset.insert(code[i]);
    for (int x : need) {
        fill_ball(x, buf);
        for (int k = 0; k < BALL; ++k)
            if (!fixed.count(buf[k])) candset.insert(buf[k]);
    }

    struct Cand {
        int w;
        std::vector<int> ids;
    };
    std::vector<Cand> cands;
    cands.reserve(candset.size());
    for (int w : candset) {
        fill_ball(w, buf);
        Cand c;
        c.w = w;
        for (int k = 0; k < BALL; ++k) {
            int id = need_id[buf[k]];
            if (id >= 0) c.ids.push_back(id);
        }
        if ((int)c.ids.size() >= min_cover) cands.push_back(std::move(c));
    }

    std::ofstream out(argv[3]);
    out << need.size() << ' ' << cands.size() << ' ' << free_k << '\n';
    for (int x : need) out << x << '\n';
    for (auto& c : cands) {
        out << c.w << ' ' << c.ids.size();
        for (int id : c.ids) out << ' ' << id;
        out << '\n';
    }
    std::fprintf(stderr, "M=%d free=%d need=%zu cand=%zu min_cover=%d\n", M, free_k,
                 need.size(), cands.size(), min_cover);
    return 0;
}
