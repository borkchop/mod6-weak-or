// Palette set-cover search: branch on a hole with the fewest covering candidates.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

static constexpr int N = 8, Q = 4, SPACE = 1 << 16;

static inline int get_sym(int w, int i) { return (w >> (2 * i)) & 3; }
static inline int set_sym(int w, int i, int s) {
    return (w & ~(3 << (2 * i))) | (s << (2 * i));
}
static std::string word_str(int w) {
    std::string s(8, '0');
    for (int i = 7; i >= 0; --i) {
        s[i] = char('0' + (w & 3));
        w >>= 2;
    }
    return s;
}

template <class F>
static void for_ball(int c, F f) {
    f(c);
    for (int i = 0; i < N; ++i) {
        int oi = get_sym(c, i);
        for (int s = 0; s < Q; ++s) if (s != oi) f(set_sym(c, i, s));
    }
    for (int i = 0; i < N; ++i) {
        int oi = get_sym(c, i);
        for (int j = i + 1; j < N; ++j) {
            int oj = get_sym(c, j);
            for (int si = 0; si < Q; ++si) if (si != oi)
                for (int sj = 0; sj < Q; ++sj) if (sj != oj)
                    f(set_sym(set_sym(c, i, si), j, sj));
        }
    }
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

static std::vector<int> load_words(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    std::vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        int w = 0, n = 0;
        for (char ch : line) if (ch >= '0' && ch <= '3') {
            w = (w << 2) | (ch - '0');
            ++n;
        }
        if (n == 8) code.push_back(w);
    }
    return code;
}

struct Solver {
    std::vector<int> palette;
    std::vector<std::vector<int>> ball;
    std::vector<std::vector<int>> coverers;  // for each ambient word, palette indices
    std::vector<uint16_t> cnt;
    std::vector<uint8_t> taken;
    std::vector<int> chosen;
    int uncovered = SPACE;
    int best_m = 1e9;
    std::vector<int> best;
    long long nodes = 0;
    std::chrono::steady_clock::time_point deadline;
    bool timed_out = false;
    int target_m = 95;

    void add(int pi) {
        taken[pi] = 1;
        chosen.push_back(pi);
        for (int y : ball[pi]) {
            if (cnt[y]++ == 0) --uncovered;
        }
    }
    void remove(int pi) {
        taken[pi] = 0;
        chosen.pop_back();
        for (int y : ball[pi]) {
            if (--cnt[y] == 0) ++uncovered;
        }
    }

    int max_gain() const {
        int gbest = 0;
        for (int pi = 0; pi < (int)palette.size(); ++pi) if (!taken[pi]) {
            int g = 0;
            for (int y : ball[pi]) if (cnt[y] == 0) ++g;
            if (g > gbest) gbest = g;
        }
        return gbest;
    }

    bool dfs() {
        if (timed_out) return false;
        if ((++nodes & 1023) == 0 && std::chrono::steady_clock::now() > deadline) {
            timed_out = true;
            return false;
        }
        if (uncovered == 0) {
            if ((int)chosen.size() < best_m) {
                best_m = (int)chosen.size();
                best = chosen;
                std::cerr << "cover M=" << best_m << " nodes=" << nodes << "\n";
            }
            return best_m <= target_m;
        }
        if ((int)chosen.size() >= target_m) return false;
        int g = 1789;
        if ((nodes & 4095) == 0) {
            int mg = max_gain();
            if (mg > 0) g = mg;
        }
        if (g <= 0) return false;
        int need = (uncovered + g - 1) / g;
        if ((int)chosen.size() + need > target_m) return false;
        if ((int)chosen.size() + need >= best_m) return false;

        // hole with fewest remaining coverers
        int best_hole = -1, best_deg = 1e9;
        std::vector<int> opts;
        for (int y = 0; y < SPACE; ++y) if (cnt[y] == 0) {
            int deg = 0;
            for (int pi : coverers[y]) if (!taken[pi]) ++deg;
            if (deg < best_deg) {
                best_deg = deg;
                best_hole = y;
                if (deg <= 1) break;
            }
        }
        if (best_hole < 0 || best_deg == 0) return false;
        opts.clear();
        for (int pi : coverers[best_hole]) if (!taken[pi]) opts.push_back(pi);
        // Keep candidate order stable; gain sorting is too expensive in the inner loop.
        for (int pi : opts) {
            add(pi);
            if (dfs()) return true;
            remove(pi);
            if (timed_out) return false;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    try {
        std::string palfile, outfile = "setcover.txt", incumbent;
        int target = 95;
        double seconds = 60;
        for (int i = 1; i < argc; ++i) {
            std::string a = argv[i];
            auto next = [&] { return std::string(argv[++i]); };
            if (a == "--palette") palfile = next();
            else if (a == "--m") target = std::stoi(next());
            else if (a == "--seconds") seconds = std::stod(next());
            else if (a == "--out") outfile = next();
            else if (a == "--incumbent") incumbent = next();
            else throw std::runtime_error("bad arg");
        }
        Solver s;
        s.palette = load_words(palfile);
        s.target_m = target;
        s.ball.resize(s.palette.size());
        s.coverers.assign(SPACE, {});
        s.cnt.assign(SPACE, 0);
        s.taken.assign(s.palette.size(), 0);
        for (int i = 0; i < (int)s.palette.size(); ++i) {
            for_ball(s.palette[i], [&](int y) {
                s.ball[i].push_back(y);
                s.coverers[y].push_back(i);
            });
        }
        int empty = 0;
        for (int y = 0; y < SPACE; ++y) if (s.coverers[y].empty()) ++empty;
        std::cerr << "palette=" << s.palette.size() << " uncoverable=" << empty << "\n";
        if (!incumbent.empty()) {
            auto words = load_words(incumbent);
            s.best_m = (int)words.size();
            std::cerr << "incumbent M=" << s.best_m << "\n";
        }
        s.deadline = std::chrono::steady_clock::now() +
                     std::chrono::duration_cast<std::chrono::steady_clock::duration>(
                         std::chrono::duration<double>(seconds));
        s.dfs();
        std::cout << "best_M=" << (s.best_m > 1000000 ? -1 : s.best_m)
                  << " nodes=" << s.nodes
                  << " timeout=" << s.timed_out << "\n";
        if (!s.best.empty()) {
            std::ofstream out(outfile);
            std::vector<int> words;
            for (int pi : s.best) words.push_back(s.palette[pi]);
            std::sort(words.begin(), words.end());
            for (int w : words) out << word_str(w) << "\n";
        }
        return (s.best_m <= target) ? 0 : 2;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
