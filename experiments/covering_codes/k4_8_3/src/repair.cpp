// Local repair for a near-cover: exhaustive 1-opt, sampled/exhaustive 2-opt,
// and ruin-and-recreate LNS on Z_4^8 with radius 3.

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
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

static std::vector<int> load_code(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    std::vector<int> code;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        int w = 0, n = 0;
        for (char ch : line) {
            if (ch >= '0' && ch <= '3') {
                w = (w << 2) | (ch - '0');
                ++n;
            }
        }
        if (n == 8) code.push_back(w);
    }
    return code;
}

static void save_code(const std::string& path, std::vector<int> code) {
    std::sort(code.begin(), code.end());
    std::ofstream out(path);
    for (int w : code) out << word_str(w) << "\n";
}

struct Cover {
    std::vector<int> code;
    std::vector<uint16_t> cnt;
    std::vector<uint8_t> used;
    int uncovered = SPACE;

    Cover() : cnt(SPACE, 0), used(SPACE, 0) {}

    void rebuild(const std::vector<int>& words) {
        std::fill(cnt.begin(), cnt.end(), 0);
        std::fill(used.begin(), used.end(), 0);
        code = words;
        uncovered = SPACE;
        for (int c : code) {
            used[c] = 1;
            for_ball(c, [&](int y) {
                if (cnt[y]++ == 0) --uncovered;
            });
        }
    }

    void remove_at(int idx) {
        int c = code[idx];
        for_ball(c, [&](int y) {
            if (--cnt[y] == 0) ++uncovered;
        });
        used[c] = 0;
        code[idx] = code.back();
        code.pop_back();
    }

    void add(int c) {
        used[c] = 1;
        code.push_back(c);
        for_ball(c, [&](int y) {
            if (cnt[y]++ == 0) --uncovered;
        });
    }

    void gains(std::vector<int>& gain) const {
        std::fill(gain.begin(), gain.end(), 0);
        for (int y = 0; y < SPACE; ++y) if (cnt[y] == 0)
            for_ball(y, [&](int c) { ++gain[c]; });
    }

    int best_unused(const std::vector<int>& gain) const {
        int best = -1, g = -1;
        for (int c = 0; c < SPACE; ++c) {
            if (!used[c] && gain[c] > g) {
                g = gain[c];
                best = c;
            }
        }
        return best;
    }
};

static bool one_opt(Cover& st, std::vector<int>& gain) {
    int start = st.uncovered;
    int best = start, bi = -1, bc = -1;
    int M = (int)st.code.size();
    for (int i = 0; i < M; ++i) {
        int old = st.code[i];
        // remove i
        for_ball(old, [&](int y) {
            if (--st.cnt[y] == 0) ++st.uncovered;
        });
        st.used[old] = 0;
        st.gains(gain);
        int c = st.best_unused(gain);
        int neu = st.uncovered - (c < 0 ? 0 : gain[c]);
        if (c >= 0 && neu < best) {
            best = neu;
            bi = i;
            bc = c;
        }
        st.used[old] = 1;
        for_ball(old, [&](int y) {
            if (st.cnt[y]++ == 0) --st.uncovered;
        });
    }
    if (bi < 0 || best >= start) return false;
    int old = st.code[bi];
    for_ball(old, [&](int y) {
        if (--st.cnt[y] == 0) ++st.uncovered;
    });
    st.used[old] = 0;
    st.code[bi] = bc;
    st.used[bc] = 1;
    for_ball(bc, [&](int y) {
        if (st.cnt[y]++ == 0) --st.uncovered;
    });
    std::cerr << "1-opt " << word_str(old) << " -> " << word_str(bc)
              << " uncovered=" << st.uncovered << "\n";
    return true;
}

static bool two_opt_sample(Cover& st, std::vector<int>& gain, std::mt19937& rng, int trials) {
    int start_unc = st.uncovered;
    auto snapshot = st.code;
    int M = (int)st.code.size();
    std::uniform_int_distribution<int> pick(0, M - 1);
    for (int t = 0; t < trials && st.uncovered > 0; ++t) {
        int i = pick(rng), j = pick(rng);
        if (i == j) continue;
        if (i < j) std::swap(i, j);
        st.remove_at(i);
        st.remove_at(j);
        st.gains(gain);
        int c1 = st.best_unused(gain);
        if (c1 >= 0) st.add(c1);
        st.gains(gain);
        int c2 = st.best_unused(gain);
        if (c2 >= 0) st.add(c2);
        if (st.uncovered < start_unc) {
            std::cerr << "2-opt improved uncovered=" << st.uncovered << "\n";
            return true;
        }
        st.rebuild(snapshot);
    }
    return false;
}

static bool lns(Cover& st, std::vector<int>& gain, std::mt19937& rng, int k) {
    int M = (int)st.code.size();
    if (k >= M) k = M / 4;
    auto snapshot = st.code;
    int start = st.uncovered;
    std::vector<int> idx(M);
    std::iota(idx.begin(), idx.end(), 0);
    std::shuffle(idx.begin(), idx.end(), rng);
    // Prefer removing words that touch holes, else random.
    std::vector<int> holes;
    for (int y = 0; y < SPACE; ++y) if (st.cnt[y] == 0) holes.push_back(y);
    std::vector<int> score(M, 0);
    if (!holes.empty()) {
        std::unordered_set<int> hs(holes.begin(), holes.end());
        for (int i = 0; i < M; ++i) {
            int s = 0;
            for_ball(st.code[i], [&](int y) {
                if (hs.count(y)) ++s;
            });
            score[i] = s;
        }
        std::sort(idx.begin(), idx.end(), [&](int a, int b) { return score[a] > score[b]; });
        // mix: take some top and some random
        std::shuffle(idx.begin() + std::min(k, M), idx.end(), rng);
    }
    std::vector<int> removed;
    std::unordered_set<int> rem;
    for (int t = 0; t < M && (int)removed.size() < k; ++t) {
        removed.push_back(st.code[idx[t]]);
        rem.insert(st.code[idx[t]]);
    }
    std::vector<int> remain;
    for (int w : st.code) if (!rem.count(w)) remain.push_back(w);
        st.rebuild(remain);
    while ((int)st.code.size() < M) {
        st.gains(gain);
        int c = st.best_unused(gain);
        if (c < 0) break;
        st.add(c);
    }
    std::cerr << "LNS k=" << k << " trial_uncovered=" << st.uncovered
              << " start=" << start << "\n";
    if (st.uncovered < start) {
        std::cerr << "LNS k=" << k << " uncovered=" << st.uncovered << "\n";
        return true;
    }
    // Accept a mild worsening so the search can leave the 183-hole basin.
    if (st.uncovered <= start + 12 && (rng() % 5 == 0)) {
        std::cerr << "LNS accept sideways uncovered=" << st.uncovered << "\n";
        return true;
    }
    st.rebuild(snapshot);
    return false;
}

int main(int argc, char** argv) {
    try {
        std::string infile, outfile = "repaired.txt";
        double seconds = 60;
        uint32_t seed = 1;
        for (int i = 1; i < argc; ++i) {
            std::string a = argv[i];
            auto next = [&] { return std::string(argv[++i]); };
            if (a == "--in") infile = next();
            else if (a == "--out") outfile = next();
            else if (a == "--seconds") seconds = std::stod(next());
            else if (a == "--seed") seed = (uint32_t)std::stoul(next());
            else throw std::runtime_error("unknown arg " + a);
        }
        if (infile.empty()) throw std::runtime_error("--in required");
        Cover st;
        st.rebuild(load_code(infile));
        std::cerr << "start M=" << st.code.size() << " uncovered=" << st.uncovered << "\n";
        std::vector<int> gain(SPACE, 0);
        std::mt19937 rng(seed);
        auto best_code = st.code;
        int best_unc = st.uncovered;
        auto t0 = std::chrono::steady_clock::now();
        auto deadline = t0 + std::chrono::duration<double>(seconds);

        while (one_opt(st, gain)) {
            if (st.uncovered < best_unc) {
                best_unc = st.uncovered;
                best_code = st.code;
            }
            if (st.uncovered == 0) break;
        }

        int stall = 0;
        while (std::chrono::steady_clock::now() < deadline && st.uncovered > 0) {
            bool improved = false;
            if (two_opt_sample(st, gain, rng, 40)) improved = true;
            int k = 3 + (int)(rng() % 6);  // 3..8
            if (!improved && lns(st, gain, rng, k)) improved = true;
            while (one_opt(st, gain)) improved = true;
            if (st.uncovered < best_unc) {
                best_unc = st.uncovered;
                best_code = st.code;
                stall = 0;
                std::cerr << "best uncovered=" << best_unc << "\n";
            } else {
                ++stall;
            }
            if (stall > 25) {
                // kick: random ruin of 6 words
                lns(st, gain, rng, 6);
                stall = 0;
            }
        }
        save_code(outfile, best_code);
        std::cout << "BEST M=" << best_code.size() << " uncovered=" << best_unc
                  << " out=" << outfile << "\n";
        return best_unc == 0 ? 0 : 2;
    } catch (const std::exception& e) {
        std::cerr << "ERROR: " << e.what() << "\n";
        return 1;
    }
}
