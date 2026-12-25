// High-speed search engine for quaternary covering codes.
// Implements Marosi, arXiv:2608.19872:
//   Section 4 focused local search (Lemma 3 sphere loss + uncovered-list gain,
//   Metropolis/tabu) and Section 5 truncated-Yates LNS (exact g(x) and ell(c)).
//
// Compile: g++ -O3 -march=native -std=c++17 -pthread -o search search.cpp

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;

static constexpr int Q = 4;

struct Engine {
    int n = 9;
    int R = 2;
    int Qn = 0;
    vector<int> pow4;
    vector<uint8_t> cnt;          // exact coverage counts, saturated at 255
    vector<uint8_t> cnt2;         // min(cnt, 2), Marosi 2-bit state
    vector<int> uncovered;        // list U of words with cnt==0
    vector<int> upos;             // position of word in U, or -1
    vector<array<uint8_t, 16>> code;  // n symbols stored in first n slots
    vector<int> code_index;       // encoded codewords, parallel to code
    unordered_set<int> code_set;
    mt19937 rng;
    vector<int> yA[8];            // Yates grades 0..R, R<=7
    vector<int> gain_map;
    vector<int> sole_map;
    long long ls_iters = 0;
    long long lns_iters = 0;
    int best_uncovered = 1e9;
    int best_M_limit = 1e9;
    vector<array<uint8_t, 16>> best_code;

    explicit Engine(int n_, int R_, uint32_t seed) : n(n_), R(R_), rng(seed) {
        Qn = 1;
        pow4.resize(n + 1);
        pow4[0] = 1;
        for (int i = 0; i < n; i++) {
            Qn *= Q;
            pow4[i + 1] = pow4[i] * Q;
        }
        cnt.assign(Qn, 0);
        cnt2.assign(Qn, 0);
        upos.assign(Qn, -1);
        for (int d = 0; d <= R; d++) yA[d].assign(Qn, 0);
        gain_map.assign(Qn, 0);
        sole_map.assign(Qn, 0);
        uncovered.reserve(Qn);
    }

    inline int encode(const array<uint8_t, 16>& w) const {
        int idx = 0;
        for (int i = n - 1; i >= 0; i--) idx = idx * Q + w[i];
        return idx;
    }

    inline void decode(int idx, array<uint8_t, 16>& w) const {
        for (int i = 0; i < n; i++) {
            w[i] = idx % Q;
            idx /= Q;
        }
    }

    inline int hamming_idx(int a, int b) const {
        int d = 0;
        for (int i = 0; i < n; i++) {
            if ((a % Q) != (b % Q)) d++;
            a /= Q;
            b /= Q;
        }
        return d;
    }

    inline int symbol_at(int idx, int p) const {
        return (idx / pow4[p]) % Q;
    }

    void add_uncovered(int w) {
        if (upos[w] != -1) return;
        upos[w] = (int)uncovered.size();
        uncovered.push_back(w);
    }

    void remove_uncovered(int w) {
        int p = upos[w];
        if (p == -1) return;
        int last = uncovered.back();
        uncovered[p] = last;
        upos[last] = p;
        uncovered.pop_back();
        upos[w] = -1;
    }

    void set_cnt(int w, int v) {
        cnt[w] = (uint8_t)v;
        uint8_t c2 = (uint8_t)min(v, 2);
        uint8_t old2 = cnt2[w];
        cnt2[w] = c2;
        if (old2 == 0 && c2 != 0) remove_uncovered(w);
        if (old2 != 0 && c2 == 0) add_uncovered(w);
    }

    void inc_cnt(int w) {
        int v = cnt[w] + 1;
        if (v > 255) v = 255;
        set_cnt(w, v);
    }

    void dec_cnt(int w) {
        int v = cnt[w] - 1;
        if (v < 0) v = 0;
        set_cnt(w, v);
    }

    template <class F>
    void walk_ball(int center, F&& fn) const {
        array<uint8_t, 16> w{};
        decode(center, w);
        fn(center);
        // distance 1
        for (int i = 0; i < n; i++) {
            uint8_t orig = w[i];
            for (int s = 0; s < Q; s++) if (s != orig) {
                w[i] = (uint8_t)s;
                fn(encode(w));
            }
            w[i] = orig;
        }
        if (R >= 2) {
            for (int i = 0; i < n; i++) {
                uint8_t oi = w[i];
                for (int si = 0; si < Q; si++) if (si != oi) {
                    w[i] = (uint8_t)si;
                    for (int j = i + 1; j < n; j++) {
                        uint8_t oj = w[j];
                        for (int sj = 0; sj < Q; sj++) if (sj != oj) {
                            w[j] = (uint8_t)sj;
                            fn(encode(w));
                        }
                        w[j] = oj;
                    }
                }
                w[i] = oi;
            }
        }
        if (R >= 3) {
            for (int i = 0; i < n; i++) {
                uint8_t oi = w[i];
                for (int si = 0; si < Q; si++) if (si != oi) {
                    w[i] = (uint8_t)si;
                    for (int j = i + 1; j < n; j++) {
                        uint8_t oj = w[j];
                        for (int sj = 0; sj < Q; sj++) if (sj != oj) {
                            w[j] = (uint8_t)sj;
                            for (int k = j + 1; k < n; k++) {
                                uint8_t ok = w[k];
                                for (int sk = 0; sk < Q; sk++) if (sk != ok) {
                                    w[k] = (uint8_t)sk;
                                    fn(encode(w));
                                }
                                w[k] = ok;
                            }
                        }
                        w[j] = oj;
                    }
                }
                w[i] = oi;
            }
        }
    }

    void rebuild_counts() {
        fill(cnt.begin(), cnt.end(), 0);
        fill(cnt2.begin(), cnt2.end(), 0);
        fill(upos.begin(), upos.end(), -1);
        uncovered.clear();
        for (int i = 0; i < Qn; i++) add_uncovered(i);
        for (int ci = 0; ci < (int)code.size(); ci++) {
            int c = code_index[ci];
            walk_ball(c, [&](int w) { inc_cnt(w); });
        }
        remember_best();
    }

    void set_code_from_indices(const vector<int>& words) {
        code.clear();
        code_index.clear();
        code_set.clear();
        for (int idx : words) {
            if (code_set.insert(idx).second) {
                array<uint8_t, 16> w{};
                decode(idx, w);
                code.push_back(w);
                code_index.push_back(idx);
            }
        }
        rebuild_counts();
    }

    bool load_code_file(const string& path) {
        ifstream in(path);
        if (!in) return false;
        vector<int> words;
        string line;
        while (getline(in, line)) {
            if (line.empty() || line[0] == '#') continue;
            string digits;
            for (char ch : line) if (ch >= '0' && ch <= '3') digits.push_back(ch);
            if ((int)digits.size() != n) continue;
            array<uint8_t, 16> w{};
            for (int i = 0; i < n; i++) w[i] = (uint8_t)(digits[i] - '0');
            words.push_back(encode(w));
        }
        if (words.empty()) return false;
        set_code_from_indices(words);
        return true;
    }

    bool save_code_file(const string& path) const {
        ofstream out(path);
        if (!out) return false;
        const auto& src = best_code.empty() ? code : best_code;
        out << "# M=" << src.size() << " n=" << n << " R=" << R
            << " uncovered=" << best_uncovered << "\n";
        vector<string> rows;
        for (auto w : src) {
            string s;
            for (int i = 0; i < n; i++) s.push_back(char('0' + w[i]));
            rows.push_back(s);
        }
        sort(rows.begin(), rows.end());
        for (auto& s : rows) out << s << "\n";
        return true;
    }

    void reset_best() {
        best_uncovered = 1e9;
        best_code.clear();
    }

    void remember_best() {
        if ((int)code.size() > best_M_limit) return;
        int u = (int)uncovered.size();
        if (u < best_uncovered || (u == best_uncovered && (int)code.size() < (int)best_code.size())) {
            best_uncovered = u;
            best_code = code;
        }
    }

    void add_codeword(int idx) {
        if (!code_set.insert(idx).second) return;
        array<uint8_t, 16> w{};
        decode(idx, w);
        code.push_back(w);
        code_index.push_back(idx);
        walk_ball(idx, [&](int x) { inc_cnt(x); });
    }

    void remove_codeword_at(int ci) {
        int idx = code_index[ci];
        walk_ball(idx, [&](int x) { dec_cnt(x); });
        code_set.erase(idx);
        int last = (int)code.size() - 1;
        if (ci != last) {
            code[ci] = code[last];
            code_index[ci] = code_index[last];
        }
        code.pop_back();
        code_index.pop_back();
    }

    void replace_codeword(int ci, int new_idx) {
        int old = code_index[ci];
        if (old == new_idx) return;
        if (code_set.count(new_idx)) return;
        walk_ball(old, [&](int x) { dec_cnt(x); });
        code_set.erase(old);
        code_set.insert(new_idx);
        code_index[ci] = new_idx;
        decode(new_idx, code[ci]);
        walk_ball(new_idx, [&](int x) { inc_cnt(x); });
    }

    // Proposition 4 truncated Yates: after the transform, yA[d][x] = N_d^S(x).
    void yates_from_indicator(const vector<uint8_t>& S) {
        for (int x = 0; x < Qn; x++) yA[0][x] = S[x] ? 1 : 0;
        for (int d = 1; d <= R; d++) fill(yA[d].begin(), yA[d].end(), 0);
        for (int axis = 0; axis < n; axis++) {
            int stride = pow4[axis];
            int block = stride * Q;
            for (int outer = 0; outer < Qn; outer += block) {
                for (int inner = 0; inner < stride; inner++) {
                    int base = outer + inner;
                    for (int d = R; d >= 1; d--) {
                        int sum = 0;
                        int pos[4];
                        for (int a = 0; a < Q; a++) {
                            pos[a] = base + a * stride;
                            sum += yA[d - 1][pos[a]];
                        }
                        for (int a = 0; a < Q; a++) {
                            yA[d][pos[a]] += sum - yA[d - 1][pos[a]];
                        }
                    }
                }
            }
        }
    }

    void compute_gain_map() {
        vector<uint8_t> S(Qn, 0);
        for (int w : uncovered) S[w] = 1;
        yates_from_indicator(S);
        for (int x = 0; x < Qn; x++) {
            int g = 0;
            for (int d = 0; d <= R; d++) g += yA[d][x];
            gain_map[x] = g;
        }
    }

    void compute_sole_map() {
        vector<uint8_t> S(Qn, 0);
        for (int x = 0; x < Qn; x++) S[x] = (cnt2[x] == 1) ? 1 : 0;
        yates_from_indicator(S);
        for (int x = 0; x < Qn; x++) {
            int g = 0;
            for (int d = 0; d <= R; d++) g += yA[d][x];
            sole_map[x] = g;
        }
    }

    int ell_of(int ci) const { return sole_map[code_index[ci]]; }

    int weakest_codeword() {
        compute_sole_map();
        int best = 0;
        int best_ell = ell_of(0);
        for (int i = 1; i < (int)code.size(); i++) {
            int e = ell_of(i);
            if (e < best_ell) {
                best_ell = e;
                best = i;
            }
        }
        return best;
    }

    // Lemma 3: loss of every coordinate move of codeword c, independent of new value.
    void lemma3_losses(int cidx, vector<int>& loss_p) {
        loss_p.assign(n, 0);
        array<uint8_t, 16> c{};
        decode(cidx, c);
        int T = 0;
        vector<int> H(n, 0);
        // Direct nested loops for R=2, with fallback for other R.
        if (R == 2) {
            for (int i = 0; i < n; i++) {
                for (int j = i + 1; j < n; j++) {
                    array<uint8_t, 16> w = c;
                    for (int si = 0; si < Q; si++) if (si != c[i]) {
                        w[i] = (uint8_t)si;
                        for (int sj = 0; sj < Q; sj++) if (sj != c[j]) {
                            w[j] = (uint8_t)sj;
                            int idx = encode(w);
                            if (cnt2[idx] == 1) {
                                T++;
                                H[i]++;
                                H[j]++;
                            }
                        }
                    }
                    w[i] = c[i];
                    w[j] = c[j];
                }
            }
        } else {
            // Generic: walk ball and keep distance exactly R.
            walk_ball(cidx, [&](int idx) {
                if (idx == cidx) return;
                if (hamming_idx(idx, cidx) != R) return;
                if (cnt2[idx] != 1) return;
                T++;
                int a = idx, b = cidx;
                for (int p = 0; p < n; p++) {
                    if ((a % Q) != (b % Q)) H[p]++;
                    a /= Q;
                    b /= Q;
                }
            });
        }
        for (int p = 0; p < n; p++) loss_p[p] = T - H[p];
    }

    int gain_of_move(int new_idx) const {
        int g = 0;
        // Scan uncovered list: a word is newly covered iff it lies in the new ball.
        // For small |U| this is the Marosi O(|U|) evaluation; for large |U| we still
        // scan U because n is tiny.
        array<uint8_t, 16> nw{};
        decode(new_idx, nw);
        for (int u : uncovered) {
            int d = 0;
            int x = u;
            for (int i = 0; i < n; i++) {
                if ((x % Q) != nw[i]) {
                    d++;
                    if (d > R) break;
                }
                x /= Q;
            }
            if (d <= R) g++;
        }
        return g;
    }

    struct Move {
        int ci;
        int p;
        int v;
        int delta;  // change in uncovered count: loss - gain; negative is better
    };

    bool focused_iteration(double temperature, vector<Move>& tabu, int tabu_tenure) {
        ls_iters++;
        if (uncovered.empty()) return true;
        int u = uncovered[rng() % uncovered.size()];
        array<uint8_t, 16> uw{};
        decode(u, uw);

        vector<int> cand;
        cand.reserve(code.size());
        int min_d = n + 1;
        for (int i = 0; i < (int)code.size(); i++) {
            int d = hamming_idx(code_index[i], u);
            if (d < min_d) min_d = d;
            if (d == R + 1) cand.push_back(i);
        }
        if (cand.empty()) {
            for (int i = 0; i < (int)code.size(); i++) {
                if (hamming_idx(code_index[i], u) == min_d) cand.push_back(i);
            }
        }
        if (cand.empty()) return false;

        Move best{ -1, -1, -1, 1000000000 };
        vector<Move> ties;
        vector<int> loss_p;
        for (int ci : cand) {
            lemma3_losses(code_index[ci], loss_p);
            array<uint8_t, 16> cw = code[ci];
            for (int p = 0; p < n; p++) {
                for (int v = 0; v < Q; v++) if (v != cw[p]) {
                    bool forbidden = false;
                    for (int t = max(0, (int)tabu.size() - tabu_tenure); t < (int)tabu.size(); t++) {
                        if (tabu[t].ci == ci && tabu[t].p == p && tabu[t].v == cw[p] && v == (int)code[ci][p]) {
                            // handled below
                        }
                        if (tabu[t].ci == ci && tabu[t].p == p && tabu[t].v == v) forbidden = true;
                    }
                    array<uint8_t, 16> moved = cw;
                    moved[p] = (uint8_t)v;
                    int nidx = encode(moved);
                    if (code_set.count(nidx)) continue;
                    int gain = gain_of_move(nidx);
                    int delta = loss_p[p] - gain;
                    if (forbidden && delta >= 0) continue;
                    if (delta < best.delta) {
                        best = {ci, p, v, delta};
                        ties.clear();
                        ties.push_back(best);
                    } else if (delta == best.delta) {
                        ties.push_back({ci, p, v, delta});
                    }
                }
            }
        }
        if (ties.empty()) return false;
        Move chosen = ties[rng() % ties.size()];

        bool accept = chosen.delta <= 0;
        if (!accept && temperature > 1e-12) {
            double pr = exp(-chosen.delta / temperature);
            accept = uniform_real_distribution<double>(0.0, 1.0)(rng) < pr;
        }
        if (!accept) return false;

        array<uint8_t, 16> moved = code[chosen.ci];
        int oldv = moved[chosen.p];
        moved[chosen.p] = (uint8_t)chosen.v;
        replace_codeword(chosen.ci, encode(moved));
        tabu.push_back({chosen.ci, chosen.p, oldv, 0});
        remember_best();
        return true;
    }

    void kick_onto_uncovered() {
        if (uncovered.empty() || code.empty()) return;
        compute_sole_map();
        int ci = weakest_codeword();
        int u = uncovered[rng() % uncovered.size()];
        replace_codeword(ci, u);
        remember_best();
    }

    int local_search(int max_iters, double t0, double t1, int stall_kick) {
        vector<Move> tabu;
        int stall = 0;
        int start_u = (int)uncovered.size();
        int best_u = start_u;
        for (int it = 0; it < max_iters; it++) {
            if (uncovered.empty()) break;
            double frac = (max_iters <= 1) ? 1.0 : double(it) / (max_iters - 1);
            double temp = t0 * pow(t1 / max(t0, 1e-12), frac);
            int before = (int)uncovered.size();
            focused_iteration(temp, tabu, 12);
            int after = (int)uncovered.size();
            if (after < best_u) {
                best_u = after;
                stall = 0;
                cerr << "  LS uncovered=" << after << " M=" << code.size() << "\n";
            } else {
                stall++;
            }
            if (stall >= stall_kick) {
                kick_onto_uncovered();
                stall = 0;
            }
            (void)before;
        }
        remember_best();
        return (int)uncovered.size();
    }

    int greedy_place_until(int target_M) {
        while ((int)code.size() < target_M) {
            compute_gain_map();
            int best_x = -1;
            int best_g = -1;
            for (int x = 0; x < Qn; x++) {
                if (code_set.count(x)) continue;
                if (gain_map[x] > best_g) {
                    best_g = gain_map[x];
                    best_x = x;
                }
            }
            if (best_x < 0) break;
            add_codeword(best_x);
            if (uncovered.empty() && (int)code.size() >= target_M) break;
        }
        remember_best();
        return (int)uncovered.size();
    }

    void destroy_weak_and_random(int k_weak, int k_rand) {
        compute_sole_map();
        vector<int> order(code.size());
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a, int b) { return ell_of(a) < ell_of(b); });
        vector<char> kill(code.size(), 0);
        int killed = 0;
        for (int i = 0; i < (int)order.size() && killed < k_weak; i++) {
            kill[order[i]] = 1;
            killed++;
        }
        int guard = 0;
        while (killed < k_weak + k_rand && killed < (int)code.size() && guard < 10000) {
            int i = rng() % code.size();
            if (!kill[i]) {
                kill[i] = 1;
                killed++;
            }
            guard++;
        }
        for (int i = (int)code.size() - 1; i >= 0; i--) if (kill[i]) remove_codeword_at(i);
    }

    void destroy_hamming_region(int radius, int max_kill) {
        if (code.empty()) return;
        int center = code_index[rng() % code.size()];
        vector<int> near;
        for (int i = 0; i < (int)code.size(); i++) {
            if (hamming_idx(code_index[i], center) <= radius) near.push_back(i);
        }
        shuffle(near.begin(), near.end(), rng);
        if ((int)near.size() > max_kill) near.resize(max_kill);
        sort(near.begin(), near.end());
        for (int i = (int)near.size() - 1; i >= 0; i--) remove_codeword_at(near[i]);
    }

    void destroy_slice(int max_kill) {
        if (code.empty()) return;
        int coord = rng() % n;
        int sym = rng() % Q;
        vector<int> slice;
        for (int i = 0; i < (int)code.size(); i++) {
            if (code[i][coord] == sym) slice.push_back(i);
        }
        shuffle(slice.begin(), slice.end(), rng);
        if ((int)slice.size() > max_kill) slice.resize(max_kill);
        sort(slice.begin(), slice.end());
        for (int i = (int)slice.size() - 1; i >= 0; i--) remove_codeword_at(slice[i]);
    }

    void swap_weak_to_gain(int swaps) {
        for (int s = 0; s < swaps; s++) {
            if (uncovered.empty() || code.empty()) return;
            compute_sole_map();
            compute_gain_map();
            int weak = 0;
            int weak_ell = ell_of(0);
            for (int i = 1; i < (int)code.size(); i++) {
                int e = ell_of(i);
                if (e < weak_ell) {
                    weak_ell = e;
                    weak = i;
                }
            }
            int best_x = -1, best_g = -1;
            for (int x = 0; x < Qn; x++) {
                if (code_set.count(x)) continue;
                if (gain_map[x] > best_g) {
                    best_g = gain_map[x];
                    best_x = x;
                }
            }
            if (best_x < 0) return;
            // Accept the swap only when it does not increase uncovered count.
            int before = (int)uncovered.size();
            int old = code_index[weak];
            replace_codeword(weak, best_x);
            int after = (int)uncovered.size();
            if (after > before) replace_codeword(weak, old);
            else remember_best();
        }
    }

    int lns_repair(int target_M, int ls_iters_after) {
        lns_iters++;
        greedy_place_until(target_M);
        swap_weak_to_gain(8);
        if (!uncovered.empty()) local_search(ls_iters_after, 1.5, 0.05, 80);
        remember_best();
        return (int)uncovered.size();
    }

    int anneal(int max_iters, double t0, double t1, double seconds_budget) {
        auto tstart = chrono::steady_clock::now();
        int stall = 0;
        int last_best = (int)uncovered.size();
        for (int it = 0; it < max_iters; it++) {
            if (uncovered.empty()) break;
            auto now = chrono::steady_clock::now();
            if (chrono::duration<double>(now - tstart).count() >= seconds_budget) break;
            double frac = (max_iters <= 1) ? 1.0 : double(it) / (max_iters - 1);
            double temp = t0 * pow(max(t1, 1e-12) / max(t0, 1e-12), frac);
            int before = (int)uncovered.size();
            int ci = (int)(rng() % code.size());
            int old_idx = code_index[ci];
            int p = (int)(rng() % n);
            uint8_t oldv = code[ci][p];
            int v = (int)(rng() % (Q - 1));
            if (v >= oldv) v++;
            array<uint8_t, 16> moved = code[ci];
            moved[p] = (uint8_t)v;
            int nidx = encode(moved);
            if (code_set.count(nidx)) continue;
            replace_codeword(ci, nidx);
            int after = (int)uncovered.size();
            int delta = after - before;
            bool accept = delta <= 0;
            if (!accept && temp > 1e-12) {
                double pr = exp(-delta / temp);
                accept = uniform_real_distribution<double>(0.0, 1.0)(rng) < pr;
            }
            if (!accept) replace_codeword(ci, old_idx);
            ls_iters++;
            remember_best();
            if (best_uncovered < last_best) {
                last_best = best_uncovered;
                stall = 0;
                cerr << "  SA uncovered=" << best_uncovered << " M=" << code.size() << "\n";
            } else {
                stall++;
            }
            if (stall > 8000) {
                kick_onto_uncovered();
                stall = 0;
            }
        }
        remember_best();
        return best_uncovered;
    }

    int run_lns(int target_M, int rounds, int destroy_k, double seconds_budget) {
        auto t0 = chrono::steady_clock::now();
        int best_u = (int)uncovered.size();
        vector<int> snapshot = code_index;
        if (!best_code.empty() && best_uncovered < best_u) {
            vector<int> best_idx;
            for (auto& w : best_code) best_idx.push_back(encode(w));
            set_code_from_indices(best_idx);
            best_u = (int)uncovered.size();
            snapshot = code_index;
        }
        for (int r = 0; r < rounds; r++) {
            auto now = chrono::steady_clock::now();
            double elapsed = chrono::duration<double>(now - t0).count();
            if (elapsed >= seconds_budget) break;
            snapshot = code_index;
            int mode = r % 3;
            if (mode == 0) destroy_weak_and_random(max(1, destroy_k / 2), max(1, destroy_k / 2));
            else if (mode == 1) destroy_hamming_region(3, destroy_k);
            else destroy_slice(destroy_k);
            int u = lns_repair(target_M, 400);
            if (u < best_u) {
                best_u = u;
                cerr << "  LNS round " << r << " uncovered=" << u
                     << " M=" << code.size() << "\n";
            } else if (u > best_u + 30) {
                set_code_from_indices(snapshot);
            }
            if (uncovered.empty() && (int)code.size() <= target_M) break;
        }
        remember_best();
        return best_uncovered;
    }

    int step_down_once(int target_M, double seconds_budget) {
        if ((int)code.size() <= target_M && uncovered.empty()) return 0;
        while ((int)code.size() > target_M) {
            int ci = weakest_codeword();
            int e = ell_of(ci);
            cerr << "  delete weakest ell=" << e << " M=" << (code.size() - 1) << "\n";
            remove_codeword_at(ci);
        }
        reset_best();
        remember_best();
        compute_gain_map();
        int gmax = 0, gx = 0;
        for (int x = 0; x < Qn; x++) if (!code_set.count(x) && gain_map[x] > gmax) {
            gmax = gain_map[x];
            gx = x;
        }
        cerr << "  after deletion uncovered=" << uncovered.size()
             << " max_gain=" << gmax << " at " << gx << "\n";
        if (uncovered.empty()) return 0;
        local_search(2000, 2.0, 0.05, 100);
        if (!uncovered.empty()) run_lns(target_M, 200, 12, seconds_budget);
        if (!uncovered.empty()) local_search(4000, 1.0, 0.02, 80);
        remember_best();
        return best_uncovered;
    }
};

static bool yates_self_test() {
    Engine e(5, 2, 1);
    vector<uint8_t> S(e.Qn, 0);
    // Mark a few random words.
    vector<int> marked = {0, 7, 19, 100, 511, 800};
    for (int x : marked) S[x] = 1;
    e.yates_from_indicator(S);
    for (int x = 0; x < e.Qn; x++) {
        int Nd[3] = {0, 0, 0};
        for (int y = 0; y < e.Qn; y++) if (S[y]) {
            int d = e.hamming_idx(x, y);
            if (d <= 2) Nd[d]++;
        }
        for (int d = 0; d <= 2; d++) {
            if (e.yA[d][x] != Nd[d]) {
                cerr << "Yates mismatch at x=" << x << " d=" << d
                     << " got " << e.yA[d][x] << " expected " << Nd[d] << "\n";
                return false;
            }
        }
    }
    // Gain map vs brute force.
    e.uncovered.clear();
    fill(e.upos.begin(), e.upos.end(), -1);
    for (int x = 0; x < e.Qn; x++) if (S[x]) e.add_uncovered(x);
    e.compute_gain_map();
    for (int x = 0; x < e.Qn; x++) {
        int g = 0;
        for (int y : e.uncovered) if (e.hamming_idx(x, y) <= 2) g++;
        if (e.gain_map[x] != g) {
            cerr << "gain mismatch\n";
            return false;
        }
    }
    cerr << "Yates self-test OK on Z_4^5\n";
    return true;
}

static void usage() {
    cerr <<
        "Usage: search --n N --R R --seed-file PATH --mode MODE [options]\n"
        "  --mode stepdown|lns|ls|anneal|greedy|selftest\n"
        "  --target M\n"
        "  --seconds T\n"
        "  --rng SEED\n"
        "  --out PATH\n"
        "  --destroy K\n";
}

int main(int argc, char** argv) {
    int n = 9, R = 2, target = 1023, rng_seed = 1, destroy_k = 12;
    double seconds = 60;
    string mode = "stepdown";
    string seed_file, out_file = "best_code.txt";
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        auto need = [&](const char* name) -> string {
            if (i + 1 >= argc) {
                cerr << "missing value for " << name << "\n";
                exit(2);
            }
            return argv[++i];
        };
        if (a == "--n") n = stoi(need("--n"));
        else if (a == "--R") R = stoi(need("--R"));
        else if (a == "--target") target = stoi(need("--target"));
        else if (a == "--seconds") seconds = stod(need("--seconds"));
        else if (a == "--rng") rng_seed = stoi(need("--rng"));
        else if (a == "--mode") mode = need("--mode");
        else if (a == "--seed-file") seed_file = need("--seed-file");
        else if (a == "--out") out_file = need("--out");
        else if (a == "--destroy") destroy_k = stoi(need("--destroy"));
        else if (a == "--help") { usage(); return 0; }
        else { cerr << "unknown arg " << a << "\n"; usage(); return 2; }
    }

    if (mode == "selftest") {
        return yates_self_test() ? 0 : 1;
    }

    Engine e(n, R, (uint32_t)rng_seed);
    e.best_M_limit = target;
    if (mode == "greedy") {
        e.set_code_from_indices({});
        e.greedy_place_until(target);
        e.remember_best();
        e.save_code_file(out_file);
        cout << "greedy M=" << e.best_code.size() << " uncovered=" << e.best_uncovered << "\n";
        return e.best_uncovered == 0 ? 0 : 1;
    }

    if (seed_file.empty() || !e.load_code_file(seed_file)) {
        cerr << "failed to load seed " << seed_file << "\n";
        return 2;
    }
    cerr << "loaded M=" << e.code.size() << " uncovered=" << e.uncovered.size()
         << " n=" << n << " R=" << R << "\n";
    e.reset_best();
    e.remember_best();

    int result_u = (int)e.uncovered.size();
    if (mode == "ls") {
        if ((int)e.code.size() > target) e.step_down_once(target, seconds * 0.2);
        result_u = e.local_search((int)max(1000.0, seconds * 200.0), 2.0, 0.05, 80);
    } else if (mode == "anneal") {
        if ((int)e.code.size() > target) {
            int ci = e.weakest_codeword();
            e.remove_codeword_at(ci);
            e.reset_best();
            e.remember_best();
            cerr << "  anneal start M=" << e.code.size()
                 << " uncovered=" << e.uncovered.size() << "\n";
        }
        result_u = e.anneal(200000000, 3.0, 0.02, seconds);
    } else if (mode == "lns") {
        if ((int)e.code.size() > target) e.step_down_once(target, seconds * 0.3);
        result_u = e.run_lns(target, 100000, destroy_k, seconds);
    } else if (mode == "stepdown") {
        auto t0 = chrono::steady_clock::now();
        result_u = e.step_down_once(target, seconds * 0.7);
        auto now = chrono::steady_clock::now();
        double used = chrono::duration<double>(now - t0).count();
        if (result_u > 0 && used < seconds) {
            result_u = e.run_lns(target, 100000, destroy_k, seconds - used);
        }
        if (result_u > 0) e.local_search(3000, 1.2, 0.03, 70);
        e.remember_best();
        result_u = e.best_uncovered;
    } else {
        usage();
        return 2;
    }

    e.save_code_file(out_file);
    cout << "done mode=" << mode << " M=" << e.best_code.size()
         << " best_uncovered=" << e.best_uncovered
         << " current_uncovered=" << e.uncovered.size()
         << " ls_iters=" << e.ls_iters
         << " lns_iters=" << e.lns_iters << "\n";
    return e.best_uncovered == 0 ? 0 : 1;
}
