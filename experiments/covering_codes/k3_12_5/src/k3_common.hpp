#pragma once
// Shared encoding for ternary length-12 words. Independent verifiers must
// not include this header: they re-implement Hamming distance themselves.

#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <algorithm>

static constexpr int N = 12;
static constexpr int Q = 3;
static constexpr int R_COVER = 5;
static constexpr int SPACE = 531441;  // 3^12
static constexpr int BALL_VOL = 35313;

inline int POW3[N + 1];
inline uint8_t DIG[SPACE][N];
inline uint8_t MOD3[8];

inline void k3_init() {
    static bool ready = false;
    if (ready) return;
    POW3[0] = 1;
    for (int i = 0; i < N; ++i) POW3[i + 1] = POW3[i] * 3;
    MOD3[0] = 0; MOD3[1] = 1; MOD3[2] = 2; MOD3[3] = 0; MOD3[4] = 1; MOD3[5] = 2;
    for (int x = 0; x < SPACE; ++x) {
        int t = x;
        for (int i = 0; i < N; ++i) {
            DIG[x][i] = static_cast<uint8_t>(t % 3);
            t /= 3;
        }
    }
    ready = true;
}

inline uint32_t pack_digits(const uint8_t d[N]) {
    uint32_t x = 0;
    for (int i = N - 1; i >= 0; --i) x = x * 3u + d[i];
    return x;
}

inline uint32_t parse_word(const std::string& s) {
    if ((int)s.size() != N) throw std::runtime_error("bad word length: " + s);
    uint8_t d[N];
    for (int i = 0; i < N; ++i) {
        if (s[i] < '0' || s[i] > '2') throw std::runtime_error("bad digit in " + s);
        d[i] = static_cast<uint8_t>(s[i] - '0');
    }
    return pack_digits(d);
}

inline std::string format_word(uint32_t x) {
    std::string s(N, '0');
    for (int i = 0; i < N; ++i) {
        s[i] = static_cast<char>('0' + DIG[x][i]);
    }
    return s;
}

inline uint32_t add_words(uint32_t a, uint32_t b) {
    uint8_t d[N];
    for (int i = 0; i < N; ++i) d[i] = MOD3[DIG[a][i] + DIG[b][i]];
    return pack_digits(d);
}

inline uint32_t scale_word(uint32_t a, int c) {
    uint8_t d[N];
    for (int i = 0; i < N; ++i) d[i] = static_cast<uint8_t>((DIG[a][i] * c) % 3);
    return pack_digits(d);
}

inline uint32_t neg_word(uint32_t a) { return scale_word(a, 2); }

inline int hamming(uint32_t a, uint32_t b) {
    int d = 0;
    for (int i = 0; i < N; ++i) d += DIG[a][i] != DIG[b][i];
    return d;
}

// Offset digits of the radius-5 ball, generated once.
inline std::vector<uint8_t> BALL_OFF;  // BALL_VOL * N digits

inline void build_ball_offsets() {
    if (!BALL_OFF.empty()) return;
    BALL_OFF.reserve(BALL_VOL * N);
    uint8_t cur[N];
    std::memset(cur, 0, N);
    auto rec = [&](auto&& self, int pos, int left) -> void {
        if (pos == N) {
            if (left >= 0) {
                for (int i = 0; i < N; ++i) BALL_OFF.push_back(cur[i]);
            }
            return;
        }
        cur[pos] = 0;
        self(self, pos + 1, left);
        if (left > 0) {
            cur[pos] = 1;
            self(self, pos + 1, left - 1);
            cur[pos] = 2;
            self(self, pos + 1, left - 1);
        }
        cur[pos] = 0;
    };
    rec(rec, 0, R_COVER);
    if ((int)BALL_OFF.size() != BALL_VOL * N) {
        throw std::runtime_error("ball volume mismatch");
    }
}

inline uint32_t ball_point(uint32_t center, int k) {
    const uint8_t* dc = DIG[center];
    const uint8_t* e = &BALL_OFF[k * N];
    uint32_t idx = 0;
    idx += MOD3[dc[0] + e[0]] * POW3[0];
    idx += MOD3[dc[1] + e[1]] * POW3[1];
    idx += MOD3[dc[2] + e[2]] * POW3[2];
    idx += MOD3[dc[3] + e[3]] * POW3[3];
    idx += MOD3[dc[4] + e[4]] * POW3[4];
    idx += MOD3[dc[5] + e[5]] * POW3[5];
    idx += MOD3[dc[6] + e[6]] * POW3[6];
    idx += MOD3[dc[7] + e[7]] * POW3[7];
    idx += MOD3[dc[8] + e[8]] * POW3[8];
    idx += MOD3[dc[9] + e[9]] * POW3[9];
    idx += MOD3[dc[10] + e[10]] * POW3[10];
    idx += MOD3[dc[11] + e[11]] * POW3[11];
    return idx;
}

inline std::vector<uint32_t> load_code(const std::string& path) {
    k3_init();
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot open " + path);
    std::vector<uint32_t> code;
    std::string tok;
    while (in >> tok) {
        if (tok[0] == '#') {
            std::string rest;
            std::getline(in, rest);
            continue;
        }
        code.push_back(parse_word(tok));
    }
    std::sort(code.begin(), code.end());
    code.erase(std::unique(code.begin(), code.end()), code.end());
    return code;
}

inline void save_code(const std::string& path, const std::vector<uint32_t>& code) {
    std::ofstream out(path);
    if (!out) throw std::runtime_error("cannot write " + path);
    auto c = code;
    std::sort(c.begin(), c.end());
    for (auto w : c) out << format_word(w) << "\n";
}

inline int count_uncovered(const std::vector<uint32_t>& code, std::vector<uint8_t>* cov_out = nullptr) {
    k3_init();
    build_ball_offsets();
    std::vector<uint8_t> cov(SPACE, 0);
    for (auto c : code) {
        for (int k = 0; k < BALL_VOL; ++k) {
            uint8_t& v = cov[ball_point(c, k)];
            if (v < 255) ++v;
        }
    }
    int unc = 0;
    for (int i = 0; i < SPACE; ++i) if (!cov[i]) ++unc;
    if (cov_out) *cov_out = std::move(cov);
    return unc;
}
