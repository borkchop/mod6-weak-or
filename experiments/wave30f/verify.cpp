// Independent verifier for Wave 30F witnesses.
// Recomputes exact degrees, origin values, and the full-cube common-zero count
// by an ANF zeta transform written separately from the search engine.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u32 = uint32_t;
using u64 = uint64_t;

struct Witness {
    std::string name;
    int N = 0, d = 0;
    std::vector<std::pair<u64, int>> q;
    std::vector<std::pair<u64, int>> F;
};

static int popcnt(u64 x) { return __builtin_popcountll(x); }

static bool parse_witness(const std::string& path, Witness& W) {
    std::ifstream in(path);
    if (!in) return false;
    std::string line, section;
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        std::istringstream ss(line);
        std::string tok;
        ss >> tok;
        if (tok == "name") { ss >> W.name; continue; }
        if (tok == "N") { ss >> W.N; continue; }
        if (tok == "d") { ss >> W.d; continue; }
        if (tok == "q") { section = "q"; continue; }
        if (tok == "F") { section = "F"; continue; }
        std::istringstream ls(line);
        std::vector<int> vals;
        int v;
        while (ls >> v) vals.push_back(v);
        if (vals.empty()) continue;
        int coeff = 1;
        if (section == "F") {
            if ((int)vals.size() < 2) return false;
            coeff = vals.back();
            vals.pop_back();
        }
        u64 mask = 0;
        for (int idx : vals) {
            if (idx < 0 || idx >= W.N) return false;
            mask |= 1ULL << idx;
        }
        if (mask == 0) return false;
        if (section == "q") W.q.push_back({mask, 1});
        else if (section == "F") W.F.push_back({mask, ((coeff % 3) + 3) % 3});
        else return false;
    }
    return W.N > 0 && W.N <= 28 && W.d > 0;
}

static int degree_of(const std::vector<std::pair<u64, int>>& terms) {
    int d = 0;
    for (auto [m, c] : terms) if (c) d = std::max(d, popcnt(m));
    return d;
}

static void zeta_f2(int N, const std::vector<std::pair<u64, int>>& terms,
                    std::vector<uint8_t>& tab) {
    u32 U = 1u << N;
    tab.assign(U, 0);
    for (auto [m, c] : terms) if (c) tab[(u32)m] ^= 1;
    for (int b = 0; b < N; ++b) {
        u32 bit = 1u << b;
        u32 step = bit << 1;
#pragma omp parallel for schedule(static)
        for (u32 base = 0; base < U; base += step) {
            for (u32 off = 0; off < bit; ++off)
                tab[base + bit + off] ^= tab[base + off];
        }
    }
}

static void zeta_f3(int N, const std::vector<std::pair<u64, int>>& terms,
                    std::vector<uint8_t>& tab) {
    u32 U = 1u << N;
    tab.assign(U, 0);
    for (auto [m, c] : terms) if (c) tab[(u32)m] = (uint8_t)c;
    for (int b = 0; b < N; ++b) {
        u32 bit = 1u << b;
        u32 step = bit << 1;
#pragma omp parallel for schedule(static)
        for (u32 base = 0; base < U; base += step) {
            for (u32 off = 0; off < bit; ++off) {
                unsigned v = tab[base + bit + off] + tab[base + off];
                tab[base + bit + off] = (uint8_t)(v >= 3 ? v - 3 : v);
            }
        }
    }
}

static bool verify_one(const Witness& W, bool tamper, std::string& why,
                       int& dq, int& dF, u64& bad) {
    Witness T = W;
    if (tamper) {
        if (!T.q.empty()) T.q[0].second ^= 1;
        else if (!T.F.empty()) T.F[0].second = (T.F[0].second + 1) % 3;
        else T.q.push_back({1, 1});
    }
    dq = degree_of(T.q);
    dF = degree_of(T.F);
    if (dq > T.d) { why = "q degree"; return false; }
    if (dF > T.d) { why = "F degree"; return false; }

    std::vector<uint8_t> qt, ft;
    zeta_f2(T.N, T.q, qt);
    zeta_f3(T.N, T.F, ft);
    if (qt[0] != 0) { why = "q(0)"; return false; }
    if (ft[0] != 0) { why = "F(0)"; return false; }

    u32 U = 1u << T.N;
    bad = 0;
#pragma omp parallel for reduction(+:bad) schedule(static)
    for (u32 x = 1; x < U; ++x) {
        if (qt[x] == 0 && ft[x] == 0) ++bad;
    }
    if (bad) { why = "common zero"; return false; }
    why = "ok";
    return true;
}

static bool bbr_sanity() {
    for (int x = 1; x < (1 << 5); ++x) {
        int w = __builtin_popcount(x);
        if ((w & 1) == 0 && (w % 3) == 0) return false;
    }
    for (int x = 1; x < (1 << 11); ++x) {
        int w = __builtin_popcount(x);
        int q = (w % 4 == 0) ? 0 : 1;
        int F = (w % 3 == 0) ? 0 : 1;
        if (q == 0 && F == 0) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    std::vector<std::string> paths;
    if (argc > 1) {
        for (int i = 1; i < argc; ++i) paths.push_back(argv[i]);
    } else {
        paths = {
            "results/cal_d2_N10.txt",
            "results/cal_d3_N27.txt",
        };
        for (const char* p : {
                 "results/CAPTURE_d3_N28.txt",
                 "results/CAPTURE_d4_N37.txt",
                 "results/CAPTURE_d2_N11.txt",
                 "results/CAPTURE_d5_N54.txt"}) {
            std::ifstream in(p);
            if (in) paths.push_back(p);
        }
    }

    int verified = 0, tamper_rejected = 0, fail = 0;
    for (const auto& path : paths) {
        Witness W;
        if (!parse_witness(path, W)) {
            std::printf("PARSE_FAIL %s\n", path.c_str());
            ++fail;
            continue;
        }
        std::string why;
        int dq = 0, dF = 0;
        u64 bad = 0;
        bool ok = verify_one(W, false, why, dq, dF, bad);
        if (ok) {
            ++verified;
            std::printf("VERIFIED %s N=%d d=%d qdeg=%d Fdeg=%d bad=0\n",
                        path.c_str(), W.N, W.d, dq, dF);
        } else {
            ++fail;
            std::printf("REJECTED %s reason=%s bad=%llu\n",
                        path.c_str(), why.c_str(), (unsigned long long)bad);
        }
        std::string why2;
        int dq2 = 0, dF2 = 0;
        u64 bad2 = 0;
        bool tok = verify_one(W, true, why2, dq2, dF2, bad2);
        if (!tok) {
            ++tamper_rejected;
            std::printf("TAMPER_REJECTED %s reason=%s\n", path.c_str(), why2.c_str());
        } else {
            ++fail;
            std::printf("TAMPER_NOT_REJECTED %s\n", path.c_str());
        }
    }

    if (bbr_sanity()) std::printf("BBR_SANITY_OK\n");
    else {
        std::printf("BBR_SANITY_FAIL\n");
        ++fail;
    }

    std::printf("VERIFIED %d/%d\n", verified, (int)paths.size());
    std::printf("TAMPER_REJECTED %d/%d\n", tamper_rejected, (int)paths.size());
    std::printf("FAIL %d\n", fail);
    if (fail == 0 && verified == (int)paths.size()) std::printf("VERIFIED\n");
    return fail ? 1 : 0;
}
