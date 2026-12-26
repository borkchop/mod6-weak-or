// Koszul-flattening lower bounds for compressed GF(2) cores.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using u64 = uint64_t;

static int comb(int n, int k) {
    if (k < 0 || k > n) return 0;
    if (k > n - k) k = n - k;
    long long r = 1;
    for (int i = 1; i <= k; ++i) r = r * (n - k + i) / i;
    return (int)r;
}

static std::vector<std::vector<int>> subsets(int n, int p) {
    std::vector<std::vector<int>> out;
    std::vector<int> cur;
    std::function<void(int)> rec = [&](int start) {
        if ((int)cur.size() == p) {
            out.push_back(cur);
            return;
        }
        for (int i = start; i < n; ++i) {
            cur.push_back(i);
            rec(i + 1);
            cur.pop_back();
        }
    };
    rec(0);
    return out;
}

struct Bits {
    std::vector<u64> w;
    explicit Bits(int nbits = 0) : w((nbits + 63) / 64, 0) {}
    void flip_bit(int i) { w[i >> 6] ^= 1ULL << (i & 63); }
    bool zero() const {
        for (u64 x : w) if (x) return false;
        return true;
    }
    int msb() const {
        for (int i = (int)w.size() - 1; i >= 0; --i) {
            if (w[i]) return i * 64 + 63 - __builtin_clzll(w[i]);
        }
        return -1;
    }
    void bit_xor(const Bits& o) {
        for (size_t i = 0; i < w.size(); ++i) w[i] ^= o.w[i];
    }
};

static int rank_rows(std::vector<Bits> rows) {
    int rank = 0;
    // Gaussian elimination using msb pivots.
    std::vector<Bits> basis;
    std::vector<int> piv;
    for (auto row : rows) {
        for (size_t i = 0; i < basis.size(); ++i) {
            int b = piv[i];
            if ((row.w[b >> 6] >> (b & 63)) & 1ULL) row.bit_xor(basis[i]);
        }
        int b = row.msb();
        if (b >= 0) {
            basis.push_back(row);
            piv.push_back(b);
            ++rank;
        }
    }
    return rank;
}

static int koszul_rank(const std::vector<uint8_t>& T, int nA, int nB, int nC, int p) {
    auto Sp = subsets(nA, p);
    auto Sp1 = subsets(nA, p + 1);
    auto key = [](const std::vector<int>& S) {
        int m = 0;
        for (int x : S) m |= 1 << x;
        return m;
    };
    std::vector<int> index1(1 << nA, -1);
    for (int i = 0; i < (int)Sp1.size(); ++i) index1[key(Sp1[i])] = i;
    int ncols = (int)Sp1.size() * nC;
    std::vector<Bits> rows;
    rows.reserve(Sp.size() * nB);
    for (const auto& S : Sp) {
        int mask = key(S);
        for (int b = 0; b < nB; ++b) {
            Bits row(ncols);
            for (int a = 0; a < nA; ++a) {
                if (mask & (1 << a)) continue;
                int id = index1[mask | (1 << a)];
                for (int c = 0; c < nC; ++c) {
                    if (T[(a * nB + b) * nC + c]) row.flip_bit(id * nC + c);
                }
            }
            rows.push_back(std::move(row));
        }
    }
    return rank_rows(std::move(rows));
}

static void permute_mode(const std::vector<uint8_t>& in, int nU, int nV, int nW, int mode,
                         std::vector<uint8_t>& out, int& nA, int& nB, int& nC) {
    if (mode == 0) {
        nA = nU; nB = nV; nC = nW;
        out = in;
        return;
    }
    if (mode == 1) {
        nA = nV; nB = nU; nC = nW;
        out.assign(nU * nV * nW, 0);
        for (int a = 0; a < nU; ++a)
            for (int b = 0; b < nV; ++b)
                for (int c = 0; c < nW; ++c)
                    out[(b * nB + a) * nC + c] = in[(a * nV + b) * nW + c];
        return;
    }
    nA = nW; nB = nU; nC = nV;
    out.assign(nU * nV * nW, 0);
    for (int a = 0; a < nU; ++a)
        for (int b = 0; b < nV; ++b)
            for (int c = 0; c < nW; ++c)
                out[(c * nB + a) * nC + b] = in[(a * nV + b) * nW + c];
}

static int koszul_lb(const std::vector<uint8_t>& core, int nU, int nV, int nW) {
    int best = 0;
    for (int mode = 0; mode < 3; ++mode) {
        std::vector<uint8_t> T;
        int nA, nB, nC;
        permute_mode(core, nU, nV, nW, mode, T, nA, nB, nC);
        for (int p = 0; p < nA - 1; ++p) {
            int kr = koszul_rank(T, nA, nB, nC, p);
            int den = comb(nA - 1, p);
            if (den <= 0) continue;
            int lb = (kr + den - 1) / den;
            if (lb > best) best = lb;
        }
    }
    return best;
}

static std::vector<uint8_t> parse_hex(const std::string& hex, int nbits) {
    std::vector<uint8_t> bits(nbits, 0);
    int n = 0;
    for (char ch : hex) {
        int v = (ch >= '0' && ch <= '9') ? ch - '0' : (ch >= 'a' && ch <= 'f') ? ch - 'a' + 10 : ch - 'A' + 10;
        for (int t = 0; t < 4 && n < nbits; ++t) bits[n++] = (v >> t) & 1;
    }
    return bits;
}

// Minimal JSON field extractors for our own mined jsonl.
static bool extract_int(const std::string& s, const std::string& key, int& out) {
    auto p = s.find("\"" + key + "\":");
    if (p == std::string::npos) return false;
    out = std::atoi(s.c_str() + p + key.size() + 3);
    return true;
}
static bool extract_str(const std::string& s, const std::string& key, std::string& out) {
    auto p = s.find("\"" + key + "\":\"");
    if (p == std::string::npos) return false;
    p += key.size() + 4;
    auto q = s.find('"', p);
    out = s.substr(p, q - p);
    return true;
}

int main(int argc, char** argv) {
    std::string in_path = "cores/mined_cores.jsonl";
    std::string out_path = "logs/koszul_bounds.jsonl";
    if (argc > 1) in_path = argv[1];
    if (argc > 2) out_path = argv[2];

    // Self-test: a rank-1 tensor has Koszul lower bound 1.
    {
        std::vector<uint8_t> T(3 * 3 * 3, 0);
        // e0 ⊗ e0 ⊗ e0
        T[(0 * 3 + 0) * 3 + 0] = 1;
        int lb = koszul_lb(T, 3, 3, 3);
        if (lb != 1) {
            std::cerr << "koszul selftest rank1 failed lb=" << lb << "\n";
            return 1;
        }
        // three independent diagonal terms, rank 3
        std::fill(T.begin(), T.end(), 0);
        T[(0 * 3 + 0) * 3 + 0] = 1;
        T[(1 * 3 + 1) * 3 + 1] = 1;
        T[(2 * 3 + 2) * 3 + 2] = 1;
        lb = koszul_lb(T, 3, 3, 3);
        if (lb < 3) {
            std::cerr << "koszul selftest rank3 failed lb=" << lb << "\n";
            return 1;
        }
        std::cerr << "koszul selftest ok rank3_lb=" << lb << "\n";
    }

    std::ifstream in(in_path);
    std::ofstream out(out_path);
    std::string line;
    int n = 0, proved = 0;
    int hist[32] = {};
    while (std::getline(in, line)) {
        if (line.empty()) continue;
        int k, rU, rV, rW;
        std::string hex, scheme;
        extract_int(line, "k", k);
        extract_int(line, "rU", rU);
        extract_int(line, "rV", rV);
        extract_int(line, "rW", rW);
        extract_str(line, "core", hex);
        extract_str(line, "scheme", scheme);
        auto bits = parse_hex(hex, rU * rV * rW);
        int lb = koszul_lb(bits, rU, rV, rW);
        if (lb >= 0 && lb < 32) hist[lb]++;
        bool cannot_drop = lb >= k;
        if (cannot_drop) ++proved;
        out << "{\"scheme\":\"" << scheme << "\",\"k\":" << k
            << ",\"rU\":" << rU << ",\"rV\":" << rV << ",\"rW\":" << rW
            << ",\"koszul_lb\":" << lb
            << ",\"cannot_drop\":" << (cannot_drop ? "true" : "false") << "}\n";
        ++n;
    }
    std::cerr << "koszul cores=" << n << " cannot_drop=" << proved << "\n";
    for (int i = 0; i < 32; ++i) if (hist[i]) std::cerr << "  lb " << i << ": " << hist[i] << "\n";
    return 0;
}
