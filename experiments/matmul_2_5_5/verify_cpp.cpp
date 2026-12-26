// Independent exact Z verifier for <2,5,5> bilinear schemes.
// Does not share code with verify_python.py.
//
// Indexing:
//   U 2x5 row-major (10), V 5x5 row-major (25), W 5x2 row-major (10).
//   Tensor: sum_{i,j,k} a_ij ⊗ b_jk ⊗ c_ki.
//
// Walks the 2500 Brent equations outermost (a,b,c) and, for each equation,
// sums U[r,a]*V[r,b]*W[r,c] over terms. Uses 64-bit integers.

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

static constexpr int NU = 10;
static constexpr int NV = 25;
static constexpr int NW = 10;
static constexpr int N = 2;
static constexpr int M = 5;
static constexpr int P = 5;

struct Scheme {
    std::vector<std::vector<long long>> U, V, W;
};

static long long parse_coeff(const std::string& tok) {
    auto slash = tok.find('/');
    if (slash == std::string::npos) return std::stoll(tok);
    long long num = std::stoll(tok.substr(0, slash));
    long long den = std::stoll(tok.substr(slash + 1));
    if (den == 0 || num % den != 0) throw std::runtime_error("non-integer coefficient " + tok);
    return num / den;
}

static std::vector<long long> parse_row_coeffs(const std::string& s, int expect) {
    std::istringstream in(s);
    std::vector<long long> out;
    std::string tok;
    while (in >> tok) out.push_back(parse_coeff(tok));
    if ((int)out.size() != expect) {
        throw std::runtime_error("expected " + std::to_string(expect) + " coefficients, got " +
                                 std::to_string(out.size()) + " in '" + s + "'");
    }
    return out;
}

static Scheme load_matmul_text(const std::string& path) {
    std::ifstream fh(path);
    if (!fh) throw std::runtime_error("cannot open " + path);
    Scheme S;
    std::string line;
    bool in_data = false;
    bool saw_data_key = false;
    std::vector<std::string> raw_lines;
    while (std::getline(fh, line)) raw_lines.push_back(line);

    auto consider = [&](const std::string& L) {
        if (L.find(';') == std::string::npos) return;
        std::string t = L;
        // split on ';'
        std::vector<std::string> parts;
        std::string cur;
        for (char ch : t) {
            if (ch == ';') {
                parts.push_back(cur);
                cur.clear();
            } else {
                cur.push_back(ch);
            }
        }
        parts.push_back(cur);
        if (parts.size() != 3) throw std::runtime_error("term without 3 matrices: " + L);
        S.U.push_back(parse_row_coeffs(parts[0], NU));
        S.V.push_back(parse_row_coeffs(parts[1], NV));
        S.W.push_back(parse_row_coeffs(parts[2], NW));
    };

    for (const auto& L : raw_lines) {
        auto pos = L.find("data:");
        if (pos != std::string::npos) {
            saw_data_key = true;
            in_data = true;
            std::string rest = L.substr(pos + 5);
            if (rest.find(';') != std::string::npos) consider(rest);
            continue;
        }
        if (in_data) {
            if (!L.empty() && (L[0] == ' ' || L[0] == '\t')) {
                consider(L);
                continue;
            }
            if (L.empty()) continue;
            break;
        }
    }
    if (!saw_data_key) {
        for (const auto& L : raw_lines) consider(L);
    }
    if (S.U.empty()) throw std::runtime_error("no terms parsed from " + path);
    return S;
}

static std::vector<long long> parse_json_array_line(const std::string& chunk) {
    std::vector<long long> out;
    std::string tok;
    for (char ch : chunk) {
        if ((ch >= '0' && ch <= '9') || ch == '-' || ch == '+') {
            tok.push_back(ch);
        } else if (!tok.empty()) {
            out.push_back(std::stoll(tok));
            tok.clear();
        }
    }
    if (!tok.empty()) out.push_back(std::stoll(tok));
    return out;
}

static Scheme load_json(const std::string& path) {
    std::ifstream fh(path);
    if (!fh) throw std::runtime_error("cannot open " + path);
    std::stringstream buf;
    buf << fh.rdbuf();
    std::string s = buf.str();
    Scheme S;
    auto extract_matrix = [&](const std::string& key) {
        std::vector<std::vector<long long>> rows;
        auto kpos = s.find("\"" + key + "\"");
        if (kpos == std::string::npos) throw std::runtime_error("missing key " + key);
        auto lb = s.find('[', kpos);
        if (lb == std::string::npos) throw std::runtime_error("bad json for " + key);
        int depth = 0;
        size_t i = lb;
        size_t row_start = std::string::npos;
        for (; i < s.size(); ++i) {
            if (s[i] == '[') {
                depth++;
                if (depth == 2) row_start = i + 1;
            } else if (s[i] == ']') {
                if (depth == 2 && row_start != std::string::npos) {
                    rows.push_back(parse_json_array_line(s.substr(row_start, i - row_start)));
                    row_start = std::string::npos;
                }
                depth--;
                if (depth == 0) break;
            }
        }
        return rows;
    };
    S.U = extract_matrix("U");
    S.V = extract_matrix("V");
    S.W = extract_matrix("W");
    if (S.U.size() != S.V.size() || S.U.size() != S.W.size())
        throw std::runtime_error("JSON U/V/W rank mismatch");
    for (size_t r = 0; r < S.U.size(); ++r) {
        if ((int)S.U[r].size() != NU || (int)S.V[r].size() != NV || (int)S.W[r].size() != NW)
            throw std::runtime_error("JSON term has wrong length");
    }
    return S;
}

static bool live_term(const std::vector<long long>& u, const std::vector<long long>& v,
                      const std::vector<long long>& w) {
    auto nz = [](const std::vector<long long>& x) {
        for (auto t : x)
            if (t != 0) return true;
        return false;
    };
    return nz(u) && nz(v) && nz(w);
}

static int expected(int a, int b, int c) {
    int i = a / M, j = a % M;
    int j2 = b / P, k = b % P;
    int k2 = c / N, i2 = c % N;
    return (j == j2 && k == k2 && i == i2) ? 1 : 0;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: verify_cpp scheme.{yml,txt,json}\n";
        return 2;
    }
    std::string path = argv[1];
    Scheme S;
    try {
        if (path.size() >= 5 && path.substr(path.size() - 5) == ".json")
            S = load_json(path);
        else
            S = load_matmul_text(path);
    } catch (const std::exception& e) {
        std::cerr << "parse error: " << e.what() << "\n";
        return 2;
    }

    int rank_live = 0;
    for (size_t r = 0; r < S.U.size(); ++r)
        if (live_term(S.U[r], S.V[r], S.W[r])) rank_live++;

    long long n_bad = 0;
    long long max_abs = 0;
    int samples = 0;
    // Outermost loop over the 2500 equations.
    for (int a = 0; a < NU; ++a) {
        for (int b = 0; b < NV; ++b) {
            for (int c = 0; c < NW; ++c) {
                long long got = 0;
                for (size_t r = 0; r < S.U.size(); ++r) {
                    if (!live_term(S.U[r], S.V[r], S.W[r])) continue;
                    got += S.U[r][a] * S.V[r][b] * S.W[r][c];
                }
                int exp = expected(a, b, c);
                long long diff = got - exp;
                if (diff != 0) {
                    n_bad++;
                    long long ad = diff < 0 ? -diff : diff;
                    if (ad > max_abs) max_abs = ad;
                    if (samples < 12) {
                        std::cerr << "disc a=" << a << " b=" << b << " c=" << c << " got=" << got
                                  << " expected=" << exp << "\n";
                        samples++;
                    }
                }
            }
        }
    }

    std::cout << "{\n"
              << "  \"path\": \"" << path << "\",\n"
              << "  \"rank_input\": " << S.U.size() << ",\n"
              << "  \"rank_live\": " << rank_live << ",\n"
              << "  \"brent_equations\": 2500,\n"
              << "  \"discrepancy_count\": " << n_bad << ",\n"
              << "  \"max_abs_discrepancy\": " << max_abs << ",\n"
              << "  \"ok\": " << (n_bad == 0 ? "true" : "false") << ",\n"
              << "  \"field\": \"Z\"\n"
              << "}\n";
    return n_bad == 0 ? 0 : 1;
}
