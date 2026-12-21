// Independent verifier for mod-6 weak-OR pairs.
// Evaluation uses a zeta transform written separately from the search units.
// Direct subset summation is retained only as a spot-check of the transform.
//
// Compile: g++ -O3 -std=c++17 -o /tmp/wave38e_verify experiments/wave38e/verify.cpp
//
// Prints VERIFIED, TAMPER_REJECTED, and WITNESS_CAPTURED yes/no.

#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

static int popcnt(uint64_t x) { return __builtin_popcountll(x); }

static int binom_mod(int n, int k, int p) {
    if (k < 0 || n < 0 || k > n) return 0;
    int res = 1;
    while (n || k) {
        int ni = n % p, ki = k % p;
        if (ki > ni) return 0;
        int num = 1, den = 1;
        for (int i = 0; i < ki; ++i) {
            num = num * (ni - i) % p;
            den = den * (i + 1) % p;
        }
        int inv = 1;
        for (int e = p - 2, b = den % p; e; e >>= 1) {
            if (e & 1) inv = inv * b % p;
            b = b * b % p;
        }
        res = res * (num % p) % p * inv % p;
        n /= p;
        k /= p;
    }
    return res;
}

static int eval_f2_direct(uint64_t x, const vector<uint8_t> &coeff) {
    int acc = 0;
    uint64_t sub = x;
    while (true) {
        acc ^= coeff[sub];
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
    return acc & 1;
}

static int eval_f3_direct(uint64_t x, const vector<uint8_t> &coeff) {
    int acc = 0;
    uint64_t sub = x;
    while (true) {
        acc += coeff[sub];
        if (sub == 0) break;
        sub = (sub - 1) & x;
    }
    return acc % 3;
}

static void zeta_f2(int N, vector<uint8_t> &a) {
    uint32_t lim = 1u << N;
    for (int i = 0; i < N; ++i) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < lim; ++m)
            if (m & bit) a[m] ^= a[m ^ bit];
    }
}

static void zeta_f3(int N, vector<uint8_t> &a) {
    uint32_t lim = 1u << N;
    for (int i = 0; i < N; ++i) {
        uint32_t bit = 1u << i;
        for (uint32_t m = 0; m < lim; ++m)
            if (m & bit) {
                uint8_t s = (uint8_t)(a[m] + a[m ^ bit]);
                a[m] = (uint8_t)(s >= 3 ? s - 3 : s);
            }
    }
}

static int max_degree(int N, const vector<uint8_t> &coeff) {
    int d = 0;
    uint64_t lim = 1ULL << N;
    for (uint64_t m = 0; m < lim; ++m)
        if (coeff[m]) d = max(d, popcnt(m));
    return d;
}

struct Scan {
    uint64_t bad = 0;
    uint64_t first_bad = 0;
    uint64_t checked = 0;
};

static Scan scan_cube_zeta(int N, vector<uint8_t> q, vector<uint8_t> F) {
    zeta_f2(N, q);
    zeta_f3(N, F);
    Scan s;
    uint64_t lim = 1ULL << N;
    for (uint64_t x = 1; x < lim; ++x) {
        ++s.checked;
        if ((q[x] & 1) == 0 && F[x] == 0) {
            if (s.bad == 0) s.first_bad = x;
            ++s.bad;
        }
    }
    return s;
}

static void fill_symmetric_d3(int N, vector<uint8_t> &q, vector<uint8_t> &F) {
    q.assign(1ULL << N, 0);
    F.assign(1ULL << N, 0);
    uint64_t lim = 1ULL << N;
    for (uint64_t m = 1; m < lim; ++m) {
        int w = popcnt(m);
        if (w >= 1 && w <= 3) q[m] = 1;
        if (w == 2) F[m] = 2;
        if (w == 3) F[m] = 1;
    }
}

static void fill_symmetric_d4(int N, vector<uint8_t> &q, vector<uint8_t> &F) {
    q.assign(1ULL << N, 0);
    F.assign(1ULL << N, 0);
    uint64_t lim = 1ULL << N;
    for (uint64_t m = 1; m < lim; ++m) {
        int w = popcnt(m);
        if (w >= 1 && w <= 4) q[m] = 1;
        if (w >= 2 && w <= 4) F[m] = 1;
    }
}

static int eval_sym_q_d3(int w) {
    int s = 0;
    for (int k = 1; k <= 3; ++k) s ^= binom_mod(w, k, 2);
    return s;
}
static int eval_sym_F_d3(int w) {
    return (2 * binom_mod(w, 2, 3) + binom_mod(w, 3, 3)) % 3;
}
static int eval_sym_q_d4(int w) {
    int s = 0;
    for (int k = 1; k <= 4; ++k) s ^= binom_mod(w, k, 2);
    return s;
}
static int eval_sym_F_d4(int w) {
    int s = 0;
    for (int k = 2; k <= 4; ++k) s += binom_mod(w, k, 3);
    return s % 3;
}

static bool weight_scan_d3(int N, int &fail_w) {
    for (int w = 1; w <= N; ++w) {
        if (eval_sym_q_d3(w) == 0 && eval_sym_F_d3(w) == 0) {
            fail_w = w;
            return false;
        }
    }
    return true;
}
static bool weight_scan_d4(int N, int &fail_w) {
    for (int w = 1; w <= N; ++w) {
        if (eval_sym_q_d4(w) == 0 && eval_sym_F_d4(w) == 0) {
            fail_w = w;
            return false;
        }
    }
    return true;
}

static bool load_witness(const string &path, int &N, int &d, vector<uint8_t> &q,
                         vector<uint8_t> &F) {
    ifstream in(path);
    if (!in) return false;
    string line;
    N = d = -1;
    vector<pair<uint64_t, int>> qe, Fe;
    while (getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        stringstream ss(line);
        string tag;
        ss >> tag;
        if (tag == "N") ss >> N;
        else if (tag == "d") ss >> d;
        else if (tag == "q") {
            uint64_t m;
            int c;
            ss >> m >> c;
            qe.push_back({m, c});
        } else if (tag == "F") {
            uint64_t m;
            int c;
            ss >> m >> c;
            Fe.push_back({m, c});
        }
    }
    if (N < 1 || N > 28 || d < 1) return false;
    q.assign(1ULL << N, 0);
    F.assign(1ULL << N, 0);
    for (auto [m, c] : qe) {
        if (m >= q.size() || (c != 0 && c != 1)) return false;
        q[m] = (uint8_t)c;
    }
    for (auto [m, c] : Fe) {
        if (m >= F.size() || c < 0 || c > 2) return false;
        F[m] = (uint8_t)c;
    }
    return true;
}

int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    int verified = 0, verified_need = 0;
    int tamper_ok = 0, tamper_need = 0;
    bool captured = false;

    auto expect = [&](bool cond, const char *msg) {
        ++verified_need;
        if (cond) ++verified;
        else cerr << "FAIL " << msg << "\n";
    };

    {
        int fw = -1;
        expect(weight_scan_d3(27, fw), "d3 N=27 weight scan");
        expect(!weight_scan_d3(28, fw) && fw == 28, "d3 N=28 weight failure at 28");
        expect(weight_scan_d4(36, fw), "d4 N=36 weight scan");
        expect(!weight_scan_d4(37, fw) && fw == 37, "d4 N=37 weight failure at 37");
    }

    {
        const int N = 27;
        vector<uint8_t> q, F;
        fill_symmetric_d3(N, q, F);
        expect(q[0] == 0 && F[0] == 0, "d3 seed constant term");
        expect(max_degree(N, q) <= 3 && max_degree(N, F) <= 3, "d3 seed degree");

        bool agree = true;
        for (uint64_t x = 0; x < (1ULL << N); x += 8191) {
            int w = popcnt(x);
            if (eval_f2_direct(x, q) != eval_sym_q_d3(w)) agree = false;
            if (eval_f3_direct(x, F) != eval_sym_F_d3(w)) agree = false;
        }
        expect(agree, "d3 direct vs weight formula");

        Scan s = scan_cube_zeta(N, q, F);
        expect(s.bad == 0 && s.checked == ((1ULL << N) - 1), "d3 N=27 full cube");

        ++tamper_need;
        vector<uint8_t> qt = q, Ft = F;
        qt[1] = 0; // drop the linear term on coordinate 0
        Scan t = scan_cube_zeta(N, qt, Ft);
        if (t.bad > 0) ++tamper_ok;
        else cerr << "FAIL tamper d3 linear drop not detected\n";
    }

    {
        const int N = 12;
        vector<uint8_t> q, F;
        fill_symmetric_d4(N, q, F);
        bool agree = true;
        for (uint64_t x = 0; x < (1ULL << N); ++x) {
            int w = popcnt(x);
            if (eval_f2_direct(x, q) != eval_sym_q_d4(w)) agree = false;
            if (eval_f3_direct(x, F) != eval_sym_F_d4(w)) agree = false;
        }
        expect(agree, "d4 direct vs weight formula");
        Scan s = scan_cube_zeta(N, q, F);
        expect(s.bad == 0, "d4 N=12 full cube restriction of the 36-seed");

        ++tamper_need;
        vector<uint8_t> Ft = F;
        Ft[3] = 0; // drop the pair {0,1}
        Scan t = scan_cube_zeta(N, q, Ft);
        if (t.bad > 0) ++tamper_ok;
        else cerr << "FAIL tamper d4 pair drop not detected\n";
    }

    string witness_path = "experiments/wave38e/witness.txt";
    if (argc >= 2) witness_path = argv[1];
    {
        ifstream probe(witness_path);
        if (probe) {
            int N = 0, d = 0;
            vector<uint8_t> q, F;
            if (!load_witness(witness_path, N, d, q, F)) {
                cerr << "FAIL witness file unreadable\n";
                ++verified_need;
            } else {
                bool ok = q[0] == 0 && F[0] == 0 && max_degree(N, q) <= d &&
                          max_degree(N, F) <= d;
                Scan s = scan_cube_zeta(N, q, F);
                ok = ok && s.bad == 0 && s.checked == ((1ULL << N) - 1);
                expect(ok, "captured witness full cube");
                if (ok && ((d == 3 && N >= 28) || (d == 4 && N >= 37))) captured = true;
                ++tamper_need;
                bool flipped = false;
                for (uint64_t m = 1; m < q.size(); ++m) {
                    if (q[m]) {
                        q[m] ^= 1;
                        flipped = true;
                        break;
                    }
                }
                if (!flipped) q[1] ^= 1;
                Scan t = scan_cube_zeta(N, q, F);
                if (t.bad > 0) ++tamper_ok;
                else cerr << "FAIL witness tamper not detected\n";
            }
        }
    }

    cout << "VERIFIED " << verified << "/" << verified_need << "\n";
    cout << "TAMPER_REJECTED " << tamper_ok << "/" << tamper_need << "\n";
    cout << "WITNESS_CAPTURED " << (captured ? "yes" : "no") << "\n";
    bool pass = verified == verified_need && tamper_ok == tamper_need && verified_need > 0;
    return pass ? 0 : 1;
}
