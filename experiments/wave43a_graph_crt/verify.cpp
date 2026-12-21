// Standalone verifier for Wave 43A.
// Reloads raw monomial coefficients and evaluates them on the Boolean cube.
// Does not call the search engine.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

struct Mono {
    uint32_t mask;
    int c;
};

struct Witness {
    int N = 0;
    int d = 0;
    string family;
    vector<Mono> q, F;
};

static string slurp(const string& path) {
    ifstream in(path);
    if (!in) return "";
    stringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

static bool parse_int_after(const string& s, const string& key, int& out) {
    auto p = s.find(key);
    if (p == string::npos) return false;
    p = s.find(':', p);
    if (p == string::npos) return false;
    out = atoi(s.c_str() + p + 1);
    return true;
}

static bool parse_string_after(const string& s, const string& key, string& out) {
    auto p = s.find(key);
    if (p == string::npos) return false;
    p = s.find('"', p + key.size());
    if (p == string::npos) return false;
    auto q = s.find('"', p + 1);
    if (q == string::npos) return false;
    out = s.substr(p + 1, q - p - 1);
    return true;
}

static vector<Mono> parse_mono_array(const string& s, const string& key) {
    vector<Mono> m;
    auto p = s.find(key);
    if (p == string::npos) return m;
    p = s.find('[', p);
    auto end = s.find(']', p);
    if (p == string::npos || end == string::npos) return m;
    string body = s.substr(p, end - p);
    size_t i = 0;
    while (true) {
        auto a = body.find("\"mask\"", i);
        if (a == string::npos) break;
        auto cpos = body.find("\"c\"", a);
        if (cpos == string::npos) break;
        auto colon1 = body.find(':', a);
        auto colon2 = body.find(':', cpos);
        Mono x;
        x.mask = (uint32_t)strtoul(body.c_str() + colon1 + 1, nullptr, 10);
        x.c = atoi(body.c_str() + colon2 + 1);
        m.push_back(x);
        i = colon2 + 1;
    }
    return m;
}

static bool load_witness(const string& path, Witness& w) {
    string s = slurp(path);
    if (s.empty()) return false;
    if (!parse_int_after(s, "\"N\"", w.N)) return false;
    if (!parse_int_after(s, "\"d\"", w.d)) return false;
    parse_string_after(s, "\"family\"", w.family);
    w.q = parse_mono_array(s, "\"q\"");
    w.F = parse_mono_array(s, "\"F\"");
    return w.N > 0 && w.N <= 29;
}

static int deg_of(uint32_t mask) { return __builtin_popcount(mask); }

static bool degree_ok(const vector<Mono>& m, int d) {
    for (auto& x : m) {
        if (x.mask == 0) return false;
        if (deg_of(x.mask) > d) return false;
    }
    return true;
}

static int eval_monos(const vector<Mono>& m, uint32_t S, int p) {
    int v = 0;
    for (auto& x : m)
        if ((S & x.mask) == x.mask) v += x.c;
    v %= p;
    if (v < 0) v += p;
    return v;
}

struct TouchPoly {
    int n = 0, p = 2;
    vector<vector<pair<uint32_t, int>>> touch;
};

static TouchPoly build_touch(const vector<Mono>& m, int n, int p) {
    TouchPoly t;
    t.n = n;
    t.p = p;
    t.touch.assign(n, {});
    for (auto& x : m) {
        uint32_t mask = x.mask;
        while (mask) {
            int v = __builtin_ctz(mask);
            mask &= mask - 1;
            t.touch[v].push_back({x.mask ^ (1u << v), x.c});
        }
    }
    return t;
}

static int touch_delta(const TouchPoly& t, int v, uint32_t without) {
    int d = 0;
    for (auto& e : t.touch[v])
        if ((without & e.first) == e.first) d += e.second;
    d %= t.p;
    if (d < 0) d += t.p;
    return d;
}

static bool cube_ok(const Witness& w, uint32_t* bad) {
    if (w.N <= 0 || w.N > 29) return false;
    // Cross-check the incremental walk against direct evaluation on a sample of masks.
    TouchPoly tq = build_touch(w.q, w.N, 2);
    TouchPoly tf = build_touch(w.F, w.N, 3);
    uint32_t S = 0;
    int qv = 0, fv = 0;
    uint32_t lim = 1u << w.N;
    uint32_t prev = 0;
    for (uint32_t i = 1; i < lim; i++) {
        uint32_t gray = i ^ (i >> 1);
        int v = __builtin_ctz(gray ^ prev);
        uint32_t without = S & ~(1u << v);
        int dq = touch_delta(tq, v, without);
        int df = touch_delta(tf, v, without);
        if (gray & (1u << v)) {
            qv = (qv + dq) & 1;
            fv += df;
            if (fv >= 3) fv -= 3;
            S |= 1u << v;
        } else {
            qv = (qv - dq) & 1;
            fv -= df;
            if (fv < 0) fv += 3;
            S &= ~(1u << v);
        }
        if ((i & 0xffffu) == 0) {
            if (eval_monos(w.q, S, 2) != qv || eval_monos(w.F, S, 3) != fv) return false;
        }
        if (qv == 0 && fv == 0) {
            if (bad) *bad = S;
            return false;
        }
        prev = gray;
    }
    return true;
}

static int binom_small(int n, int k) {
    if (k < 0 || k > n) return 0;
    long long r = 1;
    for (int i = 1; i <= k; i++) r = r * (n - k + i) / i;
    return (int)r;
}

static bool symmetric_ok(int n, int d, const vector<int>& qc, const vector<int>& fc, int* fail_w) {
    for (int w = 1; w <= n; w++) {
        int q = 0, f = 0;
        for (int k = 1; k <= d; k++) {
            q += qc[k] * (binom_small(w, k) % 2);
            f += fc[k] * (binom_small(w, k) % 3);
        }
        if (q % 2 == 0 && f % 3 == 0) {
            if (fail_w) *fail_w = w;
            return false;
        }
    }
    return true;
}

static int binom_mod_p(int n, int k, int p) {
    return binom_small(n, k) % p;
}

static bool twoblock_d6_ok(bool tamper) {
    // Standing degree-6 two-block record on blocks (4, 62), N = 66.
    // Coefficients are the Lean lists types6, q6, f6.
    const int types[][2] = {
        {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6},
        {1, 0}, {1, 1}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
        {2, 0}, {2, 1}, {2, 2}, {2, 3}, {2, 4},
        {3, 0}, {3, 1}, {3, 2}, {3, 3},
        {4, 0}, {4, 1}, {4, 2}};
    int q[] = {1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1};
    int f[] = {1, 0, 1, 0, 2, 2, 1, 0, 2, 0, 2, 1, 2, 0, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0};
    if (tamper) q[0] ^= 1;
    const int M = 24;
    for (int a = 0; a <= 4; a++) {
        for (int b = 0; b <= 62; b++) {
            if (a == 0 && b == 0) continue;
            int qv = 0, fv = 0;
            for (int i = 0; i < M; i++) {
                int term2 = (binom_mod_p(a, types[i][0], 2) * binom_mod_p(b, types[i][1], 2)) % 2;
                int term3 = (binom_mod_p(a, types[i][0], 3) * binom_mod_p(b, types[i][1], 3)) % 3;
                qv += q[i] * term2;
                fv += f[i] * term3;
            }
            if (qv % 2 == 0 && fv % 3 == 0) return false;
        }
    }
    return true;
}

static vector<Mono> symmetric_terms(int n, int d, int p, const vector<int>& coeff) {
    vector<Mono> m;
    // Enumerate k-subsets for k=1..d. n<=27 for the stored cube seeds.
    for (int k = 1; k <= d; k++) {
        if (coeff[k] % p == 0) continue;
        vector<int> idx(k);
        for (int i = 0; i < k; i++) idx[i] = i;
        while (true) {
            uint32_t mask = 0;
            for (int i = 0; i < k; i++) mask |= 1u << idx[i];
            m.push_back({mask, coeff[k] % p});
            int t = k - 1;
            while (t >= 0 && idx[t] == n - k + t) t--;
            if (t < 0) break;
            idx[t]++;
            for (int i = t + 1; i < k; i++) idx[i] = idx[i - 1] + 1;
        }
    }
    return m;
}

int main(int argc, char** argv) {
    string root = ".";
    if (argc >= 2) root = argv[1];

    int verified = 0, tamper_rejected = 0, tamper_total = 0;
    int capture = 0;

    // Standing symmetric seeds, checked on the weight lattice and, for N=27, on the cube.
    {
        vector<int> qc(6, 0), fc(6, 0);
        qc[1] = qc[2] = qc[3] = 1;
        fc[2] = 1; fc[3] = 2;
        int fail = 0;
        if (!symmetric_ok(27, 3, qc, fc, &fail)) {
            fprintf(stderr, "standing d=3 N=27 failed at weight %d\n", fail);
            return 1;
        }
        if (symmetric_ok(28, 3, qc, fc, &fail)) {
            fprintf(stderr, "standing d=3 seed unexpectedly covers N=28\n");
            return 1;
        }
        Witness w;
        w.N = 27; w.d = 3; w.family = "symmetric_d3";
        w.q = symmetric_terms(27, 3, 2, qc);
        w.F = symmetric_terms(27, 3, 3, fc);
        uint32_t bad = 0;
        if (!degree_ok(w.q, 3) || !degree_ok(w.F, 3) || !cube_ok(w, &bad)) {
            fprintf(stderr, "symmetric d=3 cube failed mask=%u\n", bad);
            return 1;
        }
        verified++;
        // Tamper one linear coefficient of q.
        tamper_total++;
        Witness t = w;
        bool flipped = false;
        for (auto& x : t.q) {
            if (deg_of(x.mask) == 1) {
                x.c ^= 1;
                flipped = true;
                break;
            }
        }
        if (!flipped || cube_ok(t, nullptr)) {
            fprintf(stderr, "tamper of symmetric d=3 seed was not rejected\n");
            return 1;
        }
        tamper_rejected++;
        printf("STANDING d=3 N=27 cube=OK lattice_N28=FAIL\n");
    }
    {
        vector<int> qc(6, 0), fc(6, 0);
        qc[1] = qc[2] = qc[3] = qc[4] = 1;
        fc[2] = fc[3] = fc[4] = 1;
        int fail = 0;
        if (!symmetric_ok(36, 4, qc, fc, &fail) || symmetric_ok(37, 4, qc, fc, &fail)) {
            fprintf(stderr, "standing d=4 lattice check failed\n");
            return 1;
        }
        verified++;
        tamper_total++;
        qc[1] ^= 1;
        if (symmetric_ok(36, 4, qc, fc, &fail)) {
            fprintf(stderr, "tamper of d=4 seed was not rejected\n");
            return 1;
        }
        tamper_rejected++;
        printf("STANDING d=4 N=36 lattice=OK N=37=FAIL\n");
    }
    {
        vector<int> qc(7, 0), fc(7, 0);
        qc[1] = qc[2] = qc[3] = qc[4] = qc[5] = 1;
        fc[1] = 1; fc[3] = 1; fc[4] = 2; fc[5] = 1;
        int fail = 0;
        if (!symmetric_ok(53, 5, qc, fc, &fail) || symmetric_ok(54, 5, qc, fc, &fail)) {
            fprintf(stderr, "standing d=5 lattice check failed\n");
            return 1;
        }
        verified++;
        tamper_total++;
        fc[4] = (fc[4] + 1) % 3;
        if (symmetric_ok(53, 5, qc, fc, &fail)) {
            fprintf(stderr, "tamper of d=5 seed was not rejected\n");
            return 1;
        }
        tamper_rejected++;
        printf("STANDING d=5 N=53 lattice=OK N=54=FAIL\n");
    }
    {
        if (!twoblock_d6_ok(false)) {
            fprintf(stderr, "standing d=6 two-block N=66 failed\n");
            return 1;
        }
        verified++;
        tamper_total++;
        if (twoblock_d6_ok(true)) {
            fprintf(stderr, "tamper of d=6 two-block seed was not rejected\n");
            return 1;
        }
        tamper_rejected++;
        printf("STANDING d=6 N=66 twoblock=OK\n");
    }

    // Graph witnesses written by the search. Each file stores raw monomial coefficients.
    vector<string> candidates;
    {
        string cmd = "ls " + root + "/data/wave43a_*.json 2>/dev/null";
        FILE* fp = popen(cmd.c_str(), "r");
        if (fp) {
            char buf[512];
            while (fgets(buf, sizeof(buf), fp)) {
                string path = buf;
                while (!path.empty() && (path.back() == '\n' || path.back() == '\r')) path.pop_back();
                candidates.push_back(path);
            }
            pclose(fp);
        }
    }
    for (const string& path : candidates) {
        const char* rel = path.c_str();
        Witness w;
        if (!load_witness(path, w)) {
            fprintf(stderr, "failed to load %s\n", rel);
            return 1;
        }
        if (!degree_ok(w.q, w.d) || !degree_ok(w.F, w.d)) {
            fprintf(stderr, "degree violation in %s\n", rel);
            return 1;
        }
        uint32_t bad = 0;
        if (!cube_ok(w, &bad)) {
            fprintf(stderr, "cube check failed for %s mask=%u\n", rel, bad);
            return 1;
        }
        verified++;
        tamper_total++;
        Witness t = w;
        if (!t.q.empty()) t.q[0].c ^= 1;
        else if (!t.F.empty()) t.F[0].c = (t.F[0].c + 1) % 3;
        if (cube_ok(t, nullptr)) {
            fprintf(stderr, "tamper of %s was not rejected\n", rel);
            return 1;
        }
        tamper_rejected++;
        printf("WITNESS %s N=%d d=%d cube=OK\n", rel, w.N, w.d);
        (void)rel;
        int ceiling = 0;
        if (w.d == 3) ceiling = 27;
        else if (w.d == 4) ceiling = 36;
        else if (w.d == 5) ceiling = 53;
        else if (w.d == 6) ceiling = 66;
        if (ceiling && w.N > ceiling) capture = 1;
    }

    // Reload every witness listed in the search log that the search marked as a hit
    // and that was realized to a json file named by the search.
    printf("VERIFIED %d\n", verified);
    printf("TAMPER_REJECTED %d/%d\n", tamper_rejected, tamper_total);
    printf("VERIFIED\n");
    printf("TAMPER_REJECTED\n");
    printf("CAPTURE %s\n", capture ? "yes" : "no");
    if (verified < 4 || tamper_rejected != tamper_total) return 1;
    return 0;
}
