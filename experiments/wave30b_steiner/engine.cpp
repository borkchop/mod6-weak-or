/* Overlapping combinatorial-design incidence search for mod-6 weak-OR pairs.
 *
 * Builds q over F_2 and F over F_3 from Steiner, projective/affine, Paley
 * and circulant block systems, then optimises coefficients by simulated
 * annealing, WalkSAT-style flips, and F_2 CEGAR on the zeros of F.
 *
 * Build: g++ -O3 -march=native -fopenmp -o engine engine.cpp
 */
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <immintrin.h>
#include <numeric>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using u64 = uint64_t;
using Clock = std::chrono::steady_clock;

static double now_sec() {
    return std::chrono::duration<double>(Clock::now().time_since_epoch()).count();
}

static int popcnt(u64 x) { return __builtin_popcountll(x); }

struct Rng {
    u64 s;
    explicit Rng(u64 seed) : s(seed ? seed : 0x9E3779B97F4A7C15ULL) {}
    u64 next() {
        u64 x = s;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        s = x;
        return x * 0x2545F4914F6CDD1DULL;
    }
    int operator()(int n) { return n <= 0 ? 0 : (int)(next() % (u64)n); }
    double u01() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

struct Poly {
    int N = 0, d = 0, mod = 2;
    std::vector<u64> mon;
    std::vector<int> coeff; /* parallel to mon, nonzero */
    std::vector<std::vector<int>> inc; /* per variable */

    void init(int n, int deg, int m) {
        N = n;
        d = deg;
        mod = m;
        mon.clear();
        coeff.clear();
        inc.assign(N, {});
    }

    void rebuild_inc() {
        inc.assign(N, {});
        for (int i = 0; i < (int)mon.size(); i++) {
            u64 m = mon[i];
            for (int v = 0; v < N; v++)
                if (m & (1ULL << v)) inc[v].push_back(i);
        }
    }

    void set_term(u64 mask, int c) {
        if (!mask) return;
        c %= mod;
        if (c < 0) c += mod;
        for (int i = 0; i < (int)mon.size(); i++) {
            if (mon[i] == mask) {
                if (c == 0) {
                    mon[i] = mon.back();
                    coeff[i] = coeff.back();
                    mon.pop_back();
                    coeff.pop_back();
                } else {
                    coeff[i] = c;
                }
                return;
            }
        }
        if (c) {
            mon.push_back(mask);
            coeff.push_back(c);
        }
    }

    int get_term(u64 mask) const {
        for (int i = 0; i < (int)mon.size(); i++)
            if (mon[i] == mask) return coeff[i];
        return 0;
    }

    void add_term(u64 mask, int c) { set_term(mask, get_term(mask) + c); }

    int eval(u64 x) const {
        int s = 0;
        for (int i = 0; i < (int)mon.size(); i++) {
            if ((mon[i] & x) == mon[i]) {
                s += coeff[i];
                if (s >= mod) s -= mod;
                if (mod == 2) s &= 1;
            }
        }
        return mod == 2 ? (s & 1) : s;
    }

    int degree() const {
        int g = 0;
        for (auto m : mon) g = std::max(g, popcnt(m));
        return g;
    }
};

static void write_witness(const std::string &path, int N, int d, const Poly &q, const Poly &F) {
    std::ofstream out(path);
    out << "N " << N << " " << d << "\n";
    out << "q " << q.mon.size() << "\n";
    for (size_t i = 0; i < q.mon.size(); i++) {
        char buf[32];
        std::snprintf(buf, sizeof(buf), "%llx", (unsigned long long)q.mon[i]);
        out << buf << " " << q.coeff[i] << "\n";
    }
    out << "F " << F.mon.size() << "\n";
    for (size_t i = 0; i < F.mon.size(); i++) {
        char buf[32];
        std::snprintf(buf, sizeof(buf), "%llx", (unsigned long long)F.mon[i]);
        out << buf << " " << F.coeff[i] << "\n";
    }
}

/* Gray-code scan used only for small self-tests. */
static long long scan_gray(const Poly &q, const Poly &F, u64 *first_bad, double deadline) {
    const int N = q.N;
    Poly qq = q, ff = F;
    qq.rebuild_inc();
    ff.rebuild_inc();
    long long bad = 0;
    u64 wit = 0;
    u64 x = 0;
    int qv = 0, fv = 0;
    const u64 LIM = 1ULL << N;
    for (u64 g = 1; g < LIM; g++) {
        if ((g & 0xFFFFF) == 0 && now_sec() > deadline) return -2;
        int v = __builtin_ctzll(g);
        u64 bit = 1ULL << v;
        bool on = !(x & bit);
        x ^= bit;
        auto upd = [&](const Poly &p, int &val, bool f3) {
            for (int id : p.inc[v]) {
                u64 m = p.mon[id];
                if (on) {
                    if ((x & m) == m) val += p.coeff[id];
                } else {
                    if (((x | bit) & m) == m) val -= p.coeff[id];
                }
            }
            if (f3) {
                val %= 3;
                if (val < 0) val += 3;
            } else {
                val &= 1;
            }
        };
        upd(qq, qv, false);
        upd(ff, fv, true);
        if (qv == 0 && fv == 0) {
            if (bad == 0) wit = x;
            bad++;
        }
    }
    if (first_bad) *first_bad = wit;
    return bad;
}

/* Subset-zeta scan for N <= 28. */
static long long scan_zeta(const Poly &q, const Poly &F, u64 *first_bad, double deadline) {
    const int N = q.N;
    const u64 L = 1ULL << N;
    std::vector<uint8_t> qv(L, 0), fv(L, 0);
    for (size_t i = 0; i < q.mon.size(); i++) qv[q.mon[i]] ^= 1;
    for (size_t i = 0; i < F.mon.size(); i++) {
        int v = fv[F.mon[i]] + F.coeff[i];
        if (v >= 3) v -= 3;
        fv[F.mon[i]] = (uint8_t)v;
    }
    for (int i = 0; i < N; i++) {
        if (now_sec() > deadline) return -2;
        u64 bit = 1ULL << i;
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (long long m = 0; m < (long long)L; m++) {
            if ((u64)m & bit) {
                qv[m] ^= qv[m ^ bit];
                int t = (int)fv[m] + (int)fv[m ^ bit];
                if (t >= 3) t -= 3;
                fv[m] = (uint8_t)t;
            }
        }
    }
    long long bad = 0;
    u64 wit = 0;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        long long local = 0;
        u64 lw = 0;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (long long m = 1; m < (long long)L; m++) {
            if (!qv[m] && !fv[m]) {
                if (!local) lw = (u64)m;
                local++;
            }
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            if (local && (!bad || lw < wit)) wit = lw;
            bad += local;
        }
    }
    if (first_bad) *first_bad = wit;
    return bad;
}

/* Bitsliced zeta on 16-bit slices, OpenMP over outer assignments. */
static long long scan_slice(const Poly &q, const Poly &F, u64 *first_bad, double deadline) {
    const int N = q.N;
    const int K = 16;
    const int outer_bits = N - K;
    const u64 outer_lim = 1ULL << outer_bits;
    const u64 inner_mask = (1ULL << K) - 1;
    std::vector<uint32_t> qlo(q.mon.size()), qhi(q.mon.size()), flo(F.mon.size()), fhi(F.mon.size());
    std::vector<uint8_t> fc(F.mon.size());
    for (size_t i = 0; i < q.mon.size(); i++) {
        qlo[i] = (uint32_t)(q.mon[i] & inner_mask);
        qhi[i] = (uint32_t)(q.mon[i] >> K);
    }
    for (size_t i = 0; i < F.mon.size(); i++) {
        flo[i] = (uint32_t)(F.mon[i] & inner_mask);
        fhi[i] = (uint32_t)(F.mon[i] >> K);
        fc[i] = (uint8_t)F.coeff[i];
    }
    auto f2_zeta = [](u64 *a) {
        for (int i = 0; i < 6; i++) {
            u64 step = 1ULL << i;
            u64 hibit = 0;
            for (int b = 0; b < 64; b++)
                if (b & step) hibit |= 1ULL << b;
            for (int w = 0; w < 1024; w++) {
                u64 x = a[w];
                a[w] = x ^ ((x & ~hibit) << step);
            }
        }
        for (int i = 6; i < 16; i++) {
            int step = 1 << (i - 6);
            for (int w = 0; w < 1024; w++)
                if (w & step) a[w] ^= a[w ^ step];
        }
    };
    auto add_mod3 = [](u64 &a0, u64 &a1, u64 b0, u64 b1) {
        u64 x0 = a0, x1 = a1;
        u64 r1 = ((~x0 & ~x1) & (b0 & ~b1)) | ((x0 & ~x1) & (~b0 & ~b1)) | ((~x0 & x1) & (~b0 & b1));
        u64 r2 = ((~x0 & ~x1) & (~b0 & b1)) | ((~x0 & x1) & (~b0 & ~b1)) | ((x0 & ~x1) & (b0 & ~b1));
        a0 = r1;
        a1 = r2;
    };
    auto f3_zeta = [&](u64 *p0, u64 *p1) {
        for (int i = 0; i < 6; i++) {
            int step = 1 << i;
            u64 himask = 0;
            for (int b = 0; b < 64; b++)
                if (b & step) himask |= 1ULL << b;
            for (int w = 0; w < 1024; w++) {
                u64 b0 = (p0[w] << step) & himask;
                u64 b1 = (p1[w] << step) & himask;
                u64 a0 = p0[w] & himask;
                u64 a1 = p1[w] & himask;
                add_mod3(a0, a1, b0, b1);
                p0[w] = (p0[w] & ~himask) | (a0 & himask);
                p1[w] = (p1[w] & ~himask) | (a1 & himask);
            }
        }
        for (int i = 6; i < 16; i++) {
            int step = 1 << (i - 6);
            for (int w = 0; w < 1024; w++)
                if (w & step) add_mod3(p0[w], p1[w], p0[w ^ step], p1[w ^ step]);
        }
    };
    long long bad = 0;
    u64 wit = ~0ULL;
    bool timeout = false;
#ifdef _OPENMP
#pragma omp parallel
#endif
    {
        u64 qbits[1024], p0[1024], p1[1024];
        long long local = 0;
        u64 lw = ~0ULL;
#ifdef _OPENMP
#pragma omp for schedule(static)
#endif
        for (long long ou = 0; ou < (long long)outer_lim; ou++) {
            if (timeout) continue;
            if ((ou & 4095) == 0 && now_sec() > deadline) {
                timeout = true;
                continue;
            }
            std::memset(qbits, 0, sizeof(qbits));
            std::memset(p0, 0, sizeof(p0));
            std::memset(p1, 0, sizeof(p1));
            for (size_t i = 0; i < qhi.size(); i++)
                if ((qhi[i] & (uint32_t)ou) == qhi[i])
                    qbits[qlo[i] >> 6] ^= 1ULL << (qlo[i] & 63);
            for (size_t i = 0; i < fhi.size(); i++)
                if ((fhi[i] & (uint32_t)ou) == fhi[i]) {
                    uint32_t lo = flo[i];
                    int w = lo >> 6;
                    u64 bit = 1ULL << (lo & 63);
                    int v = (p0[w] & bit) ? 1 : (p1[w] & bit) ? 2 : 0;
                    v += fc[i];
                    if (v >= 3) v -= 3;
                    p0[w] &= ~bit;
                    p1[w] &= ~bit;
                    if (v == 1) p0[w] |= bit;
                    if (v == 2) p1[w] |= bit;
                }
            f2_zeta(qbits);
            f3_zeta(p0, p1);
            for (int w = 0; w < 1024; w++) {
                u64 bmask = ~qbits[w] & ~p0[w] & ~p1[w];
                if (ou == 0 && w == 0) bmask &= ~1ULL;
                if (!bmask) continue;
                local += __builtin_popcountll(bmask);
                if (lw == ~0ULL) {
                    int bit = __builtin_ctzll(bmask);
                    lw = ((u64)ou << K) | (u64)(w * 64 + bit);
                }
            }
        }
#ifdef _OPENMP
#pragma omp critical
#endif
        {
            bad += local;
            if (local && lw < wit) wit = lw;
        }
    }
    if (timeout) return -2;
    if (first_bad) *first_bad = (wit == ~0ULL ? 0 : wit);
    return bad;
}

static long long scan_full(const Poly &q, const Poly &F, u64 *first_bad, double deadline) {
    if (q.N <= 28) return scan_zeta(q, F, first_bad, deadline);
    return scan_slice(q, F, first_bad, deadline);
}

static long long sample_bad(const Poly &q, const Poly &F, int samples, Rng &rng, std::vector<u64> *badpts,
                            int cap) {
    long long bad = 0;
    u64 mask = (q.N == 64) ? ~0ULL : ((1ULL << q.N) - 1);
    if (badpts) badpts->clear();
    for (int i = 0; i < samples; i++) {
        u64 x = rng.next() & mask;
        if (!x) continue;
        if (q.eval(x) == 0 && F.eval(x) == 0) {
            bad++;
            if (badpts && (int)badpts->size() < cap) badpts->push_back(x);
        }
    }
    return bad;
}

/* ---------------- designs ---------------- */

static u64 bits_of(const std::vector<int> &vs) {
    u64 m = 0;
    for (int v : vs) m |= 1ULL << v;
    return m;
}

static std::vector<u64> sts_ag33() {
    /* STS(27) from affine geometry AG(3,3). Points F_3^3. */
    auto enc = [](int x, int y, int z) { return x + 3 * y + 9 * z; };
    std::unordered_set<u64> seen;
    std::vector<u64> blocks;
    for (int x = 0; x < 3; x++)
        for (int y = 0; y < 3; y++)
            for (int z = 0; z < 3; z++)
                for (int dx = 0; dx < 3; dx++)
                    for (int dy = 0; dy < 3; dy++)
                        for (int dz = 0; dz < 3; dz++) {
                            if (!dx && !dy && !dz) continue;
                            int a = enc(x, y, z);
                            int b = enc((x + dx) % 3, (y + dy) % 3, (z + dz) % 3);
                            int c = enc((x + 2 * dx) % 3, (y + 2 * dy) % 3, (z + 2 * dz) % 3);
                            u64 m = (1ULL << a) | (1ULL << b) | (1ULL << c);
                            if (seen.insert(m).second) blocks.push_back(m);
                        }
    return blocks;
}

static std::vector<u64> sts27_plus_apex(int N, Rng &rng) {
    auto base = sts_ag33();
    std::vector<u64> blocks = base;
    /* Overlap the apex with a 1-factorization-like set of triples. */
    int apex = 27;
    if (N <= apex) return blocks;
    std::vector<int> pts(27);
    std::iota(pts.begin(), pts.end(), 0);
    for (int t = 0; t < 40; t++) {
        int i = rng(27), j = rng(27);
        if (i == j) continue;
        blocks.push_back((1ULL << apex) | (1ULL << i) | (1ULL << j));
    }
    /* Extra overlapping: apex with each AG direction pair from origin-like stars. */
    for (int i = 0; i < 27; i++) {
        int j = (i + 1) % 27;
        blocks.push_back((1ULL << apex) | (1ULL << i) | (1ULL << j));
    }
    return blocks;
}

static bool is_prime(int n) {
    if (n < 2) return false;
    for (int d = 2; d * d <= n; d++)
        if (n % d == 0) return false;
    return true;
}

static int mod_pow(int a, int e, int p) {
    long long r = 1, x = a % p;
    while (e) {
        if (e & 1) r = r * x % p;
        x = x * x % p;
        e >>= 1;
    }
    return (int)r;
}

static bool is_qr(int a, int p) {
    a %= p;
    if (a < 0) a += p;
    if (a == 0) return false;
    return mod_pow(a, (p - 1) / 2, p) == 1;
}

static std::vector<u64> paley_triangles(int p, int N) {
    std::vector<u64> blocks;
    std::unordered_set<u64> seen;
    auto edge = [&](int i, int j) {
        if (i == j) return false;
        int d = (j - i) % p;
        if (d < 0) d += p;
        if (p % 4 == 3) {
            /* tournament: i -> j if d QR; triangle if cyclic */
            return is_qr(d, p);
        }
        return is_qr(d, p); /* undirected Paley graph */
    };
    int n = std::min(p, N);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++)
            if (i != j && edge(i, j))
                for (int k = 0; k < n; k++)
                    if (k != i && k != j && edge(j, k) && edge(k, i)) {
                        u64 m = (1ULL << i) | (1ULL << j) | (1ULL << k);
                        if (seen.insert(m).second) blocks.push_back(m);
                    }
    /* If N > p, attach extra points to Paley neighbourhoods. */
    for (int extra = p; extra < N; extra++) {
        for (int i = 0; i < p; i++) {
            int j = (i + 1) % p;
            blocks.push_back((1ULL << extra) | (1ULL << i) | (1ULL << j));
        }
    }
    return blocks;
}

static std::vector<u64> paley_4cliques(int p, int N) {
    std::vector<u64> blocks;
    std::unordered_set<u64> seen;
    int n = std::min(p, N);
    auto adj = [&](int i, int j) {
        int d = (j - i) % p;
        if (d < 0) d += p;
        return i != j && is_qr(d, p);
    };
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            if (adj(a, b))
                for (int c = b + 1; c < n; c++)
                    if (adj(a, c) && adj(b, c))
                        for (int d = c + 1; d < n; d++)
                            if (adj(a, d) && adj(b, d) && adj(c, d)) {
                                u64 m = (1ULL << a) | (1ULL << b) | (1ULL << c) | (1ULL << d);
                                if (seen.insert(m).second) blocks.push_back(m);
                            }
    for (int extra = p; extra < N; extra++) {
        for (int i = 0; i < std::min(p, 12); i++) {
            int j = (i + 1) % p, k = (i + 2) % p;
            blocks.push_back((1ULL << extra) | (1ULL << i) | (1ULL << j) | (1ULL << k));
        }
    }
    return blocks;
}

static std::vector<u64> pg32_lines() {
    /* PG(3,2): 15 points = nonzero vectors of F_2^4. Lines have 3 points. */
    std::vector<u64> blocks;
    std::unordered_set<u64> seen;
    for (int a = 1; a < 16; a++)
        for (int b = a + 1; b < 16; b++) {
            int c = a ^ b;
            if (c > b) {
                u64 m = (1ULL << (a - 1)) | (1ULL << (b - 1)) | (1ULL << (c - 1));
                if (seen.insert(m).second) blocks.push_back(m);
            }
        }
    return blocks;
}

static std::vector<u64> pg32_plus(int N, Rng &rng) {
    auto lines = pg32_lines();
    std::vector<u64> blocks = lines;
    for (int extra = 15; extra < N; extra++) {
        int i = rng(15), j = rng(15);
        if (i == j) j = (i + 1) % 15;
        blocks.push_back((1ULL << extra) | (1ULL << i) | (1ULL << j));
        /* overlap extra with a PG line */
        u64 L = lines[rng((int)lines.size())];
        int p0 = __builtin_ctzll(L);
        blocks.push_back((1ULL << extra) | (1ULL << p0) | (L & ~(1ULL << p0) ? 1ULL << __builtin_ctzll(L & (L - 1)) : 1ULL << ((p0 + 1) % 15)));
    }
    /* chain extras together */
    for (int extra = 15; extra + 1 < N; extra++) {
        blocks.push_back((1ULL << extra) | (1ULL << (extra + 1)) | (1ULL << (extra % 15)));
    }
    return blocks;
}

/* PG(2,q) for prime q: (q^3-1)/(q-1) points. */
static std::vector<std::array<int, 3>> pg2_points(int q) {
    std::vector<std::array<int, 3>> pts;
    for (int x = 0; x < q; x++)
        for (int y = 0; y < q; y++)
            for (int z = 0; z < q; z++) {
                if (!x && !y && !z) continue;
                /* normalize: first nonzero = 1 */
                int a = x, b = y, c = z;
                int inv = 1;
                if (a) {
                    inv = mod_pow(a, q - 2, q);
                } else if (b) {
                    inv = mod_pow(b, q - 2, q);
                } else {
                    inv = mod_pow(c, q - 2, q);
                }
                a = a * inv % q;
                b = b * inv % q;
                c = c * inv % q;
                std::array<int, 3> v{a, b, c};
                if (std::find(pts.begin(), pts.end(), v) == pts.end()) pts.push_back(v);
            }
    return pts;
}

static std::vector<u64> pg2_lines(int q, int N, int take) {
    auto pts = pg2_points(q);
    int P = (int)pts.size();
    std::vector<u64> lines;
    std::unordered_set<u64> seen;
    auto idx = [&](std::array<int, 3> v) {
        int a = v[0], b = v[1], c = v[2];
        int inv = 1;
        if (a) inv = mod_pow(a, q - 2, q);
        else if (b) inv = mod_pow(b, q - 2, q);
        else inv = mod_pow(c, q - 2, q);
        v = {a * inv % q, b * inv % q, c * inv % q};
        for (int i = 0; i < P; i++)
            if (pts[i] == v) return i;
        return -1;
    };
    for (int i = 0; i < P; i++)
        for (int j = i + 1; j < P; j++) {
            std::vector<int> line;
            /* points spanned by pts[i], pts[j] */
            for (int s = 0; s < q; s++)
                for (int t = 0; t < q; t++) {
                    if (!s && !t) continue;
                    std::array<int, 3> v{(s * pts[i][0] + t * pts[j][0]) % q,
                                         (s * pts[i][1] + t * pts[j][1]) % q,
                                         (s * pts[i][2] + t * pts[j][2]) % q};
                    int id = idx(v);
                    if (id >= 0 && std::find(line.begin(), line.end(), id) == line.end())
                        line.push_back(id);
                }
            if ((int)line.size() != q + 1) continue;
            /* emit `take`-subsets of the line as overlapping blocks */
            int L = (int)line.size();
            std::vector<int> id = line;
            std::sort(id.begin(), id.end());
            if (take == 3 && L >= 3) {
                for (int a = 0; a < L; a++)
                    for (int b = a + 1; b < L; b++)
                        for (int c = b + 1; c < L; c++) {
                            if (id[c] >= N) continue;
                            u64 m = (1ULL << id[a]) | (1ULL << id[b]) | (1ULL << id[c]);
                            if (id[a] < N && seen.insert(m).second) lines.push_back(m);
                        }
            } else if (take == 4 && L >= 4) {
                for (int a = 0; a < L; a++)
                    for (int b = a + 1; b < L; b++)
                        for (int c = b + 1; c < L; c++)
                            for (int d = c + 1; d < L; d++) {
                                if (id[d] >= N) continue;
                                u64 m = (1ULL << id[a]) | (1ULL << id[b]) | (1ULL << id[c]) |
                                        (1ULL << id[d]);
                                if (seen.insert(m).second) lines.push_back(m);
                            }
            }
        }
    return lines;
}

static std::vector<u64> ag25_plus(int N, int take) {
    /* AG(2,5): 25 points, lines of 5. */
    std::vector<u64> blocks;
    std::unordered_set<u64> seen;
    auto enc = [](int x, int y) { return x + 5 * y; };
    for (int x = 0; x < 5; x++)
        for (int y = 0; y < 5; y++)
            for (int dx = 0; dx < 5; dx++)
                for (int dy = 0; dy < 5; dy++) {
                    if (!dx && !dy) continue;
                    std::vector<int> line;
                    for (int t = 0; t < 5; t++)
                        line.push_back(enc((x + t * dx) % 5, (y + t * dy) % 5));
                    std::sort(line.begin(), line.end());
                    line.erase(std::unique(line.begin(), line.end()), line.end());
                    if ((int)line.size() != 5) continue;
                    int L = 5;
                    if (take == 3) {
                        for (int a = 0; a < L; a++)
                            for (int b = a + 1; b < L; b++)
                                for (int c = b + 1; c < L; c++) {
                                    u64 m = (1ULL << line[a]) | (1ULL << line[b]) | (1ULL << line[c]);
                                    if (seen.insert(m).second) blocks.push_back(m);
                                }
                    } else {
                        for (int a = 0; a < L; a++)
                            for (int b = a + 1; b < L; b++)
                                for (int c = b + 1; c < L; c++)
                                    for (int d = c + 1; d < L; d++) {
                                        u64 m = (1ULL << line[a]) | (1ULL << line[b]) |
                                                (1ULL << line[c]) | (1ULL << line[d]);
                                        if (seen.insert(m).second) blocks.push_back(m);
                                    }
                    }
                }
    for (int extra = 25; extra < N; extra++) {
        for (int i = 0; i < 25; i += 2) {
            int j = (i + 5) % 25;
            if (take == 3)
                blocks.push_back((1ULL << extra) | (1ULL << i) | (1ULL << j));
            else
                blocks.push_back((1ULL << extra) | (1ULL << i) | (1ULL << j) | (1ULL << ((i + 1) % 25)));
        }
    }
    return blocks;
}

static std::vector<u64> sqs32_puncture(int N) {
    /* SQS(32) from AG(5,2): 4-sets that sum to 0. Puncture down to N. */
    std::vector<u64> blocks;
    int V = 32;
    for (int a = 0; a < V; a++)
        for (int b = a + 1; b < V; b++)
            for (int c = b + 1; c < V; c++) {
                int d = a ^ b ^ c;
                if (d > c && d < V) {
                    if (a < N && b < N && c < N && d < N)
                        blocks.push_back((1ULL << a) | (1ULL << b) | (1ULL << c) | (1ULL << d));
                }
            }
    return blocks;
}

static std::vector<u64> circulant_blocks(int N, int k, const std::vector<int> &diffs) {
    std::vector<u64> blocks;
    std::unordered_set<u64> seen;
    for (int s = 0; s < N; s++) {
        u64 m = 1ULL << s;
        int cur = s;
        bool ok = true;
        for (int d : diffs) {
            cur = (cur + d) % N;
            if (m & (1ULL << cur)) {
                ok = false;
                break;
            }
            m |= 1ULL << cur;
        }
        if (ok && popcnt(m) == k && seen.insert(m).second) blocks.push_back(m);
    }
    return blocks;
}

static std::vector<u64> union_blocks(const std::vector<u64> &A, const std::vector<u64> &B) {
    std::unordered_set<u64> s(A.begin(), A.end());
    std::vector<u64> out = A;
    for (auto m : B)
        if (s.insert(m).second) out.push_back(m);
    return out;
}

static std::vector<u64> permute_blocks(const std::vector<u64> &B, const std::vector<int> &pi, int N) {
    std::vector<u64> out;
    for (auto m : B) {
        u64 r = 0;
        for (int v = 0; v < N; v++)
            if (m & (1ULL << v)) r |= 1ULL << pi[v];
        out.push_back(r);
    }
    return out;
}

static void fill_symmetric(Poly &q, Poly &F, int N, int d, const std::vector<int> &qc,
                           const std::vector<int> &fc) {
    q.init(N, d, 2);
    F.init(N, d, 3);
    std::vector<int> idx(d);
    std::function<void(int, int, int)> rec = [&](int k, int start, int filled) {
        if (filled == k) {
            u64 m = 0;
            for (int t = 0; t < k; t++) m |= 1ULL << idx[t];
            if (qc[k - 1]) q.set_term(m, qc[k - 1]);
            if (fc[k - 1]) F.set_term(m, fc[k - 1]);
            return;
        }
        for (int v = start; v <= N - (k - filled); v++) {
            idx[filled] = v;
            rec(k, v + 1, filled + 1);
        }
    };
    for (int k = 1; k <= d; k++) rec(k, 0, 0);
}

static void incidence_poly(Poly &p, const std::vector<u64> &blocks, Rng &rng, int mode) {
    /* mode 0: all coeff 1; 1: random nonzero; 2: random including zero */
    for (auto m : blocks) {
        int c;
        if (mode == 0) c = 1;
        else if (mode == 1) c = 1 + rng(p.mod - 1);
        else c = rng(p.mod);
        if (c) p.add_term(m, c);
    }
}

static void add_all_low(Poly &p, int maxk, int mode, Rng &rng) {
    std::vector<int> idx(maxk);
    std::function<void(int, int, int)> rec = [&](int k, int start, int filled) {
        if (filled == k) {
            u64 m = 0;
            for (int t = 0; t < k; t++) m |= 1ULL << idx[t];
            int c = (mode == 0) ? 1 : rng(p.mod);
            if (c) p.add_term(m, c);
            return;
        }
        for (int v = start; v <= p.N - (k - filled); v++) {
            idx[filled] = v;
            rec(k, v + 1, filled + 1);
        }
    };
    for (int k = 1; k <= maxk && k <= p.d; k++) rec(k, 0, 0);
}

/* Collect monomials of degree <= d. */
static std::vector<u64> all_monomials(int N, int d) {
    std::vector<u64> out;
    std::vector<int> idx(d);
    std::function<void(int, int, int)> rec = [&](int k, int start, int filled) {
        if (filled == k) {
            u64 m = 0;
            for (int t = 0; t < k; t++) m |= 1ULL << idx[t];
            out.push_back(m);
            return;
        }
        for (int v = start; v <= N - (k - filled); v++) {
            idx[filled] = v;
            rec(k, v + 1, filled + 1);
        }
    };
    for (int k = 1; k <= d; k++) rec(k, 0, 0);
    return out;
}

/* Bit-packed F2 Gaussian elimination: solve A x = 1 on given points.
 * Columns = monomials. Returns true if consistent; fills q. */
static bool cegar_solve_q(int N, int d, const Poly &F, const std::vector<u64> &pts,
                          const std::vector<u64> &cols, Poly &q_out) {
    const int C = (int)cols.size();
    const int W = (C + 63) >> 6;
    std::vector<std::vector<u64>> rows;
    std::vector<uint8_t> rhs;
    rows.reserve(pts.size());
    for (u64 x : pts) {
        if (!x) continue;
        if (F.eval(x) != 0) continue;
        std::vector<u64> row(W, 0);
        for (int j = 0; j < C; j++)
            if ((cols[j] & x) == cols[j]) row[j >> 6] |= 1ULL << (j & 63);
        rows.push_back(std::move(row));
        rhs.push_back(1);
    }
    if (rows.empty()) {
        q_out.init(N, d, 2);
        return true;
    }
    int R = (int)rows.size();
    int rank = 0;
    std::vector<int> pivot_col(R, -1);
    std::vector<int> where(C, -1);
    for (int col = 0; col < C && rank < R; col++) {
        int sel = -1;
        for (int i = rank; i < R; i++)
            if ((rows[i][col >> 6] >> (col & 63)) & 1ULL) {
                sel = i;
                break;
            }
        if (sel < 0) continue;
        std::swap(rows[sel], rows[rank]);
        std::swap(rhs[sel], rhs[rank]);
        for (int i = 0; i < R; i++) {
            if (i == rank) continue;
            if ((rows[i][col >> 6] >> (col & 63)) & 1ULL) {
                for (int w = 0; w < W; w++) rows[i][w] ^= rows[rank][w];
                rhs[i] ^= rhs[rank];
            }
        }
        where[col] = rank;
        pivot_col[rank] = col;
        rank++;
    }
    for (int i = rank; i < R; i++)
        if (rhs[i]) return false;
    q_out.init(N, d, 2);
    for (int i = 0; i < rank; i++) {
        if (rhs[i] && pivot_col[i] >= 0) q_out.set_term(cols[pivot_col[i]], 1);
    }
    return true;
}

static void random_F_from_blocks(Poly &F, const std::vector<u64> &blocks, Rng &rng, bool dense_low) {
    F.init(F.N, F.d, 3);
    incidence_poly(F, blocks, rng, 1);
    if (dense_low) add_all_low(F, std::min(2, F.d), 1, rng);
    /* guarantee some linear mass so F is not identically zero on weight-1 */
    for (int i = 0; i < F.N; i++)
        if (F.get_term(1ULL << i) == 0 && rng(3) == 0) F.set_term(1ULL << i, 1 + rng(2));
}

struct SearchState {
    int N, d;
    double deadline;
    long long best_sample = 1LL << 60;
    int trials = 0;
    int cegar_unsat = 0;
    int cegar_sat_sample = 0;
    bool found = false;
    Poly best_q, best_F;
    std::string found_path;
};

static bool consider(SearchState &S, Poly q, Poly F, const std::string &tag) {
    S.trials++;
    if (q.degree() > S.d || F.degree() > S.d) return false;
    if (q.eval(0) || F.eval(0)) return false;
    u64 badx = 0;
    long long bad = scan_full(q, F, &badx, S.deadline);
    if (bad == 0) {
        S.found = true;
        S.best_q = q;
        S.best_F = F;
        char path[256];
        std::snprintf(path, sizeof(path), "candidate_%s_d%d_N%d.txt", tag.c_str(), S.d, S.N);
        write_witness(path, S.N, S.d, q, F);
        S.found_path = path;
        std::printf("FOUND %s bad=0\n", path);
        std::fflush(stdout);
        return true;
    }
    return false;
}

static void anneal_pair(SearchState &S, Poly q, Poly F, const std::vector<u64> &moves, Rng &rng,
                        int steps) {
    q.rebuild_inc();
    F.rebuild_inc();
    std::vector<u64> badpts;
    long long cur = sample_bad(q, F, 4000, rng, &badpts, 64);
    Poly bq = q, bf = F;
    long long best = cur;
    for (int step = 0; step < steps; step++) {
        if (now_sec() > S.deadline || S.found) return;
        Poly nq = q, nf = F;
        int kind = rng(4);
        if (kind == 0 && !moves.empty()) {
            u64 m = moves[rng((int)moves.size())];
            nq.set_term(m, nq.get_term(m) ^ 1);
        } else if (kind == 1 && !moves.empty()) {
            u64 m = moves[rng((int)moves.size())];
            nf.set_term(m, (nf.get_term(m) + 1 + rng(2)) % 3);
        } else if (kind == 2) {
            int v = rng(S.N);
            u64 m = 1ULL << v;
            if (rng(2)) nq.set_term(m, nq.get_term(m) ^ 1);
            else nf.set_term(m, (nf.get_term(m) + 1) % 3);
        } else if (!badpts.empty()) {
            /* WalkSAT: flip a monomial contained in a bad point */
            u64 x = badpts[rng((int)badpts.size())];
            u64 m = 0;
            /* pick a random submask of x of size 1..d */
            int bits[64], nb = 0;
            for (int v = 0; v < S.N; v++)
                if (x & (1ULL << v)) bits[nb++] = v;
            int k = 1 + rng(std::min(S.d, nb));
            for (int i = 0; i < k; i++) {
                int j = i + rng(nb - i);
                std::swap(bits[i], bits[j]);
                m |= 1ULL << bits[i];
            }
            if (rng(2)) nq.set_term(m, nq.get_term(m) ^ 1);
            else nf.set_term(m, (nf.get_term(m) + 1 + rng(2)) % 3);
        }
        long long nb = sample_bad(nq, nf, 4000, rng, &badpts, 64);
        double T = 2.5 * (1.0 - (double)step / steps) + 0.05;
        if (nb <= cur || rng.u01() < std::exp((cur - nb) / T)) {
            q.mon.swap(nq.mon);
            q.coeff.swap(nq.coeff);
            F.mon.swap(nf.mon);
            F.coeff.swap(nf.coeff);
            cur = nb;
            if (cur < best) {
                best = cur;
                bq = q;
                bf = F;
                if (best < S.best_sample) S.best_sample = best;
                if (best == 0) {
                    consider(S, q, F, "anneal");
                    return;
                }
            }
        }
    }
    if (best == 0) consider(S, bq, bf, "anneal");
}

static void cegar_family(SearchState &S, const std::vector<u64> &blocks, const std::vector<u64> &cols,
                         Rng &rng, int restarts, const char *name) {
    for (int r = 0; r < restarts && !S.found && now_sec() < S.deadline; r++) {
        Poly F;
        F.N = S.N;
        F.d = S.d;
        random_F_from_blocks(F, blocks, rng, r % 2 == 0);
        /* sample zeros of F */
        std::vector<u64> zeros;
        u64 mask = (1ULL << S.N) - 1;
        int want = (S.N <= 28) ? 6000 : 2500;
        int guard = 0;
        while ((int)zeros.size() < want && guard < want * 20) {
            guard++;
            u64 x = rng.next() & mask;
            if (x && F.eval(x) == 0) zeros.push_back(x);
        }
        /* always include weight-1 points if they are F-zeros */
        for (int v = 0; v < S.N; v++) {
            u64 x = 1ULL << v;
            if (F.eval(x) == 0) zeros.push_back(x);
        }
        Poly q;
        bool sat = cegar_solve_q(S.N, S.d, F, zeros, cols, q);
        if (!sat) {
            S.cegar_unsat++;
            continue;
        }
        S.cegar_sat_sample++;
        /* enlarge sample */
        for (int extra = 0; extra < 3; extra++) {
            std::vector<u64> more = zeros;
            for (int i = 0; i < want; i++) {
                u64 x = rng.next() & mask;
                if (x && F.eval(x) == 0) more.push_back(x);
            }
            Poly q2;
            if (!cegar_solve_q(S.N, S.d, F, more, cols, q2)) {
                sat = false;
                break;
            }
            q = q2;
            zeros.swap(more);
        }
        if (!sat) {
            S.cegar_unsat++;
            continue;
        }
        long long sb = sample_bad(q, F, 8000, rng, nullptr, 0);
        if (sb < S.best_sample) S.best_sample = sb;
        if (sb == 0) consider(S, q, F, name);
        else anneal_pair(S, q, F, blocks, rng, 80);
        S.trials++;
    }
}

static void extension_search(SearchState &S, Rng &rng) {
    /* Restrict to a standing seed on N-1 bits and search terms that use the last bit. */
    int N0 = S.N - 1;
    Poly q0, F0;
    if (S.d == 3) fill_symmetric(q0, F0, N0, 3, {1, 1, 1}, {0, 2, 1});
    else fill_symmetric(q0, F0, N0, 4, {1, 1, 1, 1}, {0, 1, 1, 1});
    Poly q = q0, F = F0;
    q.N = S.N;
    F.N = S.N;
    q.d = S.d;
    F.d = S.d;
    /* last bit must be covered: set linear terms */
    int last = S.N - 1;
    q.set_term(1ULL << last, 1);
    /* overlapping design: STS/Paley triples/quads that include `last` */
    std::vector<u64> moves;
    auto base = (S.d == 3) ? sts_ag33() : sqs32_puncture(std::min(32, N0));
    if (S.d == 4 && base.empty()) base = paley_4cliques(37, N0);
    for (auto m : base) {
        /* lift some blocks onto the apex */
        int p0 = __builtin_ctzll(m);
        u64 lifted = (m & ~(1ULL << p0)) | (1ULL << last);
        if (popcnt(lifted) <= S.d) moves.push_back(lifted);
        if (popcnt(m) < S.d) moves.push_back(m | (1ULL << last));
    }
    for (int i = 0; i < N0; i++) {
        moves.push_back((1ULL << last) | (1ULL << i));
        for (int j = i + 1; j < N0 && j < i + 6; j++)
            moves.push_back((1ULL << last) | (1ULL << i) | (1ULL << j));
    }
    double ext_deadline = std::min(S.deadline, now_sec() + 18.0);
    for (int t = 0; t < 200 && now_sec() < ext_deadline && !S.found; t++) {
        Poly qq = q, ff = F;
        for (int k = 0; k < 12; k++) {
            u64 m = moves[rng((int)moves.size())];
            if (rng(2)) qq.set_term(m, rng(2));
            else ff.set_term(m, rng(3));
        }
        /* keep origin zero automatically */
        long long sb = sample_bad(qq, ff, 6000, rng, nullptr, 0);
        if (sb < S.best_sample) S.best_sample = sb;
        if (sb == 0) consider(S, qq, ff, "extend");
        else if (t % 20 == 0) anneal_pair(S, qq, ff, moves, rng, 60);
        S.trials++;
    }
}

static void run_target(int N, int d, double seconds, const std::string &outdir) {
    SearchState S;
    S.N = N;
    S.d = d;
    S.deadline = now_sec() + seconds;
    Rng rng(0xC0FFEEULL + 1000 * d + N);
    std::printf("SEARCH d=%d N=%d budget=%.1fs\n", d, N, seconds);
    std::fflush(stdout);

    /* seed sanity at N-1 already handled by verifier; still try embedding */
    std::vector<u64> cols = all_monomials(N, d);
    /* For N=37, unrestricted 74k columns is too heavy; keep degree-d design columns plus all deg<=3. */
    if (N >= 37) {
        /* Degree <= 3 columns plus later family 4-blocks: unrestricted
         * C(37,4) is too wide for repeated dense elimination. */
        cols = all_monomials(N, 3);
    }

    std::vector<std::pair<std::string, std::vector<u64>>> families;
    if (d == 3) {
        families.push_back({"sts27apex", sts27_plus_apex(N, rng)});
        families.push_back({"pg32plus", pg32_plus(N, rng)});
        families.push_back({"ag25plus", ag25_plus(N, 3)});
        if (is_prime(31)) families.push_back({"paley31", paley_triangles(31, N)});
        if (is_prime(29)) families.push_back({"paley29", paley_triangles(29, N)});
        families.push_back({"pg25trip", pg2_lines(5, N, 3)});
        auto A = sts_ag33();
        std::vector<int> pi(N);
        std::iota(pi.begin(), pi.end(), 0);
        /* permute only first 27 */
        for (int i = 26; i > 0; i--) std::swap(pi[i], pi[rng(i + 1)]);
        auto B = permute_blocks(A, pi, 27);
        families.push_back({"two_sts", union_blocks(sts27_plus_apex(N, rng), B)});
        families.push_back({"circ_13_2", circulant_blocks(N, 3, {1, 3})});
        families.push_back({"circ_124", circulant_blocks(N, 3, {1, 2})});
    } else {
        families.push_back({"sqs32p", sqs32_puncture(std::min(N, 32))});
        families.push_back({"paley37q", paley_4cliques(37, N)});
        families.push_back({"paley31q", paley_4cliques(31, N)});
        families.push_back({"pg25quad", pg2_lines(5, N, 4)});
        families.push_back({"ag25quad", ag25_plus(N, 4)});
        families.push_back({"circ4", circulant_blocks(N, 4, {1, 3, 7})});
        auto P = paley_4cliques(37, N);
        std::vector<int> pi(N);
        std::iota(pi.begin(), pi.end(), 0);
        for (int i = N - 1; i > 0; i--) std::swap(pi[i], pi[rng(i + 1)]);
        families.push_back({"two_paley", union_blocks(P, permute_blocks(P, pi, N))});
        families.push_back({"sqs_paley", union_blocks(sqs32_puncture(std::min(N, 32)), paley_4cliques(31, N))});
    }

    /* Always attempt the 1-point overlapping extension of the standing seed. */
    extension_search(S, rng);

    for (auto &fam : families) {
        if (S.found || now_sec() > S.deadline) break;
        std::printf("FAMILY %s blocks=%zu\n", fam.first.c_str(), fam.second.size());
        std::fflush(stdout);
        /* deterministic incidence seeds */
        for (int mode = 0; mode < 3 && !S.found && now_sec() < S.deadline; mode++) {
            Poly q, F;
            q.init(N, d, 2);
            F.init(N, d, 3);
            incidence_poly(q, fam.second, rng, mode == 2 ? 2 : 0);
            incidence_poly(F, fam.second, rng, mode == 0 ? 0 : 1);
            add_all_low(q, 1, 0, rng);
            add_all_low(F, 1, 0, rng);
            long long sb = sample_bad(q, F, 5000, rng, nullptr, 0);
            if (sb < S.best_sample) S.best_sample = sb;
            if (sb == 0) consider(S, q, F, fam.first.c_str());
            else anneal_pair(S, q, F, fam.second, rng, 100);
            S.trials++;
        }
        std::vector<u64> use_cols = cols;
        if (N >= 37) {
            /* add the family blocks as extra columns if degree fits */
            for (auto m : fam.second)
                if (popcnt(m) <= d) use_cols.push_back(m);
            std::sort(use_cols.begin(), use_cols.end());
            use_cols.erase(std::unique(use_cols.begin(), use_cols.end()), use_cols.end());
        }
        cegar_family(S, fam.second, use_cols, rng, N >= 37 ? 4 : 8, fam.first.c_str());
    }

    std::printf("DONE d=%d N=%d found=%d trials=%d cegar_unsat=%d cegar_sat_sample=%d best_sample_bad=%lld\n",
                d, N, (int)S.found, S.trials, S.cegar_unsat, S.cegar_sat_sample, S.best_sample);
    std::fflush(stdout);
    if (S.found) {
        std::string dst = outdir + "/capture_d" + std::to_string(d) + "_N" + std::to_string(N) + ".txt";
        write_witness(dst, N, d, S.best_q, S.best_F);
    }
}

static int selftest() {
    /* Gray vs direct on the d=3 N=27 seed, N reduced? Use N=12 dense-enough random. */
    Rng rng(1);
    Poly q, F;
    q.init(12, 3, 2);
    F.init(12, 3, 3);
    auto cols = all_monomials(12, 3);
    for (auto m : cols) {
        if (rng(3) == 0) q.set_term(m, 1);
        int c = rng(3);
        if (c) F.set_term(m, c);
    }
    u64 a = 0, b = 0;
    long long g = scan_gray(q, F, &a, now_sec() + 10);
    /* brute */
    long long brute = 0;
    u64 wit = 0;
    for (u64 x = 1; x < (1ULL << 12); x++) {
        if (q.eval(x) == 0 && F.eval(x) == 0) {
            if (!brute) wit = x;
            brute++;
        }
    }
    if (g != brute) {
        std::printf("SELFTEST_FAIL gray %lld brute %lld\n", g, brute);
        return 1;
    }
    /* symmetric seeds */
    Poly qs, Fs;
    fill_symmetric(qs, Fs, 27, 3, {1, 1, 1}, {0, 2, 1});
    long long bad = scan_zeta(qs, Fs, &a, now_sec() + 30);
    if (bad != 0) {
        std::printf("SELFTEST_FAIL d3 N27 bad=%lld\n", bad);
        return 1;
    }
    fill_symmetric(qs, Fs, 28, 3, {1, 1, 1}, {0, 2, 1});
    bad = scan_zeta(qs, Fs, &a, now_sec() + 30);
    if (bad == 0) {
        std::printf("SELFTEST_FAIL d3 N28 symmetric unexpectedly valid\n");
        return 1;
    }
    /* CEGAR must recover a partner for the standing d=3 seed. */
    fill_symmetric(qs, Fs, 27, 3, {1, 1, 1}, {0, 2, 1});
    Rng rng27(7);
    std::vector<u64> zeros;
    u64 mask27 = (1ULL << 27) - 1;
    while ((int)zeros.size() < 8000) {
        u64 x = rng27.next() & mask27;
        if (x && Fs.eval(x) == 0) zeros.push_back(x);
    }
    auto cols27 = all_monomials(27, 3);
    Poly qsol;
    if (!cegar_solve_q(27, 3, Fs, zeros, cols27, qsol)) {
        std::printf("SELFTEST_FAIL cegar unsat on N=27 seed zeros\n");
        return 1;
    }
    long long sb = 0;
    for (u64 x : zeros)
        if (qsol.eval(x) == 0) sb++;
    if (sb) {
        std::printf("SELFTEST_FAIL cegar q still zero on %lld sampled F-zeros\n", sb);
        return 1;
    }
    std::printf("SELFTEST_OK gray_match=%lld n27_bad=0 n28_sym_bad=%lld first=%llx cegar_seed_ok\n",
                brute, bad, (unsigned long long)a);
    return 0;
}

int main(int argc, char **argv) {
    std::string cmd = argc > 1 ? argv[1] : "search";
    std::string outdir = ".";
    if (cmd == "selftest") return selftest();
    double budget = 150.0;
    if (argc > 2) budget = atof(argv[2]);
    if (cmd == "d3") {
        run_target(28, 3, budget, outdir);
        return 0;
    }
    if (cmd == "d4") {
        run_target(37, 4, budget, outdir);
        return 0;
    }
    double t0 = now_sec();
    /* Split remaining time between the two targets. */
    double half = budget * 0.48;
    run_target(28, 3, half, outdir);
    double left = budget - (now_sec() - t0) - 2.0;
    if (left < 5) left = 5;
    run_target(37, 4, left, outdir);
    return 0;
}
