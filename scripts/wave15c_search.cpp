// Wave 15C: structured attacks on f_12(N), the least length of a binary
// [s, N] code with no nonzero weight divisible by 12.
// Families: punctured simplex / RM(1,*) direct sums, quasi-cyclic
// (multi-circulant) systematic codes, and extended-Golay column repairs.
//
// Build: g++ -O3 -std=c++17 -march=native scripts/wave15c_search.cpp -o /tmp/wave15c_search
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Clock = chrono::steady_clock;

static Clock::time_point g_deadline;
static inline bool timed_out() { return Clock::now() >= g_deadline; }

static inline int parity32(uint32_t x) { return __builtin_parity(x); }

struct Code {
    int N = 0;
    int length = 0;
    vector<uint32_t> cols;
    string name;
};

static int weight_of(uint32_t m, const vector<uint32_t>& cols) {
    int w = 0;
    for (uint32_t c : cols) w += parity32(m & c);
    return w;
}

static bool full_ok(int N, const vector<uint32_t>& cols, int* bad_out = nullptr) {
    const uint32_t lim = 1u << N;
    int bad = 0;
    for (uint32_t m = 1; m < lim; ++m) {
        int w = weight_of(m, cols);
        if (w % 12 == 0) {
            ++bad;
            if (bad_out == nullptr) return false;
            if (bad > 4 && bad_out) break;
        }
    }
    if (bad_out) *bad_out = bad;
    return bad == 0;
}

static int rank_f2(int N, const vector<uint32_t>& cols) {
    uint32_t rows[24];
    memset(rows, 0, sizeof(rows));
    for (uint32_t c : cols) {
        uint32_t x = c;
        while (x) {
            int i = __builtin_ctz(x);
            if (i < N) rows[i] ^= c; // placeholder, replaced below
            x &= x - 1;
        }
    }
    // Rebuild properly: row i is the set of columns with bit i set.
    // Length may exceed 32, so rank the column space inside F_2^N (N <= 20).
    vector<uint32_t> basis;
    for (uint32_t c : cols) {
        uint32_t x = c & ((N == 32) ? 0xffffffffu : ((1u << N) - 1));
        for (uint32_t b : basis)
            if (x & (b & -b)) x ^= b; // reduce by pivot of b? not quite
        // Standard Gaussian on the fly with pivot = highest bit.
        for (uint32_t b : basis) {
            uint32_t piv = 1u << (31 - __builtin_clz(b));
            if (x & piv) x ^= b;
        }
        if (x) {
            uint32_t piv = 1u << (31 - __builtin_clz(x));
            for (uint32_t& b : basis)
                if (b & piv) b ^= x;
            basis.push_back(x);
        }
    }
    return (int)basis.size();
}

// The on-the-fly reduction above is messy. Use a clean version.
static int rank_clean(int N, const vector<uint32_t>& cols) {
    uint32_t basis[24];
    int r = 0;
    uint32_t mask = (N >= 32) ? 0xffffffffu : ((1u << N) - 1u);
    for (uint32_t c : cols) {
        uint32_t x = c & mask;
        for (int i = 0; i < r; ++i) {
            uint32_t piv = basis[i] & -basis[i];
            if (x & piv) x ^= basis[i];
        }
        if (!x) continue;
        uint32_t piv = x & -x;
        for (int i = 0; i < r; ++i)
            if (basis[i] & piv) basis[i] ^= x;
        basis[r++] = x;
    }
    return r;
}

struct Block {
    int dim = 0;
    int len = 0;
    vector<int> weights;     // distinct nonzero weights
    vector<uint32_t> cols;   // local columns in F_2^dim
    string name;
};

static vector<int> weight_set(int dim, const vector<uint32_t>& cols) {
    vector<char> seen(256, 0);
    uint32_t lim = 1u << dim;
    int maxw = 0;
    for (uint32_t m = 1; m < lim; ++m) {
        int w = weight_of(m, cols);
        if (w < 256) seen[w] = 1;
        if (w > maxw) maxw = w;
    }
    vector<int> out;
    for (int w = 1; w <= maxw && w < 256; ++w)
        if (seen[w]) out.push_back(w);
    return out;
}

static bool sums_ok(const vector<vector<int>>& ws, int a) {
    // Direct sum of the blocks plus I_a. Weights of I_a are 0..a.
    // Every combination of one choice from ( {0} union W_i ) plus j in 0..a,
    // not all zero, must avoid 0 mod 12.
    int k = (int)ws.size();
    // recursive over blocks; k <= 4, |W| small
    vector<int> choice(k, 0);
    // index -1 means zero. Use iterative odometer over product of (|W_i|+1).
    vector<int> radix(k), idx(k, 0);
    long long total = 1;
    for (int i = 0; i < k; ++i) {
        radix[i] = (int)ws[i].size() + 1;
        if (total > 2000000LL) return false;
        total *= radix[i];
    }
    for (long long t = 0; t < total; ++t) {
        long long x = t;
        int sum = 0;
        bool any = false;
        for (int i = 0; i < k; ++i) {
            int d = (int)(x % radix[i]);
            x /= radix[i];
            if (d == 0) continue;
            any = true;
            sum += ws[i][d - 1];
        }
        for (int j = 0; j <= a; ++j) {
            if (!any && j == 0) continue;
            if ((sum + j) % 12 == 0) return false;
        }
    }
    return true;
}

static vector<uint32_t> direct_sum_cols(const vector<Block>& blocks, int a) {
    vector<uint32_t> cols;
    int off = 0;
    for (int i = 0; i < a; ++i) cols.push_back(1u << off), off += 1; // wait, identity uses its own bits
    // Rebuild properly.
    cols.clear();
    off = 0;
    for (int i = 0; i < a; ++i) {
        cols.push_back(1u << off);
        ++off;
    }
    for (const Block& b : blocks) {
        for (uint32_t c : b.cols) cols.push_back(c << off);
        off += b.dim;
    }
    return cols;
}

static vector<Block> g_blocks;

static void consider_block(Block b) {
    if (b.dim <= 0 || b.dim > 8) return;
    if ((int)rank_clean(b.dim, b.cols) != b.dim) return;
    b.len = (int)b.cols.size();
    b.weights = weight_set(b.dim, b.cols);
    if (b.weights.empty()) return;
    // Reject if the block alone already has a bad weight (still usable inside a
    // sum only if that weight is cancelled — it isn't, the block appears alone).
    for (int w : b.weights)
        if (w % 12 == 0) return;
    g_blocks.push_back(std::move(b));
}

static void enumerate_punctured_simplex(int k, int max_drop) {
    const int nvec = (1 << k) - 1;
    vector<int> vecs;
    for (int v = 1; v <= nvec; ++v) vecs.push_back(v);
    // Drop-set recursion. Weight of message m is 2^{k-1} - hits(m).
    const int half = 1 << (k - 1);
    vector<int> drop;
    uint64_t seen = 0, kept = 0;
    function<void(int, int)> rec = [&](int start, int left) {
        if (timed_out()) return;
        if (left == 0) {
            ++seen;
            vector<uint32_t> cols;
            cols.reserve(nvec - (int)drop.size());
            vector<char> killed(nvec + 1, 0);
            for (int d : drop) killed[d] = 1;
            for (int v = 1; v <= nvec; ++v)
                if (!killed[v]) cols.push_back((uint32_t)v);
            // Fast weight mask via hits on the drop set only.
            vector<char> seenw(half + 1, 0);
            bool bad_self = false;
            uint32_t lim = 1u << k;
            for (uint32_t m = 1; m < lim; ++m) {
                int h = 0;
                for (int d : drop)
                    h += parity32(m & (uint32_t)d);
                int w = half - h;
                if (w <= 0) { bad_self = true; break; } // rank drop or zero word
                if (w % 12 == 0) { bad_self = true; break; }
                if (w <= half) seenw[w] = 1;
            }
            if (bad_self) return;
            Block b;
            b.dim = k;
            b.cols = std::move(cols);
            b.name = "S_" + to_string(k) + "_drop" + to_string((int)drop.size());
            // stash a canonical drop id in the name
            string id;
            for (int d : drop) id += (id.empty() ? "" : ",") + to_string(d);
            b.name += "{" + id + "}";
            consider_block(std::move(b));
            ++kept;
            return;
        }
        for (int i = start; i <= nvec - left; ++i) {
            drop.push_back(vecs[i]);
            rec(i + 1, left - 1);
            drop.pop_back();
            if (timed_out()) return;
        }
    };
    // Include the full simplex (drop 0).
    rec(0, 0);
    for (int d = 1; d <= max_drop; ++d) {
        drop.clear();
        rec(0, d);
        if (timed_out()) break;
    }
    fprintf(stderr, "simplex S_%d drop<=%d  enumerated-leaves kept_blocks=%llu  pool=%zu\n",
            k, max_drop, (unsigned long long)kept, g_blocks.size());
}

static void add_rm1(int m) {
    // RM(1,m): dim m+1, columns (1 | x) for x in F_2^m.
    int dim = m + 1;
    if (dim > 8) return;
    vector<uint32_t> cols;
    for (int x = 0; x < (1 << m); ++x) {
        uint32_t c = 1u; // constant coordinate in bit 0
        c |= (uint32_t)x << 1;
        cols.push_back(c);
    }
    Block b;
    b.dim = dim;
    b.cols = cols;
    b.name = "RM1_" + to_string(m);
    consider_block(std::move(b));
}

struct Found {
    Code code;
    int prev = 0;
};

static vector<Found> g_found;
static int g_best[25];

static void note_candidate(int N, vector<uint32_t> cols, const string& name) {
    if (N < 12 || N > 24) return;
    if ((int)cols.size() >= g_best[N] && g_best[N] < 100000) {
        // Still keep it if it matches a known record so we have a witness,
        // but only once.
    }
    if ((int)rank_clean(N, cols) != N) return;
    if (!full_ok(N, cols)) {
        fprintf(stderr, "REJECT name=%s N=%d len=%zu (failed exhaustive)\n",
                name.c_str(), N, cols.size());
        return;
    }
    int L = (int)cols.size();
    bool improved = L < g_best[N];
    bool first = g_best[N] >= 100000;
    if (improved || first || L == g_best[N]) {
        // Store if strictly better, or if equal to current best and we have
        // fewer than 3 witnesses at this N.
        int have = 0;
        for (auto& f : g_found)
            if (f.code.N == N && f.code.length == L) ++have;
        if (improved || first || have == 0) {
            if (improved || first) g_best[N] = L;
            Code c;
            c.N = N;
            c.length = L;
            c.cols = std::move(cols);
            c.name = name;
            Found f;
            f.code = std::move(c);
            f.prev = 0;
            g_found.push_back(std::move(f));
            fprintf(stderr, "RECORD N=%d len=%d  %s\n", N, L, name.c_str());
        }
    }
}

static bool try_remove_some(int N, vector<uint32_t> cols, const string& name, int max_remove) {
    // Greedy: while some single column can be deleted, delete the one that
    // keeps the code valid. Then, if max_remove >= 2, try one double puncture
    // on the resulting code (bounded).
    bool any = false;
    int guard = 0;
    while (!timed_out() && guard++ < 30) {
        bool removed = false;
        for (size_t i = 0; i < cols.size(); ++i) {
            vector<uint32_t> trial;
            trial.reserve(cols.size() - 1);
            for (size_t j = 0; j < cols.size(); ++j)
                if (j != i) trial.push_back(cols[j]);
            if ((int)rank_clean(N, trial) != N) continue;
            if (!full_ok(N, trial)) continue;
            cols.swap(trial);
            removed = true;
            any = true;
            note_candidate(N, cols, name + "+puncture");
            break;
        }
        if (!removed) break;
    }
    if (max_remove >= 2 && !timed_out() && cols.size() <= 80 && N <= 16) {
        for (size_t i = 0; i < cols.size() && !timed_out(); ++i) {
            for (size_t j = i + 1; j < cols.size(); ++j) {
                vector<uint32_t> trial;
                trial.reserve(cols.size() - 2);
                for (size_t k = 0; k < cols.size(); ++k)
                    if (k != i && k != j) trial.push_back(cols[k]);
                if ((int)rank_clean(N, trial) != N) continue;
                if (!full_ok(N, trial)) continue;
                note_candidate(N, trial, name + "+puncture2");
                // Recurse once from this shorter code.
                try_remove_some(N, trial, name + "+puncture2", 1);
                return true;
            }
        }
    }
    return any;
}

static void combine_blocks() {
    // Keep a short diverse pool per dimension: shortest blocks, unique weight signatures.
    map<pair<int, string>, Block> uniq;
    for (const Block& b : g_blocks) {
        string sig;
        for (int w : b.weights) sig += to_string(w) + ",";
        auto key = make_pair(b.dim, sig);
        auto it = uniq.find(key);
        if (it == uniq.end() || b.len < it->second.len) uniq[key] = b;
    }
    vector<Block> pool;
    for (auto& kv : uniq) pool.push_back(kv.second);
    sort(pool.begin(), pool.end(), [](const Block& a, const Block& b) {
        if (a.dim != b.dim) return a.dim < b.dim;
        return a.len < b.len;
    });
    fprintf(stderr, "unique blocks: %zu (from %zu)\n", pool.size(), g_blocks.size());
    // Cap per dimension.
    vector<Block> use;
    int cnt[9] = {0};
    for (const Block& b : pool) {
        if (b.dim < 9 && cnt[b.dim] >= 80) continue;
        if (b.dim < 9) cnt[b.dim]++;
        use.push_back(b);
    }
    fprintf(stderr, "combination pool: %zu\n", use.size());

    auto consider_sum = [&](const vector<Block>& bs) {
        int d = 0;
        vector<vector<int>> ws;
        string name;
        for (const Block& b : bs) {
            d += b.dim;
            ws.push_back(b.weights);
            if (!name.empty()) name += " + ";
            name += b.name;
        }
        if (d > 20) return;
        for (int N = max(12, d); N <= min(20, d + 11); ++N) {
            if (timed_out()) return;
            int a = N - d;
            if (a < 0) continue;
            if (!sums_ok(ws, a)) continue;
            vector<uint32_t> cols = direct_sum_cols(bs, a);
            string full = (a ? ("I_" + to_string(a) + " + ") : "") + name;
            int L = (int)cols.size();
            if (L > g_best[N] + 2 && g_best[N] < 500) continue;
            note_candidate(N, cols, full);
            if (L <= g_best[N] && N <= 16 && L <= 90)
                try_remove_some(N, cols, full, N <= 14 ? 2 : 1);
        }
    };

    int U = (int)use.size();
    for (int i = 0; i < U && !timed_out(); ++i) consider_sum({use[i]});
    for (int i = 0; i < U && !timed_out(); ++i)
        for (int j = i; j < U && !timed_out(); ++j) {
            if (use[i].dim + use[j].dim > 20) continue;
            if (use[i].len + use[j].len > 160) continue;
            consider_sum({use[i], use[j]});
        }
    // Triples: only relatively short blocks.
    vector<int> short_idx;
    for (int i = 0; i < U; ++i)
        if (use[i].len <= 40 && use[i].dim <= 6) short_idx.push_back(i);
    fprintf(stderr, "triple pool: %zu\n", short_idx.size());
    int TS = (int)short_idx.size();
    for (int ii = 0; ii < TS && !timed_out(); ++ii)
        for (int jj = ii; jj < TS && !timed_out(); ++jj)
            for (int kk = jj; kk < TS && !timed_out(); ++kk) {
                int i = short_idx[ii], j = short_idx[jj], k = short_idx[kk];
                int d = use[i].dim + use[j].dim + use[k].dim;
                int L = use[i].len + use[j].len + use[k].len;
                if (d > 20 || d < 8) continue;
                if (L > 120) continue;
                consider_sum({use[i], use[j], use[k]});
            }
    // Quadruples of very short dim-3/4/5 blocks.
    vector<int> tiny;
    for (int i = 0; i < U; ++i)
        if (use[i].len <= 31 && use[i].dim >= 3 && use[i].dim <= 5) tiny.push_back(i);
    int Q = (int)tiny.size();
    fprintf(stderr, "quad pool: %zu\n", tiny.size());
    for (int a = 0; a < Q && !timed_out(); ++a)
        for (int b = a; b < Q && !timed_out(); ++b)
            for (int c = b; c < Q && !timed_out(); ++c)
                for (int d = c; d < Q && !timed_out(); ++d) {
                    int i1 = tiny[a], i2 = tiny[b], i3 = tiny[c], i4 = tiny[d];
                    int dim = use[i1].dim + use[i2].dim + use[i3].dim + use[i4].dim;
                    int L = use[i1].len + use[i2].len + use[i3].len + use[i4].len;
                    if (dim > 20 || dim < 12) continue;
                    if (L > 100) continue;
                    consider_sum({use[i1], use[i2], use[i3], use[i4]});
                }
}

// ---------------- quasi-cyclic multi-circulant ----------------

static inline uint32_t rotw(uint32_t s, int r, int w) {
    if (w <= 0) return 0;
    r %= w;
    if (r < 0) r += w;
    if (r == 0) return s & ((w == 32) ? 0xffffffffu : ((1u << w) - 1u));
    uint32_t mask = (w == 32) ? 0xffffffffu : ((1u << w) - 1u);
    return ((s << r) | (s >> (w - r))) & mask;
}

static bool qc_ok_rows(int N, uint32_t rowpat[]) {
    // Gray-code scan. rowpat[i] is the w-bit parity pattern of information row i.
    uint32_t m = 0;
    uint32_t syn = 0;
    uint32_t lim = 1u << N;
    for (uint32_t t = 1; t < lim; ++t) {
        int b = __builtin_ctz(t);
        m ^= 1u << b;
        syn ^= rowpat[b];
        int W = __builtin_popcount(m) + __builtin_popcount(syn);
        if (W % 12 == 0) return false;
    }
    return true;
}

static void search_qc() {
    fprintf(stderr, "QC search\n");
    // 2-block and 3-block systematic circulant families.
    // G = [ I_{n1} 0 ... | circulant rows of seed s1 ]
    //     [ 0 I_{n2} ... | circulant rows of seed s2 ]
    for (int N = 12; N <= 16 && !timed_out(); ++N) {
        for (int parts = 2; parts <= 3 && !timed_out(); ++parts) {
            // balanced split
            vector<int> splits;
            if (parts == 2) {
                for (int n1 = N / 2 - 1; n1 <= N / 2 + 1; ++n1)
                    if (n1 >= 3 && N - n1 >= 3) splits.push_back(n1);
            } else {
                splits.push_back(N / 3);
            }
            for (int n1 : splits) {
                int rest = N - n1;
                int n2 = (parts == 2) ? rest : rest / 2;
                int n3 = (parts == 2) ? 0 : rest - n2;
                if (n2 < 3) continue;
                if (parts == 3 && n3 < 3) continue;
                for (int w = 4; w <= 12 && !timed_out(); ++w) {
                    int length = N + w;
                    if (length >= g_best[N] && g_best[N] < 100000) {
                        // Still search if we might beat; skip only if already longer than best.
                        if (length >= g_best[N]) continue;
                    }
                    uint64_t space = 1ull << (w * parts);
                    // Exhaustive up to 2^22, otherwise stride-sample within the time cap.
                    uint64_t limit = space;
                    uint64_t stride = 1;
                    if (space > (1ull << 22)) {
                        stride = space >> 22;
                        if (stride < 1) stride = 1;
                        limit = space;
                    }
                    uint64_t tested = 0, survivors = 0;
                    auto t0 = Clock::now();
                    for (uint64_t idx = 1; idx < limit && !timed_out(); idx += stride) {
                        uint32_t mask = (w == 32) ? 0xffffffffu : ((1u << w) - 1u);
                        uint32_t s1 = (uint32_t)(idx & mask);
                        uint32_t s2 = (uint32_t)((idx >> w) & mask);
                        uint32_t s3 = (parts == 3) ? (uint32_t)((idx >> (2 * w)) & mask) : 0;
                        if (s1 == 0 && s2 == 0 && s3 == 0) continue;
                        uint32_t rowpat[24];
                        for (int i = 0; i < n1; ++i) rowpat[i] = rotw(s1, i, w);
                        for (int i = 0; i < n2; ++i) rowpat[n1 + i] = rotw(s2, i, w);
                        for (int i = 0; i < n3; ++i) rowpat[n1 + n2 + i] = rotw(s3, i, w);
                        ++tested;
                        if (!qc_ok_rows(N, rowpat)) continue;
                        ++survivors;
                        // Materialize columns and confirm rank (identity guarantees rank N).
                        vector<uint32_t> cols;
                        for (int i = 0; i < N; ++i) cols.push_back(1u << i);
                        for (int j = 0; j < w; ++j) {
                            uint32_t col = 0;
                            for (int i = 0; i < N; ++i) {
                                if ((rowpat[i] >> j) & 1u) col |= 1u << i;
                            }
                            cols.push_back(col);
                        }
                        char buf[160];
                        snprintf(buf, sizeof(buf),
                                 "QC parts=%d split=%d+%d+%d w=%d s1=%u s2=%u s3=%u",
                                 parts, n1, n2, n3, w, s1, s2, s3);
                        note_candidate(N, cols, buf);
                        if (survivors >= 3) break;
                    }
                    auto ms = chrono::duration_cast<chrono::milliseconds>(Clock::now() - t0).count();
                    if (tested)
                        fprintf(stderr, "QC N=%d parts=%d %d+%d+%d w=%d len=%d tested=%llu surv=%llu %lldms\n",
                                N, parts, n1, n2, n3, w, length,
                                (unsigned long long)tested, (unsigned long long)survivors, (long long)ms);
                    if (ms > 20000) {
                        // keep going but this width was expensive; caller deadline still applies
                    }
                }
            }
        }
    }
}

// ---------------- Golay column repair ----------------

static bool build_extended_golay(uint32_t cols_out[24]) {
    // Cyclic binary Golay [23,12] via g(x) = x^11+x^10+x^6+x^5+x^4+x^2+1 = 0xC75,
    // then overall parity -> extended [24,12].
    const uint32_t g = 0xC75u;
    const int n = 23;
    uint32_t rows[12];
    for (int i = 0; i < 12; ++i) {
        // x^i * g(x) as a 23-bit word. g has degree 11, i <= 11, so no wrap
        // if we reduce mod x^23-1. Degree of x^i g is <= 22, so no wrap.
        rows[i] = (g << i) & ((1u << n) - 1u);
    }
    // Overall parity bit in position 23.
    for (int i = 0; i < 12; ++i) {
        int p = __builtin_parity(rows[i]);
        if (p) rows[i] |= 1u << 23;
    }
    // RREF to check dimension and to produce columns in information coordinates.
    // Work on 12 row-bitsets of 24 bits.
    uint32_t R[12];
    memcpy(R, rows, sizeof(R));
    int prow = 0;
    for (int col = 0; col < 24 && prow < 12; ++col) {
        int sel = -1;
        for (int i = prow; i < 12; ++i)
            if ((R[i] >> col) & 1u) { sel = i; break; }
        if (sel < 0) continue;
        swap(R[prow], R[sel]);
        for (int i = 0; i < 12; ++i)
            if (i != prow && ((R[i] >> col) & 1u)) R[i] ^= R[prow];
        ++prow;
    }
    if (prow != 12) return false;
    // Convert systematic-ish rows into 24 columns of 12-bit vectors.
    // After RREF the rows still span the code. Column j's 12 bits are row bits.
    for (int j = 0; j < 24; ++j) {
        uint32_t c = 0;
        for (int i = 0; i < 12; ++i)
            if ((R[i] >> j) & 1u) c |= 1u << i;
        cols_out[j] = c;
    }
    // Verify weight distribution on the information messages relative to these columns.
    int hist[25];
    memset(hist, 0, sizeof(hist));
    for (uint32_t m = 0; m < 4096; ++m) {
        int w = 0;
        for (int j = 0; j < 24; ++j) w += parity32(m & cols_out[j]);
        if (w <= 24) hist[w]++;
    }
    fprintf(stderr, "Golay weight hist:");
    for (int w = 0; w <= 24; ++w)
        if (hist[w]) fprintf(stderr, " %d:%d", w, hist[w]);
    fprintf(stderr, "\n");
    return hist[0] == 1 && hist[8] == 759 && hist[12] == 2576 && hist[16] == 759 && hist[24] == 1;
}

static void search_golay() {
    uint32_t base[24];
    if (!build_extended_golay(base)) {
        fprintf(stderr, "Golay construction FAILED weight check; skipping Golay phase\n");
        return;
    }
    fprintf(stderr, "Golay OK\n");
    // Precompute codeword weight class: 0 good-or-zero, 1 = needs delta avoiding 0 mod 12
    // Store base weight of each message.
    static uint8_t bw[4096];
    for (uint32_t m = 0; m < 4096; ++m) {
        int w = 0;
        for (int j = 0; j < 24; ++j) w += parity32(m & base[j]);
        bw[m] = (uint8_t)w;
    }
    auto eval_added = [&](const vector<uint32_t>& extra) -> bool {
        for (uint32_t m = 1; m < 4096; ++m) {
            int d = 0;
            for (uint32_t v : extra) d += parity32(m & v);
            if ((bw[m] + d) % 12 == 0) return false;
        }
        return true;
    };
    // k = 1..3 exact-ish: random + exhaustive on a reduced net.
    // Exact k=1.
    for (uint32_t v = 1; v < 4096 && !timed_out(); ++v) {
        if (eval_added({v})) {
            vector<uint32_t> cols(base, base + 24);
            cols.push_back(v);
            note_candidate(12, cols, "Golay24+1col");
            fprintf(stderr, "Golay +1 SUCCESS v=%u\n", v);
            return;
        }
    }
    fprintf(stderr, "Golay +1 none\n");
    // k=2: all unordered pairs is 8e6 * 4096 too slow. Sample pairs of independent
    // vectors densely, plus all pairs inside a random subspace sweep.
    // Exact: for every v1, try v2 in a Gray scan but abort budget.
    uint64_t trials = 0;
    for (uint32_t v1 = 1; v1 < 4096 && !timed_out(); ++v1) {
        // Only try v2 > v1, but stride to cover the space. Full scan of v2 for
        // every v1 is 8e6 * ~200 average = 1.6e9, acceptable if the inner
        // loop aborts immediately. Most pairs fail on the all-ones or the
        // first weight-12 word. Precompute messages that are weight 12 or 24
        // and orthogonal to v1; v2 must hit them.
        vector<uint32_t> need;
        need.reserve(1024);
        for (uint32_t m = 1; m < 4096; ++m) {
            if (parity32(m & v1)) continue;
            if (bw[m] == 12 || bw[m] == 24) need.push_back(m);
        }
        if (need.empty()) {
            // v1 alone already covers every bad word. Would have been found at k=1
            // unless a weight-8 word was pushed — with k=1, delta is 0 or 1, weight
            // 8 stays safe. So empty need means k=1 works. Skip.
            continue;
        }
        // v2 must satisfy <m,v2>=1 for every m in need. Solve the affine system.
        // If consistent, ANY solution works for k=2 because delta in {0,1,2}
        // and the only failure mode for k<=3 on Golay weights is delta=0 on
        // weight 12 or 24. Weight 8 + 2 = 10, weight 16+2=18, all safe.
        uint32_t basis[12];
        int rhs[12];
        int rank = 0;
        bool cons = true;
        for (uint32_t m : need) {
            uint32_t x = m;
            int b = 1;
            for (int i = 0; i < rank; ++i) {
                uint32_t piv = basis[i] & -basis[i];
                if (x & piv) {
                    x ^= basis[i];
                    b ^= rhs[i];
                }
            }
            if (x == 0) {
                if (b) { cons = false; break; }
            } else {
                basis[rank] = x;
                rhs[rank] = b;
                ++rank;
            }
        }
        ++trials;
        if (!cons) continue;
        // Build one solution v2.
        uint32_t v2 = 0;
        // Back-substitute: basis stored with low pivots, not necessarily reduced
        // against later pivots. Re-reduce fully.
        for (int i = 0; i < rank; ++i) {
            uint32_t piv = basis[i] & -basis[i];
            for (int j = 0; j < rank; ++j)
                if (j != i && (basis[j] & piv)) {
                    basis[j] ^= basis[i];
                    rhs[j] ^= rhs[i];
                }
        }
        for (int i = 0; i < rank; ++i)
            if (rhs[i]) v2 |= (basis[i] & -basis[i]);
        if (v2 == 0 || v2 == v1) continue;
        if (eval_added({v1, v2})) {
            vector<uint32_t> cols(base, base + 24);
            cols.push_back(v1);
            cols.push_back(v2);
            note_candidate(12, cols, "Golay24+2col");
            fprintf(stderr, "Golay +2 SUCCESS v1=%u v2=%u\n", v1, v2);
            return;
        }
    }
    fprintf(stderr, "Golay +2 none (v1 trials %llu)\n", (unsigned long long)trials);

    // k=3: uncovered kernel of a 3-dim dual subspace must miss every weight-12/24
    // message. Random sample of triples plus a sweep of RREF with free bits limited.
    auto t_end = Clock::now() + chrono::seconds(25);
    uint64_t t3 = 0, hit = 0;
    uint64_t rng = 0x123456789abcdefULL;
    auto rnd = [&]() {
        rng ^= rng << 7;
        rng ^= rng >> 9;
        rng ^= rng << 8;
        return rng;
    };
    while (Clock::now() < t_end && !timed_out()) {
        uint32_t v1 = (uint32_t)(rnd() & 4095u);
        uint32_t v2 = (uint32_t)(rnd() & 4095u);
        uint32_t v3 = (uint32_t)(rnd() & 4095u);
        if (v1 == 0 || v2 == 0 || v3 == 0) continue;
        ++t3;
        // Quick necessary condition: every weight-12 message hits at least one.
        // Check a fixed sample of bad messages first, then full.
        bool ok = true;
        for (uint32_t m = 1; m < 4096; ++m) {
            int d = parity32(m & v1) + parity32(m & v2) + parity32(m & v3);
            if ((bw[m] + d) % 12 == 0) { ok = false; break; }
        }
        if (!ok) continue;
        ++hit;
        vector<uint32_t> cols(base, base + 24);
        cols.push_back(v1);
        cols.push_back(v2);
        cols.push_back(v3);
        note_candidate(12, cols, "Golay24+3col");
        fprintf(stderr, "Golay +3 SUCCESS\n");
        return;
    }
    fprintf(stderr, "Golay +3 none (random triples %llu)\n", (unsigned long long)t3);

    // Column replacement, r = 1 exact: replace one of 24 columns by any vector.
    fprintf(stderr, "Golay replace-1\n");
    for (int pos = 0; pos < 24 && !timed_out(); ++pos) {
        for (uint32_t v = 0; v < 4096; ++v) {
            if (v == base[pos]) continue;
            uint32_t saved = base[pos];
            base[pos] = v;
            bool ok = true;
            for (uint32_t m = 1; m < 4096; ++m) {
                int w = 0;
                for (int j = 0; j < 24; ++j) w += parity32(m & base[j]);
                if (w % 12 == 0) { ok = false; break; }
            }
            if (ok && rank_clean(12, vector<uint32_t>(base, base + 24)) == 12) {
                note_candidate(12, vector<uint32_t>(base, base + 24), "Golay_replace1");
                fprintf(stderr, "Golay replace-1 SUCCESS pos=%d v=%u\n", pos, v);
                return;
            }
            base[pos] = saved;
        }
    }
    fprintf(stderr, "Golay replace-1 none\n");
}

static void write_json(const string& path) {
    // Dedup by (N, length, columns).
    ofstream out(path);
    out << "{\n  \"modulus\": 12,\n  \"codes\": [\n";
    bool first = true;
    vector<Found> keep;
    for (const auto& f : g_found) {
        bool dup = false;
        for (const auto& k : keep) {
            if (k.code.N == f.code.N && k.code.cols == f.code.cols) dup = true;
        }
        if (!dup) keep.push_back(f);
    }
    // Prefer shortest per N, at most 3.
    vector<Found> final;
    for (int N = 12; N <= 24; ++N) {
        vector<Found> mine;
        for (const auto& f : keep)
            if (f.code.N == N) mine.push_back(f);
        sort(mine.begin(), mine.end(), [](const Found& a, const Found& b) {
            return a.code.length < b.code.length;
        });
        int took = 0;
        for (const auto& f : mine) {
            if (took >= 2 && f.code.length > g_best[N]) break;
            if (took >= 3) break;
            final.push_back(f);
            ++took;
        }
    }
    for (const auto& f : final) {
        if (!first) out << ",\n";
        first = false;
        out << "    {\n";
        out << "      \"N\": " << f.code.N << ",\n";
        out << "      \"length\": " << f.code.length << ",\n";
        out << "      \"construction\": \"";
        for (char ch : f.code.name) {
            if (ch == '\\' || ch == '\"') out << '\\';
            out << ch;
        }
        out << "\",\n";
        out << "      \"columns\": [";
        for (size_t i = 0; i < f.code.cols.size(); ++i) {
            if (i) out << ", ";
            out << f.code.cols[i];
        }
        out << "]\n    }";
    }
    out << "\n  ]\n}\n";
    fprintf(stderr, "wrote %zu codes to %s\n", final.size(), path.c_str());
}

static void baseline() {
    // I_7 + S_5 punctured at {1,2,3,8}.
    vector<uint32_t> cols;
    for (int i = 0; i < 7; ++i) cols.push_back(1u << i);
    for (int v = 1; v < 32; ++v)
        if (v != 1 && v != 2 && v != 3 && v != 8) cols.push_back((uint32_t)v << 7);
    int bad = 0;
    bool ok = full_ok(12, cols, &bad);
    fprintf(stderr, "baseline I7+S5drop{1,2,3,8}: len=%zu rank=%d ok=%d bad=%d\n",
            cols.size(), rank_clean(12, cols), (int)ok, bad);
    if (ok) note_candidate(12, cols, "I_7 + S_5_drop{1,2,3,8}");

    // I_3 + two copies of that punctured S_5.
    vector<uint32_t> c2;
    for (int i = 0; i < 3; ++i) c2.push_back(1u << i);
    for (int copy = 0; copy < 2; ++copy) {
        int off = 3 + 5 * copy;
        for (int v = 1; v < 32; ++v)
            if (v != 1 && v != 2 && v != 3 && v != 8) c2.push_back((uint32_t)v << off);
    }
    ok = full_ok(13, c2, &bad);
    fprintf(stderr, "baseline I3+two S5drop4: len=%zu rank=%d ok=%d bad=%d\n",
            c2.size(), rank_clean(13, c2), (int)ok, bad);
    if (ok) note_candidate(13, c2, "I_3 + S_5_drop{1,2,3,8} + S_5_drop{1,2,3,8}");
}

int main(int argc, char** argv) {
    int seconds = 150;
    string outp = "data/wave15c/witnesses.json";
    if (argc >= 2) seconds = atoi(argv[1]);
    if (argc >= 3) outp = argv[2];
    g_deadline = Clock::now() + chrono::seconds(seconds);
    for (int i = 0; i < 25; ++i) g_best[i] = 1000000;
    // Known verified ceilings we are trying to beat. A strictly shorter code
    // replaces these. Equal-length witnesses are kept by note_candidate once.
    g_best[12] = 34;
    g_best[13] = 57;
    g_best[14] = 124;
    g_best[15] = 125;

    baseline();
    fprintf(stderr, "enumerating punctured simplices\n");
    enumerate_punctured_simplex(3, 4);
    enumerate_punctured_simplex(4, 6);
    enumerate_punctured_simplex(5, 6);
    if (!timed_out()) enumerate_punctured_simplex(6, 3);
    add_rm1(3);
    add_rm1(4);
    add_rm1(5);
    fprintf(stderr, "pool %zu\n", g_blocks.size());
    combine_blocks();
    if (!timed_out()) search_qc();
    if (!timed_out()) search_golay();

    fprintf(stderr, "BEST");
    for (int N = 12; N <= 20; ++N)
        if (g_best[N] < 1000000) fprintf(stderr, "  f12(%d)<=%d", N, g_best[N]);
    fprintf(stderr, "\n");
    write_json(outp);
    return 0;
}
