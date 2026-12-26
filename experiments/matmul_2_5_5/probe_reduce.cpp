// Probe: full GF(2) dependence reductions from the naive <2,5,5> scheme.
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

static constexpr int MAXR = 80;
struct Sch {
    int r = 0;
    uint32_t u[MAXR], v[MAXR], w[MAXR];
};
struct Rng {
    uint64_t s;
    uint64_t next() {
        s ^= s >> 12;
        s ^= s << 25;
        s ^= s >> 27;
        return s * 0x2545F4914F6CDD1DULL;
    }
    int bounded(int n) { return n ? (int)(next() % (uint64_t)n) : 0; }
};

static void canon(Sch& s) {
    int n = 0;
    for (int i = 0; i < s.r; ++i) {
        if (!s.u[i] || !s.v[i] || !s.w[i]) continue;
        int f = -1;
        for (int j = 0; j < n; ++j)
            if (s.u[j] == s.u[i] && s.v[j] == s.v[i] && s.w[j] == s.w[i]) {
                f = j;
                break;
            }
        if (f >= 0) {
            s.u[f] = s.u[--n];
            s.v[f] = s.v[n];
            s.w[f] = s.w[n];
        } else {
            s.u[n] = s.u[i];
            s.v[n] = s.v[i];
            s.w[n] = s.w[i];
            ++n;
        }
    }
    s.r = n;
}

static int rank_bits(std::vector<uint32_t> rows, int bits) {
    int rank = 0;
    for (int col = 0; col < bits && rank < (int)rows.size(); ++col) {
        int piv = -1;
        for (int i = rank; i < (int)rows.size(); ++i)
            if ((rows[i] >> col) & 1u) {
                piv = i;
                break;
            }
        if (piv < 0) continue;
        std::swap(rows[piv], rows[rank]);
        for (int i = 0; i < (int)rows.size(); ++i)
            if (i != rank && ((rows[i] >> col) & 1u)) rows[i] ^= rows[rank];
        ++rank;
    }
    return rank;
}

// Reduce a group sharing one factor by linear dependence of another factor.
static bool reduce_groups(Sch& s, int which) {
    // which 0: group by u, depend on v, fold w
    // which 1: group by u, depend on w, fold v
    // which 2: group by v, depend on u, fold w
    // which 3: group by v, depend on w, fold u
    // which 4: group by w, depend on u, fold v
    // which 5: group by w, depend on v, fold u
    std::unordered_map<uint32_t, std::vector<int>> groups;
    for (int i = 0; i < s.r; ++i) {
        uint32_t key = (which <= 1) ? s.u[i] : (which <= 3 ? s.v[i] : s.w[i]);
        groups[key].push_back(i);
    }
    for (auto& kv : groups) {
        auto& idx = kv.second;
        int t = (int)idx.size();
        if (t < 2) continue;
        std::vector<uint32_t> rows;
        int bits = 25;
        for (int id : idx) {
            if (which == 0 || which == 5) {
                rows.push_back(s.v[id]);
                bits = 25;
            } else if (which == 1 || which == 3) {
                rows.push_back(s.w[id]);
                bits = 10;
            } else {
                rows.push_back(s.u[id]);
                bits = 10;
            }
        }
        int rk = rank_bits(rows, bits);
        if (rk == t) continue;
        // Find a dependent vector: incremental basis
        std::vector<uint32_t> basis, combo_w_unused;
        std::vector<int> basis_ids;
        std::vector<uint32_t> basis_coord;  // unused
        int dep = -1;
        std::vector<int> used;
        for (int p = 0; p < t; ++p) {
            std::vector<uint32_t> trial = basis;
            trial.push_back(rows[p]);
            if (rank_bits(trial, bits) > (int)basis.size()) {
                basis.push_back(rows[p]);
                basis_ids.push_back(idx[p]);
            } else {
                dep = p;
                break;
            }
        }
        if (dep < 0) continue;
        // Express rows[dep] as xor of a subset of current basis via brute force if basis small,
        // else gaussian coordinates.
        uint32_t target = rows[dep];
        int b = (int)basis.size();
        int found_mask = -1;
        if (b <= 16) {
            for (int mask = 0; mask < (1 << b); ++mask) {
                uint32_t acc = 0;
                for (int i = 0; i < b; ++i)
                    if (mask & (1 << i)) acc ^= basis[i];
                if (acc == target) {
                    found_mask = mask;
                    break;
                }
            }
        }
        if (found_mask < 0) continue;
        int dep_id = idx[dep];
        // fold dep into basis terms
        for (int i = 0; i < b; ++i)
            if (found_mask & (1 << i)) {
                int id = basis_ids[i];
                if (which == 0 || which == 2) s.w[id] ^= s.w[dep_id];
                else if (which == 1 || which == 4) s.v[id] ^= s.v[dep_id];
                else s.u[id] ^= s.u[dep_id];
            }
        s.u[dep_id] = s.u[s.r - 1];
        s.v[dep_id] = s.v[s.r - 1];
        s.w[dep_id] = s.w[s.r - 1];
        --s.r;
        canon(s);
        return true;
    }
    return false;
}

static void reduce_all(Sch& s) {
    int g = 0;
    bool ch = true;
    while (ch && ++g < 300) {
        ch = false;
        for (int w = 0; w < 6; ++w)
            if (reduce_groups(s, w)) {
                ch = true;
                break;
            }
    }
}

struct Flip {
    int i, j, k;
};
static void collect(const Sch& s, std::vector<Flip>& out) {
    out.clear();
    for (int i = 0; i < s.r; ++i)
        for (int j = i + 1; j < s.r; ++j) {
            if (s.u[i] && s.u[i] == s.u[j] && s.v[i] != s.v[j] && s.w[i] != s.w[j]) {
                out.push_back({i, j, 0});
                out.push_back({i, j, 1});
            }
            if (s.v[i] && s.v[i] == s.v[j] && s.u[i] != s.u[j] && s.w[i] != s.w[j]) {
                out.push_back({i, j, 2});
                out.push_back({i, j, 3});
            }
            if (s.w[i] && s.w[i] == s.w[j] && s.u[i] != s.u[j] && s.v[i] != s.v[j]) {
                out.push_back({i, j, 4});
                out.push_back({i, j, 5});
            }
        }
}
static bool apply(Sch& s, Flip f) {
    int i = f.i, j = f.j;
    uint32_t ui = s.u[i], vi = s.v[i], wi = s.w[i], uj = s.u[j], vj = s.v[j], wj = s.w[j];
    uint32_t au, av, aw, bu, bv, bw;
    switch (f.k) {
        case 0:
            au = ui;
            av = vi;
            aw = wi ^ wj;
            bu = ui;
            bv = vi ^ vj;
            bw = wj;
            break;
        case 1:
            au = ui;
            av = vi ^ vj;
            aw = wi;
            bu = ui;
            bv = vj;
            bw = wi ^ wj;
            break;
        case 2:
            au = ui;
            av = vi;
            aw = wi ^ wj;
            bu = ui ^ uj;
            bv = vi;
            bw = wj;
            break;
        case 3:
            au = ui ^ uj;
            av = vi;
            aw = wi;
            bu = uj;
            bv = vi;
            bw = wi ^ wj;
            break;
        case 4:
            au = ui;
            av = vi ^ vj;
            aw = wi;
            bu = ui ^ uj;
            bv = vj;
            bw = wi;
            break;
        default:
            au = ui ^ uj;
            av = vi;
            aw = wi;
            bu = uj;
            bv = vi ^ vj;
            bw = wi;
            break;
    }
    if (!au || !av || !aw || !bu || !bv || !bw) return false;
    s.u[i] = au;
    s.v[i] = av;
    s.w[i] = aw;
    s.u[j] = bu;
    s.v[j] = bv;
    s.w[j] = bw;
    canon(s);
    return true;
}

static Sch load_yaml(const std::string& path) {
    std::ifstream in(path);
    Sch s;
    std::string line;
    while (std::getline(in, line)) {
        if (line.find(';') == std::string::npos) continue;
        auto p1 = line.find(';'), p2 = line.find(';', p1 + 1);
        auto parse = [](const std::string& t) {
            std::istringstream ss(t);
            std::vector<int> v;
            int x;
            while (ss >> x) v.push_back(x);
            return v;
        };
        auto U = parse(line.substr(0, p1));
        auto V = parse(line.substr(p1 + 1, p2 - p1 - 1));
        auto W = parse(line.substr(p2 + 1));
        uint32_t u = 0, v = 0, w = 0;
        for (int i = 0; i < (int)U.size(); ++i)
            if (U[i] & 1) u |= 1u << i;
        for (int i = 0; i < (int)V.size(); ++i)
            if (V[i] & 1) v |= 1u << i;
        for (int i = 0; i < (int)W.size(); ++i)
            if (W[i] & 1) w |= 1u << i;
        s.u[s.r] = u;
        s.v[s.r] = v;
        s.w[s.r] = w;
        s.r++;
    }
    return s;
}

int main(int argc, char** argv) {
    std::string path = argc > 1 ? argv[1] : "schemes/naive_50.yml";
    long long steps = argc > 2 ? std::atoll(argv[2]) : 200000;
    Sch seed = load_yaml(path);
    Sch s = seed;
    Rng rng{7};
    std::vector<Flip> fs;
    collect(s, fs);
    std::cout << "start rank=" << s.r << " flips=" << fs.size() << std::endl;
    int best = s.r;
    long long red = 0;
    for (long long step = 1; step <= steps; ++step) {
        reduce_all(s);
        if (s.r < best) {
            best = s.r;
            std::cout << "rank " << best << " step " << step << " red " << red << std::endl;
            if (best <= 39) break;
        }
        collect(s, fs);
        if (fs.empty()) {
            // plus: split term 0 on a random w bit
            if (s.r + 1 < MAXR) {
                uint32_t extra = 1u << (rng.bounded(10));
                if (extra != s.w[0]) {
                    uint32_t w0 = s.w[0];
                    s.w[0] = extra;
                    s.u[s.r] = s.u[0];
                    s.v[s.r] = s.v[0];
                    s.w[s.r] = w0 ^ extra;
                    s.r++;
                    canon(s);
                }
            } else
                s = seed;
            continue;
        }
        bool moved = false;
        if ((step & 3) == 0) {
            int start = rng.bounded((int)fs.size());
            for (int t = 0; t < (int)fs.size(); ++t) {
                Sch T = s;
                if (!apply(T, fs[(start + t) % (int)fs.size()])) continue;
                reduce_all(T);
                if (T.r < s.r) {
                    s = T;
                    red++;
                    moved = true;
                    break;
                }
            }
        }
        if (!moved) apply(s, fs[rng.bounded((int)fs.size())]);
    }
    std::cout << "done best=" << best << " red=" << red << std::endl;
    return 0;
}
