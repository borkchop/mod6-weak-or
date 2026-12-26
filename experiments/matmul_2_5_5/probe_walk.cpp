// Fast GF(2) walk probe: start from a seed, flip, detect reductions.
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

static constexpr int MAXR = 64;
struct S {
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
    int bounded(int n) { return (int)(next() % (uint64_t)n); }
};

static void canon(S& s) {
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
            s.u[f] = s.u[n - 1];
            s.v[f] = s.v[n - 1];
            s.w[f] = s.w[n - 1];
            --n;
        } else {
            s.u[n] = s.u[i];
            s.v[n] = s.v[i];
            s.w[n] = s.w[i];
            ++n;
        }
    }
    s.r = n;
}

static uint64_t key2(uint32_t a, uint32_t b) { return (uint64_t)a << 32 | b; }

static bool reduce_once(S& s) {
    std::unordered_map<uint64_t, int> uv, uw, vw;
    uv.reserve(s.r * 2);
    for (int i = 0; i < s.r; ++i) {
        auto it = uv.find(key2(s.u[i], s.v[i]));
        if (it != uv.end()) {
            int j = it->second;
            s.w[j] ^= s.w[i];
            s.u[i] = s.u[s.r - 1];
            s.v[i] = s.v[s.r - 1];
            s.w[i] = s.w[s.r - 1];
            --s.r;
            canon(s);
            return true;
        }
        uv[key2(s.u[i], s.v[i])] = i;
        it = uw.find(key2(s.u[i], s.w[i]));
        if (it != uw.end()) {
            int j = it->second;
            s.v[j] ^= s.v[i];
            s.u[i] = s.u[s.r - 1];
            s.v[i] = s.v[s.r - 1];
            s.w[i] = s.w[s.r - 1];
            --s.r;
            canon(s);
            return true;
        }
        uw[key2(s.u[i], s.w[i])] = i;
        it = vw.find(key2(s.v[i], s.w[i]));
        if (it != vw.end()) {
            int j = it->second;
            s.u[j] ^= s.u[i];
            s.u[i] = s.u[s.r - 1];
            s.v[i] = s.v[s.r - 1];
            s.w[i] = s.w[s.r - 1];
            --s.r;
            canon(s);
            return true;
        }
        vw[key2(s.v[i], s.w[i])] = i;
    }
    // 3-term: shared factor and XOR of the other factor is 0
    for (int i = 0; i < s.r; ++i)
        for (int j = i + 1; j < s.r; ++j)
            for (int k = j + 1; k < s.r; ++k) {
                if (s.u[i] == s.u[j] && s.u[i] == s.u[k] && (s.v[i] ^ s.v[j] ^ s.v[k]) == 0) {
                    uint32_t u = s.u[i], vi = s.v[i], vj = s.v[j];
                    uint32_t wi = s.w[i] ^ s.w[k], wj = s.w[j] ^ s.w[k];
                    auto del = [&](int idx) {
                        s.u[idx] = s.u[s.r - 1];
                        s.v[idx] = s.v[s.r - 1];
                        s.w[idx] = s.w[s.r - 1];
                        --s.r;
                    };
                    del(k);
                    del(j);
                    del(i);
                    s.u[s.r] = u;
                    s.v[s.r] = vi;
                    s.w[s.r] = wi;
                    ++s.r;
                    s.u[s.r] = u;
                    s.v[s.r] = vj;
                    s.w[s.r] = wj;
                    ++s.r;
                    canon(s);
                    return true;
                }
            }
    return false;
}

static void reduce_all(S& s) {
    int g = 0;
    while (reduce_once(s) && ++g < 256) {
    }
}

struct Flip {
    int i, j, k;
};
static void collect(const S& s, std::vector<Flip>& out) {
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

static bool apply(S& s, Flip f) {
    int i = f.i, j = f.j;
    uint32_t ui = s.u[i], vi = s.v[i], wi = s.w[i], uj = s.u[j], vj = s.v[j], wj = s.w[j];
    uint32_t a_u, a_v, a_w, b_u, b_v, b_w;
    switch (f.k) {
        case 0:
            a_u = ui;
            a_v = vi;
            a_w = wi ^ wj;
            b_u = ui;
            b_v = vi ^ vj;
            b_w = wj;
            break;
        case 1:
            a_u = ui;
            a_v = vi ^ vj;
            a_w = wi;
            b_u = ui;
            b_v = vj;
            b_w = wi ^ wj;
            break;
        case 2:
            a_u = ui;
            a_v = vi;
            a_w = wi ^ wj;
            b_u = ui ^ uj;
            b_v = vi;
            b_w = wj;
            break;
        case 3:
            a_u = ui ^ uj;
            a_v = vi;
            a_w = wi;
            b_u = uj;
            b_v = vi;
            b_w = wi ^ wj;
            break;
        case 4:
            a_u = ui;
            a_v = vi ^ vj;
            a_w = wi;
            b_u = ui ^ uj;
            b_v = vj;
            b_w = wi;
            break;
        default:
            a_u = ui ^ uj;
            a_v = vi;
            a_w = wi;
            b_u = uj;
            b_v = vi ^ vj;
            b_w = wi;
            break;
    }
    if (!a_u || !a_v || !a_w || !b_u || !b_v || !b_w) return false;
    s.u[i] = a_u;
    s.v[i] = a_v;
    s.w[i] = a_w;
    s.u[j] = b_u;
    s.v[j] = b_v;
    s.w[j] = b_w;
    canon(s);
    return true;
}

static S load_yaml(const std::string& path) {
    std::ifstream in(path);
    S s;
    std::string line;
    while (std::getline(in, line)) {
        if (line.find(';') == std::string::npos) continue;
        auto p1 = line.find(';');
        auto p2 = line.find(';', p1 + 1);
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
        for (int i = 0; i < 10; ++i)
            if (U[i] & 1) u |= 1u << i;
        for (int i = 0; i < 25; ++i)
            if (V[i] & 1) v |= 1u << i;
        for (int i = 0; i < 10; ++i)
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
    long long steps = argc > 2 ? std::atoll(argv[2]) : 2000000;
    S seed = load_yaml(path);
    Rng rng{1};
    S s = seed;
    std::vector<Flip> fs;
    collect(s, fs);
    std::cout << "start rank=" << s.r << " flips=" << fs.size() << "\n";
    int best = s.r;
    long long reductions = 0;
    for (long long step = 1; step <= steps; ++step) {
        reduce_all(s);
        if (s.r < best) {
            best = s.r;
            std::cout << "rank " << best << " at step " << step << " reductions=" << reductions << "\n";
            if (best <= 39) break;
        }
        collect(s, fs);
        if (fs.empty()) {
            s = seed;
            continue;
        }
        bool moved = false;
        if ((step & 7) == 0) {
            int trials = (int)fs.size();
            int start = rng.bounded((int)fs.size());
            for (int t = 0; t < trials; ++t) {
                S T = s;
                if (!apply(T, fs[(start + t) % (int)fs.size()])) continue;
                int before = T.r;
                reduce_all(T);
                if (T.r < before || T.r < s.r) {
                    s = T;
                    reductions++;
                    moved = true;
                    break;
                }
            }
        }
        if (!moved) apply(s, fs[rng.bounded((int)fs.size())]);
        if (s.r > 55) s = seed;
    }
    std::cout << "done best=" << best << " reductions=" << reductions << "\n";
    return 0;
}
