// Fast local search / greedy clique for Z/6Z matching-vector families.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;

static inline int mod6(int x) {
    x %= 6;
    if (x < 0) x += 6;
    return x;
}

struct Family {
    int M, m;
    vector<int> U, V; // row-major M*m
};

static int ip(const vector<int>& U, const vector<int>& V, int M, int m, int i, int j) {
    int s = 0;
    const int* u = &U[i * m];
    const int* v = &V[j * m];
    for (int k = 0; k < m; ++k) s += u[k] * v[k];
    return mod6(s);
}

static int violations(const Family& F) {
    int bad = 0;
    for (int i = 0; i < F.M; ++i) {
        for (int j = 0; j < F.M; ++j) {
            int val = ip(F.U, F.V, F.M, F.m, i, j);
            if (i == j) bad += (val != 0);
            else bad += (val == 0);
        }
    }
    return bad;
}

static void random_family(Family& F, mt19937& rng) {
    uniform_int_distribution<int> dist(0, 5);
    for (int i = 0; i < F.M * F.m; ++i) {
        F.U[i] = dist(rng);
        F.V[i] = dist(rng);
    }
}

static bool local_search(Family& F, mt19937& rng, int max_iters) {
    int best = violations(F);
    if (best == 0) return true;
    uniform_int_distribution<int> rowdist(0, F.M - 1);
    uniform_int_distribution<int> coldist(0, F.m - 1);
    uniform_int_distribution<int> sidedist(0, 1);
    uniform_int_distribution<int> valdist(0, 5);
    for (int it = 0; it < max_iters; ++it) {
        int i = rowdist(rng);
        int k = coldist(rng);
        int side = sidedist(rng);
        int old = side ? F.V[i * F.m + k] : F.U[i * F.m + k];
        int neu = valdist(rng);
        if (neu == old) continue;
        if (side) F.V[i * F.m + k] = neu;
        else F.U[i * F.m + k] = neu;
        int now = violations(F);
        if (now <= best || (rng() % 50 == 0)) {
            best = now;
            if (best == 0) return true;
        } else {
            if (side) F.V[i * F.m + k] = old;
            else F.U[i * F.m + k] = old;
        }
    }
    return violations(F) == 0;
}

static void print_family(const Family& F) {
    cout << "FOUND " << F.M << " " << F.m << "\n";
    for (int i = 0; i < F.M; ++i) {
        for (int k = 0; k < F.m; ++k) {
            if (k) cout << ' ';
            cout << F.U[i * F.m + k];
        }
        cout << " | ";
        for (int k = 0; k < F.m; ++k) {
            if (k) cout << ' ';
            cout << F.V[i * F.m + k];
        }
        cout << "\n";
    }
}

// Symmetric isotropic greedy + swap search.
static int sqmod[6] = {0, 1, 4, 3, 4, 1};

static bool isotropic(const vector<int>& u) {
    int s = 0;
    for (int x : u) s += sqmod[x];
    return mod6(s) == 0;
}

static int ipu(const vector<int>& a, const vector<int>& b) {
    int s = 0;
    for (size_t i = 0; i < a.size(); ++i) s += a[i] * b[i];
    return mod6(s);
}

static vector<vector<int>> all_isotropic(int m) {
    vector<vector<int>> out;
    vector<int> cur(m, 0);
    function<void(int)> rec = [&](int idx) {
        if (idx == m) {
            if (isotropic(cur)) out.push_back(cur);
            return;
        }
        for (int v = 0; v < 6; ++v) {
            cur[idx] = v;
            rec(idx + 1);
        }
    };
    rec(0);
    return out;
}

static vector<int> greedy_clique(const vector<vector<int>>& verts, mt19937& rng) {
    vector<int> order(verts.size());
    iota(order.begin(), order.end(), 0);
    shuffle(order.begin(), order.end(), rng);
    vector<int> clique;
    for (int idx : order) {
        bool ok = true;
        for (int c : clique) {
            if (ipu(verts[idx], verts[c]) == 0) {
                ok = false;
                break;
            }
        }
        if (ok) clique.push_back(idx);
    }
    return clique;
}

int main(int argc, char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (argc < 4) {
        cerr << "usage: search_mv MODE m M_or_unused seed [time_ms]\n";
        return 1;
    }
    string mode = argv[1];
    int m = stoi(argv[2]);
    int Mtarget = stoi(argv[3]);
    uint64_t seed = stoull(argv[4]);
    int time_ms = (argc >= 6) ? stoi(argv[5]) : 20000;
    mt19937 rng(seed);
    auto t0 = chrono::steady_clock::now();
    auto elapsed = [&]() {
        return chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - t0).count();
    };

    if (mode == "asym") {
        Family F{Mtarget, m, vector<int>(Mtarget * m), vector<int>(Mtarget * m)};
        int restarts = 0;
        while (elapsed() < time_ms) {
            random_family(F, rng);
            int iters = 2000 + 50 * Mtarget * m;
            if (local_search(F, rng, iters)) {
                print_family(F);
                return 0;
            }
            ++restarts;
        }
        cout << "FAIL asym restarts " << restarts << " best_seen_not_tracked\n";
        return 0;
    }

    if (mode == "sym") {
        if (m > 6) {
            cout << "FAIL sym m too large for enumerate\n";
            return 0;
        }
        auto verts = all_isotropic(m);
        int best = 0;
        vector<int> bestc;
        int tries = 0;
        while (elapsed() < time_ms) {
            auto c = greedy_clique(verts, rng);
            // local improvement: try add
            bool improved = true;
            while (improved) {
                improved = false;
                for (int i = 0; i < (int)verts.size(); ++i) {
                    bool ok = true;
                    for (int cidx : c) {
                        if (i == cidx || ipu(verts[i], verts[cidx]) == 0) {
                            ok = false;
                            break;
                        }
                    }
                    if (ok) {
                        c.push_back(i);
                        improved = true;
                    }
                }
            }
            if ((int)c.size() > best) {
                best = (int)c.size();
                bestc = c;
            }
            ++tries;
        }
        cout << "SYM_BEST " << best << " tries " << tries << " verts " << verts.size() << "\n";
        Family F{best, m, vector<int>(best * m), vector<int>(best * m)};
        for (int i = 0; i < best; ++i) {
            for (int k = 0; k < m; ++k) {
                F.U[i * m + k] = verts[bestc[i]][k];
                F.V[i * m + k] = verts[bestc[i]][k];
            }
        }
        if (best > 0 && violations(F) == 0) print_family(F);
        return 0;
    }

    cerr << "unknown mode\n";
    return 1;
}
