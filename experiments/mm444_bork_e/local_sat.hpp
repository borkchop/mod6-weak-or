// Exact local rank search for small GF(2) tensors via MiniSat.
#pragma once
#include "gf2.hpp"
#include <unistd.h>

inline bool sat_local_rank(const SmallTen& T, int target, SmallDec& out, int timeout_s = 2) {
    if (target <= 0) return T.zero();
    if (T.zero()) { out.r = 0; return true; }
    if (target == 1) {
        uint8_t u, v, w;
        if (!is_rank1(T, u, v, w) || !u) return false;
        out.r = 1; out.u[0] = u; out.v[0] = v; out.w[0] = w;
        return true;
    }
    int a = T.a, b = T.b, c = T.c;
    if (a <= 0 || b <= 0 || c <= 0) return false;

    // Variables: for each term t, bits of u,v,w. 1-based MiniSat ids.
    auto uid = [&](int t, int i) { return 1 + t * (a + b + c) + i; };
    auto vid = [&](int t, int j) { return 1 + t * (a + b + c) + a + j; };
    auto wid = [&](int t, int k) { return 1 + t * (a + b + c) + a + b + k; };
    int next = 1 + target * (a + b + c);

    std::vector<std::array<int, 8>> clauses;
    auto add1 = [&](int x) { clauses.push_back({x, 0, 0, 0, 0, 0, 0, 1}); };
    auto add2 = [&](int x, int y) { clauses.push_back({x, y, 0, 0, 0, 0, 0, 2}); };
    auto add3 = [&](int x, int y, int z) { clauses.push_back({x, y, z, 0, 0, 0, 0, 3}); };
    auto add4 = [&](int x, int y, int z, int w) { clauses.push_back({x, y, z, w, 0, 0, 0, 4}); };

    // Nonzero factors.
    for (int t = 0; t < target; t++) {
        std::array<int, 8> cu{}, cv{}, cw{};
        cu[7] = a; cv[7] = b; cw[7] = c;
        for (int i = 0; i < a; i++) cu[i] = uid(t, i);
        for (int j = 0; j < b; j++) cv[j] = vid(t, j);
        for (int k = 0; k < c; k++) cw[k] = wid(t, k);
        clauses.push_back(cu);
        clauses.push_back(cv);
        clauses.push_back(cw);
    }

    // For each tensor entry, XOR of term contributions equals T.
    // contrib_{t,i,j,k} = u_ti & v_tj & w_tk
    for (int i = 0; i < a; i++)
        for (int j = 0; j < b; j++)
            for (int k = 0; k < c; k++) {
                std::vector<int> xs;
                for (int t = 0; t < target; t++) {
                    int p = next++;
                    int U = uid(t, i), V = vid(t, j), W = wid(t, k);
                    // p <=> U & V & W
                    add2(-p, U); add2(-p, V); add2(-p, W);
                    add4(p, -U, -V, -W);
                    xs.push_back(p);
                }
                // XOR chain
                int acc = xs[0];
                for (size_t q = 1; q < xs.size(); q++) {
                    int z = next++;
                    int x = acc, y = xs[q];
                    // z <=> x xor y
                    add3(-x, -y, -z);
                    add3(x, y, -z);
                    add3(x, -y, z);
                    add3(-x, y, z);
                    acc = z;
                }
                if (T.t[i][j][k]) add1(acc);
                else add1(-acc);
            }

    char in_tmpl[] = "/tmp/mm444_sat_XXXXXX";
    int fd = mkstemp(in_tmpl);
    if (fd < 0) return false;
    close(fd);
    std::string in_path = in_tmpl;
    std::string out_path = in_path + ".out";
    {
        std::ofstream f(in_path);
        f << "p cnf " << (next - 1) << " " << clauses.size() << "\n";
        for (auto& cl : clauses) {
            for (int t = 0; t < cl[7]; t++) f << cl[t] << " ";
            f << "0\n";
        }
    }
    std::string cmd = "minisat -cpu-lim=" + std::to_string(timeout_s) + " " + in_path + " " + out_path + " >/dev/null 2>&1";
    int rc = std::system(cmd.c_str());
    (void)rc;
    std::ifstream fo(out_path);
    std::string status;
    bool sat = false;
    if (fo && std::getline(fo, status) && status.find("SAT") != std::string::npos && status.find("UNSAT") == std::string::npos) {
        std::vector<int> val(next, 0);
        int lit;
        while (fo >> lit) {
            if (lit == 0) continue;
            int id = std::abs(lit);
            if (id < next) val[id] = lit > 0;
        }
        out.r = 0;
        for (int t = 0; t < target; t++) {
            uint8_t u = 0, v = 0, w = 0;
            for (int i = 0; i < a; i++) if (val[uid(t, i)]) u |= (uint8_t)(1u << i);
            for (int j = 0; j < b; j++) if (val[vid(t, j)]) v |= (uint8_t)(1u << j);
            for (int k = 0; k < c; k++) if (val[wid(t, k)]) w |= (uint8_t)(1u << k);
            if (u && v && w) {
                out.u[out.r] = u; out.v[out.r] = v; out.w[out.r] = w; out.r++;
            }
        }
        sat = out.r > 0 && out.r <= target;
    }
    std::remove(in_path.c_str());
    std::remove(out_path.c_str());
    return sat;
}

inline bool try_collapse_subset_sat(Scheme& S, const int* idx, int k, Rng& rng, bool use_sat) {
    SmallTen T;
    LocalMap M;
    if (!subset_small_tensor(S, idx, k, T, M)) return false;
    int mf = T.zero() ? 0 : max_flatten(T);
    if (mf >= k) return false;
    SmallDec D{};
    int nodes = 0;
    bool found = false;
    int target = k - 1;
    int vol = M.du * M.dv * M.dw;
    bool exact_ok = (k <= 4) || (std::min(M.du, std::min(M.dv, M.dw)) <= 3 && vol <= 48) || (vol <= 27);
    if (exact_ok) found = small_rank_search(T, target, D, nodes, 1500);
    if (!found) found = small_rank_heuristic(T, target, D, rng, 300);
    if (!found && use_sat && k <= 8 && M.du <= 4 && M.dv <= 4 && M.dw <= 4)
        found = sat_local_rank(T, target, D, 1);
    if (!found || D.r >= k) return false;
    Scheme backup = S;
    apply_small_dec(S, idx, k, D, M);
    full_reduce(S);
    if (!scheme_equals_matmul(S) || S.r >= backup.r) { S = backup; return false; }
    return true;
}
