// Enumerate small Boolean formulas over necklace/comparison atoms and
// report those that give a single SB cycle on a built-in grid.
#include <cstdint>
#include <iostream>
#include <vector>
#include <string>

using u64 = uint64_t;

static int M, N;
static u64 MN, MM;

static u64 ipow(int m, int n) {
    u64 r = 1;
    for (int i = 0; i < n; ++i) r *= (u64)m;
    return r;
}

static void decode_alpha(u64 idx, int* a, int len) {
    for (int i = len - 1; i >= 0; --i) {
        a[i] = (int)(idx % (u64)M);
        idx /= (u64)M;
    }
}

static bool is_neck(const int* s, int len) {
    for (int r = 1; r < len; ++r) {
        for (int i = 0; i < len; ++i) {
            int x = s[(i + r) % len];
            int y = s[i];
            if (x < y) return false;
            if (x > y) break;
        }
    }
    return true;
}

enum {
    F_NECK_ENDMAX = 0,
    F_NECK_FRONT0,
    F_NECK_END0,
    F_NECK_ALPHA,
    F_FIRST0,
    F_LAST0,
    F_FIRSTMAX,
    F_LASTMAX,
    F_FLT,
    F_FEQ,
    F_CONST,
    F_SUM0,
    F_MID0,
    F_HAS0,
    F_COUNT
};

static bool feat(int f, const int* a, int len) {
    int s[64];
    switch (f) {
        case F_NECK_ENDMAX:
            for (int i = 0; i < len; ++i) s[i] = a[i];
            s[len] = M - 1;
            return is_neck(s, len + 1);
        case F_NECK_FRONT0:
            s[0] = 0;
            for (int i = 0; i < len; ++i) s[i + 1] = a[i];
            return is_neck(s, len + 1);
        case F_NECK_END0:
            for (int i = 0; i < len; ++i) s[i] = a[i];
            s[len] = 0;
            return is_neck(s, len + 1);
        case F_NECK_ALPHA:
            return is_neck(a, len);
        case F_FIRST0: return a[0] == 0;
        case F_LAST0: return a[len - 1] == 0;
        case F_FIRSTMAX: return a[0] == M - 1;
        case F_LASTMAX: return a[len - 1] == M - 1;
        case F_FLT: return a[0] < a[len - 1];
        case F_FEQ: return a[0] == a[len - 1];
        case F_CONST: {
            for (int i = 1; i < len; ++i) if (a[i] != a[0]) return false;
            return true;
        }
        case F_SUM0: {
            int t = 0;
            for (int i = 0; i < len; ++i) t += a[i];
            return t % M == 0;
        }
        case F_MID0: return a[len / 2] == 0;
        case F_HAS0: {
            for (int i = 0; i < len; ++i) if (a[i] == 0) return true;
            return false;
        }
    }
    return false;
}

static int cycles_rule(int nfeat_mode, int f1, int n1, int f2, int n2, int f3, int n3, int comb) {
    // comb 0: OR of literals; comb 1: AND of literals; comb 2: (l1 OR l2) AND l3; comb 3: (l1 AND l2) OR l3
    std::vector<uint8_t> B(MM);
    int a[64];
    int len = N - 1;
    for (u64 idx = 0; idx < MM; ++idx) {
        decode_alpha(idx, a, len);
        bool l1 = feat(f1, a, len); if (n1) l1 = !l1;
        bool bump;
        if (nfeat_mode == 1) bump = l1;
        else {
            bool l2 = feat(f2, a, len); if (n2) l2 = !l2;
            if (nfeat_mode == 2) {
                bump = (comb == 1) ? (l1 && l2) : (l1 || l2);
            } else {
                bool l3 = feat(f3, a, len); if (n3) l3 = !l3;
                if (comb == 0) bump = l1 || l2 || l3;
                else if (comb == 1) bump = l1 && l2 && l3;
                else if (comb == 2) bump = (l1 || l2) && l3;
                else bump = (l1 && l2) || l3;
            }
        }
        // constants must bump for Hamiltonicity; do not force, rule must do it
        B[idx] = bump ? 1 : 0;
    }
    std::vector<int> succ(MN);
    for (u64 v = 0; v < MN; ++v) {
        u64 alpha = v % MM;
        int x1 = (int)(v / MM);
        int last = (x1 + (B[alpha] ? 1 : 0)) % M;
        succ[v] = (int)(alpha * (u64)M + (u64)last);
    }
    std::vector<uint8_t> seen(MN, 0);
    int c = 0;
    for (u64 s = 0; s < MN; ++s) {
        if (seen[s]) continue;
        ++c;
        u64 v = s;
        while (!seen[v]) {
            seen[v] = 1;
            v = (u64)succ[v];
        }
    }
    return c;
}

struct Inst { int m, n; };

static bool check_all(const std::vector<Inst>& grid, int mode, int f1, int n1, int f2, int n2, int f3, int n3, int comb) {
    for (auto in : grid) {
        M = in.m; N = in.n;
        MN = ipow(M, N);
        MM = ipow(M, N - 1);
        if (cycles_rule(mode, f1, n1, f2, n2, f3, n3, comb) != 1) return false;
    }
    return true;
}

int main() {
    std::vector<Inst> grid = {
        {2,3},{3,3},{4,3},{5,3},
        {2,5},{3,5},{4,5},
        {2,7},{3,7}
    };
    int hits = 0, tested = 0;
    // 1 literal
    for (int f1 = 0; f1 < F_COUNT; ++f1)
        for (int n1 = 0; n1 < 2; ++n1) {
            ++tested;
            if (check_all(grid, 1, f1, n1, 0, 0, 0, 0, 0)) {
                ++hits;
                std::cout << "HIT1 " << (n1?"!":"") << f1 << "\n";
            }
        }
    // 2 literals
    for (int f1 = 0; f1 < F_COUNT; ++f1)
    for (int f2 = f1; f2 < F_COUNT; ++f2)
    for (int n1 = 0; n1 < 2; ++n1)
    for (int n2 = 0; n2 < 2; ++n2)
    for (int comb = 0; comb < 2; ++comb) {
        ++tested;
        if (check_all(grid, 2, f1, n1, f2, n2, 0, 0, comb)) {
            ++hits;
            std::cout << "HIT2 comb" << comb << " " << (n1?"!":"") << f1
                      << " " << (n2?"!":"") << f2 << "\n";
        }
    }
    // 3 literals, distinct-ish
    for (int f1 = 0; f1 < F_COUNT; ++f1)
    for (int f2 = f1; f2 < F_COUNT; ++f2)
    for (int f3 = f2; f3 < F_COUNT; ++f3)
    for (int n1 = 0; n1 < 2; ++n1)
    for (int n2 = 0; n2 < 2; ++n2)
    for (int n3 = 0; n3 < 2; ++n3)
    for (int comb = 0; comb < 4; ++comb) {
        ++tested;
        if (check_all(grid, 3, f1, n1, f2, n2, f3, n3, comb)) {
            ++hits;
            std::cout << "HIT3 comb" << comb << " " << (n1?"!":"") << f1
                      << " " << (n2?"!":"") << f2 << " " << (n3?"!":"") << f3 << "\n";
        }
    }
    std::cerr << "tested " << tested << " hits " << hits << "\n";
    return 0;
}
