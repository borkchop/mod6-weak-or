// Find order-2 sandwich symmetries (P,Q,R) of <4,4,4> that commute with or invert
// the C5 dual action of T = S^3.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <vector>

using namespace f16;

static uint16_t INV[1 << 16];
static uint8_t ISINV[1 << 16];

static void precompute_inv() {
    for (int m = 0; m < (1 << 16); m++) {
        ISINV[m] = 0;
        try {
            INV[m] = minv((uint16_t)m);
            ISINV[m] = 1;
        } catch (...) {
        }
    }
}

struct Term {
    uint16_t u, v, w;
};

static Term sandwich(Term t, uint16_t P, uint16_t Q, uint16_t R) {
    uint16_t Pt = mtrans(P), Qt = mtrans(Q), Rt = mtrans(R);
    Term o;
    o.u = mmul(mmul(INV[Pt], t.u), Qt);
    o.v = mmul(mmul(INV[Qt], t.v), Rt);
    o.w = mmul(mmul(P, t.w), INV[R]);
    return o;
}

static Term actT(const Action& A, Term t, bool inverse) {
    uint16_t P = inverse ? A.Tinv : A.T;
    uint16_t Pt = mtrans(P);
    uint16_t Ptinv = INV[Pt];
    uint16_t Pinv = INV[P];
    Term o;
    o.u = mmul(mmul(Ptinv, t.u), Pt);
    o.v = mmul(mmul(Ptinv, t.v), Pt);
    o.w = mmul(mmul(P, t.w), Pinv);
    return o;
}

static bool eq(Term a, Term b) { return a.u == b.u && a.v == b.v && a.w == b.w; }

int main() {
    precompute_inv();
    Action A;
    std::vector<uint16_t> invol;
    for (int m = 1; m < (1 << 16); m++) {
        if (!ISINV[m]) continue;
        if (mmul((uint16_t)m, (uint16_t)m) == mid()) invol.push_back((uint16_t)m);
    }
    fprintf(stderr, "involutions %zu\n", invol.size());

    // Probe terms: a few matrix units and one dense term.
    Term probes[6] = {
        {1u << 0, 1u << 0, 1u << 0},
        {1u << 1, 1u << 4, 1u << 0},
        {0xA53C, 0x3C5A, 0x1111},
        {0xFFFF, 0x0F0F, 0x8421},
        {0x1234, 0xFEDC, 0x00FF},
        {A.T, A.Tt, A.K[3]},
    };

    long long comm = 0, inv = 0, invol_ok = 0;
    FILE* fc = fopen("logs/z2_commuting.txt", "w");
    FILE* fi = fopen("logs/z2_inverting.txt", "w");

    for (uint16_t P : invol) {
        for (uint16_t Q : invol) {
            for (uint16_t R : invol) {
                // skip identity
                if (P == mid() && Q == mid() && R == mid()) continue;
                bool is_inv = true;
                bool is_comm = true;
                bool is_invert = true;
                for (Term t : probes) {
                    Term s = sandwich(t, P, Q, R);
                    Term ss = sandwich(s, P, Q, R);
                    if (!eq(ss, t)) { is_inv = false; break; }
                    Term left = sandwich(actT(A, t, false), P, Q, R);
                    Term right_c = actT(A, s, false);
                    Term right_i = actT(A, s, true);
                    if (!eq(left, right_c)) is_comm = false;
                    if (!eq(left, right_i)) is_invert = false;
                    if (!is_comm && !is_invert) break;
                }
                if (!is_inv) continue;
                invol_ok++;
                if (is_comm) {
                    comm++;
                    fprintf(fc, "%u %u %u\n", P, Q, R);
                } else if (is_invert) {
                    inv++;
                    fprintf(fi, "%u %u %u\n", P, Q, R);
                }
            }
        }
    }
    fclose(fc);
    fclose(fi);
    printf("sandwich_involutions %lld commuting %lld inverting %lld\n", invol_ok, comm, inv);
    return 0;
}
