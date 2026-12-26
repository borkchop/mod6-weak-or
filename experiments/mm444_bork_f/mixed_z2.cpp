// Enumerate the order-2 families in the three transpose cosets and test whether
// any commutes with or inverts the dual C5 action of T = S^3.
#include "f16.hpp"

#include <cstdint>
#include <cstdio>
#include <vector>

using namespace f16;

static uint16_t INV[1 << 16];
static uint16_t TR[1 << 16];
static std::vector<uint16_t> GL;
static std::vector<uint16_t> SYM;

struct Term { uint16_t u, v, w; };

static Term sandwich(Term t, uint16_t P, uint16_t Q, uint16_t R) {
    return {
        mmul(mmul(INV[TR[P]], t.u), TR[Q]),
        mmul(mmul(INV[TR[Q]], t.v), TR[R]),
        mmul(mmul(P, t.w), INV[R]),
    };
}

static Term sigma(Term t, int which) {
    if (which == 0) return {TR[t.v], TR[t.u], TR[t.w]};
    if (which == 1) return {TR[t.u], t.w, t.v};
    return {t.w, TR[t.v], t.u};
}

static Term actT(const Action& A, Term t, bool inverse) {
    uint16_t P = inverse ? A.Tinv : A.T;
    uint16_t Pt = TR[P];
    return {
        mmul(mmul(INV[Pt], t.u), Pt),
        mmul(mmul(INV[Pt], t.v), Pt),
        mmul(mmul(P, t.w), INV[P]),
    };
}

static bool eq(Term a, Term b) { return a.u == b.u && a.v == b.v && a.w == b.w; }

static Term apply_s(Term t, int which, uint16_t P, uint16_t Q, uint16_t R) {
    return sandwich(sigma(t, which), P, Q, R);
}

static const Term PROBES[6] = {
    {0x8421, 0x8421, 0x8421},
    {0xA53C, 0x3C5A, 0x1111},
    {0x1234, 0xFEDC, 0x00FF},
    {1u << 1, 1u << 4, 1u << 0},
    {0xFFFF, 0x0F0F, 0x8421},
    {0x00FF, 0xFF00, 0x8421},
};

static bool order2(int which, uint16_t P, uint16_t Q, uint16_t R) {
    for (Term t : PROBES) {
        Term s2 = apply_s(apply_s(t, which, P, Q, R), which, P, Q, R);
        if (!eq(s2, t)) return false;
    }
    return true;
}

static void classify(const Action& A, int which, uint16_t P, uint16_t Q, uint16_t R,
                     long long& order2n, long long& comm, long long& inv, FILE* out) {
    if (!order2(which, P, Q, R)) return;
    order2n++;
    bool is_c = true, is_i = true;
    for (Term t : PROBES) {
        Term left = apply_s(actT(A, t, false), which, P, Q, R);
        Term mid = apply_s(t, which, P, Q, R);
        if (!eq(left, actT(A, mid, false))) is_c = false;
        if (!eq(left, actT(A, mid, true))) is_i = false;
    }
    if (is_c) {
        comm++;
        fprintf(out, "{\"sigma\":%d,\"P\":%u,\"Q\":%u,\"R\":%u,\"kind\":\"commute\"}\n", which, P, Q, R);
    } else if (is_i) {
        inv++;
        if (inv <= 3)
            fprintf(out, "{\"sigma\":%d,\"P\":%u,\"Q\":%u,\"R\":%u,\"kind\":\"invert\"}\n", which, P, Q, R);
    }
}

int main() {
    if (mid() != 0x8421) {
        fprintf(stderr, "identity packing mismatch\n");
        return 1;
    }
    for (int m = 0; m < (1 << 16); m++) TR[m] = mtrans((uint16_t)m);
    for (int m = 1; m < (1 << 16); m++) {
        try {
            INV[m] = minv((uint16_t)m);
            GL.push_back((uint16_t)m);
            if (TR[m] == (uint16_t)m) SYM.push_back((uint16_t)m);
        } catch (...) {}
    }
    Action A;
    FILE* out = fopen("logs/mixed_z2.jsonl", "w");

    // Necessity scans on |GL|^2: a slot of s^2 that does not depend on the
    // remaining matrix must match the closed-form family.
    long long nec0 = 0, exc0 = 0;
    for (uint16_t P : GL) {
        for (uint16_t R : GL) {
            bool fix = true;
            for (uint16_t W : { (uint16_t)0x8421, (uint16_t)0x00FF, (uint16_t)0x1234 }) {
                Term t{0x8421, 0x8421, W};
                Term s2 = apply_s(apply_s(t, 0, P, 0x8421, R), 0, P, 0x8421, R);
                if (s2.w != W) { fix = false; break; }
            }
            if (!fix) continue;
            nec0++;
            if (!(TR[P] == P && R == P)) exc0++;
        }
    }

    long long o0 = 0, c0 = 0, i0 = 0;
    long long family0_fail = 0;
    for (uint16_t P : SYM) {
        for (uint16_t Q : SYM) {
            if (!order2(0, P, Q, P)) family0_fail++;
            classify(A, 0, P, Q, P, o0, c0, i0, out);
        }
    }
    // Outside the family, sample? Full complement is |GL|^3. Check every
    // symmetric-P, R=P, non-symmetric Q, which the family excludes.
    long long outside0 = 0;
    for (uint16_t P : SYM) {
        for (uint16_t Q : GL) {
            if (TR[Q] == Q) continue;
            if (order2(0, P, Q, P)) outside0++;
        }
    }

    long long o1 = 0, c1 = 0, i1 = 0, family1_fail = 0;
    for (uint16_t P : SYM) {
        if (!order2(1, P, P, P)) family1_fail++;
        classify(A, 1, P, P, P, o1, c1, i1, out);
    }

    long long o2 = 0, c2 = 0, i2 = 0, family2_fail = 0;
    for (uint16_t P : SYM) {
        for (uint16_t Q : GL) {
            uint16_t R = TR[Q];
            if (!order2(2, P, Q, R)) family2_fail++;
            classify(A, 2, P, Q, R, o2, c2, i2, out);
        }
    }

    // Necessity for sigma 2: if s^2 fixes W on probes with a dummy? Scan P,R
    // is not the right slice. Instead scan every P and, for Q = I, every R,
    // and record whether order-2 forces P symmetric and R = Q^T = I.
    long long nec2 = 0, exc2 = 0;
    for (uint16_t P : GL) {
        for (uint16_t R : GL) {
            if (!order2(2, P, 0x8421, R)) continue;
            nec2++;
            if (!(TR[P] == P && R == TR[0x8421])) exc2++;
        }
    }

    printf("sym %zu\n", SYM.size());
    printf("sigma0 Wnecessity survivors %lld exceptions %lld\n", nec0, exc0);
    printf("sigma0 family_fail %lld outside_nonsymQ %lld order2 %lld commute %lld invert %lld\n",
           family0_fail, outside0, o0, c0, i0);
    printf("sigma1 family_fail %lld order2 %lld commute %lld invert %lld\n",
           family1_fail, o1, c1, i1);
    printf("sigma2 family_fail %lld order2 %lld commute %lld invert %lld\n",
           family2_fail, o2, c2, i2);
    printf("sigma2 Q=I order2 %lld exceptions_to_closed_form %lld\n", nec2, exc2);
    fclose(out);
    return 0;
}
