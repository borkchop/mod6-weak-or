"""Standalone check of symmetric weak-OR seeds, their lifts, and Z/6 MV families.

Independent of pairs.py / mvlib.py (only numpy + verify_mv6.py for the vector part).

A pair is two coefficient vectors in the binomial basis,
    g2(s) = sum_i c2[i-1] binom(s,i) mod 2,   g3(s) = sum_i c3[i-1] binom(s,i) mod 3,
with degrees d_p = len(c_p) (leading coefficient nonzero).  "covers W" means
g2(0) = g3(0) = 0 and for every s in [1,W]: g2(s) != 0 or g3(s) != 0, and the
first common zero is exactly s = W+1 (so W is sharp).

Checks:
 1. seeds          : sharp W, degrees, lambda = (W+1)/((d2+1)(d3+1))
 2. lifts          : lift2 / lift3 recomputed here from values + Newton interpolation;
                     the lifted coefficient vectors are then checked DIRECTLY
                     (degrees and sharp W by evaluation), and the predicted
                     W'+1 = 2(W+1) resp. 3(W+1), d2' = 2 d2 + 1 resp. d3' = 3 d3 + 2 are confirmed.
 3. Z/6 families   : every families/*.npz passed on the command line is checked
                     on all M^2 inner products (verify_mv6.check).
 4. tampers        : corrupted claims that must be rejected.
Prints VERIFIED / TAMPER_REJECTED lines; exit status 0 iff all pass.

usage: python3 verify_seeds_lifts.py [families/*.npz ...]
"""
import sys
from math import comb

import numpy as np

import verify_mv6

FAIL = []


def ev(c, p, s):
    return sum(ci * comb(s, i + 1) for i, ci in enumerate(c)) % p


def newton(vals, p):
    row = [v % p for v in vals]
    out = []
    for _ in range(len(row)):
        out.append(row[0])
        row = [(row[i + 1] - row[i]) % p for i in range(len(row) - 1)]
    assert out[0] == 0
    c = out[1:]
    while c and c[-1] == 0:
        c.pop()
    return c


def sharp_W(c2, c3, limit=200000):
    """first common zero minus 1 (None if g(0) != 0 or no common zero below limit)"""
    if ev(c2, 2, 0) or ev(c3, 3, 0):
        return None
    for s in range(1, limit):
        if ev(c2, 2, s) == 0 and ev(c3, 3, s) == 0:
            return s - 1
    return None


def period(c, p):
    P = 1
    while P <= len(c):
        P *= p
    return P


def lift2(c2, c3):
    P3 = period(c3, 3)
    alpha = (P3 + 1) // 2
    L = 2 * (len(c2) + 1) + 2 * P3 + 2      # > new degrees; Newton recovers them exactly
    v2 = [(s % 2 + (1 + s % 2) * ev(c2, 2, s // 2)) % 2 for s in range(L)]
    v3 = [ev(c3, 3, alpha * s) for s in range(L)]
    return newton(v2, 2), newton(v3, 3)


def lift3(c2, c3):
    P2 = period(c2, 2)
    beta = next(x for x in range(1, 3 * P2 + 2) if (3 * x) % P2 == 1 % P2)
    L = 3 * (len(c3) + 1) + 2 * P2 + 3
    v3 = [(s % 3 + (1 - (s % 3) ** 2) * ev(c3, 3, s // 3)) % 3 for s in range(L)]
    v2 = [ev(c2, 2, beta * s) for s in range(L)]
    return newton(v2, 2), newton(v3, 3)


def report(ok, label):
    print(("VERIFIED " if ok else "FAILED   ") + label)
    if not ok:
        FAIL.append(label)


def tamper(rejected, label):
    print(("TAMPER_REJECTED " if rejected else "TAMPER_ACCEPTED(!) ") + label)
    if not rejected:
        FAIL.append("tamper " + label)


SEEDS = {
    "bbr (6=2*3)": ([1], [1, 2], 5),          # g2 = s mod 2, g3 = [s != 0 mod 3] (deg 2)
    "exact3 b=1": ([1], [1], 5),              # g3 = s mod 3
    "mixed deg-3 (27)": ([1, 1, 1], [0, 2, 1], 27),
    "pure F3 deg 3": ([], [1, 2, 1], 6),
    "pure F3 deg 9": ([], [1, 2, 1, 2, 1, 2, 1, 2, 1], 18),
}


def pure_seed(b):
    """degree 3^(b-1) F_3 function: c*[s mod 3^(b-1) != 0] + c*digit_{b-1}(s); covers [1, 2*3^(b-1)]"""
    q = 3 ** (b - 1)
    vals = [((1 if (s % q) else 0) + (s // q) % 3) % 3 for s in range(3 * q)]
    return newton(vals, 3)


def main(npz):
    print("== 1. seeds")
    for name, (c2, c3, W) in SEEDS.items():
        Wc = sharp_W(c2, c3)
        lam = (W + 1) / ((len(c2) + 1) * (len(c3) + 1))
        report(Wc == W, f"seed {name}: d2={len(c2)} d3={len(c3)} W={Wc} (claimed {W}) lambda={lam:.4f}")
    for b in (2, 3, 4, 5):
        c3 = pure_seed(b)
        W = sharp_W([], c3)
        q = 3 ** (b - 1)
        report(len(c3) == q and W == 2 * q,
               f"pure F3 seed b={b}: deg={len(c3)} (=3^{b-1}) W={W} (=2*3^{b-1}) lambda={(W + 1) / (len(c3) + 1):.4f}")

    print("== 2. lifts (lifted pairs checked directly)")
    for name, (c2, c3, W) in SEEDS.items():
        cur, curW = (c2, c3), W
        for step in "2323":
            d2, d3 = len(cur[0]), len(cur[1])
            new = lift2(*cur) if step == "2" else lift3(*cur)
            predW = 2 * (curW + 1) - 1 if step == "2" else 3 * (curW + 1) - 1
            pd2 = (2 * d2 + 1 if step == "2" else d2)
            pd3 = (d3 if step == "2" else 3 * d3 + 2)
            Wn = sharp_W(*new)
            ok = Wn == predW and len(new[0]) <= pd2 and len(new[1]) <= pd3
            lam = (Wn + 1) / ((len(new[0]) + 1) * (len(new[1]) + 1))
            report(ok, f"lift{step} of [{name}]: d2={len(new[0])}<={pd2} d3={len(new[1])}<={pd3} "
                       f"W={Wn} (pred {predW}) lambda={lam:.4f}")
            cur, curW = new, Wn
    # the a=4, j=2 instance asked about: 4 x lift2 of the pure degree-9 seed
    cur = ([], pure_seed(3))
    for _ in range(4):
        cur = lift2(*cur)
    Wn = sharp_W(*cur)
    report(Wn == 303 and len(cur[0]) == 15 and len(cur[1]) == 9,
           f"a=4,j=2 instance: d2={len(cur[0])} d3={len(cur[1])} W={Wn} (=16*19-1) lambda={(Wn + 1) / 160:.4f}")

    print("== 3. Z/6 matching-vector families")
    for path in npz:
        z = np.load(path)
        bd, bo, k = verify_mv6.check(z["U"], z["V"])
        M = z["U"].shape[0]
        report(bd == 0 and bo == 0 and k == M * M,
               f"{path}: M={M} m={z['U'].shape[1]} pairs={k} bad_diag={bd} bad_off={bo}")

    print("== 4. tampers")
    c2, c3, W = SEEDS["mixed deg-3 (27)"]
    tamper(sharp_W(c2, c3) != W + 1, "claim W=28 for the degree-3 seed (true sharp W is 27)")
    tamper(sharp_W(c2 + [0], [1] + c3[1:]) != 27, "perturb c3[0] of the degree-3 seed")
    tamper(sharp_W(c2, []) != 27, "drop g3 entirely (g3 := 0) from the degree-3 seed")
    # naive pairing of the pure seed with g2=[s != 0 mod 16] (no composition with alpha)
    g2 = newton([0 if s % 16 == 0 else 1 for s in range(16)], 2)
    Wn = sharp_W(g2, pure_seed(3))
    tamper(Wn != 303, f"naive pairing (g2=[s!=0 mod 16], raw pure seed) claimed W=303; actual W={Wn}")
    # lift with the wrong multiplier (alpha=1) must not double W
    c2s, c3s, Ws = SEEDS["pure F3 deg 9"]
    v2 = [(s % 2 + (1 + s % 2) * ev(c2s, 2, s // 2)) % 2 for s in range(80)]
    bad = (newton(v2, 2), c3s)
    tamper(sharp_W(*bad) != 2 * (Ws + 1) - 1, "lift2 without the alpha substitution")
    if npz:
        z = np.load(npz[0])
        U, V = z["U"].copy(), z["V"].copy()
        U[1] = U[0]
        bd, bo, _ = verify_mv6.check(U, V, stop_early=True)
        tamper(bd + bo > 0, f"{npz[0]}: duplicate u_1 := u_0")
        V = z["V"].copy(); V[0] = 0
        bd, bo, _ = verify_mv6.check(z["U"], V, stop_early=True)
        tamper(bd + bo > 0, f"{npz[0]}: zero v_0")
    print("ALL PASS" if not FAIL else f"FAILURES: {FAIL}")
    return not FAIL


if __name__ == "__main__":
    sys.exit(0 if main(sys.argv[1:]) else 1)
