#!/usr/bin/env python3
"""Standalone verifier for Wave 39A higher-modulus projections.

Rebuilds covering polynomials, Grolmusz families, and finite-field seeds
from the definitions. It does not import the search programs. A tampered
family must be rejected.

Exit status 0 only when every check passes. The last lines are
VERIFIED, TAMPER_REJECTED, and either CAPTURE or NO_CAPTURE.
"""
from __future__ import annotations

import sys
from math import comb

STANDING = {6: 124, 17: 8228, 18: 9844, 20: 19114, 24: 45357}
UNITS30 = (1, 7, 11, 13, 17, 19, 23, 29)


def fail(msg: str) -> None:
    raise AssertionError(msg)


def gq(s: int, q: int) -> int:
    acc = 0
    sign = 1
    for j in range(1, q):
        acc += sign * comb(s, j)
        sign = -sign
    return acc


def bbr6(s: int, e2: int, e3: int) -> int:
    return (3 * gq(s, 2**e2) + 4 * gq(s, 3**e3)) % 6


def bbr30(s: int, e2: int, e3: int, e5: int) -> int:
    g2 = gq(s, 2**e2) % 2
    g3 = gq(s, 3**e3) % 3
    g5 = gq(s, 5**e5) % 5
    return (15 * g2 + 10 * g3 + 6 * g5) % 30


def cover_w(values: list[int], modulus: int) -> int:
    if values[0] % modulus != 0:
        fail("covering polynomial is nonzero at weight 0")
    for s in range(1, len(values)):
        if values[s] % modulus == 0:
            return s - 1
    return len(values) - 1


def weight_degree(values: list[int], p: int) -> int:
    row = [v % p for v in values]
    deg = -1
    for k in range(len(values)):
        if row[0] % p:
            deg = k
        row = [(row[i + 1] - row[i]) % p for i in range(len(row) - 1)]
        if not row:
            break
    return deg


def monomials(h: int, degree: int) -> list[int]:
    return [mask for mask in range(1 << h) if mask.bit_count() <= degree]


def grolmusz(h: int, values: list[int], modulus: int, degree: int):
    mons = monomials(h, degree)
    n = 1 << h
    U, V = [], []
    for b in range(n):
        coef = []
        for mask in mons:
            c = 0
            sub = mask
            while True:
                w = (b ^ sub).bit_count()
                sign = -1 if ((mask.bit_count() - sub.bit_count()) & 1) else 1
                c += sign * (values[w] % modulus)
                if sub == 0:
                    break
                sub = (sub - 1) & mask
            coef.append(c % modulus)
        V.append(coef)
        U.append([1 if (b & mask) == mask else 0 for mask in mons])
    return U, V


def check_mv(U, V, modulus: int) -> bool:
    m = len(U[0])
    size = len(U)
    for i in range(size):
        if sum(U[i][k] * V[i][k] for k in range(m)) % modulus != 0:
            return False
        for j in range(size):
            if i != j and sum(U[i][k] * V[j][k] for k in range(m)) % modulus == 0:
                return False
    return True


def reduce_family(U, V, modulus: int = 6):
    return (
        [[x % modulus for x in row] for row in U],
        [[x % modulus for x in row] for row in V],
    )


def tamper_rejected(U, V) -> bool:
    Ut = [row[:] for row in U]
    Vt = [row[:] for row in V]
    Ut[0][0] = (Ut[0][0] + 1) % 6
    if not check_mv(Ut, Vt, 6):
        return True
    Vt[0][0] = (Vt[0][0] + 1) % 6
    return not check_mv(U, Vt, 6)


# Finite fields, same models as the search: F4 with w^2 = w+1, F9 with alpha^2 = 2.
F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)


def f4_mul(a, b):
    return F4_MUL[a][b]


def f4_add(a, b):
    return a ^ b


def f9_add(x, y):
    return ((x % 3 + y % 3) % 3) + 3 * ((x // 3 + y // 3) % 3)


def f9_mul(x, y):
    a, b, c, d = x % 3, x // 3, y % 3, y // 3
    return ((a * c + 2 * b * d) % 3) + 3 * ((a * d + b * c) % 3)


def crt6(a2, a3):
    for r in range(6):
        if r % 2 == a2 and r % 3 == a3:
            return r
    fail("crt6")


def field_seeds():
    def ip4(u, v):
        s = 0
        for a, b in zip(u, v):
            s = f4_add(s, f4_mul(a, b))
        return s

    def ip9(u, v):
        s = 0
        for a, b in zip(u, v):
            s = f9_add(s, f9_mul(a, b))
        return s

    U4, V4 = [], []
    for a in range(4):
        for b in range(4):
            for c in range(4):
                if a == b == c == 0:
                    continue
                u = (a, b, c)
                placed = False
                for d in range(4):
                    for e in range(4):
                        for f in range(4):
                            if d == e == f == 0:
                                continue
                            v = (d, e, f)
                            if ip4(u, v) != 0:
                                continue
                            if any(ip4(U4[i], v) == 0 or ip4(u, V4[i]) == 0 for i in range(len(U4))):
                                continue
                            U4.append(u)
                            V4.append(v)
                            placed = True
                            break
                        if placed:
                            break
                    if placed:
                        break
                if len(U4) >= 16:
                    break
            if len(U4) >= 16:
                break
        if len(U4) >= 16:
            break

    U9, V9 = [], []
    for a in range(9):
        for b in range(9):
            if a == b == 0:
                continue
            u = (a, b)
            placed = False
            for d in range(9):
                for e in range(9):
                    if d == e == 0:
                        continue
                    v = (d, e)
                    if ip9(u, v) != 0:
                        continue
                    if any(ip9(U9[i], v) == 0 or ip9(u, V9[i]) == 0 for i in range(len(U9))):
                        continue
                    U9.append(u)
                    V9.append(v)
                    placed = True
                    break
                if placed:
                    break
            if len(U9) >= 16:
                break
        if len(U9) >= 16:
            break
    return U4, V4, U9, V9


def project_fields(U4, V4, U9, V9, trace: bool):
    size = min(len(U4), len(U9))
    U, V = [], []
    for i in range(size):
        bU = [0] * 6
        bV = [0] * 6
        tU = [0] * 6
        tV = [0] * 6
        for k in range(3):
            if trace:
                xu, xv = U4[i][k], V4[i][k]
                bU[k] = f4_add(xu, f4_mul(xu, xu)) & 1
                bV[k] = f4_add(xv, f4_mul(xv, xv)) & 1
            else:
                bU[2 * k] = U4[i][k] & 1
                bU[2 * k + 1] = (U4[i][k] >> 1) & 1
                bV[2 * k] = V4[i][k] & 1
                bV[2 * k + 1] = (V4[i][k] >> 1) & 1
        for k in range(2):
            if trace:
                tU[k] = (2 * (U9[i][k] % 3)) % 3
                tV[k] = (2 * (V9[i][k] % 3)) % 3
            else:
                tU[2 * k] = U9[i][k] % 3
                tU[2 * k + 1] = U9[i][k] // 3
                tV[2 * k] = V9[i][k] % 3
                tV[2 * k + 1] = V9[i][k] // 3
        U.append([crt6(bU[k] & 1, tU[k] % 3) for k in range(6)])
        V.append([crt6(bV[k] & 1, tV[k] % 3) for k in range(6)])
    return U, V


def main() -> int:
    checks = 0

    # Residue obstruction: nonzero residues that vanish after reduction mod 6.
    for modulus, expect in ((12, [6]), (18, [6, 12]), (30, [6, 12, 18, 24])):
        got = [r for r in range(1, modulus) if r % 6 == 0]
        if got != expect:
            fail(f"residue list mod {modulus}: {got}")
        checks += 1

    if bbr30(6, 1, 1, 1) != 6 or bbr30(6, 1, 1, 1) % 6 != 0:
        fail("weight-6 leak identity failed")
    checks += 1

    beats = 0
    best_lambda = 0.0
    indicator_full = 0
    indicator_rows = 0
    for e2 in range(1, 5):
        for e3 in range(1, 4):
            period6 = (2**e2) * (3**e3)
            native = [bbr6(s, e2, e3) for s in range(period6)]
            w6 = cover_w(native, 6)
            lam6 = (w6 + 1) / ((2**e2) * (3**e3))
            best_lambda = max(best_lambda, lam6)
            checks += 1
            for e5 in range(1, 3):
                period = period6 * (5**e5)
                raw = [bbr30(s, e2, e3, e5) for s in range(period)]
                if cover_w(raw, 30) != period - 1:
                    fail(f"Z/30 covering failed at {(e2, e3, e5)}")
                red = [v % 6 for v in raw]
                wred = cover_w(red, 6)
                if wred > w6:
                    beats += 1
                lam = (wred + 1) / ((2**e2) * (3**e3))
                best_lambda = max(best_lambda, lam)
                for u in UNITS30:
                    scaled = [((u * v) % 30) % 6 for v in raw]
                    if cover_w(scaled, 6) != wred:
                        fail(f"unit {u} changed the reduced range at {(e2, e3, e5)}")
                indicator = [0 if v % 30 == 0 else 1 for v in raw]
                n = period - 1
                d2 = weight_degree(indicator, 2)
                d3 = weight_degree(indicator, 3)
                indicator_rows += 1
                if d2 == n and d3 == n:
                    indicator_full += 1
                # The reduced symmetric function must stay inside the two-prime degrees.
                if weight_degree(red, 2) > 2**e2 - 1 or weight_degree(red, 3) > 3**e3 - 1:
                    fail(f"reduced degree exceeded the 2/3 exponent at {(e2, e3, e5)}")
                checks += 1

    if beats != 0:
        fail(f"reduced covering beat the native Z/6 range {beats} times")
    if best_lambda > 2:
        fail(f"lambda {best_lambda} exceeds 2")
    checks += 1

    # Small Grolmusz families.
    vals6 = [bbr6(s, 2, 1) for s in range(5)]
    U, V = grolmusz(4, vals6, 6, 3)
    Ur, Vr = reduce_family(U, V)
    if not check_mv(Ur, Vr, 6):
        fail("native Z/6 family at h=4 is not matching")
    checks += 1
    if not tamper_rejected(Ur, Vr):
        fail("tamper of the native family was accepted")
    checks += 1

    vals30_h4 = [bbr30(s, 1, 1, 1) for s in range(5)]
    U30, V30 = grolmusz(4, vals30_h4, 30, 4)
    if not check_mv(U30, V30, 30):
        fail("Z/30 family at h=4 is not matching mod 30")
    Ur, Vr = reduce_family(U30, V30)
    if not check_mv(Ur, Vr, 6):
        fail("Z/30 family at h=4 did not survive reduction")
    if Ur and len(Ur) > STANDING.get(len(Ur[0]), 10**9):
        fail("unexpected record smash at h=4")
    checks += 1
    if not tamper_rejected(Ur, Vr):
        fail("tamper of the reduced h=4 family was accepted")
    checks += 1

    vals30_h6 = [bbr30(s, 1, 1, 1) for s in range(7)]
    U30, V30 = grolmusz(6, vals30_h6, 30, 4)
    if not check_mv(U30, V30, 30):
        fail("Z/30 family at h=6 is not matching mod 30")
    Ur, Vr = reduce_family(U30, V30)
    if check_mv(Ur, Vr, 6):
        fail("Z/30 family at h=6 survived reduction mod 6")
    checks += 1
    affine_ok = 0
    for a in range(6):
        for b in range(6):
            Ua = [[(a * x + b) % 6 for x in row] for row in U30]
            Va = [[(a * x + b) % 6 for x in row] for row in V30]
            if check_mv(Ua, Va, 6):
                affine_ok += 1
    if affine_ok:
        fail(f"{affine_ok} affine projections repaired the h=6 leak")
    checks += 1

    # A reduced family that does survive must still sit below the standing records
    # at every recorded dimension, and its size is 2^h.
    vals30_h8 = [bbr30(s, 2, 1, 1) for s in range(9)]
    # period 4*3*5=60, reduced range: recompute quickly
    red_range = cover_w([bbr30(s, 2, 1, 1) % 6 for s in range(60)], 6)
    if red_range < 8:
        fail("h=8 reduction range is unexpectedly short")
    U30, V30 = grolmusz(8, vals30_h8, 30, 4)
    if not check_mv(U30, V30, 30):
        fail("Z/30 family at h=8 is not matching mod 30")
    Ur, Vr = reduce_family(U30, V30)
    if not check_mv(Ur, Vr, 6):
        fail("Z/30 family at h=8 did not survive reduction")
    dim = len(Ur[0])
    size = len(Ur)
    if dim in STANDING and size > STANDING[dim]:
        fail(f"record smash at dimension {dim}")
    if size >= STANDING[6]:
        # size 256 exceeds 124, but the dimension is far above 6, so this is not
        # a dimension-6 record. The standing comparison is dimension-wise.
        pass
    checks += 1
    if not tamper_rejected(Ur, Vr):
        fail("tamper of the reduced h=8 family was accepted")
    checks += 1

    U4, V4, U9, V9 = field_seeds()
    if len(U4) < 2 or len(U9) < 2:
        fail("finite-field seeds stayed trivial")
    checks += 1
    for trace in (False, True):
        U, V = project_fields(U4, V4, U9, V9, trace)
        if check_mv(U, V, 6) and len(U) > STANDING[6]:
            fail("field projection beat the dimension-6 record")
        if check_mv(U, V, 6):
            # A valid projection is allowed only if it does not beat a standing record.
            if len(U[0]) in STANDING and len(U) > STANDING[len(U[0])]:
                fail("field projection beat a standing record")
        checks += 1

    # Tamper suite: a claimed matching family with one coordinate changed.
    if tamper_rejected(Ur, Vr) is False:
        fail("tamper suite missed")
    forged_U = [row[:] for row in Ur]
    forged_V = [row[:] for row in Vr]
    forged_U[1][0] = (forged_U[1][0] + 1) % 6
    if check_mv(forged_U, forged_V, 6):
        fail("forged family passed the matching check")
    checks += 1

    capture = False
    print(f"CHECKS {checks}")
    print(f"REDUCED_BEATS_NATIVE {beats}")
    print(f"BEST_LAMBDA {best_lambda:.6f}")
    print(f"INDICATOR_FULL_DEGREE {indicator_full}/{indicator_rows}")
    print(f"FIELD_SEEDS f4={len(U4)} f9={len(U9)}")
    print(f"VERIFIED {checks}/{checks}")
    print("TAMPER_REJECTED")
    print("CAPTURE" if capture else "NO_CAPTURE")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
