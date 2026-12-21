#!/usr/bin/env python3
"""Independent verifier for Wave 42C.

Rebuilds the dimension-24 matching-vector family from its orbit patterns,
recomputes every inner product modulo 6, and rejects a one-coordinate
tamper. Covering polynomials are recomputed from binomial coefficients.
The checker does not import or execute the search program.

Exit status 0 only when every check passes. The last lines are
VERIFIED, TAMPER_REJECTED, and either CAPTURE or NO_CAPTURE.
"""

from __future__ import annotations

import sys
from itertools import combinations, permutations
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "out"

STANDING = {6: 124, 17: 8228, 18: 9844, 20: 19114, 24: 44853}

# Residue-class scaling patterns for m ≡ 0 (mod 6). Marks are deltas added
# to the background pair (a, b).
M24_PATTERNS = [
    (0, 5, [(1, 1)] * 5),
    (2, 5, [(1, 1)] * 3),
    (3, 2, [(1, 1), (4, 4)]),
    (1, 5, [(1, 2), (1, 2)]),
    (1, 1, []),
]


def fail(msg: str) -> None:
    raise AssertionError(msg)


def orbit_vectors(m: int, patterns) -> tuple[np.ndarray, np.ndarray]:
    rows_u = []
    rows_v = []
    seen = set()
    for a, b, marks in patterns:
        marks = [tuple(mark) for mark in marks]
        for order in sorted(set(permutations(marks))):
            for positions in combinations(range(m), len(marks)):
                u = [a] * m
                v = [b] * m
                for i, (s, t) in zip(positions, order):
                    u[i] = (a + s) % 6
                    v[i] = (b + t) % 6
                key = (tuple(u), tuple(v))
                if key in seen:
                    fail("duplicate orbit vector")
                seen.add(key)
                rows_u.append(u)
                rows_v.append(v)
    return np.asarray(rows_u, dtype=np.int16), np.asarray(rows_v, dtype=np.int16)


def check_mv(U: np.ndarray, V: np.ndarray, name: str) -> None:
    if U.shape != V.shape or U.ndim != 2 or U.shape[0] == 0:
        fail(f"{name}: empty or mismatched family")
    if np.any(U < 0) or np.any(U > 5) or np.any(V < 0) or np.any(V > 5):
        fail(f"{name}: coordinate outside Z/6Z")
    M = U.shape[0]
    diag = np.sum(U.astype(np.int32) * V.astype(np.int32), axis=1) % 6
    if np.any(diag != 0):
        fail(f"{name}: diagonal nonzero")
    Vt = V.T.astype(np.int32)
    step = 64
    for i0 in range(0, M, step):
        block = (U[i0 : i0 + step].astype(np.int32) @ Vt) % 6
        for r in range(block.shape[0]):
            block[r, i0 + r] = 1
        if np.any(block == 0):
            fail(f"{name}: off-diagonal zero")


def tamper_rejected(U: np.ndarray, V: np.ndarray) -> bool:
    Ut = U.copy()
    Vt = V.copy()
    Ut[0, 0] = (int(Ut[0, 0]) + 1) % 6
    try:
        check_mv(Ut, V, "tamper-u")
    except AssertionError:
        return True
    Vt[0, 0] = (int(Vt[0, 0]) + 1) % 6
    try:
        check_mv(U, Vt, "tamper-v")
    except AssertionError:
        return True
    return False


def binom_mod_prime(n: int, k: int, p: int) -> int:
    if k < 0 or k > n or n < 0:
        return 0
    res = 1
    while n > 0 or k > 0:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        num = den = 1
        for i in range(1, ki + 1):
            num *= ni - ki + i
            den *= i
        res = (res * (num // den)) % p
        n //= p
        k //= p
    return res


def gq(s: int, q: int) -> int:
    acc = 0
    sign = 1
    for j in range(1, q):
        acc += sign * comb(s, j)
        sign = -sign
    return acc


def bbr6(s: int, e2: int, e3: int) -> int:
    return (3 * gq(s, 2**e2) + 4 * gq(s, 3**e3)) % 6


def first_zero(values, modulus: int) -> int:
    if values[0] % modulus != 0:
        fail("covering polynomial is nonzero at weight 0")
    for s in range(1, len(values)):
        if values[s] % modulus == 0:
            return s
    return len(values)


def cover_checks() -> tuple[int, float]:
    checks = 0
    best = 0.0
    # Native asymmetric BBR grid.
    for e2 in range(1, 7):
        for e3 in range(1, 5):
            period = (2**e2) * (3**e3)
            vals = [bbr6(s, e2, e3) for s in range(period + 1)]
            fz = first_zero(vals, 6)
            W = fz - 1
            d2 = 2**e2 - 1
            d3 = 3**e3 - 1
            lam = (W + 1) / ((d2 + 1) * (d3 + 1))
            best = max(best, lam)
            if lam > 2:
                fail(f"native lambda {lam} exceeds 2 at {(e2, e3)}")
            checks += 1
    # Alternating ternary seeds, first zero 2*3^b + 1.
    for b in range(1, 7):
        d = 3**b
        coeffs = [0] + [1 if k % 2 else 2 for k in range(1, d + 1)]
        fz = None
        for s in range(0, 2 * d + 3):
            val = 0
            for k, ck in enumerate(coeffs):
                val = (val + ck * binom_mod_prime(s, k, 3)) % 3
            if s == 0:
                if val != 0:
                    fail("alternating seed nonzero at 0")
            elif val == 0:
                fz = s
                break
        if fz != 2 * d + 1:
            fail(f"alternating seed b={b} first zero {fz}, expected {2 * d + 1}")
        W = fz - 1
        lam = (W + 1) / (d + 1)
        best = max(best, lam)
        if not (lam < 2):
            fail(f"alternating lambda {lam} is not below 2")
        checks += 1
    # Higher modulus 2^a * 3^b, reduced mod 6, measured degrees via differences
    # on a bounded window. A longer zero-free run is allowed only when the
    # resulting lambda stays at most 2.
    for a in range(1, 5):
        for b in range(1, 4):
            m2, m3 = 2**a, 3**b
            period = m2 * m3
            red = []
            for s in range(period):
                g2 = gq(s, m2) % m2
                g3 = gq(s, m3) % m3
                raw = None
                for x in range(period):
                    if x % m2 == g2 and x % m3 == g3:
                        raw = x
                        break
                red.append(raw % 6)
            fz = first_zero(red, 6)
            W = fz - 1
            # degree over F2/F3 by iterated differences on the available window
            def degree(vals, p):
                row = [v % p for v in vals]
                deg = -1
                for k in range(len(vals)):
                    if row[0] % p:
                        deg = k
                    row = [(row[i + 1] - row[i]) % p for i in range(len(row) - 1)]
                    if not row:
                        break
                return deg

            d2 = max(degree(red, 2), 0)
            d3 = max(degree(red, 3), 0)
            lam = (W + 1) / ((d2 + 1) * (d3 + 1))
            best = max(best, lam)
            if lam > 2:
                fail(f"reduced lambda {lam} exceeds 2 at {(a, b)}")
            checks += 1
    return checks, best


def gadget_checks() -> int:
    # a+b+ab vanishes at (4,4); a^2+b^2 vanishes at (3,3); neither is a
    # full-residue tensor gadget.
    if (4 + 4 + 4 * 4) % 6 != 0:
        fail("bilinear gadget identity failed")
    if (3 * 3 + 3 * 3) % 6 != 0:
        fail("square gadget identity failed")
    full = 0
    for c in range(6):
        ok = True
        for a in range(6):
            for b in range(6):
                g = (a + b + c * a * b) % 6
                if a == 0 and b == 0:
                    ok = ok and g == 0
                else:
                    ok = ok and g != 0
        if ok:
            full += 1
    if full != 0:
        fail("a bilinear gadget covered every residue pair")
    return 2


def load_family(path: Path):
    lines = path.read_text().splitlines()
    m, M, _tag = lines[0].split()
    m, M = int(m), int(M)
    rows = [list(map(int, line.split())) for line in lines[1:] if line.strip()]
    if len(rows) != 2 * M:
        fail(f"{path.name}: expected {2 * M} vector rows")
    U = np.asarray(rows[:M], dtype=np.int16)
    V = np.asarray(rows[M:], dtype=np.int16)
    if U.shape != (M, m) or V.shape != (M, m):
        fail(f"{path.name}: shape mismatch")
    return U, V


def main() -> int:
    checks = 0
    expected = (
        comb(24, 5) + comb(24, 3) + 3 * comb(24, 2) + 1
    )
    if expected != 45357:
        fail(f"closed form {expected} != 45357")
    checks += 1

    U, V = orbit_vectors(24, M24_PATTERNS)
    if U.shape[0] != 45357:
        fail(f"materialized size {U.shape[0]} != 45357")
    check_mv(U, V, "m24-scale")
    checks += 1
    if not tamper_rejected(U, V):
        fail("tamper of the dimension-24 family was accepted")
    checks += 1

    stored = OUT / "capture_m24.txt"
    if stored.exists():
        SU, SV = load_family(stored)
        if SU.shape != U.shape or not np.array_equal(SU, U) or not np.array_equal(SV, V):
            # Stored order may differ from the verifier's enumeration order.
            # Recheck the stored vectors directly.
            check_mv(SU, SV, "stored-m24")
            if SU.shape[0] != 45357:
                fail("stored dimension-24 family has the wrong size")
        else:
            check_mv(SU, SV, "stored-m24")
        if not tamper_rejected(SU, SV):
            fail("tamper of the stored dimension-24 family was accepted")
        checks += 1

    c_checks, best_lam = cover_checks()
    checks += c_checks
    checks += gadget_checks()

    capture = U.shape[0] > STANDING[24]
    if not capture:
        fail("dimension-24 family does not beat the standing size 44853")

    print(f"CHECKS {checks}")
    print(f"M24 {U.shape[0]}")
    print(f"BEST_LAMBDA {best_lam:.6f}")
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
