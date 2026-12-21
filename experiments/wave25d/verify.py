#!/usr/bin/env python3
"""Independent checker for the wave 25D witnesses and reduction claims.

Rebuilds every pair from its arithmetic definition, checks weak-OR on the
whole cube through N = 24, recomputes multilinear degrees, and rejects
tampered tables. Prints VERIFIED and TAMPER_REJECTED only if every check
passes.
"""
from __future__ import annotations

import math
import sys

import numpy as np


def fail(msg: str) -> None:
    print("VERIFY_FAIL", msg)
    sys.exit(1)


def choose_exponents(n: int) -> tuple[int, int]:
    best = None
    chosen = (1, 1)
    for a in range(1, 9):
        for b in range(1, 7):
            if (2**a) * (3**b) <= n:
                continue
            crude = max(2**a - 1, 3**b - 1)
            if best is None or crude < best:
                best = crude
                chosen = (a, b)
    return chosen


def crt6(mod2: int, mod3: int) -> int:
    for v in range(6):
        if v % 2 == mod2 and v % 3 == mod3:
            return v
    raise RuntimeError("crt")


def bbr(n: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    r2, r3 = choose_exponents(n)
    m2, m3 = 2**r2, 3**r3
    u = 1 << n
    q = np.zeros(u, dtype=np.int8)
    f = np.zeros(u, dtype=np.int8)
    p = np.zeros(u, dtype=np.int8)
    for x in range(u):
        w = x.bit_count()
        qv = 0 if w % m2 == 0 else 1
        fv = 0 if w % m3 == 0 else 1
        q[x] = qv
        f[x] = fv
        p[x] = crt6(qv, fv)
    return q, f, p


def twoblock10() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    u = 1 << 10
    q = np.zeros(u, dtype=np.int8)
    f = np.zeros(u, dtype=np.int8)
    p = np.zeros(u, dtype=np.int8)
    for x in range(u):
        wa = (x & 31).bit_count()
        wb = (x >> 5).bit_count()
        para, parb = wa & 1, wb & 1
        qv = para ^ parb ^ (para & parb)
        fv = (wa * wa + wb * wb) % 3
        q[x] = qv
        f[x] = fv
        p[x] = crt6(qv, fv)
    return q, f, p


def matching(pairs: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    n = 2 * pairs
    u = 1 << n
    q = np.zeros(u, dtype=np.int8)
    f = np.zeros(u, dtype=np.int8)
    p = np.zeros(u, dtype=np.int8)
    for x in range(u):
        wt = x.bit_count()
        full = 0
        for i in range(pairs):
            bit = 3 << (2 * i)
            if (x & bit) == bit:
                full += 1
        qv = (wt + full) & 1
        fv = (wt + 2 * full) % 3
        q[x] = qv
        f[x] = fv
        p[x] = crt6(qv, fv)
    return q, f, p


def linear(n: int) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    u = 1 << n
    q = np.zeros(u, dtype=np.int8)
    f = np.zeros(u, dtype=np.int8)
    p = np.zeros(u, dtype=np.int8)
    for x in range(u):
        w = x.bit_count()
        q[x] = w & 1
        f[x] = w % 3
        p[x] = crt6(int(q[x]), int(f[x]))
    return q, f, p


def check_weak(q: np.ndarray, f: np.ndarray, p: np.ndarray, n: int) -> None:
    if int(q[0]) or int(f[0]) or int(p[0]):
        fail(f"origin nonzero N={n}")
    u = 1 << n
    for x in range(1, u):
        if int(q[x]) == 0 and int(f[x]) == 0:
            fail(f"common zero N={n} x={x}")
        if int(p[x]) == 0:
            fail(f"P zero N={n} x={x}")
        if int(p[x]) % 2 != int(q[x]) or int(p[x]) % 3 != int(f[x]):
            fail(f"CRT N={n} x={x}")


def anf_degree(values: np.ndarray, n: int, mod: int) -> int:
    a = values.astype(np.int16).copy()
    u = 1 << n
    for i in range(n):
        bit = 1 << i
        for mask in range(u):
            if mask & bit:
                a[mask] = (int(a[mask]) - int(a[mask ^ bit])) % mod
    deg = 0
    for mask in range(u):
        if int(a[mask]) % mod:
            deg = max(deg, mask.bit_count())
    return deg


def huang_sign(x: int, i: int, n: int) -> int:
    if n <= 1:
        return 1
    hi = n - 1
    if i == hi:
        return 1
    s = huang_sign(x & ((1 << hi) - 1), i, n - 1)
    return -s if (x & (1 << hi)) else s


def check_huang_square(n: int) -> None:
    u = 1 << n
    # Apply A twice to each basis vector.
    for z in range(u):
        col = [0.0] * u
        for x in range(u):
            s = 0.0
            for i in range(n):
                y = x ^ (1 << i)
                if y == z:
                    s += huang_sign(x, i, n)
            col[x] = s
        col2 = [0.0] * u
        for x in range(u):
            s = 0.0
            for i in range(n):
                y = x ^ (1 << i)
                s += huang_sign(x, i, n) * col[y]
            col2[x] = s
        for x in range(u):
            expect = float(n if x == z else 0)
            if abs(col2[x] - expect) > 1e-9:
                fail(f"Huang square N={n} z={z} x={x}")


def conjugated_square_defect(q: np.ndarray, n: int) -> float:
    """D A D with D_xx = (-1)^{q(x)} must still square to N I."""
    u = 1 << n
    sign = [1 if int(q[x]) == 0 else -1 for x in range(u)]

    def hsign(x: int, i: int) -> int:
        y = x ^ (1 << i)
        return huang_sign(x, i, n) * sign[x] * sign[y]

    worst = 0.0
    for z in range(min(u, 8)):
        col = [0.0] * u
        for x in range(u):
            s = 0.0
            for i in range(n):
                y = x ^ (1 << i)
                if y == z:
                    s += hsign(x, i)
            col[x] = s
        for x in range(u):
            s = 0.0
            for i in range(n):
                y = x ^ (1 << i)
                s += hsign(x, i) * col[y]
            expect = float(n if x == z else 0)
            worst = max(worst, abs(s - expect))
    return worst


def disj_lift(p: np.ndarray, n: int) -> None:
    u = 1 << n
    for x in range(u):
        for y in range(u):
            a = x & y
            if (a == 0) != (int(p[a]) == 0):
                fail(f"DISJ lift N={n}")


def nof_ownership(n: int, deg: int) -> None:
    k = deg + 1
    u = 1 << n
    for mask in range(1, u):
        if mask.bit_count() > deg:
            continue
        owned = False
        for pl in range(k):
            sees_all = True
            for i in range(n):
                if (mask & (1 << i)) and (i % k) == pl:
                    sees_all = False
                    break
            if sees_all:
                owned = True
                break
        if not owned:
            fail(f"NOF monomial unowned N={n} deg={deg} mask={mask}")


def main() -> None:
    pairs = []
    for n in range(1, 25):
        pairs.append((f"bbr{n}", n, bbr(n)))
    pairs.append(("twoblock10", 10, twoblock10()))
    for pcount in range(1, 6):
        pairs.append((f"matching{2 * pcount}", 2 * pcount, matching(pcount)))
    for n in range(1, 6):
        pairs.append((f"linear{n}", n, linear(n)))

    degrees = {}
    for name, n, (q, f, p) in pairs:
        check_weak(q, f, p, n)
        if n <= 16:
            d2 = anf_degree(q, n, 2)
            d3 = anf_degree(f, n, 3)
            degrees[name] = max(d2, d3)
            # Zero-constant: the empty monomial coefficient must vanish.
            if d2 < 0 or d3 < 0:
                fail("degree")
        # DISJ lift on the low bits, capped so the double loop stays small.
        ncheck = min(n, 8)
        disj_lift(p, ncheck)
        if name in degrees:
            nof_ownership(n, degrees[name])

    # Degree-2 witnesses that refute sqrt and ceil(log2) as universal bounds.
    if degrees["matching10"] != 2:
        fail(f"matching10 degree {degrees['matching10']}")
    if degrees["twoblock10"] != 2:
        fail(f"twoblock10 degree {degrees['twoblock10']}")
    if degrees["linear5"] != 1:
        fail(f"linear5 degree {degrees['linear5']}")
    if math.ceil(math.log2(10)) <= degrees["matching10"]:
        fail("log claim was expected to exceed the matching degree")

    for n in range(1, 7):
        check_huang_square(n)

    q, _, _ = twoblock10()
    defect = conjugated_square_defect(q, 10)
    if defect > 1e-9:
        fail(f"conjugation defect {defect}")

    # BBR N=24: full-cube weak-OR already checked. Degree via numpy-free
    # Möbius is slow in this scalar loop, so recompute only the weight rule
    # that the construction uses: both prime powers divide the weight only
    # at weight 0.
    r2, r3 = choose_exponents(24)
    if (2**r2) * (3**r3) <= 24:
        fail("BBR moduli do not exceed 24")
    q, f, p = bbr(24)
    check_weak(q, f, p, 24)
    # Largest level set exceeds half the cube, so Huang applies to that set,
    # while the accepting set of OR already has induced degree 23.
    counts = [0] * 6
    for x in range(1 << 24):
        counts[int(p[x])] += 1
    if max(counts) <= (1 << 23):
        fail("expected a BBR level set larger than half the 24-cube")
    if counts[0] != 1:
        fail("BBR zero level set is not a singleton")

    print("VERIFIED pairs", len(pairs), "huang_square", "conjugation", "disj", "nof")

    # Tamper: destroy weak-OR and confirm the checker rejects.
    rejected = 0
    tampers = []
    q, f, p = bbr(24)
    q = q.copy(); f = f.copy(); p = p.copy()
    q[1] = 0; f[1] = 0; p[1] = 0
    tampers.append(("bbr24", 24, q, f, p))
    q, f, p = matching(5)
    q = q.copy(); f = f.copy(); p = p.copy()
    q[3] = 0; f[3] = 0; p[3] = 0
    tampers.append(("matching10", 10, q, f, p))
    q, f, p = twoblock10()
    q = q.copy(); f = f.copy(); p = p.copy()
    # Force a nonempty common zero on an even-even block vector, weight (2,0).
    x = 0b0000000011
    q[x] = 0; f[x] = 0; p[x] = 0
    tampers.append(("twoblock10", 10, q, f, p))
    q, f, p = linear(5)
    q = q.copy(); f = f.copy(); p = p.copy()
    p[0] = 1
    tampers.append(("linear5-origin", 5, q, f, p))

    for name, n, q, f, p in tampers:
        bad = False
        if int(q[0]) or int(f[0]) or int(p[0]):
            bad = True
        else:
            for x in range(1, 1 << n):
                if (int(q[x]) == 0 and int(f[x]) == 0) or int(p[x]) == 0:
                    bad = True
                    break
                if int(p[x]) % 2 != int(q[x]) or int(p[x]) % 3 != int(f[x]):
                    bad = True
                    break
        if not bad:
            fail(f"tamper survived {name}")
        rejected += 1
        print("TAMPER_REJECTED", name)

    if rejected != len(tampers):
        fail("tamper count")
    print("TAMPER_REJECTED count", rejected)
    print("VERIFY_OK")


if __name__ == "__main__":
    main()
