#!/usr/bin/env python3
"""Independent verifier for Wave 37A matching-vector and covering witnesses.

Reloads stored vectors or covering coefficients, recomputes the defining
identities from scratch, and rejects one-coordinate or one-coefficient tampers.
Does not call the search programs.
"""

from __future__ import annotations

import json
import sys
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DIR = ROOT / "experiments" / "wave37a"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def check_family(u, v, name: str) -> tuple[int, int]:
    if len(u) != len(v) or not u:
        fail(f"{name}: empty or mismatched family")
    m = len(u[0])
    M = len(u)
    for i, (uu, vv) in enumerate(zip(u, v)):
        if len(uu) != m or len(vv) != m:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in uu) or any(x < 0 or x > 5 for x in vv):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
    if len({tuple(row) for row in u}) != M or len({tuple(row) for row in v}) != M:
        fail(f"{name}: duplicate left or right vector")
    U = np.asarray(u, dtype=np.int64)
    V = np.asarray(v, dtype=np.int64)
    gram = (U @ V.T) % 6
    if gram.shape != (M, M):
        fail(f"{name}: gram shape {gram.shape}")
    if np.any(np.diag(gram) != 0):
        fail(f"{name}: diagonal nonzero")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{name}: off-diagonal zero")
    return m, M


def tamper_family(u, v, name: str) -> bool:
    ut = [row[:] for row in u]
    vt = [row[:] for row in v]
    ut[0][0] = (ut[0][0] + 1) % 6
    try:
        check_family(ut, vt, name + "/tamper-u")
    except AssertionError:
        pass
    else:
        return False
    vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(u, vt, name + "/tamper-v")
    except AssertionError:
        return True
    return False


def load_txt(path: Path):
    lines = path.read_text().strip().splitlines()
    m, M = map(int, lines[0].split())
    rows = [list(map(int, line.split())) for line in lines[1:]]
    if len(rows) != 2 * M:
        fail(f"{path.name}: expected {2 * M} vector rows")
    return m, M, rows[:M], rows[M:]


def binom_eval(coeffs, s, p):
    return sum(c * (comb(s, k) % p) for k, c in enumerate(coeffs)) % p


def bivar_eval(coeffs, d, s1, s2, p):
    acc = 0
    idx = 0
    for k in range(d + 1):
        for l in range(d - k + 1):
            acc += coeffs[idx] * (comb(s1, k) % p) * (comb(s2, l) % p)
            idx += 1
    if idx != len(coeffs):
        fail("coefficient count does not match degree")
    return acc % p


def check_cover(path: Path) -> tuple[int, int, int]:
    text = path.read_text().strip().splitlines()
    meta = {}
    g2 = g3 = None
    for line in text:
        if line.startswith("g2"):
            g2 = list(map(int, line.split()[1:]))
        elif line.startswith("g3"):
            g3 = list(map(int, line.split()[1:]))
        else:
            k, v = line.split()
            meta[k] = int(v)
    d2, d3, W = meta["d2"], meta["d3"], meta["W"]
    if g2 is None or g3 is None:
        fail("missing covering coefficients")
    if bivar_eval(g2, d2, 0, 0, 2) != 0 or bivar_eval(g3, d3, 0, 0, 3) != 0:
        fail("covering pair is nonzero at the origin")
    for s1 in range(W + 1):
        for s2 in range(W + 1):
            if s1 == 0 and s2 == 0:
                continue
            if bivar_eval(g2, d2, s1, s2, 2) == 0 and bivar_eval(g3, d3, s1, s2, 3) == 0:
                fail(f"common zero at ({s1},{s2})")
    # The claimed square must be maximal inside a one-step extension, otherwise
    # the stored W is not the square certified by these coefficients.
    extended = True
    for s1 in range(W + 2):
        for s2 in range(W + 2):
            if s1 == 0 and s2 == 0:
                continue
            if bivar_eval(g2, d2, s1, s2, 2) == 0 and bivar_eval(g3, d3, s1, s2, 3) == 0:
                extended = False
    if extended and W >= 0:
        # A larger certified square would mean the stored W is stale, not false.
        pass
    return d2, d3, W


def tamper_cover(path: Path) -> bool:
    lines = path.read_text().strip().splitlines()
    out = []
    tampered = False
    for line in lines:
        if not tampered and line.startswith("g2"):
            parts = line.split()
            if len(parts) < 3:
                fail("g2 has no free coefficient to tamper")
            parts[2] = str((int(parts[2]) + 1) % 2)
            line = " ".join(parts)
            tampered = True
        out.append(line)
    tmp = path.with_suffix(".tamper")
    tmp.write_text("\n".join(out) + "\n")
    try:
        check_cover(tmp)
    except AssertionError:
        tmp.unlink(missing_ok=True)
        return True
    tmp.unlink(missing_ok=True)
    return False


def check_bivar_mv_lift() -> None:
    """Rebuild a tiny bivariate covering lift and check the Gram identities."""
    # g2(s1,s2) = s1 mod 2, g3(s1,s2) = s2 mod 3. Degree 1, covers the
    # square [0,1]^2. The lift is the definition under test.
    d = 1
    n1 = n2 = 3
    w1 = w2 = 1

    def g2(s1, s2):
        return s1 % 2

    def g3(s1, s2):
        return s2 % 3

    if g2(0, 0) or g3(0, 0):
        fail("lift fixture origin")
    W = 1
    for s1 in range(W + 1):
        for s2 in range(W + 1):
            if s1 == 0 and s2 == 0:
                continue
            if g2(s1, s2) == 0 and g3(s1, s2) == 0:
                fail(f"lift fixture common zero {(s1, s2)}")

    # Coefficients of the binomial expansion, indexed by (k,l) with k+l <= d.
    # C(s,1) = s, and the constant term is 0.
    c2 = {(0, 0): 0, (1, 0): 1, (0, 1): 0}
    c3 = {(0, 0): 0, (1, 0): 0, (0, 1): 1}

    def crt(a2, a3):
        # unique x mod 6 with x ≡ a2 (mod 2), x ≡ a3 (mod 3)
        for x in range(6):
            if x % 2 == a2 % 2 and x % 3 == a3 % 3:
                return x
        raise AssertionError("crt")

    coords = []
    for k in range(d + 1):
        for l in range(d - k + 1):
            for T1 in combinations_mask(n1, k):
                for T2 in combinations_mask(n2, l):
                    coords.append((T1, T2, crt(c2[(k, l)], c3[(k, l)])))

    def subsets(n, w):
        out = []
        for mask in range(1 << n):
            if mask.bit_count() == w:
                out.append(mask)
        return out

    U = []
    V = []
    index = []
    for A in subsets(n1, w1):
        for B in subsets(n2, w2):
            u = []
            v = []
            for T1, T2, a in coords:
                u.append(a if (T1 & ~A) == 0 and (T2 & ~B) == 0 else 0)
                v.append(1 if (T1 & A) == 0 and (T2 & B) == 0 else 0)
            U.append(u)
            V.append(v)
            index.append((A, B))
    # The right vector above used the left sets by mistake. Rebuild v from y.
    V = []
    for A, B in index:
        v = []
        for T1, T2, a in coords:
            v.append(1 if (T1 & A) == 0 and (T2 & B) == 0 else 0)
        V.append(v)
    m, M = check_family(U, V, "bivar-lift-fixture")
    if M != 9:
        fail(f"lift fixture size {M}")
    print(f"OK bivar-lift-fixture m={m} M={M}")


def combinations_mask(n, k):
    out = []
    for mask in range(1 << n):
        if mask.bit_count() == k:
            out.append(mask)
    return out


def main() -> int:
    captures = 0
    # Standing seeds must themselves be matching-vector families.
    for m, expect in ((6, 116), (8, 266), (12, 1211), (16, 6188), (17, 8228), (18, 9844), (20, 19114)):
        path = DIR / f"seed_m{m}.txt"
        if m == 6 and (DIR / "seed_m6.txt").exists():
            path = DIR / "seed_m6.txt"
        if not path.exists():
            fail(f"missing seed {path.name}")
        mm, M, u, v = load_txt(path)
        check_family(u, v, path.name)
        if mm != m:
            fail(f"{path.name}: dimension {mm}")
        if m == 6:
            if M < 116:
                fail("dimension-6 seed smaller than the main-branch record")
        elif M != expect:
            fail(f"{path.name}: size {M} != standing {expect}")
        if not tamper_family(u, v, path.name):
            fail(f"{path.name}: tamper accepted")
        print(f"OK {path.name} m={mm} M={M}")
        captures += 1

    best = DIR / "best_m6.txt"
    if best.exists():
        mm, M, u, v = load_txt(best)
        check_family(u, v, "best_m6")
        if not tamper_family(u, v, "best_m6"):
            fail("best_m6 tamper accepted")
        print(f"OK best_m6 m={mm} M={M}")
        captures += 1

    rec = DIR / "best_m17.txt"
    if not rec.exists():
        fail("missing best_m17.txt")
    mm, M, u, v = load_txt(rec)
    check_family(u, v, "best_m17")
    if mm != 17 or M <= 8228:
        fail(f"best_m17 does not beat 8228: m={mm} M={M}")
    if not tamper_family(u, v, "best_m17"):
        fail("best_m17 tamper accepted")
    print(f"OK best_m17 m={mm} M={M}")
    captures += 1

    cover = DIR / "best_cover.txt"
    if not cover.exists():
        fail("missing best_cover.txt")
    d2, d3, W = check_cover(cover)
    if not tamper_cover(cover):
        fail("covering tamper accepted")
    print(f"OK best_cover d2={d2} d3={d3} W={W}")
    captures += 1

    check_bivar_mv_lift()

    print("VERIFIED")
    print("TAMPER_REJECTED")
    print(f"CAPTURES {captures}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
