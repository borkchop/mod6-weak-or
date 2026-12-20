#!/usr/bin/env python3
"""Independent exact verifier for the N=28 weight-2 derivative 14-cube dual.

The support is the diagonal 14-cube of coordinate pairs {2j,2j+1}. A monomial
touches a pair when it uses at least one bit of that pair. Touching 14 pairs
requires degree at least 14, so every monomial of degree <= 13 leaves a free
pair. The alternating sum over a free pair is zero, hence every moment through
degree 13 vanishes.

The checker recomputes the support, the derivative zeros, the free-pair
criterion, and rejects a tampered witness.
"""
from __future__ import annotations

from pathlib import Path
import sys

N = 28
K = 13
NPAIRS = 14
A_MASK = 0b11


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def q_e123(x: int) -> int:
    return 0 if x.bit_count() % 4 == 0 else 1


def deriv_zero(x: int) -> bool:
    return (q_e123(x ^ A_MASK) ^ q_e123(x) ^ q_e123(A_MASK)) == 0


def pair_mask(j: int) -> int:
    return (1 << (2 * j)) | (1 << (2 * j + 1))


def cube_point(T: int) -> int:
    x = 0
    for j in range(NPAIRS):
        if T >> j & 1:
            x |= pair_mask(j)
    return x


def expected_support():
    out = {}
    for T in range(1 << NPAIRS):
        x = cube_point(T)
        mu = 2 if T.bit_count() & 1 else 1
        out[x] = mu
    return out


def load_dual(path: Path):
    rows = path.read_text().splitlines()
    require(rows and rows[0].startswith("DUAL "), "missing DUAL header")
    n = int(rows[0].split()[1])
    supp = []
    for line in rows[1:]:
        if not line.strip():
            continue
        x, w = map(int, line.split())
        supp.append((x, w))
    require(len(supp) == n, "support length mismatch")
    return supp


def check_dual(supp):
    expect = expected_support()
    seen = {}
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << N), f"mask out of range: {x}")
        require(w in (1, 2), f"weight not in {{1,2}}: {w}")
        require(deriv_zero(x), f"support point not a derivative zero: {x}")
        require(x not in seen, f"duplicate support point {x}")
        require(x in expect, f"support point not on the pair cube: {x}")
        require(w == expect[x], f"wrong alternating weight at {x}")
        seen[x] = w
        if x == 0:
            origin = w
    require(len(seen) == 1 << NPAIRS, "support is not the full 14-cube")
    require(origin != 0, "origin weight is zero")
    # A degree-k monomial uses k bits, so it can touch at most k pairs.
    require(K < NPAIRS, "degree budget can touch every pair")
    # Explicit witness: the first K coordinates miss pair 13.
    witness = (1 << K) - 1
    touched = sum(1 for j in range(NPAIRS) if witness & pair_mask(j))
    require(touched <= K, "witness touches more pairs than its degree")
    require(touched < NPAIRS, "degree-13 witness touches every pair")
    return origin, len(seen)


def tamper(supp):
    out = list(supp)
    for i, (x, w) in enumerate(out):
        if x != 0:
            out[i] = (x, 1 if w == 2 else 2)
            return out
    return [(0, 1)]


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: verify_dual.py artifacts/weight2_n28.dual")
    supp = load_dual(Path(sys.argv[1]))
    origin, ns = check_dual(supp)
    rejected = False
    try:
        check_dual(tamper(supp))
    except AssertionError:
        rejected = True
    require(rejected, "tampered witness was accepted")
    print(
        f"VERIFY ok n={N} support={ns} origin={origin} "
        f"free_pair_degree_lt={NPAIRS} tamper_rejected=1"
    )


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
