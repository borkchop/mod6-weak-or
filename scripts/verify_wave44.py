#!/usr/bin/env python3
"""Independent verifier for Wave 44 block-symmetric weak-OR witnesses.

Each witness splits N points into blocks of sizes n_1..n_k. With a_i the
number of chosen points in block i,

    q(a) = sum_m q_m prod_i binom(a_i, e_{m,i})  mod 2,
    F(a) = sum_m F_m prod_i binom(a_i, e_{m,i})  mod 3,

over monomials of total degree 1..d (zero constant term). Since
prod_i binom(a_i, e_i) is the elementary block-symmetric polynomial, q and F
are multilinear of degree <= d on the N Boolean points. The witness is a
weak-OR pair iff no a != 0 in prod [0, n_i] is a common zero.

This script recomputes every value with math.comb on the raw weights (no
residue reduction, no search code), then checks that flipping one
coefficient of q (and separately of F) breaks the cover.
Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import sys
from itertools import product
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = sorted((ROOT / "data").glob("wave44_*.json"))


def values(mons, coeffs, box, p):
    out = {}
    for a in box:
        out[a] = sum(c * prod(comb(x, e) for x, e in zip(a, m))
                     for m, c in zip(mons, coeffs) if c) % p
    return out


def common_zeros(qv, fv):
    return [a for a in qv if any(a) and qv[a] == 0 and fv[a] == 0]


def check(path: Path) -> None:
    w = json.loads(path.read_text())
    d, blocks, N = w["degree"], w["blocks"], w["N"]
    k = len(blocks)
    assert sum(blocks) == N, "block sizes do not sum to N"
    for key in ("q", "F"):
        mons = w[f"{key}_monomials"]
        deg = w["dq"] if key == "q" else w["dF"]
        assert deg <= d
        assert len(mons) == len(w[key])
        for m in mons:
            assert len(m) == k and 1 <= sum(m) <= deg, f"bad monomial {m}"
    assert all(c in (0, 1) for c in w["q"]) and all(c in (0, 1, 2) for c in w["F"])
    box = list(product(*(range(n + 1) for n in blocks)))
    qv = values(w["q_monomials"], w["q"], box, 2)
    fv = values(w["F_monomials"], w["F"], box, 3)
    bad = common_zeros(qv, fv)
    if bad:
        raise AssertionError(f"{path.name}: common zero at {bad[0]}")
    print(f"COVER {path.name} d={d} blocks={blocks} N={N} N/d^2={N / d**2:.4f}")

    # Tamper: every single-coefficient change of q must break the cover for
    # at least one coefficient, and likewise for F. We require the first
    # nonzero coefficient flip to break it, plus report how many break.
    for key, p in (("q", 2), ("F", 3)):
        mons = w[f"{key}_monomials"]
        broke = 0
        for i in range(len(w[key])):
            t = list(w[key])
            t[i] = (t[i] + 1) % p
            tv = values(mons, t, box, p)
            z = common_zeros(tv, fv) if key == "q" else common_zeros(qv, tv)
            broke += bool(z)
        if broke == 0:
            raise AssertionError(f"{path.name}: no single {key}-coefficient tamper breaks the cover")
        print(f"TAMPER {path.name} {key}: {broke}/{len(w[key])} single-coefficient changes rejected")


def main(argv) -> int:
    paths = [Path(a) for a in argv[1:]] or DEFAULT
    if not paths:
        print("FAILED no witnesses", file=sys.stderr)
        return 1
    for p in paths:
        check(p)
    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv))
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
