#!/usr/bin/env python3
"""Independent verifier for Wave 52C witnesses.

Does not import experiments/wave52c. Reloads stored JSON witnesses and
recomputes every claimed evaluation from scratch.

Weak-OR witnesses
  kind = "weak_or_symmetric":
      h and F are given by binomial coefficient lists (zero constant).
      Checks every weight s = 1..N.
  kind = "weak_or_blocks":
      block-symmetric monomials. Checks every point of the weight box.
  kind = "weak_or_cube":
      explicit monomial lists. Checks every point of {0,1}^N.

Matching-vector witnesses
  kind = "mv":
      checks every pair of inner products mod 6, and that left and right
      vectors are respectively distinct.

Each witness is then tampered by changing one stored entry; the tamper
must break the check.

Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import sys
from itertools import product
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave52c"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def binom_eval(coeffs: list[int], s: int, p: int) -> int:
    total = 0
    for k, c in enumerate(coeffs):
        if k == 0 or c == 0:
            continue
        total += c * comb(s, k)
    return total % p


def check_symmetric(w: dict) -> None:
    n, d = w["N"], w["d"]
    h, f = w["h"], w["F"]
    if len(h) - 1 > d or len(f) - 1 > d:
        fail(f"{w['name']}: degree exceeds d")
    if h[0] != 0 or f[0] != 0:
        fail(f"{w['name']}: nonzero constant term")
    if any(c not in (0, 1) for c in h) or any(c not in (0, 1, 2) for c in f):
        fail(f"{w['name']}: coefficient outside the field")
    for s in range(1, n + 1):
        if binom_eval(h, s, 2) == 0 and binom_eval(f, s, 3) == 0:
            fail(f"{w['name']}: common zero at weight {s}")
    # Symmetric polynomials are constant on weights, so the weight scan is
    # equivalent to the full cube. For N <= 16 the verifier also expands every
    # point, so the check is literally over all 2^N - 1 nonzero inputs.
    if n <= 16:
        for x in range(1, 1 << n):
            s = x.bit_count()
            if binom_eval(h, s, 2) == 0 and binom_eval(f, s, 3) == 0:
                fail(f"{w['name']}: common zero at point {x}")


def tamper_symmetric(w: dict) -> bool:
    """A one-entry change must break the cover. Prefer a coefficient flip.
    If every coefficient flip is absorbed, flipping the stored degree claim
    is not an evaluation tamper; require some coefficient flip to fail.
    """
    for i in range(1, len(w["h"])):
        hh = list(w["h"])
        hh[i] ^= 1
        try:
            check_symmetric({**w, "h": hh})
        except AssertionError:
            return True
    for i in range(1, len(w["F"])):
        ff = list(w["F"])
        ff[i] = (ff[i] + 1) % 3
        try:
            check_symmetric({**w, "F": ff})
        except AssertionError:
            return True
    return False


def block_eval(mons, coeffs, weights, p: int) -> int:
    total = 0
    for mon, c in zip(mons, coeffs):
        if c == 0:
            continue
        term = c
        for e, a in zip(mon, weights):
            term *= comb(a, e)
        total += term
    return total % p


def check_blocks(w: dict) -> None:
    blocks = w["blocks"]
    n = sum(blocks)
    if n != w["N"]:
        fail(f"{w['name']}: block sizes do not sum to N")
    d = w["d"]
    for mon in w["h_monomials"] + w["F_monomials"]:
        if sum(mon) < 1 or sum(mon) > d:
            fail(f"{w['name']}: monomial degree out of range")
    box = list(product(*(range(b + 1) for b in blocks)))
    for weights in box:
        if all(a == 0 for a in weights):
            continue
        hv = block_eval(w["h_monomials"], w["h"], weights, 2)
        fv = block_eval(w["F_monomials"], w["F"], weights, 3)
        if hv == 0 and fv == 0:
            fail(f"{w['name']}: common zero at block weights {weights}")


def tamper_blocks(w: dict) -> bool:
    for i in range(len(w["h"])):
        cc = list(w["h"])
        cc[i] = (cc[i] + 1) % 2
        try:
            check_blocks({**w, "h": cc})
        except AssertionError:
            return True
    for i in range(len(w["F"])):
        cc = list(w["F"])
        cc[i] = (cc[i] + 1) % 3
        try:
            check_blocks({**w, "F": cc})
        except AssertionError:
            return True
    return False


def cube_values_binary(n: int, mons: list[list[int]]) -> np.ndarray:
    v = np.zeros(1 << n, dtype=np.uint8)
    idx = np.arange(1 << n)
    for mon in mons:
        term = np.ones(1 << n, dtype=np.uint8)
        for i in mon:
            term &= ((idx >> i) & 1).astype(np.uint8)
        v ^= term
    return v


def cube_values_ternary(n: int, terms: list[dict]) -> np.ndarray:
    v = np.zeros(1 << n, dtype=np.int16)
    idx = np.arange(1 << n)
    for t in terms:
        term = np.ones(1 << n, dtype=np.int16)
        for i in t["mon"]:
            term *= ((idx >> i) & 1).astype(np.int16)
        v += int(t["c"]) * term
    return v % 3


def check_cube(w: dict) -> None:
    n, d = w["N"], w["d"]
    if n > 22:
        fail(f"{w['name']}: cube witness N={n} is too large for the stored full-cube check")
    for mon in w["h_monomials"]:
        if not (1 <= len(mon) <= d):
            fail(f"{w['name']}: binary monomial degree out of range")
    for t in w["F_terms"]:
        if not (1 <= len(t["mon"]) <= w.get("s", d)):
            fail(f"{w['name']}: ternary monomial degree out of range")
        if t["c"] not in (1, 2):
            fail(f"{w['name']}: ternary coefficient outside {{1,2}}")
    hv = cube_values_binary(n, w["h_monomials"])
    fv = cube_values_ternary(n, w["F_terms"])
    if hv[0] != 0 or fv[0] != 0:
        fail(f"{w['name']}: nonzero value at the origin")
    common = np.nonzero((hv[1:] == 0) & (fv[1:] == 0))[0]
    if common.size:
        fail(f"{w['name']}: common zero at point {int(common[0]) + 1}")


def tamper_cube(w: dict) -> bool:
    if w["h_monomials"]:
        try:
            check_cube({**w, "h_monomials": w["h_monomials"][1:]})
        except AssertionError:
            return True
    if w["F_terms"]:
        terms = [dict(t) for t in w["F_terms"]]
        terms[0] = {"mon": terms[0]["mon"], "c": 1 if terms[0]["c"] == 2 else 2}
        try:
            check_cube({**w, "F_terms": terms})
        except AssertionError:
            return True
        # deleting the first ternary term is a second one-entry tamper
        try:
            check_cube({**w, "F_terms": w["F_terms"][1:]})
        except AssertionError:
            return True
    return False


def check_mv(w: dict) -> None:
    u = np.array(w["u"], dtype=np.int64)
    v = np.array(w["v"], dtype=np.int64)
    if u.ndim != 2 or v.shape != u.shape or u.shape[0] == 0:
        fail(f"{w['name']}: bad MV shape")
    m_count, m = u.shape
    if m != w["m"] or m_count != w["M"]:
        fail(f"{w['name']}: header mismatch")
    if u.min() < 0 or u.max() > 5 or v.min() < 0 or v.max() > 5:
        fail(f"{w['name']}: coordinate outside Z/6Z")
    if len({row.tobytes() for row in u}) != m_count:
        fail(f"{w['name']}: duplicate left vector")
    if len({row.tobytes() for row in v}) != m_count:
        fail(f"{w['name']}: duplicate right vector")
    # Exact integer products. Entries <= 5, dimension modest for stored witnesses.
    gram = (u @ v.T) % 6
    if np.any(np.diag(gram) != 0):
        fail(f"{w['name']}: diagonal inner product nonzero")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{w['name']}: off-diagonal inner product zero")


def tamper_mv(w: dict) -> bool:
    u = [list(row) for row in w["u"]]
    u[0][0] = (u[0][0] + 1) % 6
    try:
        check_mv({**w, "u": u})
    except AssertionError:
        return True
    v = [list(row) for row in w["v"]]
    v[0][0] = (v[0][0] + 1) % 6
    try:
        check_mv({**w, "v": v})
    except AssertionError:
        return True
    return False


def check_file(path: Path) -> None:
    w = json.loads(path.read_text())
    kind = w["kind"]
    if kind == "weak_or_symmetric":
        check_symmetric(w)
        if not tamper_symmetric(w):
            fail(f"{path.name}: tamper was accepted")
    elif kind == "weak_or_blocks":
        check_blocks(w)
        if not tamper_blocks(w):
            fail(f"{path.name}: tamper was accepted")
    elif kind == "weak_or_cube":
        check_cube(w)
        if not tamper_cube(w):
            fail(f"{path.name}: tamper was accepted")
    elif kind == "mv":
        check_mv(w)
        if not tamper_mv(w):
            fail(f"{path.name}: tamper was accepted")
    else:
        fail(f"{path.name}: unknown kind {kind}")
    print(f"OK {path.name} kind={kind}")


def main() -> int:
    files = sorted(DATA.glob("*.json"))
    if not files:
        fail("no witnesses in data/wave52c")
    for path in files:
        check_file(path)
    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
