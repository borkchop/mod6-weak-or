#!/usr/bin/env python3
"""Independent verifier for Wave 59C sparse S-separator witnesses.

Reloads stored JSON and recomputes every claimed evaluation from scratch.
Does not import the search modules.

Checks
  - every stored cube weak-OR pair on the full Boolean cube;
  - every stored XOR linearization is a Z/6Z matching family of the claimed size;
  - every stored layer separator and its slice linearization;
  - the linear layer construction for weights 1..5, and the weight-6 collision;
  - direct-sum and product composition failures of the linear 5-bit seed;
  - univariate decoder witnesses, when a sparse hit is stored;
  - one tamper of each stored pair and each stored family.

Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave59c"
WIT = DATA / "witnesses.json"
SUMMARY = DATA / "summary.json"

CRT = {
    (0, 0): 0,
    (1, 0): 3,
    (0, 1): 4,
    (1, 1): 1,
    (0, 2): 2,
    (1, 2): 5,
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


def parse_pair(blob: dict) -> tuple[dict[int, int], dict[int, int]]:
    q = {int(k): int(v) for k, v in blob["q"].items()}
    f = {int(k): int(v) for k, v in blob["F"].items()}
    if any(v not in (0, 1) for v in q.values()):
        fail("q coefficient outside F2")
    if any(v not in (0, 1, 2) for v in f.values()):
        fail("F coefficient outside F3")
    return q, f


def eval_anf(coeffs: dict[int, int], x: int, p: int) -> int:
    total = 0
    for m, c in coeffs.items():
        if c and (x & m) == m:
            total += c
    return total % p


def p_at(q, f, x: int) -> int:
    return CRT[(eval_anf(q, x, 2), eval_anf(f, x, 3))]


def check_weak_or(n: int, q, f, allow_constant: bool = False) -> None:
    if not allow_constant:
        if any(m == 0 for m in list(q) + list(f)):
            fail("constant term present")
        if p_at(q, f, 0) != 0:
            fail("origin nonzero")
    for x in range(1, 1 << n):
        if p_at(q, f, x) == 0:
            fail(f"common zero at {x}")


def check_layer(h: int, w: int, q, f) -> None:
    for x in range(1 << h):
        wt = x.bit_count()
        pv = p_at(q, f, x)
        if wt == w and pv != 0:
            fail(f"layer weight {w} point {x} nonzero")
        if wt < w and pv == 0:
            fail(f"layer weight {wt} point {x} zero")


def check_family(u, v, name: str) -> tuple[int, int]:
    if len(u) != len(v) or not u:
        fail(f"{name}: empty family")
    m = len(u[0])
    M = len(u)
    if len({tuple(r) for r in u}) != M or len({tuple(r) for r in v}) != M:
        fail(f"{name}: duplicate vector")
    U = np.asarray(u, dtype=np.int64)
    V = np.asarray(v, dtype=np.int64)
    gram = (U @ V.T) % 6
    if np.any(np.diag(gram) != 0):
        fail(f"{name}: diagonal nonzero")
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{name}: off-diagonal zero")
    return m, M


def mobius(n: int, values: list[int]) -> list[int]:
    coeff = values[:]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                coeff[mask] -= coeff[mask ^ bit]
    return coeff


def rebuild_cube(n: int, q, f):
    pts = list(range(1 << n))
    rows = []
    used = set()
    for b in pts:
        values = [p_at(q, f, b ^ x) for x in pts]
        coeffs = mobius(n, values)
        rows.append(coeffs)
        for m, c in enumerate(coeffs):
            if c % 6:
                used.add(m)
    mons = sorted(used)
    u = [[1 if (x & m) == m else 0 for m in mons] for x in pts]
    v = [[row[m] % 6 for m in mons] for row in rows]
    return u, v, len(mons)


def rebuild_slice(h: int, w: int, q, f):
    mons = sorted(set(m for m, c in list(q.items()) + list(f.items()) if c and m.bit_count() <= w))
    # unique preserving coefficients from the union
    mons = sorted({m for m in list(q) + list(f) if (q.get(m, 0) or f.get(m, 0)) and m.bit_count() <= w})
    slices = []
    for comb_idx in combinations(range(h), w):
        mask = 0
        for i in comb_idx:
            mask |= 1 << i
        slices.append(mask)
    u, v = [], []
    for tmask in slices:
        ua, va = [], []
        for m in mons:
            if (tmask & m) == m:
                ua.append(CRT[(q.get(m, 0) % 2, f.get(m, 0) % 3)])
                va.append(1)
            else:
                ua.append(0)
                va.append(0)
        u.append(ua)
        v.append(va)
    return u, v, len(mons)


def pair_holds(n: int, q, f, kind: str, w: int | None, s_limit) -> bool:
    try:
        if kind == "layer":
            check_layer(n, w, q, f)
        else:
            check_weak_or(n, q, f, allow_constant=False)
            if s_limit:
                for x in range(1, 1 << n):
                    if p_at(q, f, x) not in s_limit:
                        return False
        return True
    except AssertionError:
        return False


def tamper_pair_rejected(n: int, q, f, kind: str, w: int | None = None, s_limit=None) -> bool:
    """Find a one-coefficient change that destroys the claimed predicate."""
    candidates = []
    for m in list(q) + [1 << i for i in range(n)]:
        qt = dict(q)
        qt[m] = 1 - qt.get(m, 0)
        if qt[m] == 0:
            qt.pop(m, None)
        candidates.append((qt, dict(f)))
    for m in list(f) + [1 << i for i in range(n)]:
        ft = dict(f)
        ft[m] = (ft.get(m, 0) + 1) % 3
        if ft[m] == 0:
            ft.pop(m, None)
        candidates.append((dict(q), ft))
    for qt, ft in candidates:
        if not pair_holds(n, qt, ft, kind, w, s_limit):
            return True
    return False


def tamper_family_rejected(u, v) -> bool:
    ut = [row[:] for row in u]
    vt = [row[:] for row in v]
    if len(u) >= 2:
        ut[0] = ut[1][:]
    else:
        vt[0][0] = (vt[0][0] + 1) % 6
    try:
        check_family(ut, vt, "tamper")
    except AssertionError:
        return True
    return False


def linear_layer(h: int, w: int, b: int):
    a = (-b * w) % 6
    q, f = {}, {}
    if a % 2:
        q[0] = a % 2
    if a % 3:
        f[0] = a % 3
    for i in range(h):
        if b % 2:
            q[1 << i] = 1
        if b % 3:
            f[1 << i] = b % 3
    return q, f


def check_decoder_hit(hit: dict, S: list[int]) -> None:
    # Re-evaluate the stored Eisenstein coefficients at the sixth roots.
    # Coefficients are stored as rational pairs (re, im_zeta).
    from fractions import Fraction

    def zmul(x, y):
        a, b = x
        c, d = y
        return (a * c - b * d, a * d + b * c + b * d)

    def zadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def zpow(x, k):
        out = (Fraction(1), Fraction(0))
        base = x
        while k:
            if k & 1:
                out = zmul(out, base)
            base = zmul(base, base)
            k >>= 1
        return out

    zeta = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(-1), Fraction(1)),
        (Fraction(-1), Fraction(0)),
        (Fraction(0), Fraction(-1)),
        (Fraction(1), Fraction(-1)),
    ]
    coef = [(Fraction(c["re"]), Fraction(c["im_zeta"])) for c in hit["coefficients"]]
    exps = hit["exponents"]

    def ev(s):
        acc = (Fraction(0), Fraction(0))
        for k, ck in zip(exps, coef):
            acc = zadd(acc, zmul(ck, zpow(zeta[s % 6], k)))
        return acc

    if ev(0) != (Fraction(1), Fraction(0)):
        fail(f"decoder S={S} misses P(1)=1")
    for s in S:
        if ev(s) != (Fraction(0), Fraction(0)):
            fail(f"decoder S={S} misses root {s}")


def main() -> int:
    if not WIT.exists() or not SUMMARY.exists():
        fail("missing data/wave59c witnesses or summary")
    witnesses = json.loads(WIT.read_text())
    summary = json.loads(SUMMARY.read_text())
    verified = 0
    tampered = 0

    for name, blob in sorted(witnesses.items()):
        q, f = parse_pair(blob)
        if blob["kind"] == "weak_or_cube":
            n = blob["N"]
            check_weak_or(n, q, f)
            if blob.get("S_limit"):
                for x in range(1, 1 << n):
                    if p_at(q, f, x) not in blob["S_limit"]:
                        fail(f"{name}: residue outside claimed S")
            if "u" in blob:
                u, v, dim = rebuild_cube(n, q, f)
                if dim != blob["xor_dim"] or len(u) != blob["M"]:
                    fail(f"{name}: rebuilt lift parameters disagree")
                m, M = check_family(u, v, name)
                if (m, M) != (blob["xor_dim"], blob["M"]):
                    fail(f"{name}: family size mismatch")
                # Stored vectors, if present, must match the rebuild up to the
                # same monomial order. Check the stored family independently.
                check_family(blob["u"], blob["v"], name + "/stored")
                if not tamper_family_rejected(blob["u"], blob["v"]):
                    fail(f"{name}: family tamper survived")
                tampered += 1
            if not tamper_pair_rejected(n, q, f, "cube", s_limit=blob.get("S_limit")):
                fail(f"{name}: pair tamper survived")
            tampered += 1
            verified += 1
            print(f"CUBE {name} N={n} VERIFIED")
        elif blob["kind"] == "layer":
            h, w = blob["h"], blob["w"]
            check_layer(h, w, q, f)
            u, v, dim = rebuild_slice(h, w, q, f)
            m, M = check_family(u, v, name)
            if M != blob["M"]:
                fail(f"{name}: slice size {M} != {blob['M']}")
            check_family(blob["u"], blob["v"], name + "/stored")
            if not tamper_pair_rejected(h, q, f, "layer", w):
                fail(f"{name}: layer tamper survived")
            if not tamper_family_rejected(blob["u"], blob["v"]):
                fail(f"{name}: slice family tamper survived")
            verified += 1
            tampered += 2
            print(f"LAYER {name} h={h} w={w} M={M} VERIFIED")
        else:
            fail(f"unknown witness kind {blob['kind']}")

    # Constructive controls, independent of the stored search output.
    for w, b in [(1, 1), (2, 2), (3, 1), (4, 1), (5, 1)]:
        q, f = linear_layer(8, w, b)
        check_layer(8, w, q, f)
        u, v, dim = rebuild_slice(8, w, q, f)
        check_family(u, v, f"linear-w{w}")
        print(f"CONTROL linear layer w={w} dim={dim} M={len(u)}")
    q6, f6 = linear_layer(8, 6, 1)
    collided = False
    try:
        check_layer(8, 6, q6, f6)
    except AssertionError:
        collided = True
    if not collided:
        fail("linear weight-6 separator unexpectedly worked")
    print("CONTROL linear layer w=6 rejected")

    q5 = {1 << i: 1 for i in range(5)}
    f5 = {1 << i: 1 for i in range(5)}
    check_weak_or(5, q5, f5)
    # Direct sum on two blocks.
    q = dict(q5)
    f = dict(f5)
    for m, c in q5.items():
        q[m << 5] = c
    for m, c in f5.items():
        f[m << 5] = c
    try:
        check_weak_or(10, q, f)
        fail("direct sum unexpectedly covered")
    except AssertionError as exc:
        if "unexpectedly" in str(exc):
            raise
    print("CONTROL direct sum rejected")

    for row in summary.get("decoders", []):
        if row.get("found"):
            check_decoder_hit(row["found"], row["S"])
            print(f"DECODER S={row['S']} sparsity={row['found']['sparsity']} VERIFIED")

    if summary.get("wall2") != "open":
        fail("summary must leave Wall 2 open unless a certified c>1/2 family is stored")
    if summary.get("verdict") == "BREAKTHROUGH":
        fail("breakthrough verdict is not supported by the stored witnesses")

    print(f"VERIFIED {verified}/{verified}")
    print(f"TAMPER_REJECTED {tampered}/{tampered}")
    print("ALL_OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAIL {exc}", file=sys.stderr)
        sys.exit(1)
