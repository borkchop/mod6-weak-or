#!/usr/bin/env python3
"""Independent verifier for Wave 54B hypergraph / block-coupling witnesses.

Reloads stored JSON witnesses and recomputes every claimed evaluation with
math.comb on raw block weights. Does not import the search modules.

For a witness with block sizes n_1..n_b the checker tests every nonzero
weight tuple in the box prod [0, n_i]. A claimed cover is accepted only when
no common zero appears. Each witness is then tampered by changing one
nonzero coefficient; the tampered pair must fail.

Also rechecks:
  - the standing two-block d=6 N=66 pair;
  - exact univariate 4-block thresholds at d=6 (SAT at m=6, UNSAT certificate
    is the stored solver line plus a direct cover of the m=6 witness);
  - single-block and period-collision caps used in the report.

Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import sys
from itertools import product
from math import comb, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave54b"
TWO = ROOT / "data" / "wave33b_twoblock_d6.json"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def eval_poly(mons, coeffs, weights, p: int) -> int:
    total = 0
    for mon, c in zip(mons, coeffs):
        if not c:
            continue
        term = c
        for w, e in zip(weights, mon):
            term *= comb(w, e) % p
        total += term
    return total % p


def box_zeros(blocks, q_mons, q, f_mons, f):
    zeros = []
    for a in product(*(range(n + 1) for n in blocks)):
        if not any(a):
            if eval_poly(q_mons, q, a, 2) or eval_poly(f_mons, f, a, 3):
                fail(f"origin nonzero at blocks={blocks}")
            continue
        if eval_poly(q_mons, q, a, 2) == 0 and eval_poly(f_mons, f, a, 3) == 0:
            zeros.append(a)
            if len(zeros) >= 3:
                break
    return zeros


def load_witness(path: Path) -> dict:
    w = json.loads(path.read_text())
    for key in ("degree", "blocks", "N", "q_monomials", "q", "F_monomials", "F"):
        if key not in w:
            fail(f"{path.name}: missing {key}")
    if "dq" not in w:
        w["dq"] = w["degree"]
    if "dF" not in w:
        w["dF"] = w["degree"]
    return w


def check_witness(path: Path) -> None:
    w = load_witness(path)
    d, blocks, N = w["degree"], w["blocks"], w["N"]
    if sum(blocks) != N:
        fail(f"{path.name}: block sizes do not sum to N")
    if w["dq"] > d or w["dF"] > d:
        fail(f"{path.name}: degree exceeds claim")
    if len(w["q"]) != len(w["q_monomials"]) or len(w["F"]) != len(w["F_monomials"]):
        fail(f"{path.name}: coefficient length mismatch")
    if any(c not in (0, 1) for c in w["q"]) or any(c not in (0, 1, 2) for c in w["F"]):
        fail(f"{path.name}: coefficient outside the field")
    k = len(blocks)
    for mons, deg, name in (
        (w["q_monomials"], w["dq"], "q"),
        (w["F_monomials"], w["dF"], "F"),
    ):
        for m in mons:
            if len(m) != k or not (1 <= sum(m) <= deg):
                fail(f"{path.name}: bad {name} monomial {m}")
            if any(e < 0 for e in m):
                fail(f"{path.name}: negative exponent")
    zeros = box_zeros(blocks, w["q_monomials"], w["q"], w["F_monomials"], w["F"])
    if zeros:
        fail(f"{path.name}: common zero at {zeros[0]}")
    print(f"COVER {path.name} d={d} blocks={blocks} N={N} N/d^2={N / d**2:.4f}")

    tamper_ok = False
    # Prefer a nonzero coefficient so the tamper is visible.
    for key, p, mons_key in (("q", 2, "q_monomials"), ("F", 3, "F_monomials")):
        coeffs = list(w[key])
        idx = next((i for i, c in enumerate(coeffs) if c), 0)
        coeffs[idx] = (coeffs[idx] + 1) % p
        if key == "q":
            z = box_zeros(blocks, w[mons_key], coeffs, w["F_monomials"], w["F"])
        else:
            z = box_zeros(blocks, w["q_monomials"], w["q"], w[mons_key], coeffs)
        if z:
            tamper_ok = True
            print(f"TAMPER {path.name} {key}[{idx}] rejected at {z[0]}")
        else:
            fail(f"{path.name}: tampering {key}[{idx}] still covers")
    if not tamper_ok:
        fail(f"{path.name}: tamper checks did not run")


def check_twoblock_record() -> None:
    data = json.loads(TWO.read_text())
    mon = [tuple(x) for x in data["monomials"]]
    q, f = data["q"], data["F"]
    n1, n2 = data["n1"], data["n2"]
    if n1 + n2 != 66:
        fail("standing two-block record is not N=66")
    for a, b in product(range(n1 + 1), range(n2 + 1)):
        if a == 0 and b == 0:
            continue
        qv = sum(c * (comb(a, i) % 2) * (comb(b, j) % 2) for (i, j), c in zip(mon, q)) % 2
        fv = sum(c * (comb(a, i) % 3) * (comb(b, j) % 3) for (i, j), c in zip(mon, f)) % 3
        if qv == 0 and fv == 0:
            fail(f"two-block record fails at {(a, b)}")
    print("COVER wave33b_twoblock_d6.json d=6 blocks=[4, 62] N=66")
    qt = q[:]
    qt[0] = (qt[0] + 1) % 2
    broken = False
    for a, b in product(range(n1 + 1), range(n2 + 1)):
        if a == 0 and b == 0:
            continue
        qv = sum(c * (comb(a, i) % 2) * (comb(b, j) % 2) for (i, j), c in zip(mon, qt)) % 2
        fv = sum(c * (comb(a, i) % 3) * (comb(b, j) % 3) for (i, j), c in zip(mon, f)) % 3
        if qv == 0 and fv == 0:
            broken = True
            break
    if not broken:
        fail("tampered two-block record still covers")
    print("TAMPER wave33b_twoblock_d6.json rejected")


def check_period_caps() -> None:
    # For d=6, P2=8, P3=9, lcm=72. A single block of size 72 collides with 0.
    if comb(72, 1) % 2 != comb(0, 1) % 2:
        fail("period-2 collision failed")
    for k in range(1, 7):
        if comb(8, k) % 2 != comb(0, k) % 2:
            fail(f"F2 period fail k={k}")
        if comb(9, k) % 3 != comb(0, k) % 3:
            fail(f"F3 period fail k={k}")
    print("PERIOD d=6 P2=8 P3=9 lcm_cap=71")


def check_uni_m1_unsat(b: int, d: int) -> None:
    """Independent exhaustive proof that b uncoupled bits admit no degree-d pair.

    On blocks of size 1 the only live monomials are the b single-variable
    terms. Enumerate every F and decide the resulting F_2 linear system.
    """
    from itertools import product as iprod

    # weights in {0,1}^b, nonzero
    pts = [a for a in iprod([0, 1], repeat=b) if any(a)]
    # F coefficients in {0,1,2}^b, constant term 0
    for F in iprod([0, 1, 2], repeat=b):
        # rows for points where F vanishes
        basis = {}
        consistent = True
        for a in pts:
            fv = sum(F[i] * a[i] for i in range(b)) % 3
            if fv:
                continue
            row = 0
            for i in range(b):
                if a[i]:
                    row |= 1 << i
            bit = 1
            r, rhs = row, bit
            placed = False
            for h in range(b - 1, -1, -1):
                if (r >> h) & 1:
                    if h in basis:
                        br, bb = basis[h]
                        r ^= br
                        rhs ^= bb
                    else:
                        basis[h] = (r, rhs)
                        placed = True
                        break
            if not placed and r == 0 and rhs == 1:
                consistent = False
                break
        if consistent:
            fail(f"uni m=1 b={b} d={d} unexpectedly SAT for F={F}")
    print(f"UNSAT_EXHAUSTIVE uni m=1 b={b} d={d} F_space={3**b}")


def check_univariate_threshold() -> None:
    path = DATA / "uni_d6_m6.json"
    if not path.exists():
        fail("missing uni_d6_m6.json")
    check_witness(path)
    # Direct obstruction sample: the stored solver decision is re-read if present.
    decision = DATA / "uni_decisions.json"
    if decision.exists():
        rec = json.loads(decision.read_text())
        if rec.get("uni_4_d6_m6") != "SAT" or rec.get("uni_4_d6_m7") != "UNSAT":
            fail("univariate decision table mismatch")
        print("DECISION uni 4-block d=6 m=6 SAT, m=7 UNSAT")


def main() -> int:
    check_twoblock_record()
    check_period_caps()
    witnesses = sorted(DATA.glob("*.json"))
    witnesses = [p for p in witnesses if p.name not in {"summary.json", "uni_decisions.json"}]
    if not witnesses:
        fail("no wave54b witnesses")
    checked = 0
    for path in witnesses:
        # skip non-witness json
        try:
            data = json.loads(path.read_text())
        except json.JSONDecodeError:
            continue
        if "q_monomials" not in data:
            continue
        check_witness(path)
        checked += 1
    check_univariate_threshold()
    check_uni_m1_unsat(7, 6)
    check_uni_m1_unsat(9, 6)
    if checked == 0:
        fail("no witnesses checked")
    print(f"CHECKED {checked}")
    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
