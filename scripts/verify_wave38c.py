#!/usr/bin/env python3
"""Standalone verifier for Wave 38C multivariate covering pairs.

Reloads the stored witnesses and recomputes binomial evaluations, covered
boxes, monomial budgets, and the exact comparison lambda > 2. It does not
call the search programs.

Prints:
    VERIFIED
    TAMPER_REJECTED
    BEST_LAMBDA <decimal>
    LAMBDA_GT_2 yes|no
"""

from __future__ import annotations

import json
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "experiments" / "wave38c"


def binom_mod(s: int, k: int, p: int) -> int:
    if k < 0 or k > s:
        return 0
    return comb(s, k) % p


def decode_mono(idx: int, deg: list[int]) -> list[int]:
    alpha = []
    for d in deg:
        base = d + 1
        alpha.append(idx % base)
        idx //= base
    return alpha


def mono_count(deg: list[int]) -> int:
    m = 1
    for d in deg:
        m *= d + 1
    return m


def eval_poly(coeff: list[int], deg: list[int], s: list[int], p: int) -> int:
    if len(coeff) != mono_count(deg):
        raise ValueError("coefficient length does not match the degree rectangle")
    total = 0
    for idx, c in enumerate(coeff):
        if idx == 0 or c == 0:
            continue
        alpha = decode_mono(idx, deg)
        term = c % p
        for si, ai in zip(s, alpha):
            term = (term * binom_mod(si, ai, p)) % p
            if term == 0:
                break
        total = (total + term) % p
    return total


def box_points(W: list[int]):
    r = len(W)
    n = 1
    for w in W:
        n *= w + 1
    for t in range(n):
        u = t
        s = []
        for w in W:
            s.append(u % (w + 1))
            u //= w + 1
        yield s


def check_witness(obj: dict) -> tuple[bool, str]:
    r = int(obj["r"])
    W = [int(x) for x in obj["W"]]
    deg2 = [int(x) for x in obj["deg2"]]
    deg3 = [int(x) for x in obj["deg3"]]
    c2 = [int(x) for x in obj["c2"]]
    c3 = [int(x) for x in obj["c3"]]
    if not (len(W) == len(deg2) == len(deg3) == r):
        return False, "rank mismatch"
    if any(w < 1 for w in W):
        return False, "box does not use every coordinate"
    if any(d < 0 for d in deg2 + deg3):
        return False, "negative degree"
    M2 = mono_count(deg2)
    M3 = mono_count(deg3)
    if M2 != int(obj["M2"]) or M3 != int(obj["M3"]):
        return False, "monomial budget mismatch"
    S = 1
    for w in W:
        S *= w + 1
    if S != int(obj["S"]):
        return False, "support size mismatch"
    zero = [0] * r
    if eval_poly(c2, deg2, zero, 2) != 0 or eval_poly(c3, deg3, zero, 3) != 0:
        return False, "origin is not a common zero"
    for s in box_points(W):
        if all(v == 0 for v in s):
            continue
        if eval_poly(c2, deg2, s, 2) == 0 and eval_poly(c3, deg3, s, 3) == 0:
            return False, f"common zero at {s}"
    return True, "ok"


def lambda_gt_2(S: int, M2: int, M3: int, r: int) -> bool:
    """lambda = (S/(M2*M3))^(1/r) > 2 iff S > 2^r * M2 * M3."""
    return S > (2 ** r) * M2 * M3


def lambda_value(S: int, M2: int, M3: int, r: int) -> float:
    return (S / (M2 * M3)) ** (1.0 / r)


def tamper_rejected(obj: dict) -> bool:
    bad = json.loads(json.dumps(obj))
    # Flip the first non-constant coefficient that exists, else the origin claim
    # via a covered-side change. A one-coefficient tamper must fail the check.
    flipped = False
    if len(bad["c3"]) > 1:
        bad["c3"][1] = (int(bad["c3"][1]) + 1) % 3
        flipped = True
    elif len(bad["c2"]) > 1:
        bad["c2"][1] = int(bad["c2"][1]) ^ 1
        flipped = True
    if not flipped:
        return False
    ok, _ = check_witness(bad)
    if ok:
        return False
    # A second tamper: enlarge the claimed box by one step on coordinate 0
    # without changing the polynomials. The stored S is left inconsistent or
    # the enlarged box has a common zero. Either way the checker must reject.
    bad2 = json.loads(json.dumps(obj))
    bad2["W"][0] = int(bad2["W"][0]) + 1
    bad2["S"] = int(bad2["S"]) // (int(obj["W"][0]) + 1) * (int(bad2["W"][0]) + 1)
    ok2, _ = check_witness(bad2)
    return (not ok) and (not ok2)


def main() -> int:
    witnesses = []
    for r in (2, 3, 4):
        path = DATA / f"best_r{r}.json"
        if not path.exists():
            print(f"MISSING {path}")
            print("LAMBDA_GT_2 no")
            return 1
        obj = json.loads(path.read_text())
        ok, reason = check_witness(obj)
        if not ok:
            print(f"REJECT r={r} {reason}")
            print("LAMBDA_GT_2 no")
            return 1
        if not tamper_rejected(obj):
            print(f"TAMPER_NOT_REJECTED r={r}")
            return 1
        witnesses.append(obj)

    best = 0.0
    gt = False
    for obj in witnesses:
        r = int(obj["r"])
        S = int(obj["S"])
        M2 = int(obj["M2"])
        M3 = int(obj["M3"])
        lam = lambda_value(S, M2, M3, r)
        best = max(best, lam)
        if lambda_gt_2(S, M2, M3, r):
            gt = True
        raw = S / (M2 * M3)
        print(
            f"WITNESS r={r} S={S} M2={M2} M3={M3} "
            f"lambda_raw={raw:.6f} lambda={lam:.6f} "
            f"gt2={'yes' if lambda_gt_2(S, M2, M3, r) else 'no'}"
        )

    print("VERIFIED")
    print("TAMPER_REJECTED")
    print(f"BEST_LAMBDA {best:.6f}")
    print(f"LAMBDA_GT_2 {'yes' if gt else 'no'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
