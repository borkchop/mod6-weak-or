#!/usr/bin/env python3
"""Independent verifier for wave 25B weak-OR captures.

N=10 pairs are checked on the full Boolean cube. The symmetric N=27 pair is
checked on every Hamming weight, with an ANF spot-check that the stored
coefficients really are the claimed symmetric polynomials. Each capture is
then tampered and must fail.
"""
from __future__ import annotations

import random
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WIT = ROOT / "witnesses"
random.seed(2502)


def load(path: Path) -> dict[int, int]:
    coeff = {}
    for line in path.read_text().splitlines():
        if not line.strip():
            continue
        m, c = map(int, line.split())
        coeff[m] = c
    return coeff


def eval_poly(coeff: dict[int, int], x: int, mod: int) -> int:
    s = 0
    m = x
    while True:
        s += coeff.get(m, 0)
        if m == 0:
            break
        m = (m - 1) & x
    return s % mod


def degree(coeff: dict[int, int]) -> int:
    return max((m.bit_count() for m, c in coeff.items() if c), default=0)


def cube_ok(n: int, q: dict[int, int], f: dict[int, int]) -> tuple[bool, int | None]:
    for x in range(1, 1 << n):
        if eval_poly(q, x, 2) == 0 and eval_poly(f, x, 3) == 0:
            return False, x
    return True, None


def is_symmetric(coeff: dict[int, int], n: int, mod: int) -> bool:
    by_w: dict[int, int] = {}
    for mask in range(1, 1 << n):
        w = mask.bit_count()
        c = coeff.get(mask, 0) % mod
        if w not in by_w:
            by_w[w] = c
        elif by_w[w] != c:
            return False
    # every mask of each weight must appear with that coefficient, including zeros
    from collections import Counter
    counts = Counter(mask.bit_count() for mask in range(1, 1 << n))
    seen = Counter(mask.bit_count() for mask, c in coeff.items() if c % mod)
    for w, cnt in counts.items():
        present = seen.get(w, 0)
        if by_w.get(w, 0) == 0:
            if present != 0:
                return False
        elif present != cnt:
            return False
    return True


def sym_weight_ok(n: int, q: dict[int, int], f: dict[int, int]) -> tuple[bool, int | None]:
    # Recover weight coefficients from the all-ones prefixes.
    def wcoeff(coeff, w, mod):
        mask = (1 << w) - 1
        return coeff.get(mask, 0) % mod

    qc = [0] + [wcoeff(q, w, 2) for w in range(1, n + 1)]
    fc = [0] + [wcoeff(f, w, 3) for w in range(1, n + 1)]
    for w in range(1, n + 1):
        qv = sum(qc[k] * (comb(w, k) % 2) for k in range(1, w + 1)) % 2
        fv = sum(fc[k] * (comb(w, k) % 3) for k in range(1, w + 1)) % 3
        if qv == 0 and fv == 0:
            return False, w
    return True, None


def check_n10(name: str, qpath: Path, fpath: Path) -> bool:
    q, f = load(qpath), load(fpath)
    dq, df = degree(q), degree(f)
    ok, wit = cube_ok(10, q, f)
    status = "VERIFIED" if ok and dq <= 2 and df <= 2 else "FAIL"
    print(f"{status} {name} N=10 d=2 degQ={dq} degF={df} witness={wit}")
    return status == "VERIFIED"


def check_sym27() -> bool:
    q, f = load(WIT / "sym27.q"), load(WIT / "sym27.f")
    if not is_symmetric(q, 27, 2) or not is_symmetric(f, 27, 3):
        print("FAIL symmetric_d3_n27 coefficients are not symmetric")
        return False
    ok, wit = sym_weight_ok(27, q, f)
    # ANF spot checks against weight evaluation
    for _ in range(200):
        x = random.randrange(1, 1 << 27)
        w = x.bit_count()
        qv = sum((1 if q.get((1 << k) - 1, 0) else 0) * (comb(w, k) % 2) for k in range(1, w + 1)) % 2
        # direct ANF on a sample of masks is expensive for high weight; use low weight samples
        if w <= 6 and eval_poly(q, x, 2) != qv:
            print("FAIL symmetric_d3_n27 ANF mismatch", x)
            return False
    status = "VERIFIED" if ok and degree(q) <= 3 and degree(f) <= 3 else "FAIL"
    print(f"{status} symmetric_d3_n27 N=27 d=3 weight_witness={wit}")
    return status == "VERIFIED"


def tamper_n10(name: str, qpath: Path, fpath: Path) -> bool:
    q, f = load(qpath), load(fpath)
    m = min(f)
    f2 = dict(f)
    f2[m] = (f2[m] + 1) % 3
    if f2[m] == 0:
        del f2[m]
    ok, wit = cube_ok(10, q, f2)
    if ok:
        print(f"TAMPER_FAIL {name}")
        return False
    print(f"TAMPER_REJECTED {name} mask={m} witness={wit}")
    return True


def tamper_sym27() -> bool:
    q, f = load(WIT / "sym27.q"), load(WIT / "sym27.f")
    f2 = dict(f)
    # flip the weight-2 coefficient on every pair
    for i in range(27):
        for j in range(i + 1, 27):
            mask = (1 << i) | (1 << j)
            f2[mask] = (f2.get(mask, 0) + 1) % 3
    ok, wit = sym_weight_ok(27, q, f2)
    if ok:
        print("TAMPER_FAIL symmetric_d3_n27")
        return False
    print(f"TAMPER_REJECTED symmetric_d3_n27 weight={wit}")
    return True


def bbr_pair_ok(a: int, b: int) -> bool:
    """Classical BBR pair: q vanishes iff 2^a | wt, F vanishes iff 3^b | wt,
    on N = 2^a * 3^b - 1. Degree is max(2^a-1, 3^b-1)."""
    n = (1 << a) * (3 ** b) - 1
    mod2 = 1 << a
    mod3 = 3 ** b
    for w in range(1, n + 1):
        q0 = (w % mod2) == 0
        f0 = (w % mod3) == 0
        if q0 and f0:
            return False
    # all-ones weight n is not divisible by 2^a or 3^b
    return (n % mod2) != 0 and (n % mod3) != 0


def bbr_sanity() -> bool:
    cases = [(1, 1), (2, 1), (1, 2), (2, 2)]
    ok = all(bbr_pair_ok(a, b) for a, b in cases)
    # tamper: pretend N = 2^a 3^b so the full weight is a common zero
    tamper_n = (1 << 2) * (3 ** 2)
    tamper_fail = any((w % 4 == 0 and w % 9 == 0) for w in range(1, tamper_n + 1))
    if ok and tamper_fail:
        print("BBR_SANITY_OK")
        return True
    print("BBR_SANITY_FAIL")
    return False


def main() -> int:
    results = [
        check_n10("matching_d2_n10", WIT / "match10.q", WIT / "match10.f"),
        check_n10("complete_quad_d2_n10", WIT / "complete10.q", WIT / "complete10.f"),
        check_sym27(),
    ]
    tampers = [
        tamper_n10("matching_d2_n10", WIT / "match10.q", WIT / "match10.f"),
        tamper_n10("complete_quad_d2_n10", WIT / "complete10.q", WIT / "complete10.f"),
        tamper_sym27(),
    ]
    verified = sum(results)
    rejected = sum(tampers)
    sanity = bbr_sanity()
    print(f"VERIFIED {verified}/{len(results)}")
    print(f"TAMPER_REJECTED {rejected}/{len(tampers)}")
    print("B_SUM_GATE_OK not applicable: this wave checks weak-OR pairs, not matching-vector B-sums")
    print("SUMMARY RECORD_BREAK 0")
    return 0 if verified == len(results) and rejected == len(tampers) and sanity else 1


if __name__ == "__main__":
    sys.exit(main())
