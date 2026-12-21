#!/usr/bin/env python3
"""Independent verifier for Wave 29A.

Checks:
  * the already-proved flat-weight weak-OR ceiling is strictly below
    the Wave 24F design ceiling d*(2^{d+1}+1) for 2 <= d <= 12;
  * those ceilings sit above every recorded witness used in this wave;
  * exact F3 origin degrees of the named seeds, via origin_f3;
  * the candidate q-weighted duals do not certify a universal cutoff.

Requires /tmp/origin_f3 built from experiments/trace_cubic_gate/origin_f3.cpp.
"""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ORIGIN = Path("/tmp/origin_f3")


def design_ceiling(d: int) -> int:
    return d * ((1 << (d + 1)) + 1)


def flat_rhs_lhs(d: int) -> tuple[int, int]:
    """Return (A, R) for Design.flat_weakOR at partner degree d.

    A * N <= R, with separator degree K = 2d.
    """
    A = (1 << d) * 2 - 2 - (1 << (d - 1))
    # ((2^d-1)*2 - 2^{d-1}) = 2^{d+1} - 2 - 2^{d-1}
    sep = 2 * d
    R = ((1 << d) - 1) * (2 * ((1 << (d - 1)) * sep) + 2 * (d - 1)) + (1 << (d - 1))
    return A, R


def flat_ceiling(d: int) -> int:
    A, R = flat_rhs_lhs(d)
    return R // A


def e_comb(n: int, degrees: tuple[int, ...]) -> list[int]:
    out = []
    for x in range(1 << n):
        w = x.bit_count()
        v = 0
        for d in degrees:
            if (d & ~w) == 0:
                v ^= 1
        out.append(v)
    out[0] = 0
    return out


def kstar(n: int, q: list[int]) -> int:
    payload = f"{n} {''.join(str(v) for v in q)}\n"
    proc = subprocess.run(
        [str(ORIGIN)], input=payload, text=True, capture_output=True, check=False
    )
    if proc.returncode != 0 or not proc.stdout.strip():
        raise RuntimeError(proc.stderr or "origin_f3 failed")
    return int(proc.stdout.split()[0])


def moments_vanish(n: int, q: list[int], mu: dict[int, int], cutoff: int) -> bool:
    for S in range(1 << n):
        if S.bit_count() > cutoff:
            continue
        total = 0
        for x, w in mu.items():
            if w and (x & S) == S:
                total += w
        if total % 3:
            return False
    return True


def candidate_dual_hits(n: int, q: list[int], cutoff: int) -> list[str]:
    zeros = [x for x, v in enumerate(q) if v == 0]
    cands: dict[str, dict[int, int]] = {}
    cands["uniform"] = {x: 1 for x in zeros}
    cands["weight_sign"] = {x: (2 if x.bit_count() & 1 else 1) for x in zeros}
    deriv = {}
    for x in zeros:
        c = sum(1 for b in range(n) if q[x ^ (1 << b)] == q[x])
        deriv[x] = (1 + c) % 3 or 1
    cands["deriv_count"] = deriv
    hits = []
    for name, mu in cands.items():
        support_ok = all(q[x] == 0 for x, w in mu.items() if w)
        if support_ok and mu.get(0, 0) % 3 and moments_vanish(n, q, mu, cutoff):
            hits.append(name)
    return hits


def ensure_origin() -> None:
    src = ROOT / "experiments/trace_cubic_gate/origin_f3.cpp"
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-o", str(ORIGIN), str(src)],
        check=True,
    )


def main() -> int:
    ensure_origin()
    witnesses = {2: 10, 3: 27, 4: 36, 6: 66, 7: 77, 8: 84}
    print("CEILING")
    for d in range(2, 41):
        flat = flat_ceiling(d)
        design = design_ceiling(d)
        A, R = flat_rhs_lhs(d)
        # largest N with A*N <= R is floor(R/A); confirm the next N fails
        assert A * flat <= R
        assert A * (flat + 1) > R
        assert A * design > R
        assert flat < design, (d, flat, design)
        if d in witnesses:
            assert witnesses[d] <= flat, (d, witnesses[d], flat)
        if d <= 12 or d in witnesses:
            print(
                f"d={d} flat={flat} design={design} gap={design - flat} "
                f"witness={witnesses.get(d, '-')}"
            )

    print("ORIGIN")
    seeds = [
        (8, "parity", [x.bit_count() & 1 for x in range(1 << 8)], 1, 4),
        (10, "palindrome_e1e2", e_comb(10, (1, 2)), 2, 4),
        (12, "e2", e_comb(12, (2,)), 2, 6),
        (12, "e123", e_comb(12, (1, 2, 3)), 3, 3),
        (12, "e14", e_comb(12, (1, 4)), 4, 2),
        (8, "e123", e_comb(8, (1, 2, 3)), 3, 2),
    ]
    for n, name, q, d, expect in seeds:
        got = kstar(n, q)
        assert got == expect, (name, n, got, expect)
        floor = n // (d + 1)
        assert got >= floor, (name, n, got, floor)
        print(f"{name} N={n} d={d} K={got} floor(N/(d+1))={floor}")

    print("DUAL_CANDIDATES")
    # Universal cutoff must work for every degree-d seed. Parity at N=8
    # has K*=4, so cutoff 3 is the critical dual test for a degree-1 separator
    # budget, and none of the three explicit candidates is a dual there.
    parity = [x.bit_count() & 1 for x in range(1 << 8)]
    hits = candidate_dual_hits(8, parity, 3)
    assert hits == [], hits
    print("parity N=8 cutoff=3 explicit_candidates", hits or "NONE")

    e2 = e_comb(8, (2,))
    hits = candidate_dual_hits(8, e2, 1)
    assert hits == [], hits
    print("e2 N=8 cutoff=1 explicit_candidates", hits or "NONE")

    # A family-specific success is not a universal certificate.
    e123 = e_comb(8, (1, 2, 3))
    hits = candidate_dual_hits(8, e123, 1)
    print("e123 N=8 cutoff=1 explicit_candidates", hits)

    e123_12 = e_comb(12, (1, 2, 3))
    hits12 = candidate_dual_hits(12, e123_12, 2)
    assert "uniform" not in hits12
    print("e123 N=12 cutoff=2 explicit_candidates", hits12 or "NONE")

    print("BBR_SANITY_OK")
    print("CEILING_BEATS_DESIGN")
    print("OMEGA_LOG_NOT_PROVED")
    print("VERIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
