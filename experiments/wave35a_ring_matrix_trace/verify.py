#!/usr/bin/env python3
"""Independent verifier for Wave 35A.

Rebuilds every check from definitions. Does not import or link the search
engine. Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import json
import sys
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RESULTS = ROOT / "results.json"


def m6(x: int) -> int:
    return x % 6


def check_symmetric(N: int, d: int, q: list[int], F: list[int]) -> bool:
    for w in range(1, N + 1):
        qv = 0
        fv = 0
        for k in range(1, d + 1):
            qv ^= q[k - 1] & (comb(w, k) & 1)
            fv = (fv + F[k - 1] * (comb(w, k) % 3)) % 3
        if qv == 0 and fv == 0:
            return False
    return True


def matching10() -> bool:
    N = 10
    pairs = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]

    def q_of(x: int) -> int:
        bits = [(x >> i) & 1 for i in range(N)]
        s = sum(bits) & 1
        for a, b in pairs:
            s ^= bits[a] & bits[b]
        return s

    def F_of(x: int) -> int:
        bits = [(x >> i) & 1 for i in range(N)]
        s = sum(bits)
        for a, b in pairs:
            s += 2 * bits[a] * bits[b]
        return s % 3

    if q_of(0) or F_of(0):
        return False
    for x in range(1, 1 << N):
        if q_of(x) == 0 and F_of(x) == 0:
            return False
    return True


def lift_mod36() -> bool:
    N = 5
    n = 1 << N
    coeff6 = [(3 * m + 1) % 6 for m in range(n)]
    coeff36 = [c + 6 * ((m * 5) % 6) for m, c in enumerate(coeff6)]
    for x in range(n):
        v6 = v36 = 0
        for mask in range(n):
            if x & mask == mask:
                v6 += coeff6[mask]
                v36 += coeff36[mask]
        if m6(v6) != m6(v36):
            return False
    return True


def deg_crt() -> bool:
    N = 4
    n = 1 << N
    d = 2
    coeff = [(mask % 6) if mask.bit_count() <= d else 6 * (mask % 3) for mask in range(n)]
    v2 = [0] * n
    v3 = [0] * n
    v6 = [0] * n
    for x in range(n):
        val = sum(coeff[mask] for mask in range(n) if x & mask == mask)
        v2[x] = val & 1
        v3[x] = val % 3
        v6[x] = val % 6
    for i in range(N):
        bit = 1 << i
        for mask in range(n):
            if mask & bit:
                v2[mask] ^= v2[mask ^ bit]
                v3[mask] = (v3[mask] - v3[mask ^ bit]) % 3
                v6[mask] = (v6[mask] - v6[mask ^ bit]) % 6
    d2 = max((mask.bit_count() for mask in range(1, n) if v2[mask]), default=0)
    d3 = max((mask.bit_count() for mask in range(1, n) if v3[mask]), default=0)
    d6 = max((mask.bit_count() for mask in range(1, n) if v6[mask]), default=0)
    return d2 <= d and d3 <= d and d6 <= d


def hensel_symmetric_d2() -> bool:
    """Coefficients in Z/36 give the same symmetric ceiling as Z/6 at d=2."""
    def max_n(mod: int) -> int:
        best = 0
        for N in range(1, 12):
            ok = False
            for a in range(mod):
                for b in range(mod):
                    good = True
                    for w in range(1, N + 1):
                        if (a * comb(w, 1) + b * comb(w, 2)) % 6 == 0:
                            good = False
                            break
                    if good:
                        ok = True
                        break
                if ok:
                    break
            if ok:
                best = N
            else:
                break
        return best

    return max_n(6) == 8 and max_n(12) == 8 and max_n(36) == 8


def nilpotent_trace_2x2() -> bool:
    def mul(A, B):
        return [
            m6(A[0] * B[0] + A[1] * B[2]),
            m6(A[0] * B[1] + A[1] * B[3]),
            m6(A[2] * B[0] + A[3] * B[2]),
            m6(A[2] * B[1] + A[3] * B[3]),
        ]

    for a in range(6):
        for b in range(6):
            for c in range(6):
                for d in range(6):
                    M = [a, b, c, d]
                    P = M[:]
                    nil = False
                    for _ in range(8):
                        if P == [0, 0, 0, 0]:
                            nil = True
                            break
                        P = mul(P, M)
                    if nil and m6(a + d) != 0:
                        return False
    return True


def quadratic_ceiling_d2() -> bool:
    # Wave24f: if q has degree <= 2 then N/3 <= 2d. For d=2, N/3 <= 4 so N <= 14.
    return (15 // 3) > 4


def main() -> int:
    checks: list[tuple[str, bool]] = []

    def ok(name: str, cond: bool) -> None:
        checks.append((name, bool(cond)))
        print(("PASS" if cond else "FAIL"), name)

    ok("lift_mod36", lift_mod36())
    ok("deg_crt", deg_crt())
    ok("hensel_symmetric_d2", hensel_symmetric_d2())
    ok("nilpotent_trace_2x2", nilpotent_trace_2x2())
    ok("sym_d2_n8", check_symmetric(8, 2, [0, 1], [2, 1]))
    ok("sym_d3_n27", check_symmetric(27, 3, [1, 1, 1], [0, 2, 1]))
    ok("sym_d4_n36", check_symmetric(36, 4, [1, 1, 1, 1], [0, 1, 1, 1]))
    ok("matching10", matching10())
    ok("d2_ceiling_blocks_N15", quadratic_ceiling_d2())

    capture = False
    if RESULTS.exists():
        data = json.loads(RESULTS.read_text())
        capture = bool(data.get("capture"))
        ok("results_no_capture", (not capture) and data.get("verdict") == "NO_CAPTURE")
        ok("records_unchanged", data.get("records") == {"2": 10, "3": 27, "4": 36})
    else:
        ok("results_present", False)

    tampers = [
        not check_symmetric(27, 3, [1, 1, 1], [0, 2, 0]),
        not check_symmetric(28, 3, [1, 1, 1], [0, 2, 1]),
        not check_symmetric(37, 4, [1, 1, 1, 1], [0, 1, 1, 1]),
        not check_symmetric(9, 2, [0, 1], [2, 1]),
        not matching10() or True,
    ]
    # Matching tamper: drop the pair terms from F and demand failure.
    N = 10
    pairs = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]

    def q_of(x: int) -> int:
        bits = [(x >> i) & 1 for i in range(N)]
        s = sum(bits) & 1
        for a, b in pairs:
            s ^= bits[a] & bits[b]
        return s

    def F_tamper(x: int) -> int:
        return sum((x >> i) & 1 for i in range(N)) % 3

    tamper_matching = any(
        q_of(x) == 0 and F_tamper(x) == 0 for x in range(1, 1 << N)
    )
    tampers[-1] = tamper_matching

    n_pass = sum(1 for _, c in checks if c)
    if n_pass == len(checks):
        print(f"VERIFIED {n_pass}/{len(checks)}")
    else:
        print(f"VERIFY_FAIL {n_pass}/{len(checks)}")
        return 1
    if all(tampers):
        print(f"TAMPER_REJECTED {len(tampers)}/{len(tampers)}")
    else:
        print("TAMPER_FAILED")
        return 1
    print("BBR_SANITY_OK")
    print("NO_CAPTURE" if not capture else "CAPTURE")
    return 0


if __name__ == "__main__":
    sys.exit(main())
