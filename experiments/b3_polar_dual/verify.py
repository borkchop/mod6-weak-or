#!/usr/bin/env python3
"""Independent checks for the B3 reduction and the inclusion-rank counterexample.

Hard timeout is enforced by the caller. Tampered witnesses must be rejected.
"""
from __future__ import annotations

import subprocess
import sys
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def popcnt(x: int) -> int:
    return x.bit_count()


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def modm(n: int, m: int) -> list[int]:
    return [0 if popcnt(x) % m == 0 else 1 for x in range(1 << n)]


def rank_inclusion(n: int, L: int) -> int:
    """F3 rank of the inclusion matrix with columns wt ≡ 0 mod 3, rows wt ≥ L."""
    M = 1 << n
    cols = [t for t in range(1, M) if popcnt(t) % 3 == 0]
    rows = [u for u in range(M) if popcnt(u) >= L]
    C, R = len(cols), len(rows)
    A = [[1 if (t & u) == t else 0 for t in cols] for u in rows]
    rank = 0
    for col in range(C):
        piv = None
        for r in range(rank, R):
            if A[r][col] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1 if A[rank][col] == 1 else 2
        for j in range(col, C):
            A[rank][j] = (A[rank][j] * inv) % 3
        for r in range(R):
            if r != rank and A[r][col]:
                f = A[r][col]
                for j in range(col, C):
                    A[r][j] = (A[r][j] - f * A[rank][j]) % 3
        rank += 1
    return rank


def formula(n: int, L: int) -> int:
    s = 0
    k = n - L
    while k >= 0:
        s += comb(n, k)
        k -= 3
    return s


def subset_sum_ok(n: int, q: list[int], K: int, v: dict[int, int]) -> bool:
    M = 1 << n
    for t, c in v.items():
        if t == 0 or popcnt(t) % 3 or q[t] != 1 or c % 3 == 0 and c != 0:
            if t == 0 or popcnt(t) % 3 or q[t] != 1:
                return False
    for u in range(M):
        if popcnt(u) < K + 3:
            continue
        s = 0
        t = u
        while t:
            if popcnt(t) % 3 == 0 and q[t] == 1:
                s = (s + v.get(t, 0)) % 3
            t = (t - 1) & u
        if s != 1:
            return False
    return True


def b3_of(n: int, q: list[int]) -> int:
    for K in range(0, n + 1):
        if K + 3 > n or solve_primal(n, q, K) is not None:
            return K
    return n


def solve_primal(n: int, q: list[int], K: int) -> dict[int, int] | None:
    M = 1 << n
    cols = [t for t in range(1, M) if popcnt(t) % 3 == 0 and q[t] == 1]
    rows = [u for u in range(M) if popcnt(u) >= K + 3]
    C, R = len(cols), len(rows)
    A = [[1 if (t & u) == t else 0 for t in cols] + [1] for u in rows]
    rank = 0
    pivots = []
    for col in range(C):
        piv = None
        for r in range(rank, R):
            if A[r][col] % 3:
                piv = r
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = 1 if A[rank][col] == 1 else 2
        for j in range(col, C + 1):
            A[rank][j] = (A[rank][j] * inv) % 3
        for r in range(R):
            if r != rank and A[r][col]:
                f = A[r][col]
                for j in range(col, C + 1):
                    A[r][j] = (A[r][j] - f * A[rank][j]) % 3
        pivots.append(col)
        rank += 1
    for r in range(rank, R):
        if A[r][C] % 3:
            return None
    coef = [0] * C
    for i, col in enumerate(pivots):
        s = A[i][C]
        for j in range(col + 1, C):
            s = (s - A[i][j] * coef[j]) % 3
        coef[col] = s
    return {t: c for t, c in zip(cols, coef) if c}


def origin_degree(n: int, q: list[int], binary: Path) -> int:
    s = "".join(map(str, q))
    out = subprocess.check_output([str(binary)], input=f"{n} {s}\n".encode(), timeout=90)
    return int(out.decode().split()[0])


def enlarged(n: int, q: list[int]) -> list[int]:
    out = [0 if (q[x] == 0 or popcnt(x) % 3 != 0) else 1 for x in range(1 << n)]
    out[0] = 0
    return out


def main() -> int:
    # Rank counterexample, independent of the C solver.
    r84 = rank_inclusion(8, 4)
    f84 = formula(8, 4)
    r86 = rank_inclusion(8, 6)
    f86 = formula(8, 6)
    print(f"rank N=8 L=4 {r84} formula {f84}")
    print(f"rank N=8 L=6 {r86} formula {f86}")
    if r84 == f84:
        print("FAIL: counterexample disappeared")
        return 1
    if r86 != f86:
        print("FAIL: formula should hold at N=8 L=6")
        return 1

    # Primal certificate and tamper rejection on e123, N=8, K=0.
    q = e123(8)
    v = solve_primal(8, q, 0)
    if v is None or not subset_sum_ok(8, q, 0, v):
        print("FAIL: primal certificate")
        return 1
    tampered = dict(v)
    key = next(iter(tampered))
    tampered[key] = (tampered[key] + 1) % 3
    if subset_sum_ok(8, q, 0, tampered):
        print("FAIL: tampered primal accepted")
        return 1
    print(f"primal e123 N=8 accepted, tamper rejected, support {len(v)}")

    # B3 + 2 = enlarged origin degree, using the existing interpolator if present.
    binary = Path("/tmp/b3/origin_f3")
    if not binary.exists():
        src = ROOT / "experiments" / "trace_cubic_gate" / "origin_f3.cpp"
        subprocess.check_call(["g++", "-O3", "-std=c++17", "-o", str(binary), str(src)])
    for n, name, qq in [
        (8, "e123", e123(8)),
        (8, "mod8", modm(8, 8)),
        (10, "e123", e123(10)),
        (12, "e123", e123(12)),
        (12, "mod8", modm(12, 8)),
    ]:
        B = b3_of(n, qq)
        oE = origin_degree(n, enlarged(n, qq), binary)
        ok = oE == B + 2
        print(f"{name} N={n} B3={B} enlarged_o={oE} B3+2={B+2} match={ok}")
        if not ok:
            return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
