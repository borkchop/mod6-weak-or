#!/usr/bin/env python3
"""Independent verifier for Wave 36A matching-vector and covering certificates.

Reconstructs the weight-3 family and its bilinear gadget lift from the
recipe, recomputes every inner product modulo 6, rechecks the alternating
covering seeds with Lucas binomials, and rejects one-coordinate and
one-coefficient tampers. Does not import the search programs.
"""

from __future__ import annotations

import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CW3 = ROOT / "data" / "wave36a_cw3_m6.txt"
LIFT = ROOT / "data" / "wave36a_lift_m48.txt"
COVER = ROOT / "data" / "wave36a_cover_cert.txt"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def mod6(x: int) -> int:
    return x % 6


def binom_mod_prime(n: int, k: int, p: int) -> int:
    if k < 0 or k > n or n < 0:
        return 0
    res = 1
    while n > 0 or k > 0:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        num = den = 1
        for i in range(1, ki + 1):
            num *= ni - ki + i
            den *= i
        res = (res * (num // den)) % p
        n //= p
        k //= p
    return res


def load_family(path: Path) -> tuple[int, list[list[int]], list[list[int]], str]:
    lines = path.read_text().strip().splitlines()
    m_s, M_s, tag = lines[0].split()
    m, M = int(m_s), int(M_s)
    if len(lines) != 1 + 2 * M:
        fail(f"{path.name}: expected {2 * M} vector rows")
    U = [[int(x) for x in lines[1 + i].split()] for i in range(M)]
    V = [[int(x) for x in lines[1 + M + i].split()] for i in range(M)]
    return m, U, V, tag


def check_family(U: list[list[int]], V: list[list[int]], name: str) -> tuple[int, int, set[int]]:
    if len(U) != len(V) or not U:
        fail(f"{name}: empty or mismatched family")
    m = len(U[0])
    M = len(U)
    for i, (uu, vv) in enumerate(zip(U, V)):
        if len(uu) != m or len(vv) != m:
            fail(f"{name}: ragged vector at {i}")
        if any(x < 0 or x > 5 for x in uu + vv):
            fail(f"{name}: coordinate outside Z/6Z at {i}")
    if len({tuple(row) for row in U}) != M or len({tuple(row) for row in V}) != M:
        fail(f"{name}: duplicate left or right vector")
    residues: set[int] = set()
    pairs = 0
    for i in range(M):
        diag = sum(U[i][k] * V[i][k] for k in range(m)) % 6
        pairs += 1
        if diag != 0:
            fail(f"{name}: diagonal nonzero at {i}: {diag}")
        for j in range(M):
            if i == j:
                continue
            ip = sum(U[i][k] * V[j][k] for k in range(m)) % 6
            pairs += 1
            if ip == 0:
                fail(f"{name}: off-diagonal zero at ({i},{j})")
            residues.add(ip)
    if pairs != M * M:
        fail(f"{name}: pair count {pairs} != {M * M}")
    return m, M, residues


def reconstruct_cw3() -> tuple[list[list[int]], list[list[int]]]:
    U, V = [], []
    for S in combinations(range(6), 3):
        chosen = set(S)
        U.append([0 if i in chosen else 1 for i in range(6)])
        V.append([1 if i in chosen else 0 for i in range(6)])
    return U, V


def reconstruct_lift(U: list[list[int]], V: list[list[int]], c: int = 1):
    m = len(U[0])
    LU, LV = [], []
    for i in range(len(U)):
        for p in range(len(U)):
            u = U[i][:] + U[p][:]
            v = V[i][:] + V[p][:]
            for a in range(m):
                for b in range(m):
                    u.append(mod6(U[i][a] * U[p][b]))
                    v.append(mod6(c * V[i][a] * V[p][b]))
            LU.append(u)
            LV.append(v)
    return LU, LV


def family_broken(U, V, name: str) -> bool:
    try:
        check_family(U, V, name)
    except AssertionError:
        return True
    return False


def tamper_family(U, V, name: str) -> bool:
    # A one-coordinate change must be rejected either because the matching
    # conditions fail or because the stored vectors no longer match.
    rejected_u = False
    rejected_v = False
    m = len(U[0])
    for k in range(m):
        Ut = [row[:] for row in U]
        Ut[0][k] = (Ut[0][k] + 1) % 6
        if family_broken(Ut, V, name + "/tamper-u"):
            rejected_u = True
            break
    for k in range(m):
        Vt = [row[:] for row in V]
        Vt[0][k] = (Vt[0][k] + 1) % 6
        if family_broken(U, Vt, name + "/tamper-v"):
            rejected_v = True
            break
    return rejected_u and rejected_v


def eval_binom(coeffs: list[int], s: int, p: int) -> int:
    v = 0
    for k, c in enumerate(coeffs):
        v += c * binom_mod_prime(s, k, p)
    return v % p


def first_zero(coeffs: list[int], p: int, limit: int) -> int:
    if eval_binom(coeffs, 0, p) != 0:
        fail("covering polynomial nonzero at 0")
    for s in range(1, limit + 1):
        if eval_binom(coeffs, s, p) == 0:
            return s
    return limit + 1


def check_cover() -> None:
    rows = []
    for line in COVER.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if parts[0] != "d3" or parts[2] != "first" or parts[4] != "c3":
            fail(f"bad cover row: {line}")
        d = int(parts[1])
        first = int(parts[3])
        coeffs = [int(ch) for ch in parts[5]]
        if len(coeffs) != d + 1 or coeffs[0] != 0:
            fail(f"bad coefficient length for d={d}")
        rows.append((d, first, coeffs))
    if [d for d, _, _ in rows] != [9, 27, 81, 243, 729]:
        fail("covering certificate degrees mismatch")
    best = 0.0
    for d, first, coeffs in rows:
        got = first_zero(coeffs, 3, first + 2)
        if got != first:
            fail(f"d={d}: first zero {got} != claimed {first}")
        # The seed must be nonzero on every earlier positive weight.
        for s in range(1, first):
            if eval_binom(coeffs, s, 3) == 0:
                fail(f"d={d}: unexpected zero at {s}")
        lam = first / (d + 1)
        if lam > 2.0:
            fail(f"d={d}: lambda {lam} > 2")
        best = max(best, lam)
        # 2d+1 barrier for these seeds.
        if first != 2 * d + 1:
            fail(f"d={d}: first zero {first} != 2d+1")
    if best <= 1.99:
        fail(f"best lambda {best} unexpectedly small")
    print(f"COVER_OK best_lambda={best:.6f} lambda_le_2=1")


def tamper_cover() -> bool:
    rows = []
    for line in COVER.read_text().splitlines():
        if line.startswith("d3 "):
            rows.append(line.split())
    d = int(rows[0][1])
    claimed = int(rows[0][3])
    coeffs = [int(ch) for ch in rows[0][5]]
    coeffs[1] = (coeffs[1] + 1) % 3
    got = first_zero(coeffs, 3, claimed + 2)
    return got != claimed


def main() -> int:
    U, V = reconstruct_cw3()
    m, M, residues = check_family(U, V, "cw3-reconstructed")
    if (m, M) != (6, 20):
        fail(f"cw3 size {(m, M)} != (6, 20)")
    if not residues <= {1, 2, 3, 5}:
        fail(f"cw3 residues {residues} leave the gadget set")
    sm, sU, sV, _ = load_family(CW3)
    if (sm, sU, sV) != (m, U, V):
        fail("stored weight-3 family disagrees with reconstruction")
    check_family(sU, sV, "cw3-stored")

    LU, LV = reconstruct_lift(U, V, 1)
    lm, lM, lres = check_family(LU, LV, "lift-reconstructed")
    if (lm, lM) != (48, 400):
        fail(f"lift size {(lm, lM)} != (48, 400)")
    if not lres <= {1, 2, 3, 5}:
        fail(f"lift residues {lres} leave the gadget set")
    tm, tU, tV, _ = load_family(LIFT)
    if (tm, tU, tV) != (lm, LU, LV):
        fail("stored lift disagrees with reconstruction")
    check_family(tU, tV, "lift-stored")

    if not tamper_family(U, V, "cw3"):
        fail("weight-3 tamper accepted")
    if not tamper_family(LU, LV, "lift"):
        fail("lift tamper accepted")

    check_cover()
    if not tamper_cover():
        fail("covering tamper accepted")

    print("VERIFIED 3/3")
    print("TAMPER_REJECTED 3/3")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAILED {exc}", file=sys.stderr)
        sys.exit(1)
