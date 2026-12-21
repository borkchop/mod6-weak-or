#!/usr/bin/env python3
"""Standalone tamper-checked verifier for A o B = I_L factorizations.

Loads (U2, V2, U3, V3), recomputes A = U2 V2^T mod 2 and B = U3 V3^T mod 3,
checks the diagonal and off-diagonal conditions, and recomputes exact ranks.
"""

from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WIT = ROOT / "experiments" / "wave16d" / "witnesses"


def rank_mod(M: list[list[int]], mod: int) -> int:
    A = [row[:] for row in M]
    n = len(A)
    if n == 0:
        return 0
    m = len(A[0])
    rank = 0
    for col in range(m):
        piv = None
        for i in range(rank, n):
            if A[i][col] % mod:
                piv = i
                break
        if piv is None:
            continue
        A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col] % mod, -1, mod)
        for j in range(m):
            A[rank][j] = (A[rank][j] * inv) % mod
        for i in range(n):
            if i == rank:
                continue
            f = A[i][col] % mod
            if f:
                for j in range(m):
                    A[i][j] = (A[i][j] - f * A[rank][j]) % mod
        rank += 1
    return rank


def matmul(U: list[list[int]], V: list[list[int]], mod: int) -> list[list[int]]:
    n = len(U)
    r = len(U[0])
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = 0
            ui = U[i]
            vj = V[j]
            for k in range(r):
                s += ui[k] * vj[k]
            M[i][j] = s % mod
    return M


def check_witness(data: dict) -> tuple[bool, str, int, int]:
    try:
        L = int(data["L"])
        U2, V2, U3, V3 = data["U2"], data["V2"], data["U3"], data["V3"]
    except (KeyError, TypeError, ValueError) as exc:
        return False, f"malformed witness: {exc}", -1, -1
    if L <= 0 or len(U2) != L or len(V2) != L or len(U3) != L or len(V3) != L:
        return False, "factor row count does not match L", -1, -1
    r2 = len(U2[0])
    r3 = len(U3[0])
    if r2 <= 0 or r3 <= 0:
        return False, "empty factor width", -1, -1
    for name, mat, width, mod in (
        ("U2", U2, r2, 2),
        ("V2", V2, r2, 2),
        ("U3", U3, r3, 3),
        ("V3", V3, r3, 3),
    ):
        if any(len(row) != width for row in mat):
            return False, f"{name} has ragged rows", -1, -1
        for row in mat:
            for x in row:
                if not isinstance(x, int) or x < 0 or x >= mod:
                    return False, f"{name} entry {x} outside 0..{mod - 1}", -1, -1
    if len(V2[0]) != r2 or len(V3[0]) != r3:
        return False, "U/V widths disagree", -1, -1
    A = matmul(U2, V2, 2)
    B = matmul(U3, V3, 3)
    for i in range(L):
        if A[i][i] != 1:
            return False, f"A[{i},{i}]={A[i][i]} != 1", -1, -1
        if B[i][i] != 1:
            return False, f"B[{i},{i}]={B[i][i]} != 1", -1, -1
    for i in range(L):
        for j in range(L):
            if i == j:
                continue
            if A[i][j] != 0 and B[i][j] != 0:
                return False, f"off-diagonal ({i},{j}) has A={A[i][j]} B={B[i][j]}", -1, -1
    rank2 = rank_mod(A, 2)
    rank3 = rank_mod(B, 3)
    if "rank2" in data and int(data["rank2"]) != rank2:
        return False, f"claimed rank2 {data['rank2']} != recomputed {rank2}", rank2, rank3
    if "rank3" in data and int(data["rank3"]) != rank3:
        return False, f"claimed rank3 {data['rank3']} != recomputed {rank3}", rank2, rank3
    if rank2 > r2 or rank3 > r3:
        return False, "rank exceeds factor width", rank2, rank3
    return True, "ok", rank2, rank3


def tamper_cases(data: dict) -> list[tuple[str, dict]]:
    cases = []
    bad = copy.deepcopy(data)
    bad["U2"][0][0] = (bad["U2"][0][0] + 1) % 2
    cases.append(("flip_U2", bad))
    bad = copy.deepcopy(data)
    bad["V3"][0][0] = (bad["V3"][0][0] + 1) % 3
    cases.append(("bump_V3", bad))
    bad = copy.deepcopy(data)
    bad["U3"][0] = [0] * len(bad["U3"][0])
    cases.append(("zero_U3_row", bad))
    bad = copy.deepcopy(data)
    if len(bad["U2"]) >= 2:
        # Cloning a whole atom onto another index forces both A and B
        # off-diagonal entries equal to the diagonal 1.
        for key in ("U2", "V2", "U3", "V3"):
            bad[key][1] = list(bad[key][0])
        cases.append(("clone_atom", bad))
    bad = copy.deepcopy(data)
    bad["U2"][0][0] = 7
    cases.append(("out_of_range", bad))
    bad = copy.deepcopy(data)
    bad["rank2"] = int(data.get("factor_r2", len(data["U2"][0]))) + 5
    cases.append(("lie_rank2", bad))
    return cases


def main() -> int:
    paths = [Path(p) for p in sys.argv[1:]]
    if not paths:
        paths = sorted(WIT.glob("*.json"))
    if not paths:
        print("no witnesses")
        return 1
    verified = 0
    tamper_rejected = 0
    tamper_total = 0
    failed = 0
    for path in paths:
        data = json.loads(path.read_text())
        ok, msg, r2, r3 = check_witness(data)
        if not ok:
            print(f"FAIL {path.name}: {msg}")
            failed += 1
            continue
        verified += 1
        print(
            f"OK {path.name}: L={data['L']} rank_F2={r2} rank_F3={r3} "
            f"product={r2 * r3}"
        )
        for label, tampered in tamper_cases(data):
            tamper_total += 1
            tok, tmsg, _, _ = check_witness(tampered)
            if tok:
                print(f"TAMPER_ACCEPTED {path.name} {label}")
                failed += 1
            else:
                tamper_rejected += 1
                print(f"TAMPER_REJECTED {path.name} {label}: {tmsg}")
    print(f"VERIFIED {verified}/{len(paths)}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{tamper_total}")
    return 0 if failed == 0 and verified == len(paths) else 1


if __name__ == "__main__":
    sys.exit(main())
