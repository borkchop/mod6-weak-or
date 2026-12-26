#!/usr/bin/env python3
"""Standalone verifier for Wave 19A Z/6Z matching-vector witnesses.

Every witness is rechecked from the raw vectors on all M^2 pairs.
Ranks are recomputed.  Each witness is then tampered and must be rejected.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ART = ROOT / "experiments" / "wave19a" / "artifacts"


def ip_mod(u, v) -> int:
    return sum(int(a) * int(b) for a, b in zip(u, v)) % 6


def rank_mod(mat, p: int) -> int:
    A = [[int(x) % p for x in row] for row in mat]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i][c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c]:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(cols)]
        r += 1
        if r == rows:
            break
    return r


def verify_family(U, V) -> tuple[bool, str]:
    if not U or len(U) != len(V):
        return False, "empty or mismatched"
    m = len(U[0])
    if any(len(u) != m for u in U) or any(len(v) != m for v in V):
        return False, "ragged"
    if any(not (0 <= int(x) <= 5) for row in list(U) + list(V) for x in row):
        return False, "coordinate outside Z/6Z"
    M = len(U)
    for i in range(M):
        for j in range(M):
            val = ip_mod(U[i], V[j])
            if i == j and val != 0:
                return False, f"diagonal {(i, j)} = {val}"
            if i != j and val == 0:
                return False, f"off-diagonal {(i, j)} = 0"
    return True, "ok"


def factorization_ranks(U, V) -> tuple[int, int]:
    M = len(U)
    G = [[ip_mod(U[i], V[j]) for j in range(M)] for i in range(M)]
    B = [[1 if G[i][j] % 2 == 0 else 0 for j in range(M)] for i in range(M)]
    A = [[1 if G[i][j] % 3 == 0 else 0 for j in range(M)] for i in range(M)]
    return rank_mod(B, 2), rank_mod(A, 3)


def tamper(U, V):
    U2 = [list(u) for u in U]
    V2 = [list(v) for v in V]
    # Force the first diagonal inner product to become nonzero, or an
    # off-diagonal product to become zero, by rewriting one coordinate.
    U2[0][0] = (U2[0][0] + 1) % 6
    return U2, V2


def bbr_sanity() -> bool:
    """BBR values mod 6 vanish on 0..n only at weight 0, for the periods used."""
    sys.path.insert(0, str(ROOT / "experiments" / "wave19a"))
    from asymptotic_mv import bbr_value, binom_mod_table, choose_period

    for n in (3, 4, 5, 6, 8, 10):
        d, t, a, b = choose_period(n)
        C = binom_mod_table(max(n, 3 ** b, 1 << a) + 2)
        vals = [bbr_value(w, a, b, C) for w in range(n + 1)]
        if vals[0] != 0 or any(v == 0 for v in vals[1:]):
            print(f"BBR_SANITY_FAIL n={n} vals={vals}")
            return False
        if d != max((1 << a) - 1, (3 ** b) - 1):
            return False
    return True


def main() -> int:
    index = json.loads((ART / "index.json").read_text())
    witnesses = list(index["witnesses"])
    extra = ART / "rank_reduced_best.json"
    if extra.exists():
        witnesses.append({"file": extra.name, "name": "rank_reduced_best", "M": None, "m": None})

    verified = 0
    tamper_rejected = 0
    for item in witnesses:
        path = ART / item["file"]
        data = json.loads(path.read_text())
        U, V = data["U"], data["V"]
        ok, reason = verify_family(U, V)
        if not ok:
            print(f"FAIL {item['file']}: {reason}")
            return 1
        if item.get("M") not in (None, len(U)) or item.get("m") not in (None, len(U[0])):
            print(f"FAIL {item['file']}: index size mismatch")
            return 1
        if "rank_F2_B" in data:
            r2, r3 = factorization_ranks(U, V)
            if r2 != data["rank_F2_B"] or r3 != data["rank_F3_A"]:
                print(f"FAIL {item['file']}: rank mismatch {r2},{r3}")
                return 1
        verified += 1
        TU, TV = tamper(U, V)
        tok, _ = verify_family(TU, TV)
        if tok:
            print(f"FAIL {item['file']}: tamper accepted")
            return 1
        tamper_rejected += 1
        print(f"OK {item['file']} M={len(U)} m={len(U[0])}")

    if not bbr_sanity():
        return 1
    print("BBR_SANITY_OK")
    print(f"VERIFIED {verified}/{len(witnesses)}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{len(witnesses)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
