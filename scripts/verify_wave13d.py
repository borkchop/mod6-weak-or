#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 13D matching-vector witnesses."""
from __future__ import annotations

import argparse
import copy
import json
import sys
from pathlib import Path

MOD = 6


def ip_mod(u, v, mod=MOD):
    return sum(int(a) * int(b) for a, b in zip(u, v)) % mod


def rank_mod_p(mat, p):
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


def verify_payload(data, label):
    U = data["U"]
    V = data["V"]
    A = data["A"]
    B = data["B"]
    M = data["M"]
    m = data["m"]
    if len(U) != M or len(V) != M:
        raise AssertionError(f"{label}: M mismatch")
    if any(len(u) != m for u in U) or any(len(v) != m for v in V):
        raise AssertionError(f"{label}: dimension mismatch")
    if len(A) != M or len(B) != M:
        raise AssertionError(f"{label}: matrix size mismatch")

    # Exhaustive M^2 inner products.
    gram = [[0] * M for _ in range(M)]
    for i in range(M):
        for j in range(M):
            gram[i][j] = ip_mod(U[i], V[j])
            if i == j and gram[i][j] != 0:
                raise AssertionError(f"{label}: diagonal inner product {gram[i][j]} at {i}")
            if i != j and gram[i][j] == 0:
                raise AssertionError(f"{label}: off-diagonal zero at ({i},{j})")

    # Rebuild co-diagonal factorization from the Gram matrix and compare.
    B2 = [[1 if gram[i][j] % 2 == 0 else 0 for j in range(M)] for i in range(M)]
    A3 = [[1 if gram[i][j] % 3 == 0 else 0 for j in range(M)] for i in range(M)]
    if A != A3 or B != B2:
        raise AssertionError(f"{label}: stored A/B do not match Gram reconstruction")

    for i in range(M):
        for j in range(M):
            prod = A[i][j] * B[i][j]
            expect = 1 if i == j else 0
            if prod != expect:
                raise AssertionError(f"{label}: A∘B != I at ({i},{j})")

    r2 = rank_mod_p(B, 2)
    r3 = rank_mod_p(A, 3)
    if r2 != data["rank_F2_B"] or r3 != data["rank_F3_A"]:
        raise AssertionError(
            f"{label}: rank mismatch stored {(data['rank_F2_B'], data['rank_F3_A'])} vs {(r2, r3)}"
        )
    return {"M": M, "m": m, "rank_F2_B": r2, "rank_F3_A": r3}


def tamper_checks(data, label):
    # 1. Flip a diagonal claim by changing one U coordinate.
    t1 = copy.deepcopy(data)
    t1["U"][0][0] = (t1["U"][0][0] + 1) % 6
    try:
        verify_payload(t1, label + "/tamperU")
        raise AssertionError(f"{label}: tamper U was accepted")
    except AssertionError as exc:
        if "tamper U was accepted" in str(exc):
            raise

    # 2. Break A∘B = I by flipping one matrix bit, keeping U,V intact.
    t2 = copy.deepcopy(data)
    t2["A"][0][0] = 1 - t2["A"][0][0]
    try:
        verify_payload(t2, label + "/tamperA")
        raise AssertionError(f"{label}: tamper A was accepted")
    except AssertionError as exc:
        if "tamper A was accepted" in str(exc):
            raise

    # 3. Lie about rank.
    t3 = copy.deepcopy(data)
    t3["rank_F2_B"] = t3["rank_F2_B"] + 1
    try:
        verify_payload(t3, label + "/tamperRank")
        raise AssertionError(f"{label}: tamper rank was accepted")
    except AssertionError as exc:
        if "tamper rank was accepted" in str(exc):
            raise


def load_witnesses(art_dir: Path):
    index_path = art_dir / "index.json"
    files = []
    if index_path.exists():
        index = json.loads(index_path.read_text())
        for item in index.get("witnesses", []):
            files.append(art_dir / item["file"])
    else:
        for path in sorted(art_dir.glob("*.json")):
            files.append(path)
    payloads = []
    for path in files:
        data = json.loads(path.read_text())
        if isinstance(data, dict) and "U" in data and "V" in data and "A" in data and "B" in data:
            payloads.append((path.name, data))
    return payloads


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--artifacts",
        default=str(Path(__file__).resolve().parents[1] / "experiments" / "wave13d" / "artifacts"),
    )
    args = parser.parse_args()
    art_dir = Path(args.artifacts)
    payloads = load_witnesses(art_dir)
    if not payloads:
        print("VERIFIED 0/0")
        print("TAMPER_REJECTED 0/0")
        return 1

    verified = 0
    tamper_ok = 0
    for name, data in payloads:
        info = verify_payload(data, name)
        tamper_checks(data, name)
        verified += 1
        tamper_ok += 1
        print(
            f"OK {name} M={info['M']} m={info['m']} "
            f"rankF2(B)={info['rank_F2_B']} rankF3(A)={info['rank_F3_A']}"
        )

    print(f"VERIFIED {verified}/{len(payloads)}")
    print(f"TAMPER_REJECTED {tamper_ok}/{len(payloads)}")
    return 0 if verified == len(payloads) and tamper_ok == len(payloads) else 1


if __name__ == "__main__":
    sys.exit(main())
