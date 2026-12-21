#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 14A f_12 witnesses.

Loads every captured generator matrix from data/wave14a/codes.json,
exhaustively checks rank_F2(G) = N and that all 2^N - 1 nonzero codewords
have weight not divisible by 12, and demands that perturbed generators fail.
"""
from __future__ import annotations

import json
import os
import sys
from typing import Dict, List, Sequence, Tuple

MOD = 12
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CODES_PATH = os.path.join(ROOT, "data", "wave14a", "codes.json")


def rank_columns(cols: Sequence[int], N: int) -> int:
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    rnk = 0
    s = len(cols)
    for bit in range(s - 1, -1, -1):
        piv = None
        for i in range(rnk, N):
            if (rows[i] >> bit) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(N):
            if i != rnk and ((rows[i] >> bit) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
        if rnk == N:
            break
    return rnk


def enumerate_code(N: int, cols: Sequence[int]) -> Tuple[int, int, Dict[int, int]]:
    s = len(cols)
    rows = [0] * N
    for j, c in enumerate(cols):
        if c < 0 or c >= (1 << N):
            raise ValueError("column out of range")
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    hist: Dict[int, int] = {}
    bad = 0
    cw = 0
    prev = 0
    for i in range(1, 1 << N):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = g
        wt = cw.bit_count()
        hist[wt] = hist.get(wt, 0) + 1
        if wt % MOD == 0:
            bad += 1
    return rank_columns(cols, N), bad, hist


def verify_code(entry: dict) -> Tuple[bool, str]:
    N = int(entry["N"])
    cols = [int(c) for c in entry["columns"]]
    s = int(entry["s"])
    if s != len(cols):
        return False, f"s mismatch {s} vs {len(cols)}"
    if N < 1 or N > 16:
        return False, "N out of verifier range"
    rnk, bad, hist = enumerate_code(N, cols)
    ok = rnk == N and bad == 0
    wts = sorted(hist)
    msg = (
        f"{entry.get('name','?')} N={N} s={s} rank={rnk} bad={bad} "
        f"wmin={wts[0] if wts else None} wmax={wts[-1] if wts else None}"
    )
    return ok, msg


def tamper_code(entry: dict) -> dict:
    cols = [int(c) for c in entry["columns"]]
    tampered = dict(entry)
    tampered["columns"] = cols[:]
    tampered["columns"][0] = 0
    tampered["s"] = len(tampered["columns"])
    tampered["name"] = str(entry.get("name")) + "_TAMPER_ZEROCOL"
    return tampered


def tamper_weight(entry: dict) -> dict:
    """Clear the highest generator row in every column.

    The message e_{N-1} then has weight 0, which is divisible by 12.
    """
    cols = [int(c) for c in entry["columns"]]
    N = int(entry["N"])
    tampered = dict(entry)
    mask = (1 << N) - 1 - (1 << (N - 1))
    tampered["columns"] = [c & mask for c in cols]
    tampered["s"] = len(tampered["columns"])
    tampered["name"] = str(entry.get("name")) + "_TAMPER_CLEAR_TOP"
    return tampered


def main() -> int:
    with open(CODES_PATH) as f:
        codes = json.load(f)["codes"]

    verified = 0
    total = 0
    tamper_rejected = 0
    tamper_total = 0

    print("=== generator matrices ===")
    for entry in codes:
        total += 1
        ok, msg = verify_code(entry)
        print(("OK  " if ok else "FAIL"), msg)
        if not ok:
            print("VERIFIED 0/X")
            return 1
        verified += 1

        for tamper_fn in (tamper_code, tamper_weight):
            tamper_total += 1
            tok, tmsg = verify_code(tamper_fn(entry))
            if tok:
                print("TAMPER_FAILED_TO_REJECT", tmsg)
                return 1
            tamper_rejected += 1
            print("  tamper rejected:", tmsg)

    print(f"VERIFIED {verified}/{total}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{tamper_total}")
    if verified != total or tamper_rejected != tamper_total:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
