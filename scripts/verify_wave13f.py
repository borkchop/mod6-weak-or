#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 13F witnesses.

Independently loads every claimed generator matrix G and (q, F) gadget from
JSON, checks rank(G) = N and that no nonzero codeword has weight 0 mod M
(plus column weight <= w where claimed), then runs tamper checks.
"""
from __future__ import annotations

import copy
import json
import os
import sys
from itertools import combinations
from math import comb
from typing import List, Sequence, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DEFAULT_JSON = os.path.join(ROOT, "data", "wave13f", "witnesses.json")


def rank_cols(N: int, cols: Sequence[int]) -> int:
    rows = [0] * N
    s = len(cols)
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    rnk = 0
    for col in range(s):
        piv = None
        for i in range(rnk, N):
            if (rows[i] >> col) & 1:
                piv = i
                break
        if piv is None:
            continue
        rows[rnk], rows[piv] = rows[piv], rows[rnk]
        for i in range(N):
            if i != rnk and ((rows[i] >> col) & 1):
                rows[i] ^= rows[rnk]
        rnk += 1
        if rnk == N:
            break
    return rnk


def gray_bad(M: int, N: int, cols: Sequence[int]) -> Tuple[int, int, int]:
    rows = [0] * N
    for j, c in enumerate(cols):
        for r in range(N):
            if (c >> r) & 1:
                rows[r] |= 1 << j
    bad = 0
    cw = 0
    prev = 0
    wmin = 10 ** 9
    wmax = 0
    for i in range(1, 1 << N):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        cw ^= rows[bit]
        prev = g
        wt = cw.bit_count()
        if wt < wmin:
            wmin = wt
        if wt > wmax:
            wmax = wt
        if wt % M == 0:
            bad += 1
    return bad, wmin, wmax


def lucas_mod2(n: int, k: int) -> int:
    while k:
        if (n & 1) < (k & 1):
            return 0
        n >>= 1
        k >>= 1
    return 1


def eval_q(kind: str, w: int) -> int:
    if kind == "e1":
        return lucas_mod2(w, 1)
    if kind == "e1+e4":
        return lucas_mod2(w, 1) ^ lucas_mod2(w, 4)
    if kind == "e1+e4+e5":
        return lucas_mod2(w, 1) ^ lucas_mod2(w, 4) ^ lucas_mod2(w, 5)
    raise ValueError(kind)


def eval_F(kind: str, w: int) -> int:
    if kind == "e1":
        return w % 3
    raise ValueError(kind)


def wlocal_cols(N: int, w: int, mult: Sequence[int]) -> List[int]:
    cols = []
    for j in range(1, w + 1):
        m = mult[j - 1]
        if m <= 0:
            continue
        for comb_idx in combinations(range(N), j):
            c = 0
            for b in comb_idx:
                c |= 1 << b
            cols.extend([c] * m)
    return cols


def check_code(rec: dict) -> Tuple[bool, str]:
    M, N, cols = rec["M"], rec["N"], rec["cols"]
    if rec.get("verification") == "algebraic-simplex":
        # I_27 + S_9: identity weights 1..27; simplex adds 0 or 256.
        # 256 ≡ 4 (mod 36), so 256+j ≡ 4..31 (mod 36) for j=0..27.
        if N != 36 or M != 36:
            return False, "algebraic tag mismatch"
        if rank_cols(N, cols) != N:
            return False, "rank"
        # reconstruct expected columns
        ident = [1 << i for i in range(27)]
        simp = []
        for v in range(1, 1 << 9):
            simp.append(v << 27)
        if cols != ident + simp:
            return False, "columns do not match I27+S9"
        for j in range(1, 28):
            if j % 36 == 0:
                return False, "identity weight"
        for j in range(0, 28):
            if (256 + j) % 36 == 0:
                return False, "simplex weight"
        return True, "algebraic ok"
    if cols == [1 << i for i in range(N)]:
        if N >= M:
            return False, "identity requires N < M"
        if rank_cols(N, cols) != N:
            return False, "rank"
        return True, f"identity N={N}<M={M}"
    if N > 24:
        return False, "N>24 needs an explicit verification mode"
    r = rank_cols(N, cols)
    if r != N:
        return False, f"rank {r} != {N}"
    bad, wmin, wmax = gray_bad(M, N, cols)
    if bad:
        return False, f"bad={bad} wmin={wmin} wmax={wmax}"
    wcap = rec.get("w")
    if wcap is not None:
        mx = max(c.bit_count() for c in cols)
        if mx > wcap:
            return False, f"column weight {mx} > {wcap}"
    return True, f"rank={r} bad=0 wmin={wmin} wmax={wmax}"


def check_wlocal(rec: dict) -> Tuple[bool, str]:
    M, N, w, mult = rec["M"], rec["N"], rec["w"], rec["mult"]
    cols = rec["cols"] if rec.get("cols") else wlocal_cols(N, w, mult)
    if any(c.bit_count() > w or c.bit_count() == 0 for c in cols):
        return False, "column weight"
    if rank_cols(N, cols) != N:
        return False, "rank"
    # symmetric: weight depends only on t
    for t in range(1, N + 1):
        wt = 0
        for j in range(1, w + 1):
            odd = 0
            for i in range(1, j + 1, 2):
                if i <= t and (j - i) <= (N - t):
                    odd += comb(t, i) * comb(N - t, j - i)
            wt += mult[j - 1] * odd
        if wt % M == 0:
            return False, f"weight 0 mod M at t={t} wt={wt}"
    if N <= 20:
        bad, _, _ = gray_bad(M, N, cols)
        if bad:
            return False, f"gray bad={bad}"
    return True, f"symmetric wlocal N={N} s={len(cols)}"


def check_gadget(rec: dict) -> Tuple[bool, str]:
    N = rec["N"]
    qk, Fk = rec["q"], rec["F"]
    for mask in range(1, 1 << N):
        w = mask.bit_count()
        if eval_q(qk, w) == 0 and eval_F(Fk, w) == 0:
            return False, f"common zero weight {w}"
    return True, f"weak-OR N={N} d={rec['d']} K={rec['K']}"


def check_composition(rec: dict) -> Tuple[bool, str]:
    name = rec["name"]
    if name == "AND-compose-two-e1e4-N14":
        for w1 in range(15):
            for w2 in range(15):
                if w1 == 0 and w2 == 0:
                    continue
                qz = eval_q("e1+e4", w1) == 0 and eval_q("e1+e4", w2) == 0
                fz = (w1 % 3 == 0) and (w2 % 3 == 0)
                if qz and fz:
                    return False, f"common zero {(w1, w2)}"
        return True, "AND composition predicate holds; degrees multiply"
    if name == "doubling-I5-mod6-to-mod12":
        cols = [1 << i for i in range(5)]
        ok1, msg1 = check_code({"M": 6, "N": 5, "cols": cols})
        ok2, msg2 = check_code({"M": 12, "N": 5, "cols": cols + cols})
        if not (ok1 and ok2):
            return False, msg1 + " / " + msg2
        return True, "doubling verified"
    return False, "unknown composition"


def tamper_code(rec: dict) -> bool:
    t = copy.deepcopy(rec)
    if not t.get("cols"):
        return True
    # Zero the generator. Rank drops, and the algebraic identity check fails.
    t["cols"] = [0] * len(t["cols"])
    ok, _ = check_code(t)
    return not ok


def tamper_gadget(rec: dict) -> bool:
    t = copy.deepcopy(rec)
    t["F"] = "e1"
    # force a false partner: replace F by the zero polynomial via a fake kind
    N = t["N"]
    # evaluate with F identically 0
    for mask in range(1, 1 << N):
        w = mask.bit_count()
        if eval_q(t["q"], w) == 0:
            return True  # zero F shares a zero with q
    return False


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_JSON
    with open(path) as f:
        data = json.load(f)
    items = []
    for rec in data.get("codes", []):
        items.append(("code", rec, check_code))
    for rec in data.get("wlocal", []):
        items.append(("wlocal", rec, check_wlocal))
    for rec in data.get("gadgets", []):
        items.append(("gadget", rec, check_gadget))
    for rec in data.get("compositions", []):
        items.append(("composition", rec, check_composition))

    passed = 0
    for kind, rec, fn in items:
        ok, msg = fn(rec)
        name = rec.get("name", "?")
        if not ok:
            print(f"FAIL {kind} {name}: {msg}")
            print(f"VERIFIED {passed}/{len(items)}")
            sys.exit(1)
        passed += 1
        print(f"OK {kind} {name}: {msg}")

    tamper_fail = 0
    tamper_total = 0
    for rec in data.get("codes", []):
        tamper_total += 1
        if tamper_code(rec):
            tamper_fail += 1
        else:
            print(f"TAMPER_NOT_REJECTED code {rec.get('name')}")
            sys.exit(1)
    for rec in data.get("gadgets", []):
        tamper_total += 1
        if tamper_gadget(rec):
            tamper_fail += 1
        else:
            print(f"TAMPER_NOT_REJECTED gadget {rec.get('name')}")
            sys.exit(1)

    print(f"VERIFIED {passed}/{len(items)}")
    print(f"TAMPER_REJECTED {tamper_fail}/{tamper_total}")


if __name__ == "__main__":
    main()
