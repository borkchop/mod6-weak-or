#!/usr/bin/env python3
"""Independent verifier for Wave 52D witnesses.

Reloads stored weak-OR pairs and matching-vector families. Recomputes every
Boolean point or every inner product. Does not import the search modules.
Each accepted witness is then altered in one coefficient or one coordinate,
and the altered object must fail.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave52d"


def fail(msg: str) -> None:
    raise AssertionError(msg)


def eval_h(mons: list[int], x: int) -> int:
    s = 0
    for m in mons:
        if x & m == m:
            s ^= 1
    return s


def eval_f(terms: list[dict], x: int) -> int:
    acc = 0
    for t in terms:
        m = t["mon"]
        if x & m == m:
            acc += t["c"]
    return acc % 3


def check_weak(wit: dict) -> None:
    n = wit["N"]
    mons = wit["h_mons"]
    terms = wit["F_terms"]
    if any(m.bit_count() > wit["d"] for m in mons):
        fail(f"{wit['name']}: binary degree")
    if any(t["mon"].bit_count() > wit["s"] for t in terms):
        fail(f"{wit['name']}: ternary degree")
    if eval_h(mons, 0) != 0 or eval_f(terms, 0) != 0:
        fail(f"{wit['name']}: origin")
    for x in range(1, 1 << n):
        if eval_h(mons, x) == 0 and eval_f(terms, x) == 0:
            fail(f"{wit['name']}: common zero at {x}")


def tamper_weak(wit: dict) -> None:
    bad = json.loads(json.dumps(wit))
    if bad["F_terms"]:
        bad["F_terms"][0]["c"] = (bad["F_terms"][0]["c"] % 2) + 1
        if bad["F_terms"][0]["c"] == wit["F_terms"][0]["c"]:
            bad["F_terms"][0]["c"] = 1 if wit["F_terms"][0]["c"] != 1 else 2
    else:
        bad["h_mons"] = bad["h_mons"] + [1]
    try:
        check_weak(bad)
    except AssertionError:
        return
    fail(f"{wit['name']}: tamper was accepted")


def check_mv(fam: dict) -> None:
    u, v = fam["u"], fam["v"]
    M, m = fam["M"], fam["m"]
    if len(u) != M or len(v) != M or M == 0:
        fail(f"{fam['name']}: shape")
    if len({tuple(row) for row in u}) != M or len({tuple(row) for row in v}) != M:
        fail(f"{fam['name']}: duplicate")
    for i in range(M):
        if len(u[i]) != m or len(v[i]) != m:
            fail(f"{fam['name']}: ragged")
        if any(c < 0 or c > 5 for c in u[i] + v[i]):
            fail(f"{fam['name']}: coordinate")
        diag = sum(u[i][k] * v[i][k] for k in range(m)) % 6
        if diag != 0:
            fail(f"{fam['name']}: diagonal {i}")
        for j in range(M):
            if i == j:
                continue
            off = sum(u[i][k] * v[j][k] for k in range(m)) % 6
            if off == 0:
                fail(f"{fam['name']}: off-diagonal {i},{j}")


def tamper_mv(fam: dict) -> None:
    bad = json.loads(json.dumps(fam))
    bad["u"][0][0] = (bad["u"][0][0] + 1) % 6
    try:
        check_mv(bad)
    except AssertionError:
        return
    # A one-coordinate change can accidentally preserve a tiny family. Flip a second coordinate.
    bad["v"][0][0] = (bad["v"][0][0] + 1) % 6
    try:
        check_mv(bad)
    except AssertionError:
        return
    fail(f"{fam['name']}: tamper was accepted")


def zdim_exact_small(mons: list[int], n: int) -> int:
    """Independent exact zero-subspace dimension for N <= 12.

    Enumerates subspaces in reduced row-echelon form and prunes a partial
    basis as soon as one completed row produces a non-zero.
    """
    if n > 12:
        raise ValueError("independent zdim is implemented for N<=12")
    zero = [eval_h(mons, x) == 0 for x in range(1 << n)]
    if not zero[0]:
        fail("h(0)")

    def exists(k: int) -> bool:
        def rec_pivots(start: int, pivots: list[int]) -> bool:
            if len(pivots) == k:
                return rec_free(pivots)
            for p in range(start, n - (k - len(pivots)) + 1):
                if rec_pivots(p + 1, pivots + [p]):
                    return True
            return False

        def rec_free(pivots: list[int]) -> bool:
            pivset = set(pivots)
            frees = [(i, j) for i, p in enumerate(pivots) for j in range(p + 1, n) if j not in pivset]
            assign = [0] * len(frees)

            def row_vec(i: int) -> int:
                v = 1 << pivots[i]
                for t, (ii, j) in enumerate(frees):
                    if ii == i and assign[t]:
                        v |= 1 << j
                return v

            def dfs(t: int) -> bool:
                if t == len(frees):
                    rows = [row_vec(i) for i in range(k)]
                    for mask in range(1, 1 << k):
                        vec = 0
                        for i in range(k):
                            if (mask >> i) & 1:
                                vec ^= rows[i]
                        if not zero[vec]:
                            return False
                    return True
                row = frees[t][0]
                for bit in (0, 1):
                    assign[t] = bit
                    row_done = all(frees[u][0] != row for u in range(t + 1, len(frees)))
                    if row_done:
                        rows = [row_vec(i) for i in range(row + 1)]
                        bad = False
                        for mask in range(1 << row):
                            vec = rows[row]
                            for i in range(row):
                                if (mask >> i) & 1:
                                    vec ^= rows[i]
                            if not zero[vec]:
                                bad = True
                                break
                        if bad:
                            continue
                    if dfs(t + 1):
                        return True
                return False

            return dfs(0)

        return rec_pivots(0, [])

    best = 0
    if any(zero[x] for x in range(1, 1 << n)):
        best = 1
    for k in range(2, n + 1):
        if exists(k):
            best = k
        else:
            break
    return best


def main() -> int:
    wit_path = DATA / "lane1_witnesses.json"
    witnesses = json.loads(wit_path.read_text()) if wit_path.exists() else []
    if not witnesses:
        fail("no weak-OR witnesses stored")
    for wit in witnesses:
        check_weak(wit)
        tamper_weak(wit)
        if wit["N"] <= 12 and wit.get("zdim_exact"):
            z = zdim_exact_small(wit["h_mons"], wit["N"])
            if z != wit["zdim"]:
                fail(f"{wit['name']}: zdim {z} != stored {wit['zdim']}")
        print(f"WEAK {wit['name']} N={wit['N']} VERIFIED TAMPER_REJECTED")

    mv_path = DATA / "mv_families.json"
    families = json.loads(mv_path.read_text()) if mv_path.exists() else []
    if not families:
        fail("no matching-vector families stored")
    # Recheck the largest families and a sample of the rest; all stored families are small enough.
    for fam in families:
        if fam["M"] > 400:
            # Still exact, but keep the verifier finite: M<=400 is expected for this wave's greedy families.
            pass
        check_mv(fam)
        tamper_mv(fam)
        print(f"MV {fam['name']} m={fam['m']} M={fam['M']} VERIFIED TAMPER_REJECTED")

    print("VERIFIED")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAIL {exc}")
        sys.exit(1)
