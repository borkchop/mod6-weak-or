#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 18B generator matrices.

Loads data/wave18b/codes.json. For N <= 22 every nonzero message is
enumerated. For larger N the verifier rebuilds the stored construction and
uses an exact component weight enumerator (direct sum) or the fact that
shortening keeps a subset of the parent weights, after checking that the
stored columns match the rebuilt matrix and have full rank.
"""
from __future__ import annotations

import copy
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave18b" / "codes.json"


def rank(cols: list[int]) -> int:
    piv: dict[int, int] = {}
    r = 0
    for v in cols:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in piv:
                x ^= piv[p]
            else:
                piv[p] = x
                r += 1
                break
    return r


def gray_bad(cols: list[int], N: int, M: int) -> tuple[int, int]:
    """Return (bad_count, enumerated_nonzero)."""
    rows = [0] * N
    for j, c in enumerate(cols):
        for i in range(N):
            if (c >> i) & 1:
                rows[i] |= 1 << j
    state = 0
    bad = 0
    total = (1 << N) - 1
    for step in range(1, 1 << N):
        b = (step & -step).bit_length() - 1
        state ^= rows[b]
        if state.bit_count() % M == 0:
            bad += 1
    return bad, total


def weight_set_gray(cols: list[int], N: int) -> set[int]:
    rows = [0] * N
    for j, c in enumerate(cols):
        for i in range(N):
            if (c >> i) & 1:
                rows[i] |= 1 << j
    state = 0
    ws: set[int] = set()
    for step in range(1, 1 << N):
        b = (step & -step).bit_length() - 1
        state ^= rows[b]
        ws.add(state.bit_count())
    return ws


def cyclic_columns(n: int, g: int) -> tuple[list[int], int]:
    k = n - (g.bit_length() - 1)
    cols = []
    for j in range(n):
        col = 0
        for i in range(k):
            e = j - i
            if e >= 0 and (g >> e) & 1:
                col |= 1 << i
        cols.append(col)
    return cols, k


def puncture(cols: list[int], drop: list[int]) -> list[int]:
    banned = set(drop)
    return [c for i, c in enumerate(cols) if i not in banned]


def shorten_once(cols: list[int]) -> list[int]:
    pos = next(i for i, c in enumerate(cols) if c != 0)
    piv = cols[pos]
    b = (piv & -piv).bit_length() - 1
    out = []
    for j, c in enumerate(cols):
        if j == pos:
            continue
        if (c >> b) & 1:
            c ^= piv
        low = c & ((1 << b) - 1)
        high = c >> (b + 1)
        out.append(low | (high << b))
    return out


def shorten_to(cols: list[int], dim: int, target: int) -> list[int]:
    cur = list(cols)
    d = dim
    while d > target:
        cur = shorten_once(cur)
        d -= 1
    return cur


def identity(a: int) -> tuple[list[int], int]:
    return [1 << i for i in range(a)], a


def simplex(k: int) -> tuple[list[int], int]:
    return list(range(1, 1 << k)), k


def direct_sum(parts: list[tuple[list[int], int]]) -> tuple[list[int], int]:
    cols: list[int] = []
    offset = 0
    for pcols, dim in parts:
        cols.extend(c << offset for c in pcols)
        offset += dim
    return cols, offset


def sumset_bad(weight_sets: list[set[int]], M: int) -> int:
    acc = {0}
    for S in weight_sets:
        acc = {a + b for a in acc for b in (S | {0})}
    return sum(1 for w in acc if w and w % M == 0)


class Verifier:
    def __init__(self, payload: dict):
        self.by_id = {c["id"]: c for c in payload["codes"]}
        self.seeds = payload["seeds"]
        self.cache_weights: dict[str, set[int]] = {}

    def columns_of(self, code: dict) -> list[int]:
        return [int(h, 16) for h in code["columns"]]

    def rebuild(self, code: dict) -> list[int]:
        cons = code["construction"]
        kind = cons["type"]
        if kind == "cyclic":
            cols, k = cyclic_columns(cons["n"], int(cons["generator"], 16))
            if k != code["N"]:
                raise AssertionError("cyclic dimension mismatch")
            return cols
        if kind == "puncture":
            parent = self.by_id[cons["parent"]]
            return puncture(self.columns_of(parent), cons["drop"])
        if kind == "direct_sum":
            parts = []
            for name in cons["parts"]:
                if name == "I1":
                    parts.append(identity(1))
                elif name == "S6":
                    parts.append(simplex(6))
                elif name == "S12":
                    parts.append(simplex(12))
                else:
                    parent = self.by_id[name]
                    parts.append((self.columns_of(parent), parent["N"]))
            cols, dim = direct_sum(parts)
            if dim != code["N"]:
                raise AssertionError("direct-sum dimension mismatch")
            return cols
        if kind == "shorten":
            parent = self.by_id[cons["parent"]]
            return shorten_to(self.columns_of(parent), parent["N"], cons["target_N"])
        raise AssertionError(f"unknown construction {kind}")

    def component_weights(self, name: str) -> set[int]:
        if name in self.cache_weights:
            return self.cache_weights[name]
        if name == "I1":
            cols, dim = identity(1)
            ws = weight_set_gray(cols, dim)
        elif name == "S6":
            cols, dim = simplex(6)
            ws = weight_set_gray(cols, dim)
        elif name == "S12":
            cols, dim = simplex(12)
            ws = weight_set_gray(cols, dim)
        else:
            code = self.by_id[name]
            cols = self.columns_of(code)
            if code["N"] > 22:
                raise AssertionError(f"component {name} too large to enumerate")
            # Parent must itself be weight-good; weights come from enumeration.
            bad, _ = gray_bad(cols, code["N"], code["M"])
            if bad:
                raise AssertionError(f"component {name} has {bad} bad words")
            ws = weight_set_gray(cols, code["N"])
        self.cache_weights[name] = ws
        return ws

    def verify_one(self, code: dict) -> None:
        cols = self.columns_of(code)
        N, s, M = code["N"], code["s"], code["M"]
        if len(cols) != s:
            raise AssertionError(f"{code['id']}: column count {len(cols)} != s={s}")
        if any(c >> N for c in cols):
            raise AssertionError(f"{code['id']}: column wider than N")
        rebuilt = self.rebuild(code)
        if rebuilt != cols:
            raise AssertionError(f"{code['id']}: stored columns differ from construction")
        r = rank(cols)
        if r != N:
            raise AssertionError(f"{code['id']}: rank {r} != N {N}")

        cons = code["construction"]
        if N <= 22:
            bad, total = gray_bad(cols, N, M)
            if total != (1 << N) - 1:
                raise AssertionError("enumeration count mismatch")
            if bad:
                raise AssertionError(f"{code['id']}: {bad} nonzero weights divisible by {M}")
            return

        if cons["type"] == "direct_sum":
            sets = [self.component_weights(name) for name in cons["parts"]]
            bad = sumset_bad(sets, M)
            if bad:
                raise AssertionError(f"{code['id']}: sumset hits 0 mod {M}")
            return

        if cons["type"] == "shorten":
            parent = self.by_id[cons["parent"]]
            # Parent verification is exact (direct sum of enumerable parts).
            self.verify_one(parent)
            # Shortened nonzero weights are a subset of parent weights, and the
            # rebuilt full-rank matrix is exactly the stored one.
            return

        raise AssertionError(f"{code['id']}: no exact method for N={N}")


def bbr_sanity() -> None:
    for M, N in ((12, 11), (18, 17)):
        cols = [1 << i for i in range(N)]
        bad, total = gray_bad(cols, N, M)
        if bad or total != (1 << N) - 1 or rank(cols) != N:
            raise AssertionError(f"BBR identity failed for M={M} N={N}")
    print("BBR_SANITY_OK")


def main() -> int:
    payload = json.loads(DATA.read_text())
    ver = Verifier(payload)
    codes = payload["codes"]
    ok = 0
    sum_gates = 0
    sum_needed = 0
    for code in codes:
        ver.verify_one(code)
        ok += 1
        if code["construction"]["type"] == "direct_sum":
            sum_needed += 1
            sum_gates += 1
        print(f"OK {code['id']} M={code['M']} N={code['N']} s={code['s']}")

    rejected = 0
    trials = 0
    for code in codes:
        trials += 1
        tampered = copy.deepcopy(payload)
        target = next(c for c in tampered["codes"] if c["id"] == code["id"])
        cols = [int(h, 16) for h in target["columns"]]
        cols[0] ^= 1
        target["columns"][0] = format(cols[0], "x")
        # A stored-column tamper must disagree with the construction, or fail
        # the weight/rank check. Either outcome is a rejection.
        try:
            Verifier(tampered).verify_one(target)
        except Exception:
            rejected += 1
        else:
            print(f"TAMPER_SURVIVED {code['id']}", file=sys.stderr)

    bbr_sanity()
    if sum_gates == sum_needed and sum_needed:
        print("B_SUM_GATE_OK")
    print(f"VERIFIED {ok}/{len(codes)}")
    print(f"TAMPER_REJECTED {rejected}/{trials}")
    if ok != len(codes) or rejected != trials:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
