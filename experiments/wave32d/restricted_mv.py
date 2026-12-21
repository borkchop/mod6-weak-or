#!/usr/bin/env python3
"""Search q-restricted subfamilies of the m=6 matching-vector family and
test whether a residue-restricted tensor stays a matching-vector family.

If every off-diagonal inner product lies in {1,5}, products stay nonzero
modulo 6, so a Kronecker tensor can preserve the matching condition.
"""

from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WIT = json.loads((ROOT / "data" / "wave24d_witnesses.json").read_text())
FAM = WIT["families"][0]
U = FAM["u"]
V = FAM["v"]
M = FAM["M"]
m = FAM["m"]


def ip(a, b) -> int:
    return sum(x * y for x, y in zip(a, b)) % 6


def restricted_greedy(allowed: set[int]) -> list[int]:
    """Greedy maximum subset whose off-diagonal products lie in allowed."""
    order = list(range(M))
    best: list[int] = []
    # several seeds
    for seed in range(min(M, 40)):
        chosen = [seed]
        for j in order:
            if j == seed:
                continue
            ok = True
            for i in chosen:
                if ip(U[i], V[j]) not in allowed or ip(U[j], V[i]) not in allowed:
                    ok = False
                    break
            if ok:
                chosen.append(j)
        if len(chosen) > len(best):
            best = chosen
    return best


def tensor_ok(idx: list[int], T: int) -> tuple[bool, int, int]:
    use = idx[:T]
    dim = m * m
    TU = []
    TV = []
    for i in use:
        for j in use:
            tu = []
            tv = []
            for a in range(m):
                for b in range(m):
                    tu.append((U[i][a] * U[j][b]) % 6)
                    tv.append((V[i][a] * V[j][b]) % 6)
            TU.append(tu)
            TV.append(tv)
    M2 = len(TU)
    diag_bad = off_bad = 0
    for i in range(M2):
        if ip(TU[i], TV[i]) != 0:
            diag_bad += 1
        for j in range(M2):
            if i != j and ip(TU[i], TV[j]) == 0:
                off_bad += 1
    return diag_bad == 0 and off_bad == 0, diag_bad, off_bad


def main() -> None:
    print("SECTION restricted_mv")
    for name, allowed in [
        ("units_1_5", {1, 5}),
        ("nonzero_not_3", {1, 2, 4, 5}),
        ("odd", {1, 3, 5}),
    ]:
        sub = restricted_greedy(allowed)
        print(f"RESTRICT {name} size={len(sub)}")
        if len(sub) >= 4:
            T = min(6, len(sub))
            ok, db, ob = tensor_ok(sub, T)
            print(f"RESTRICT_TENSOR {name} T={T} size={T*T} dim={m*m} ok={int(ok)} diag_bad={db} off_bad={ob}")
    print("RESTRICTED_DONE")


if __name__ == "__main__":
    main()
