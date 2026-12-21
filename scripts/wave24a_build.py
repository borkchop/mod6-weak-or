#!/usr/bin/env python3
"""Materialize Wave 24A orbit certificates and the m=6 insertion witness."""

from __future__ import annotations

import json
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "wave24a_witnesses.json"
M6 = ROOT / "experiments" / "wave24a" / "m6_insert.json"

# Orbit certificates: [m, claimed unique size, patterns]
ORBITS = [
    [8, 266, [[0, 3, [1, 1], [1, 1], [5, 5]], [2, 3, [1, 1], [1, 1], [1, 1], [1, 1]], [2, 2, [1, 1], [1, 1]]]],
    [9, 387, [[0, 3, [1, 1], [1, 1], [5, 5]], [2, 3, [1, 1], [1, 1], [1, 1], [1, 1]], [1, 1, [3, 3]]]],
    [10, 605, [[0, 5, [1, 1], [1, 1], [3, 3]], [2, 2, [1, 1], [3, 3]], [3, 2, [1, 1], [4, 4]], [1, 3, [2, 2], [2, 2]], [2, 5, [1, 1]], [5, 2, [1, 1]]]],
    [11, 957, [[0, 3, [1, 1], [1, 1], [5, 5]], [3, 2, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]]]],
    [12, 1211, [[0, 5, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]], [2, 5, [1, 1], [1, 1], [1, 1]], [3, 2, [1, 1], [4, 4]], [1, 5, [1, 2], [1, 2]], [1, 1]]],
    [13, 2158, [[0, 5, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]], [1, 4, [1, 1], [1, 1], [5, 5]], [2, 1, [1, 3]]]],
    [14, 3185, [[2, 5, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]], [3, 0, [1, 1], [1, 1], [5, 5]], [3, 1, [1, 2], [1, 2]]]],
    [15, 4383, [[0, 5, [1, 1], [1, 1], [1, 1], [1, 1], [1, 1]], [5, 4, [1, 1], [1, 1], [5, 5]], [1, 1, [3, 3]]]],
]


def materialize(m, patterns):
    U, V = [], []
    seen = set()
    for a, b, *marks in patterns:
        for order in sorted(set(permutations(map(tuple, marks)))):
            for positions in combinations(range(m), len(marks)):
                u, v = [a] * m, [b] * m
                for i, (s, t) in zip(positions, order):
                    u[i] = (a + s) % 6
                    v[i] = (b + t) % 6
                key = (tuple(u), tuple(v))
                if key in seen:
                    continue
                seen.add(key)
                U.append(u)
                V.append(v)
    return U, V


def main():
    witnesses = []
    m6 = json.loads(M6.read_text())
    witnesses.append(
        {
            "name": "m6-orbit-insert",
            "m": 6,
            "M": m6["M"],
            "symmetric": False,
            "construction": "translated-orbit union plus one inserted pair",
            "U": m6["u"],
            "V": m6["v"],
        }
    )
    for m, claimed, patterns in ORBITS:
        U, V = materialize(m, patterns)
        if len(U) != claimed:
            raise SystemExit(f"m={m}: materialized {len(U)} != claimed {claimed}")
        witnesses.append(
            {
                "name": f"m{m}-translated-orbits",
                "m": m,
                "M": claimed,
                "symmetric": U == V,
                "construction": "union of translated coordinate orbits",
                "patterns": patterns,
                "U": U,
                "V": V,
            }
        )
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps({"witnesses": witnesses}, indent=2))
    print(f"wrote {OUT} families={len(witnesses)}")


if __name__ == "__main__":
    main()
