#!/usr/bin/env python3
"""Rebuild Wave 24D witnesses from stored patterns and the m=6 explicit family."""

from __future__ import annotations

import json
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "data" / "wave24d_witnesses.json"


def orbit_vectors(m, patterns):
    u, v = [], []
    for a, b, *marks in patterns:
        for order in sorted(set(permutations(tuple(mark) for mark in marks))):
            for positions in combinations(range(m), len(marks)):
                x = [a] * m
                y = [b] * m
                for i, (s, t) in zip(positions, order):
                    x[i] = (a + s) % 6
                    y[i] = (b + t) % 6
                u.append(x)
                v.append(y)
    return u, v


def gram_ok(u, v) -> bool:
    m = len(u[0])
    M = len(u)
    for i in range(M):
        if sum(u[i][k] * v[i][k] for k in range(m)) % 6 != 0:
            return False
        for j in range(M):
            if i != j and sum(u[i][k] * v[j][k] for k in range(m)) % 6 == 0:
                return False
    return True


def main() -> None:
    data = json.loads(WITNESS.read_text())
    for fam in data["families"]:
        if "patterns" in fam:
            u, v = orbit_vectors(fam["m"], fam["patterns"])
            if len(u) != fam["M"] or u != fam["u"] or v != fam["v"]:
                raise SystemExit(f"rebuild mismatch {fam['name']}")
        if not gram_ok(fam["u"], fam["v"]):
            raise SystemExit(f"gram fail {fam['name']}")
        print(f"BUILT {fam['name']} m={fam['m']} M={fam['M']}")
    print("BUILD_OK", len(data["families"]))


if __name__ == "__main__":
    main()
