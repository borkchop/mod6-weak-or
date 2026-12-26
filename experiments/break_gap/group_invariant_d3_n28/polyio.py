"""Polynomial file I/O shared by the CEGAR driver and the checkers."""
from __future__ import annotations

from pathlib import Path
from typing import Dict, Iterable, Mapping, Tuple


def write_poly(path: Path, n: int, q: Mapping[int, int], b: Mapping[int, int]) -> None:
    mons = sorted(set(q) | set(b))
    lines = [f"{n}", f"{len(mons)}"]
    for mask in mons:
        lines.append(f"{mask} {int(q.get(mask, 0)) & 1} {int(b.get(mask, 0)) % 3}")
    path.write_text("\n".join(lines) + "\n")


def symmetric_pair(n: int) -> Tuple[Dict[int, int], Dict[int, int]]:
    """q = e1+e2+e3 over F2, b = 2 e2 + e3 over F3."""
    q: Dict[int, int] = {}
    b: Dict[int, int] = {}
    for i in range(n):
        q[1 << i] = 1
        b[1 << i] = 0
    for i in range(n):
        for j in range(i + 1, n):
            m = (1 << i) | (1 << j)
            q[m] = 1
            b[m] = 2
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                m = (1 << i) | (1 << j) | (1 << k)
                q[m] = 1
                b[m] = 1
    return q, b


def is_fully_symmetric(n: int, q: Mapping[int, int], b: Mapping[int, int]) -> bool:
    def coeff_sets(table, deg):
        vals = set()
        from itertools import combinations
        for comb in combinations(range(n), deg):
            m = 0
            for i in comb:
                m |= 1 << i
            vals.add(int(table.get(m, 0)))
        return vals

    return all(len(coeff_sets(q, d)) == 1 and len(coeff_sets(b, d)) == 1 for d in (1, 2, 3))
