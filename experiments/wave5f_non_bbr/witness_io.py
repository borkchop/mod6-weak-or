#!/usr/bin/env python3
"""Convert between JSON monomial witnesses and the text format used by verify.c."""
from __future__ import annotations

import json
from itertools import combinations
from math import comb


def json_to_txt(obj, path):
    n, d = obj["n"], obj["d"]
    q = obj["q"]
    b = obj["b"]
    with open(path, "w") as f:
        f.write(f"{n} {d}\n")
        f.write(f"Q {len(q)}\n")
        for coeff, mon in q:
            mon = list(mon)
            f.write(f"{int(coeff) % 2} {len(mon)} " + " ".join(map(str, mon)) + "\n")
        f.write(f"B {len(b)}\n")
        for coeff, mon in b:
            mon = list(mon)
            f.write(f"{int(coeff) % 3} {len(mon)} " + " ".join(map(str, mon)) + "\n")


def symmetric_witness(n, d, q_elem, b_elem):
    """q_elem/b_elem: length-d coefficient tuples for e1..ed."""
    q, b = [], []
    for k in range(1, d + 1):
        if q_elem[k - 1] % 2:
            for mon in combinations(range(n), k):
                q.append([1, list(mon)])
        cb = b_elem[k - 1] % 3
        if cb:
            for mon in combinations(range(n), k):
                b.append([cb, list(mon)])
    return {"n": n, "d": d, "q": q, "b": b}


def e2_witness_q(n):
    return [[1, [i, j]] for i, j in combinations(range(n), 2)]
