#!/usr/bin/env python3
"""Rebuild a residue-class S_m-orbit family at a new dimension m from a stored signature.
Usage: python3 -I build_mv_class.py source.json m out.json"""
import json, sys
from itertools import combinations, permutations
src, m, out = sys.argv[1], int(sys.argv[2]), sys.argv[3]
pats = json.load(open(src))["patterns"]
U, V = [], []
for pat in pats:
    a, b, marks = pat[0], pat[1], [tuple(x) for x in pat[2:]]
    for order in sorted(set(permutations(marks))):
        for pos in combinations(range(m), len(marks)):
            u, v = [a] * m, [b] * m
            for p, (s, t) in zip(pos, order):
                u[p], v[p] = (a + s) % 6, (b + t) % 6
            U.append("".join(map(str, u))); V.append("".join(map(str, v)))
json.dump({"m": m, "M": len(U), "patterns": pats, "u": U, "v": V}, open(out, "w"))
print(f"built m={m} M={len(U)} from {src}")
