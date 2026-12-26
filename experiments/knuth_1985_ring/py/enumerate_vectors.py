#!/usr/bin/env python3
"""Enumerate n=7 state vectors with product < 864.

A class is the lexicographically least rotation or reflection.
Classes with four cyclically consecutive 2-state sites are listed
separately: the four-binaries theorem excludes them for n >= 5.
"""
from __future__ import annotations

import json
import math
import os
from collections import Counter, defaultdict


def four_binaries(ms):
    n = len(ms)
    return any(all(ms[(i + k) % n] == 2 for k in range(4)) for i in range(n))


def canonical(t):
    t = tuple(t)
    n = len(t)
    forms = []
    for q in (t, tuple(reversed(t))):
        for r in range(n):
            forms.append(q[r:] + q[:r])
    return min(forms)


def enumerate_classes(n=7, target=864):
    raw = []

    def rec(prefix, prod):
        if len(prefix) == n:
            if prod < target:
                raw.append(tuple(prefix))
            return
        rem = n - len(prefix)
        m = 2
        while prod * m * (2 ** (rem - 1)) < target:
            rec(prefix + [m], prod * m)
            m += 1

    rec([], 1)
    excluded = [v for v in raw if four_binaries(v)]
    classes = sorted({canonical(v) for v in raw if not four_binaries(v)})
    by_prod = defaultdict(list)
    for c in classes:
        by_prod[math.prod(c)].append(list(c))
    return {
        "n": n,
        "target": target,
        "raw_tuples": len(raw),
        "raw_four_binaries": len(excluded),
        "classes": [list(c) for c in classes],
        "n_classes": len(classes),
        "by_product": {str(p): by_prod[p] for p in sorted(by_prod)},
        "product_counts": {str(p): len(by_prod[p]) for p in sorted(by_prod)},
    }


def main():
    data = enumerate_classes()
    here = os.path.dirname(os.path.abspath(__file__))
    out = os.path.join(here, "..", "data", "vectors_n7_below_864.json")
    os.makedirs(os.path.dirname(out), exist_ok=True)
    with open(out, "w") as f:
        json.dump(data, f, indent=2)
        f.write("\n")
    print(f"raw tuples product<864: {data['raw_tuples']}")
    print(f"raw with four consecutive 2s: {data['raw_four_binaries']}")
    print(f"dihedral classes remaining: {data['n_classes']}")
    for p, cs in data["by_product"].items():
        print(f"  product {p}: {len(cs)} classes")
        for c in cs:
            print(f"    {tuple(c)}")
    print("wrote", out)


if __name__ == "__main__":
    main()
