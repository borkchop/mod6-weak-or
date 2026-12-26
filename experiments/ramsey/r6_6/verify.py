#!/usr/bin/env python3
"""Independent exact K6 / I6 verifier for graph6 files.

Uses Python integers as bitmasks and ordered recursion. Shares no code with
the C++ search engine or the C++ Bron-Kerbosch verifier.
"""
from __future__ import annotations

import argparse
import sys


def decode_graph6(data: str) -> tuple[int, list[int]]:
    s = data.strip()
    if s.startswith(">>graph6<<"):
        s = s[10:]
    if not s:
        raise ValueError("empty graph6")
    raw = s.encode("ascii")
    idx = 0
    if raw[0] == 126:
        n = ((raw[1] - 63) << 12) | ((raw[2] - 63) << 6) | (raw[3] - 63)
        idx = 4
    else:
        n = raw[0] - 63
        idx = 1
    bits: list[int] = []
    for ch in raw[idx:]:
        v = ch - 63
        for k in range(5, -1, -1):
            bits.append((v >> k) & 1)
    adj = [0] * n
    p = 0
    for j in range(1, n):
        for i in range(j):
            if p < len(bits) and bits[p]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            p += 1
    return n, adj


def count_cliques(adj: list[int], cand: int, k: int) -> int:
    if k == 0:
        return 1
    pc = cand.bit_count()
    if pc < k:
        return 0
    if k == 1:
        return pc
    total = 0
    c = cand
    while c.bit_count() >= k:
        v = (c & -c).bit_length() - 1
        c ^= 1 << v
        total += count_cliques(adj, c & adj[v], k - 1)
    return total


def verify(path: str) -> int:
    with open(path, "r", encoding="ascii") as f:
        n, adj = decode_graph6(f.read())
    universe = (1 << n) - 1
    k6 = count_cliques(adj, universe, 6)
    comp = [((~adj[i]) & universe) ^ (1 << i) for i in range(n)]
    i6 = count_cliques(comp, universe, 6)
    edges = sum(a.bit_count() for a in adj) // 2
    print(f"verify.py n={n} edges={edges} K6={k6} I6={i6} score={k6 + i6}")
    if k6 == 0 and i6 == 0:
        print("PASS: no K6 and no I6")
        return 0
    print("FAIL: monochromatic K6 present in some colour")
    return 2


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("graph6")
    args = ap.parse_args()
    return verify(args.graph6)


if __name__ == "__main__":
    sys.exit(main())
