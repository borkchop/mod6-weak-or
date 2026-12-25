#!/usr/bin/env python3
"""Bit-parallel local search on H(Q) = G_2 ⊠ G_3."""

from __future__ import annotations

import itertools
import random
from typing import List, Sequence, Tuple


def q_eval(v, coeffs, mod: int) -> int:
    r = len(v)
    s = 0
    t = 0
    for i in range(r):
        for j in range(i, r):
            s += int(coeffs[t]) * int(v[i]) * int(v[j])
            t += 1
    return s % mod


def build_graph(r: int, c2, c3):
    v2 = list(itertools.product(range(2), repeat=r))
    v3 = list(itertools.product(range(3), repeat=r))
    n3 = len(v3)
    n = len(v2) * n3
    neigh = [0] * n  # Python ints as bitsets
    for i in range(n):
        a1, b1 = v2[i // n3], v3[i % n3]
        for j in range(i + 1, n):
            a2, b2 = v2[j // n3], v3[j % n3]
            d2 = tuple((a1[k] - a2[k]) % 2 for k in range(r))
            d3 = tuple((b1[k] - b2[k]) % 3 for k in range(r))
            zero2 = all(x == 0 for x in d2)
            zero3 = all(x == 0 for x in d3)
            ok2 = zero2 or q_eval(d2, c2, 2) == 0
            ok3 = zero3 or q_eval(d3, c3, 3) == 0
            if not (zero2 and zero3) and ok2 and ok3:
                neigh[i] |= 1 << j
                neigh[j] |= 1 << i
    return n, neigh, v2, v3


def set_bits(mask: int) -> List[int]:
    out = []
    while mask:
        lsb = mask & -mask
        out.append(lsb.bit_length() - 1)
        mask ^= lsb
    return out


def conflicts(neigh, chosen: int, v: int) -> bool:
    return (neigh[v] & chosen) != 0


def anneal(r: int, c2, c3, seeds: int = 8, steps: int = 20000, seed: int = 1, start_vertices=None):
    n, neigh, v2, v3 = build_graph(r, c2, c3)
    n3 = len(v3)
    rng = random.Random(seed)
    best_mask = 0
    best_size = 0

    def mask_of(vertices):
        m = 0
        for v in vertices:
            m |= 1 << v
        return m

    starts = []
    if start_vertices:
        starts.append(mask_of(start_vertices))
    for s in range(seeds):
        order = list(range(n))
        rng.shuffle(order)
        chosen = 0
        blocked = 0
        for v in order:
            if (blocked >> v) & 1:
                continue
            chosen |= 1 << v
            blocked |= neigh[v] | (1 << v)
        starts.append(chosen)

    for start in starts:
        chosen = start
        size = chosen.bit_count()
        if size > best_size:
            best_size, best_mask = size, chosen
        for step in range(steps):
            v = rng.randrange(n)
            if (chosen >> v) & 1:
                if rng.random() < 0.15:
                    chosen &= ~(1 << v)
                    size -= 1
                continue
            if not conflicts(neigh, chosen, v):
                chosen |= 1 << v
                size += 1
            else:
                # Remove one conflicting member and insert v if legal.
                conf = neigh[v] & chosen
                if conf == 0:
                    continue
                bits = set_bits(conf)
                u = bits[rng.randrange(len(bits))]
                trial = (chosen & ~(1 << u)) | (1 << v)
                # Accept the swap if v has no remaining conflict; otherwise keep a mildanneal drop.
                if not conflicts(neigh, trial & ~(1 << v), v):
                    chosen = trial
                    size = chosen.bit_count()
                elif rng.random() < 0.02:
                    chosen &= ~(1 << u)
                    size -= 1
            if size > best_size:
                best_size, best_mask = size, chosen
            if step % 4000 == 3999 and best_mask:
                chosen = best_mask
                size = best_size
    verts = []
    for i in set_bits(best_mask):
        a, b = v2[i // n3], v3[i % n3]
        row = []
        for k in range(r):
            x = None
            for cand in range(6):
                if cand % 2 == a[k] and cand % 3 == b[k]:
                    x = cand
                    break
            row.append(x)
        verts.append(row)
    return {"size": best_size, "set": verts, "vertices": n}
