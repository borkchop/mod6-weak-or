"""Monomial orbits of a permutation group on degree-<=3 squarefree terms."""
from __future__ import annotations

from itertools import combinations
from typing import Dict, List, Sequence, Tuple

from groups import Perm, image_mask, invert, point_orbits


def monomial_masks(n: int, max_deg: int = 3) -> List[int]:
    masks = []
    for k in range(1, max_deg + 1):
        for comb in combinations(range(n), k):
            m = 0
            for i in comb:
                m |= 1 << i
            masks.append(m)
    return masks


def monomial_orbits(n: int, gens: Sequence[Perm], max_deg: int = 3):
    """Return (orbit_of_mask, representatives, counts_by_degree).

    orbit_of_mask maps every nonempty mask of weight <= max_deg to an orbit id.
    """
    steps = [tuple(g) for g in gens] + [invert(tuple(g)) for g in gens]
    masks = monomial_masks(n, max_deg)
    orbit_of: Dict[int, int] = {}
    reps: List[int] = []
    counts = [0] * (max_deg + 1)
    oid = 0
    for m in masks:
        if m in orbit_of:
            continue
        reps.append(m)
        stack = [m]
        orbit_of[m] = oid
        while stack:
            cur = stack.pop()
            for g in steps:
                img = image_mask(g, cur)
                if img not in orbit_of:
                    orbit_of[img] = oid
                    stack.append(img)
        counts[m.bit_count()] += 1
        oid += 1
    missing = [m for m in masks if m not in orbit_of]
    if missing:
        raise RuntimeError(f"orbit cover incomplete, e.g. {missing[0]}")
    return orbit_of, reps, counts[1:]


def expand_coeffs(n: int, orbit_of: Dict[int, int], orbit_q: Sequence[int], orbit_b: Sequence[int]):
    """Expand orbit coefficients to dense monomial dictionaries keyed by mask."""
    q = {}
    b = {}
    for mask, oid in orbit_of.items():
        q[mask] = int(orbit_q[oid]) & 1
        b[mask] = int(orbit_b[oid]) % 3
    return q, b


def profile_of_point(x: int, orbit_of: Dict[int, int], m: int) -> Tuple[List[int], List[int]]:
    """Counts mod 2 and mod 3 of each monomial orbit inside the support of x."""
    c2 = [0] * m
    c3 = [0] * m
    bits = []
    t = x
    while t:
        bits.append((t & -t).bit_length() - 1)
        t ^= t & -t
    k = len(bits)
    for i in range(k):
        oid = orbit_of[1 << bits[i]]
        c2[oid] ^= 1
        c3[oid] = (c3[oid] + 1) % 3
        for j in range(i + 1, k):
            oid = orbit_of[(1 << bits[i]) | (1 << bits[j])]
            c2[oid] ^= 1
            c3[oid] = (c3[oid] + 1) % 3
            for r in range(j + 1, k):
                oid = orbit_of[(1 << bits[i]) | (1 << bits[j]) | (1 << bits[r])]
                c2[oid] ^= 1
                c3[oid] = (c3[oid] + 1) % 3
    return c2, c3


def describe_action(n: int, gens: Sequence[Perm]) -> dict:
    porb = point_orbits(n, gens)
    orbit_of, reps, counts = monomial_orbits(n, gens)
    return {
        "n": n,
        "n_gens": len(gens),
        "point_orbits": [len(o) for o in porb],
        "m1": counts[0],
        "m2": counts[1],
        "m3": counts[2],
        "M": sum(counts),
        "n_monomials": len(orbit_of),
        "reps": reps,
        "orbit_of": orbit_of,
    }
