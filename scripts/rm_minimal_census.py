#!/usr/bin/env python3
"""Census for minimal-support quadratics and codimension-2 flats.

Proved in Lean (Mod6WeakOR/EvenCubeSharp.lean):
  * evenCubeOriginIndicator_degree_eq
  * modFourSeven_origin_degree_le_two
  * coordinateSubcube_degree_ge

This script records the exhaustive quadratic scan and the codimension-2
closed form.  The M = 7 scan itself is scripts/m7_quadratic_scan.cpp;
here we recheck the eight extremal masks it returned and the flat formula.
"""

from __future__ import annotations

M7_HITS = [
    48099264,
    91158432,
    163019664,
    238796168,
    264494724,
    268181250,
    268427265,
    268435328,
]


def predict_flat(a: int, b: int, c: int, f: int) -> int:
    """o_F3 of a codimension-2 kernel with type counts (a, b, c, f).

    Coordinates are colored by (ell_1, ell_2) in F2^2.  a, b, c are the
    counts of the three nonzero colors and f is the count of the zero color.
    delta is 1 exactly when a, b, c are all odd.
    """
    delta = 1 if a % 2 == 1 and b % 2 == 1 and c % 2 == 1 else 0
    return f + a // 2 + b // 2 + c // 2 + delta


def active(a: int, b: int, c: int) -> bool:
    if a + c == 0 or b + c == 0 or a + b == 0:
        return False
    for t, others in ((a, (b, c)), (b, (a, c)), (c, (a, b))):
        if t == 1 and (others[0] == 0 or others[1] == 0):
            return False
    return True


def min_flat(M: int) -> tuple[int, tuple[int, int, int, int]]:
    best = None
    for f in range(M + 1):
        rem = M - f
        for a in range(rem + 1):
            for b in range(rem - a + 1):
                c = rem - a - b
                if not active(a, b, c):
                    continue
                o = predict_flat(a, b, c, f)
                if best is None or o < best[0]:
                    best = (o, (a, b, c, f))
    assert best is not None
    return best


def o_f3_masks(points: list[int], M: int, max_deg: int) -> int:
    import itertools

    nonzero = [p for p in points if p]
    for k in range(max_deg + 1):
        mons = []
        for d in range(1, k + 1):
            for comb in itertools.combinations(range(M), d):
                mask = 0
                for i in comb:
                    mask |= 1 << i
                mons.append(mask)
        nvar = len(mons)
        rows: list[list[int]] = []
        pivots: list[int] = []
        ok = True
        for p in nonzero:
            row = [1 if (p & mon) == mon else 0 for mon in mons] + [2]
            for r, pc in enumerate(pivots):
                f = row[pc]
                if not f:
                    continue
                rr = rows[r]
                for j in range(pc, nvar + 1):
                    row[j] = (row[j] - f * rr[j]) % 3
            pc = next((j for j in range(nvar) if row[j]), None)
            if pc is None:
                if row[nvar]:
                    ok = False
                    break
                continue
            if row[pc] == 2:
                for j in range(pc, nvar + 1):
                    row[j] = (row[j] * 2) % 3
            rows.append(row)
            pivots.append(pc)
        if ok:
            return k
    raise RuntimeError("no witness")


def support_from_mask(mask: int, M: int = 7) -> list[int]:
    nq_index = {}
    k = 0
    for i in range(M):
        for j in range(i + 1, M):
            nq_index[(i, j)] = k
            k += 1
    lin = mask & ((1 << M) - 1)
    quad = mask >> M
    pts = [0]
    for p in range(1, 1 << M):
        s = 1
        s ^= bin(lin & p).count("1") & 1
        for (i, j), bit in nq_index.items():
            if (quad >> bit) & 1 and (p >> i) & 1 and (p >> j) & 1:
                s ^= 1
        if s:
            pts.append(p)
    return pts


def kernel_nullity(in_support, M: int = 7) -> int:
    pairs = [(i, j) for i in range(M) for j in range(i + 1, M)]
    rows = []
    for p in range(1 << M):
        if in_support(p):
            continue
        row = 1
        for i in range(M):
            if (p >> i) & 1:
                row |= 1 << (1 + i)
        for k, (i, j) in enumerate(pairs):
            if (p >> i) & 1 and (p >> j) & 1:
                row |= 1 << (1 + M + k)
        rows.append(row)
    rank_rows: list[int] = []
    pivots: list[int] = []
    for row in rows:
        for prev, pc in zip(rank_rows, pivots):
            if (row >> pc) & 1:
                row ^= prev
        if row == 0:
            continue
        pc = (row & -row).bit_length() - 1
        rank_rows.append(row)
        pivots.append(pc)
    return 1 + M + len(pairs) - len(rank_rows)


def main() -> None:
    print("codimension-2 minimum of the closed form, all coordinates active")
    for M in range(3, 15):
        o, types = min_flat(M)
        print(f"  M={M:2d}  min_o={o:2d}  floor(M/3)={M // 3:2d}  types={types}")

    print("M=7 extremal masks from the exhaustive scan")
    for mask in M7_HITS:
        pts = support_from_mask(mask)
        o = o_f3_masks(pts, 7, 3)
        assert o == 2, (mask, o)
        assert len(pts) == 64
        print(f"  mask={mask} weight={len(pts)} o_F3={o}")

    def all_pairs(p: int) -> bool:
        wt = bin(p).count("1")
        return (wt * (wt - 1) // 2) % 2 == 0

    assert kernel_nullity(all_pairs) == 1
    print("all-pairs on 7 variables: kernel nullity 1 (minimal), o_F3=2")
    pts = [p for p in range(1 << 7) if all_pairs(p)]
    assert o_f3_masks(pts, 7, 2) == 2
    assert len(pts) == 64


if __name__ == "__main__":
    main()
