"""Exact dual certificate for q = e1+e2+e3 on 28 bits.

Seven disjoint 4-blocks span a 7-cube inside Z(q). Alternating F3 weights
on that cube kill every monomial of degree <= 6.

Also writes the cubic and dual files used by verify.py.
"""
from itertools import combinations
from math import comb
from pathlib import Path

N = 28
BLOCKS = [sum(1 << (4 * t + b) for b in range(4)) for t in range(7)]


def q_weight(w):
    return (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2


def cube_points():
    pts = []
    for mask in range(1 << 7):
        x = 0
        for t in range(7):
            if mask >> t & 1:
                x |= BLOCKS[t]
        pts.append((x, 2 if mask.bit_count() & 1 else 1, mask))
    return pts


def write_cubic(path):
    lines = [f"N {N}"]
    for i in range(N):
        lines.append(f"L {i}")
    for i, j in combinations(range(N), 2):
        lines.append(f"Q {i} {j}")
    for i, j, k in combinations(range(N), 3):
        lines.append(f"C {i} {j} {k}")
    Path(path).write_text("\n".join(lines) + "\n")


def write_dual(path, pts):
    lines = [f"DUAL {len(pts)}"]
    for x, w, _ in pts:
        lines.append(f"{x} {w}")
    Path(path).write_text("\n".join(lines) + "\n")


def check_support(pts):
    for x, w, mask in pts:
        wt = x.bit_count()
        if wt % 4 != 0 or q_weight(wt) != 0:
            raise AssertionError(f"cube point not a zero: {x}")
        if w not in (1, 2):
            raise AssertionError("bad weight")
    if pts[0][0] != 0 or pts[0][1] != 1:
        raise AssertionError("origin weight")


def check_moments(pts, k=6):
    moments = {}
    for x, w, _ in pts:
        bits = [i for i in range(N) if x >> i & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        for d in range(1, min(k, len(bits)) + 1):
            for combn in combinations(bits, d):
                m = 0
                for i in combn:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3
    tested = 0
    bad = []
    for d in range(k + 1):
        for combn in combinations(range(N), d):
            m = 0
            for i in combn:
                m |= 1 << i
            if moments.get(m, 0) % 3:
                bad.append(m)
            tested += 1
    expect = sum(comb(N, j) for j in range(k + 1))
    if tested != expect:
        raise AssertionError("moment count")
    if bad:
        raise AssertionError(f"{len(bad)} nonzero moments, first {bad[0]}")
    return tested


def main():
    out = Path(__file__).resolve().parent / "artifacts"
    out.mkdir(exist_ok=True)
    pts = cube_points()
    check_support(pts)
    tested = check_moments(pts)
    write_cubic(out / "e123_28.q")
    write_dual(out / "e123_28.dual", pts)
    # tamper
    tampered = list(pts)
    x, w, mask = tampered[1]
    tampered[1] = (x, 1 if w == 2 else 2, mask)
    rejected = False
    try:
        check_moments(tampered)
    except AssertionError:
        rejected = True
    if not rejected:
        raise AssertionError("tampered dual accepted")
    print(
        f"E123_DUAL ok support={len(pts)} moments={tested} "
        f"tamper_rejected=1 blocks={BLOCKS}"
    )


if __name__ == "__main__":
    main()
