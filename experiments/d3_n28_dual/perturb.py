"""Concrete N=28 perturbations of e1+e2+e3 and XOR / low-rank families.

A surviving 7-cube dual is accepted only after the independent moment check.
A missing dual is UNKNOWN. An anomaly requires a verified degree-<=6 separator.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import check_dual, tamper

N = 28
BLOCKS = [sum(1 << (4 * t + b) for b in range(4)) for t in range(7)]
ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ART.mkdir(exist_ok=True)


def e123_sets():
    lin = set(range(N))
    quad = set(combinations(range(N), 2))
    cub = set(combinations(range(N), 3))
    return lin, quad, cub


def eval_sets(lin, quad, cub, x):
    bits = [i for i in range(N) if x >> i & 1]
    s = 0
    for i in bits:
        if i in lin:
            s ^= 1
    for p in combinations(bits, 2):
        if p in quad:
            s ^= 1
    for t in combinations(bits, 3):
        if t in cub:
            s ^= 1
    return s


def cube_dual():
    pts = []
    for mask in range(1 << 7):
        x = 0
        for t in range(7):
            if mask >> t & 1:
                x |= BLOCKS[t]
        pts.append((x, 2 if mask.bit_count() & 1 else 1))
    return pts


def cube_still_zero(lin, quad, cub):
    for x, _ in cube_dual():
        if eval_sets(lin, quad, cub, x) != 0:
            return False
    return True


def write_q(path, lin, quad, cub):
    lines = [f"N {N}"]
    for i in sorted(lin):
        lines.append(f"L {i}")
    for i, j in sorted(quad):
        lines.append(f"Q {i} {j}")
    for t in sorted(cub):
        lines.append(f"C {t[0]} {t[1]} {t[2]}")
    Path(path).write_text("\n".join(lines) + "\n")


def write_dual(path, pts):
    lines = [f"DUAL {len(pts)}"]
    for x, w in pts:
        lines.append(f"{x} {w}")
    Path(path).write_text("\n".join(lines) + "\n")


def try_cube(name, lin, quad, cub):
    if not cube_still_zero(lin, quad, cub):
        print(f"FAMILY {name} cube_survives=0 status=UNKNOWN")
        return False
    pts = cube_dual()
    tested, origin, ns = check_dual(N, lin, quad, cub, pts)
    bad = tamper(pts)
    rejected = False
    try:
        check_dual(N, lin, quad, cub, bad)
    except AssertionError:
        rejected = True
    if not rejected:
        raise AssertionError("tamper accepted")
    write_q(ART / f"{name}.q", lin, quad, cub)
    write_dual(ART / f"{name}.dual", pts)
    print(
        f"FAMILY {name} cube_survives=1 support={ns} moments={tested} "
        f"tamper_rejected=1 status=KILL"
    )
    return True


def polar_rank(lin, quad, cub, a):
    def Q(x):
        return eval_sets(lin, quad, cub, x ^ a) ^ eval_sets(lin, quad, cub, x) ^ eval_sets(lin, quad, cub, a)

    rows = []
    Qe = [Q(1 << i) for i in range(N)]
    for i in range(N):
        row = 0
        for j in range(N):
            if i == j:
                continue
            bij = Q((1 << i) | (1 << j)) ^ Qe[i] ^ Qe[j]
            row |= bij << j
        rows.append(row)
    piv = {}
    r = 0
    for row in rows:
        while row:
            p = row.bit_length() - 1
            if p not in piv:
                piv[p] = row
                r += 1
                break
            row ^= piv[p]
    return r


def profile(name, lin, quad, cub, samples):
    # deterministic sample of positive shifts
    hist = {}
    pos = 0
    step = max(1, ((1 << N) - 1) // samples)
    a = 1
    seen = 0
    while seen < samples and a < (1 << N):
        if eval_sets(lin, quad, cub, a) == 1:
            r = polar_rank(lin, quad, cub, a)
            hist[r] = hist.get(r, 0) + 1
            pos += 1
        a = (a + step) % (1 << N)
        if a == 0:
            a = 1
        seen += 1
    print(f"PROFILE {name} sampled_positives={pos} rank_hist={dict(sorted(hist.items()))}")


def xor_triples():
    lin, quad, cub = set(), set(), set()
    for t in range(9):
        a, b, c = 3 * t, 3 * t + 1, 3 * t + 2
        quad.update([(a, b), (a, c), (b, c)])
        cub.add((a, b, c))
    # bit 27 unused
    return lin, quad, cub


def lowrank_pullback():
    """q = x0 * (sum_{j=1}^{13} x_{2j-1} x_{2j}) : cubic, derivatives of limited rank."""
    lin, quad, cub = set(), set(), set()
    for j in range(1, 14):
        cub.add(tuple(sorted((0, 2 * j - 1, 2 * j))))
    return lin, quad, cub


def main():
    lin, quad, cub = e123_sets()
    try_cube("e123", lin, quad, cub)
    profile("e123", lin, quad, cub, 64)

    # Perturbations that avoid the 7-cube: flip a monomial whose support is
    # not contained in any cube point? Every monomial is contained in the
    # all-ones cube point. So any single flip changes q at the all-ones point
    # unless that point stays zero for another reason. Check directly.
    flips = [
        ("flip_L0", "L", (0,)),
        ("flip_Q01", "Q", (0, 1)),
        ("flip_C012", "C", (0, 1, 2)),
        ("flip_C034", "C", (0, 3, 4)),  # crosses two blocks
        ("drop_all_linear", "DL", ()),
    ]
    for name, kind, args in flips:
        lin, quad, cub = e123_sets()
        if kind == "L":
            lin ^= {args[0]}
        elif kind == "Q":
            quad ^= {args}
        elif kind == "C":
            cub ^= {args}
        elif kind == "DL":
            lin = set()
        try_cube(name, lin, quad, cub)
        profile(name, lin, quad, cub, 32)

    lin, quad, cub = xor_triples()
    # unused bit 27 gives a free coordinate, but a 7-cube of unused bits is
    # unavailable. The known origin degree is 18; record polar profile only.
    print("FAMILY xor9 cube_survives=n/a status=KNOWN_O18_FROM_GLUEDORIGIN")
    profile("xor9", lin, quad, cub, 64)

    lin, quad, cub = lowrank_pullback()
    try_cube("lowrank_pullback", lin, quad, cub)
    profile("lowrank_pullback", lin, quad, cub, 64)

    # AND of 9 triples, bit 27 unused
    lin, quad, cub = set(), set(), set()
    for t in range(9):
        cub.add((3 * t, 3 * t + 1, 3 * t + 2))
    print("FAMILY and9 unused_bit=27")
    profile("and9", lin, quad, cub, 64)
    try_cube("and9", lin, quad, cub)


if __name__ == "__main__":
    main()
