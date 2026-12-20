"""Try all affine-line coefficient perturbations at (d,N)=(3,28).
Find a binary linear contradiction in each case and check it independently.
"""

from itertools import combinations, chain
from math import comb
from random import Random

N = 28


def mask(triple):
    return sum(1 << i for i in triple)


def line(triple):
    return all(sum(i // k % 3 for i in triple) % 3 == 0 for k in (1, 3, 9))


LINES = {mask(t) for t in combinations(range(27), 3) if line(t)}
MON = [mask(t) for k in (1, 2, 3) for t in combinations(range(N), k)]
COLUMN = {m: 2 << i for i, m in enumerate(MON)}
A = mask((0, 1, 2))


def row(x):
    bits = [1 << i for i in range(N) if x >> i & 1]
    t = 1  # right hand side q(x) = 1
    for i in bits:
        t ^= COLUMN[i]
    for i, j in combinations(bits, 2):
        t ^= COLUMN[i | j]
    for i, j, k in combinations(bits, 3):
        t ^= COLUMN[i | j | k]
    return t


def certificate(known, possible, upper):
    """Try points on which all unassigned perturbations vanish.
    Carry a bit mask of independent input equations for back substitution.
    """
    rnd = Random(321)
    basis = {}
    seen = []
    unknown = sorted(possible - known.keys())
    for _ in range(50000):
        x = 0
        shift = 0
        for t, c in known.items():
            if rnd.randrange(2):
                x |= t
                shift += c
        weights = [
            k
            for k in range(max(x.bit_count(), 1), upper + 1)
            if (2 * comb(k, 2) + comb(k, 3) + shift) % 3 == 0
        ]
        w = rnd.choice(weights)
        for i in range(80 if upper == 12 else 160):
            if x.bit_count() == w:
                break
            z = x | (1 << rnd.randrange(N))
            if not any(z & t == t for t in unknown):
                x = z
        if x.bit_count() != w:
            continue
        if (
            2 * comb(w, 2) + comb(w, 3) + sum(c for t, c in known.items() if t & x == t)
        ) % 3:
            continue
        v = row(x)
        used = 1 << len(seen)
        while v:
            k = v.bit_length() - 1
            if k == 0:
                seen.append(x)
                return [z for i, z in enumerate(seen) if used >> i & 1]
            if k not in basis:
                basis[k] = v, used
                seen.append(x)
                break
            r, u = basis[k]
            v ^= r
            used ^= u
    raise RuntimeError("no certificate found")


def verify(known, possible, points):
    if len(points) % 2 != 1 or not known.keys() <= possible <= LINES:
        raise ValueError("bad case or parity")
    # Use a parity set of variable tuples instead of the packed elimination rows.
    odd = set()
    for x in points:
        if not 0 < x < 1 << N:
            raise ValueError("bad point")
        sites = [i for i in range(N) if x & (1 << i)]
        pairs = list(combinations(sites, 2))
        triples = list(combinations(sites, 3))
        delta = 0
        for t in triples:
            m = mask(t)
            if m in possible:
                delta += known[m]  # an unknown active line would fail here
        if (2 * len(pairs) + len(triples) + delta) % 3:
            raise ValueError("point outside ternary zero set")
        odd.symmetric_difference_update(chain(combinations(sites, 1), pairs, triples))
    if odd:
        raise ValueError("binary monomial with odd multiplicity")


def cases():
    # Under affine maps the disjoint pairs are parallel or skew.
    for name, b in [
        ("parallel", (3, 4, 5)),
        ("skew", (9, 12, 15)),
        ("meeting", (0, 3, 6)),
    ]:
        B = mask(b)
        possible = LINES if name != "meeting" else {t for t in LINES if t & A and t & B}
        for i, j in [(1, 1), (1, 2), (2, 2)]:
            yield name, {A: i, B: j}, possible, 12 if name != "meeting" else 28
    for i in (1, 2):
        yield "one", {A: i}, {A}, 28


if __name__ == "__main__":
    if len(LINES) != 117 or len(MON) != 3682:
        raise ValueError("unexpected dimensions")
    for name, known, possible, upper in cases():
        pts = certificate(known, possible, upper)
        verify(known, possible, pts)
        print(name, tuple(known.values()), len(pts), "checked", flush=True)
    blocks = [1, 511 << 1, 511 << 10, 511 << 19]
    pts = [sum(t) for k in range(1, 5) for t in combinations(blocks, k)]
    verify({}, set(), pts)
    print("no perturbations", len(pts), "checked")
