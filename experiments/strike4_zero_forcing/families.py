"""Zero-set families for the strike-4 zero-forcing tables."""
from __future__ import annotations


def popcnt(x: int) -> int:
    return x.bit_count()


def dickson_zeros(r: int, linear_mask: int = 0) -> tuple[int, list[int]]:
    """Hyperbolic Dickson form sum_i x_{2i} x_{2i+1} + <linear_mask, x>."""
    n = 2 * r
    zeros = []
    for x in range(1 << n):
        q = 0
        for i in range(r):
            q ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if linear_mask:
            q ^= popcnt(x & linear_mask) & 1
        if q == 0:
            zeros.append(x)
    return n, zeros


def elliptic_zeros(r: int) -> tuple[int, list[int]]:
    """Elliptic form: hyperbolic rank r-1 plus x^2 + xy + y^2 on the last pair.

    Over F2, x^2 + xy + y^2 = x + y + xy, which is 0 only at (0,0) among pairs
    if we use x+y+xy. Standard anisotropic pair: q = x + y + xy vanishes iff x=y=0.
    """
    if r < 1:
        return 0, [0]
    n = 2 * r
    zeros = []
    for x in range(1 << n):
        q = 0
        for i in range(r - 1):
            q ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        q ^= a ^ b ^ (a & b)
        if q == 0:
            zeros.append(x)
    return n, zeros


def e123_zeros(n: int) -> list[int]:
    """e1+e2+e3 vanishes iff weight ≡ 0 (mod 4)."""
    return [x for x in range(1 << n) if popcnt(x) % 4 == 0]


def even_zeros(n: int) -> list[int]:
    return [x for x in range(1 << n) if popcnt(x) % 2 == 0]


def slice_zeros(n: int, w: int) -> list[int]:
    return [0] + [x for x in range(1 << n) if popcnt(x) == w]


def ball_zeros(n: int, w: int) -> list[int]:
    return [x for x in range(1 << n) if popcnt(x) <= w]


def block_cubic_zeros(blocks: int) -> tuple[int, list[int]]:
    """Sum of block cubics x*y*z on `blocks` disjoint triples. Degree 3."""
    n = 3 * blocks
    zeros = []
    for x in range(1 << n):
        q = 0
        for b in range(blocks):
            a = (x >> (3 * b)) & 1
            c = (x >> (3 * b + 1)) & 1
            d = (x >> (3 * b + 2)) & 1
            q ^= a & c & d
        if q == 0:
            zeros.append(x)
    return n, zeros


def block_product_zeros(n1: int, z1: list[int], n2: int, z2: list[int]) -> tuple[int, list[int]]:
    n = n1 + n2
    zeros = []
    s2 = set(z2)
    for a in z1:
        for b in s2:
            zeros.append(a | (b << n1))
    return n, zeros


def coordinate_cube_dim(n: int, zeros: list[int]) -> int:
    """Largest coordinate subcube through 0 contained in the zero set."""
    zset = set(zeros)
    best = 0
    # grow by DFS on coordinate indices
    coords = list(range(n))

    def rec(start: int, chosen: list[int]) -> None:
        nonlocal best
        if len(chosen) > best:
            # verify all submasks of chosen coords lie in zeros
            ok = True
            k = len(chosen)
            for mask in range(1 << k):
                x = 0
                for i, c in enumerate(chosen):
                    if mask & (1 << i):
                        x |= 1 << c
                if x not in zset:
                    ok = False
                    break
            if ok:
                best = len(chosen)
            else:
                return
        for i in range(start, n):
            chosen.append(coords[i])
            rec(i + 1, chosen)
            chosen.pop()

    rec(0, [])
    return best


def anf_eval_zero_count_check(n: int, zeros: list[int]) -> None:
    assert 0 in zeros
    assert len(zeros) == len(set(zeros))
    assert all(0 <= x < (1 << n) for x in zeros)
