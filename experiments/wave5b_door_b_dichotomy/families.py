"""Truth tables for Wave 5B. Points are bit masks, low bit first."""
from __future__ import annotations

from math import comb
import random


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q: list[int]) -> str:
    return "".join("1" if v else "0" for v in q)


def parse_bits(s: str) -> list[int]:
    return [1 if c == "1" else 0 for c in s.strip()]


def dickson(r: int, linear_mask: int = 0) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if linear_mask:
            s ^= popcnt(x & linear_mask) & 1
        q[x] = s
    return q


def elliptic(r: int) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r - 1):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        s ^= a ^ b ^ (a & b)
        q[x] = s
    return q


def elementary_sum(n: int, max_k: int) -> list[int]:
    q = [0] * (1 << n)
    for x in range(1 << n):
        w = popcnt(x)
        s = 0
        for k in range(1, max_k + 1):
            s ^= comb(w, k) & 1
        q[x] = s
    return q


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def e2_only(n: int) -> list[int]:
    """Elementary symmetric e_2 over F2: vanishes iff C(wt,2) is even."""
    q = [0] * (1 << n)
    for x in range(1 << n):
        q[x] = comb(popcnt(x), 2) & 1
    return q


def e1234(n: int) -> list[int]:
    return elementary_sum(n, 4)


def weight_mod(n: int, modulus: int) -> list[int]:
    return [0 if popcnt(x) % modulus == 0 else 1 for x in range(1 << n)]


def even_weights(n: int) -> list[int]:
    return weight_mod(n, 2)


def random_poly(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    mons = [m for m in range(1, 1 << n) if popcnt(m) <= degree]
    coeffs = {m: rng.randrange(2) for m in mons}
    tops = [m for m in mons if popcnt(m) == degree]
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
    size = 1 << n
    q = [0] * size
    for m, c in coeffs.items():
        if c:
            q[m] = 1
    for i in range(n):
        bit = 1 << i
        for x in range(size):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return q


def anf_from_coeffs(n: int, coeffs: dict[int, int]) -> list[int]:
    size = 1 << n
    q = [0] * size
    for m, c in coeffs.items():
        if c:
            q[m] = 1
    for i in range(n):
        bit = 1 << i
        for x in range(size):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return q


def derivative(q: list[int], a: int) -> list[int]:
    qa = q[a]
    return [q[x ^ a] ^ q[x] ^ qa for x in range(len(q))]


def anf_degree(q: list[int]) -> int:
    a = q[:]
    n = len(q).bit_length() - 1
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] ^= a[m ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, popcnt(m))
    return deg


def zeros_of(q: list[int]) -> list[int]:
    return [x for x, v in enumerate(q) if v == 0]


def apply_linear(q: list[int], n: int, rows: list[int]) -> list[int]:
    out = [0] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, row in enumerate(rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[x] = q[y]
    return out


def invert_rows(rows: list[int], n: int) -> list[int]:
    """Invert a GL(n,F2) matrix given as row masks."""
    A = rows[:]
    I = [1 << i for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if (A[r] >> col) & 1:
                piv = r
                break
        if piv is None:
            raise ValueError("singular")
        A[col], A[piv] = A[piv], A[col]
        I[col], I[piv] = I[piv], I[col]
        for r in range(n):
            if r != col and ((A[r] >> col) & 1):
                A[r] ^= A[col]
                I[r] ^= I[col]
    return I


def random_gl(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        basis = []
        ok = True
        for v in rows:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                ok = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if ok:
            return rows


def elliptic_two_face_dual(r: int) -> dict[int, int]:
    free = [2 * i for i in range(1, r - 1)]
    an0, an1 = 2 * r - 2, 2 * r - 1
    mu: dict[int, int] = {}
    for mask_free in range(1 << len(free)):
        base = 0
        for j, b in enumerate(free):
            if mask_free >> j & 1:
                base |= 1 << b
        for sw in (0, 1, 2):
            x = base | sw
            mu[x] = 2 if (x.bit_count() & 1) else 1
    for mask_free in range(1 << len(free)):
        base = 0b11
        for j, b in enumerate(free):
            if mask_free >> j & 1:
                base |= 1 << b
        for an in (1, 2, 3):
            x = base
            if an & 1:
                x |= 1 << an0
            if an & 2:
                x |= 1 << an1
            mu[x] = 1 if (x.bit_count() & 1) else 2
    return mu


def push_dual(mu: dict[int, int], n: int, inv_rows: list[int]) -> dict[int, int]:
    """Push a dual forward by the inverse twist: x |-> A^{-1} x in row form."""
    out: dict[int, int] = {}
    for x, w in mu.items():
        y = 0
        for i, row in enumerate(inv_rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[y] = w
    return out


def cube_dim_of_q(q: list[int]) -> int:
    n = len(q).bit_length() - 1
    L = 1 << n
    full = [False] * L
    full[0] = True
    best = 0
    for m in range(1, L):
        ok = q[m] == 0
        if ok:
            mm = m
            while mm and ok:
                b = mm & -mm
                if not full[m ^ b]:
                    ok = False
                mm ^= b
        full[m] = ok
        if ok:
            best = max(best, m.bit_count())
    return best


def slice_set(q: list[int], shifts: list[int]) -> list[int]:
    ders = [derivative(q, a) for a in shifts]
    out = []
    for x, v in enumerate(q):
        if v:
            continue
        if all(D[x] == 0 for D in ders):
            out.append(x)
    return out


def synthetic_from_set(points: list[int], n: int) -> list[int]:
    q = [1] * (1 << n)
    for x in points:
        q[x] = 0
    q[0] = 0
    return q


def restrict_literal(q: list[int], n: int, assign: dict[int, int]) -> tuple[list[int], int]:
    """Fix variables in assign to 0/1. Return (restricted q, remaining n')."""
    fixed = 0
    free = []
    for i in range(n):
        if i in assign:
            if assign[i]:
                fixed |= 1 << i
        else:
            free.append(i)
    m = len(free)
    out = [0] * (1 << m)
    for y in range(1 << m):
        x = fixed
        for j, i in enumerate(free):
            if (y >> j) & 1:
                x |= 1 << i
        out[y] = q[x]
    # Keep q(0)=0 only if the restricted origin is a zero; caller checks.
    return out, m


def block_pullback(q: list[int], n: int, blocks: list[list[int]]) -> list[int]:
    m = len(blocks)
    out = [0] * (1 << m)
    for z in range(1 << m):
        x = 0
        for k, blk in enumerate(blocks):
            if (z >> k) & 1:
                for i in blk:
                    x |= 1 << i
        out[z] = q[x]
    return out


def is_parity_like(q: list[int]) -> bool:
    """True if q vanishes exactly on even weight, or exactly on odd weight except we require q(0)=0 so even."""
    n = len(q).bit_length() - 1
    if q[0] != 0:
        return False
    for x in range(1 << n):
        expect = popcnt(x) & 1
        if q[x] != expect:
            return False
    return True


def is_weight_mod4_zero(q: list[int]) -> bool:
    n = len(q).bit_length() - 1
    for x in range(1 << n):
        if q[x] != (0 if popcnt(x) % 4 == 0 else 1):
            return False
    return True
