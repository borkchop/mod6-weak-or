"""Permutation groups on N coordinates for the d=3 group-invariant hunt.

Each constructor returns a list of generators.  Orbits are computed from
generators, so huge wreath products never need to be listed in full.
"""
from __future__ import annotations

from itertools import combinations, permutations, product
from typing import Iterable, List, Sequence, Tuple

Perm = Tuple[int, ...]


def ident(n: int) -> Perm:
    return tuple(range(n))


def compose(p: Perm, q: Perm) -> Perm:
    """Apply p first, then q: (q ∘ p)(i) = q[p[i]]."""
    return tuple(q[p[i]] for i in range(len(p)))


def invert(p: Perm) -> Perm:
    inv = [0] * len(p)
    for i, v in enumerate(p):
        inv[v] = i
    return tuple(inv)


def close_group(n: int, gens: Sequence[Perm], limit: int = 2_000_000) -> List[Perm]:
    gens = [tuple(g) for g in gens]
    for g in gens:
        if sorted(g) != list(range(n)):
            raise ValueError("generator is not a permutation of range(n)")
    group = {ident(n)}
    todo = [ident(n)]
    steps = list(gens) + [invert(g) for g in gens]
    while todo:
        h = todo.pop()
        for g in steps:
            k = compose(h, g)
            if k not in group:
                group.add(k)
                todo.append(k)
                if len(group) > limit:
                    raise RuntimeError(f"group larger than limit {limit}")
    return sorted(group)


def point_orbits(n: int, gens: Sequence[Perm]) -> List[List[int]]:
    seen = [False] * n
    orbits = []
    steps = list(gens) + [invert(g) for g in gens]
    for s in range(n):
        if seen[s]:
            continue
        orb = []
        stack = [s]
        seen[s] = True
        while stack:
            x = stack.pop()
            orb.append(x)
            for g in steps:
                y = g[x]
                if not seen[y]:
                    seen[y] = True
                    stack.append(y)
        orbits.append(sorted(orb))
    return orbits


def image_mask(p: Perm, mask: int) -> int:
    out = 0
    m = mask
    while m:
        b = (m & -m).bit_length() - 1
        out |= 1 << p[b]
        m ^= m & -m
    return out


# ---------------------------------------------------------------------------
# Finite fields
# ---------------------------------------------------------------------------

def gf27_digits(v: int) -> Tuple[int, int, int]:
    return v % 3, v // 3 % 3, v // 9


def gf27_num(d: Sequence[int]) -> int:
    return d[0] + 3 * d[1] + 9 * d[2]


def gf27_add(a: int, b: int) -> int:
    da, db = gf27_digits(a), gf27_digits(b)
    return gf27_num([(x + y) % 3 for x, y in zip(da, db)])


def gf27_mul(a: int, b: int) -> int:
    """GF(27) = F3[X]/(X^3 - X - 1), encoded as c0 + 3 c1 + 9 c2."""
    da, db = gf27_digits(a), gf27_digits(b)
    t = [0] * 5
    for i, x in enumerate(da):
        for j, y in enumerate(db):
            t[i + j] += x * y
    # X^3 = X+1, X^4 = X^2 + X
    t[1] += t[3]
    t[0] += t[3]
    t[2] += t[4]
    t[1] += t[4]
    return gf27_num([x % 3 for x in t[:3]])


def gf27_pow(a: int, e: int) -> int:
    r = 1  # multiplicative identity is 1 = (1,0,0)
    while e:
        if e & 1:
            r = gf27_mul(r, a)
        a = gf27_mul(a, a)
        e >>= 1
    return r


def gf27_inv(a: int) -> int:
    if a == 0:
        raise ZeroDivisionError
    return gf27_pow(a, 25)  # |F^*|=26


def gf27_primitive() -> int:
    for g in range(2, 27):
        seen = {gf27_pow(g, k) for k in range(1, 27)}
        if len(seen) == 26:
            return g
    raise RuntimeError("no primitive element")


def gf8_mul(a: int, b: int) -> int:
    """GF(8) with x^3 + x + 1."""
    t = 0
    while b:
        if b & 1:
            t ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return t


def gf8_pow(a: int, e: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf8_mul(r, a)
        a = gf8_mul(a, a)
        e >>= 1
    return r


# ---------------------------------------------------------------------------
# Projective-line actions on unordered pairs
# ---------------------------------------------------------------------------

def _pairs8() -> List[Tuple[int, int]]:
    return list(combinations(range(8), 2))  # 7 denotes infinity for F7; for F8, 0..7


def _pair_perm(f, points: Sequence[int] | None = None) -> Perm:
    pts = list(points) if points is not None else list(range(8))
    pairs = list(combinations(pts, 2))
    index = {p: i for i, p in enumerate(pairs)}
    out = []
    for a, b in pairs:
        u, v = f(a), f(b)
        if u > v:
            u, v = v, u
        out.append(index[(u, v)])
    return tuple(out)


def pgl27_pair_gens() -> List[Perm]:
    inf = 7

    def add1(x):
        return inf if x == inf else (x + 1) % 7

    def mul3(x):
        return inf if x == inf else (3 * x) % 7

    def inv(x):
        if x == inf:
            return 0
        if x == 0:
            return inf
        return pow(x, -1, 7)

    return [_pair_perm(add1), _pair_perm(mul3), _pair_perm(inv)]


def psl27_pair_gens() -> List[Perm]:
    inf = 7

    def add1(x):
        return inf if x == inf else (x + 1) % 7

    def neg_inv(x):
        # z |-> -1/z
        if x == inf:
            return 0
        if x == 0:
            return inf
        return (-pow(x, -1, 7)) % 7

    return [_pair_perm(add1), _pair_perm(neg_inv)]


def psl28_conj_pair_gens() -> List[Perm]:
    """PSL(2,8) on the 28 conjugate pairs of GF(64) \\ GF(8)."""

    def mul64(a, b):
        t = 0
        while b:
            if b & 1:
                t ^= a
            b >>= 1
            a <<= 1
            if a & 64:
                a ^= 0x43  # x^6 + x + 1
        return t

    def pow64(a, e):
        r = 1
        while e:
            if e & 1:
                r = mul64(r, a)
            a = mul64(a, a)
            e >>= 1
        return r

    def frob(a):
        return pow64(a, 8)

    base = [x for x in range(64) if frob(x) == x]
    assert len(base) == 8
    pairs = [(x, frob(x)) for x in range(64) if x < frob(x)]
    assert len(pairs) == 28
    index = {p: i for i, p in enumerate(pairs)}

    def apply_frob_pair(z):
        return frob(z)

    # Generators: translation by 1, multiply by a primitive of GF(8), Frobenius-inverse.
    prim = None
    for g in range(2, 64):
        if frob(g) == g and len({pow64(g, k) for k in range(1, 8)}) == 7:
            prim = g
            break
    assert prim is not None

    def perm_from_map(f) -> Perm:
        out = []
        for a, b in pairs:
            u, v = f(a), f(b)
            if u > v:
                u, v = v, u
            out.append(index[(u, v)])
        return tuple(out)

    def t(x):
        return x ^ 1

    def m(x):
        return mul64(prim, x)

    def inv(x):
        return 0 if x == 0 else pow64(x, 62)

    return [perm_from_map(t), perm_from_map(m), perm_from_map(inv)]


def s8_pair_gens() -> List[Perm]:
    pairs = list(combinations(range(8), 2))
    index = {p: i for i, p in enumerate(pairs)}

    def lift(p):
        out = []
        for a, b in pairs:
            u, v = p[a], p[b]
            if u > v:
                u, v = v, u
            out.append(index[(u, v)])
        return tuple(out)

    # Adjacent transpositions generate S8.
    gens = []
    for i in range(7):
        p = list(range(8))
        p[i], p[i + 1] = p[i + 1], p[i]
        gens.append(lift(p))
    return gens


# ---------------------------------------------------------------------------
# S7 / A7 on 7 points plus 21 unordered pairs
# ---------------------------------------------------------------------------

def _s7_on_points_and_pairs(even_only: bool) -> List[Perm]:
    pts = [(x,) for x in range(7)] + list(combinations(range(7), 2))
    assert len(pts) == 28
    index = {t: i for i, t in enumerate(pts)}

    def lift(p) -> Perm:
        out = []
        for t in pts:
            img = tuple(sorted(p[x] for x in t))
            out.append(index[img])
        return tuple(out)

    gens = []
    # transposition (0 1) and 7-cycle, or 3-cycle and even generators of A7
    if even_only:
        cyc = list(range(7))
        cyc[0], cyc[1], cyc[2] = 1, 2, 0
        gens.append(lift(tuple(cyc)))
        seven = tuple((i + 1) % 7 for i in range(7))
        gens.append(lift(seven))
    else:
        trans = list(range(7))
        trans[0], trans[1] = 1, 0
        gens.append(lift(tuple(trans)))
        seven = tuple((i + 1) % 7 for i in range(7))
        gens.append(lift(seven))
    return gens


def s7_points_pairs_gens() -> List[Perm]:
    return _s7_on_points_and_pairs(False)


def a7_points_pairs_gens() -> List[Perm]:
    return _s7_on_points_and_pairs(True)


def gl32_fano_gens() -> List[Perm]:
    """GL(3,2) on the 7 nonzero vectors of F2^3 plus their 21 unordered pairs."""
    pts = [(x,) for x in range(1, 8)] + list(combinations(range(1, 8), 2))
    index = {t: i for i, t in enumerate(pts)}

    def lift_linear(images) -> Perm:
        # images[i] = image of basis vector i (i=0,1,2), vectors encoded 1..7
        def apply(v):
            r = 0
            for b in range(3):
                if v >> b & 1:
                    r ^= images[b]
            return r

        out = []
        for t in pts:
            img = tuple(sorted(apply(x) for x in t))
            out.append(index[img])
        return tuple(out)

    # Two generators of GL(3,2): cycle and a shear-like map.
    gens = [
        lift_linear((2, 4, 1)),  # cycle of coordinates? 1->2, 2->4, 4->1; 3=1+2 -> 2+4=6, etc.
        lift_linear((1, 2, 1 ^ 4)),  # e3 -> e1+e3
    ]
    return gens


# ---------------------------------------------------------------------------
# 1 + 27 affine actions
# ---------------------------------------------------------------------------

def _agl_perm(mul_a: int, add_b: int, frob_pow: int = 0) -> Perm:
    cube = [gf27_pow(x, 3) for x in range(27)]  # Frobenius x |-> x^3
    out = []
    for x in range(27):
        y = x
        for _ in range(frob_pow):
            y = cube[y]
        y = gf27_add(gf27_mul(mul_a, y), add_b)
        out.append(y)
    out.append(27)
    return tuple(out)


def translations_f3cubed_gens() -> List[Perm]:
    return [_agl_perm(1, 1), _agl_perm(1, 3), _agl_perm(1, 9)]


def agl127_gens() -> List[Perm]:
    g = gf27_primitive()
    return [_agl_perm(1, 1), _agl_perm(1, 3), _agl_perm(1, 9), _agl_perm(g, 0)]


def agl127_index2_gens() -> List[Perm]:
    g = gf27_primitive()
    g2 = gf27_mul(g, g)
    return [_agl_perm(1, 1), _agl_perm(1, 3), _agl_perm(1, 9), _agl_perm(g2, 0)]


def f3cubed_rtimes_c13_gens() -> List[Perm]:
    return agl127_index2_gens()


def f3cubed_rtimes_sl33_gens() -> List[Perm]:
    """Translations plus SL(3,3) on F3^3, apex fixed."""

    def lin_perm(mat) -> Perm:
        out = []
        for x in range(27):
            a, b, c = gf27_digits(x)
            v = (a, b, c)
            w = [sum(mat[i][j] * v[j] for j in range(3)) % 3 for i in range(3)]
            out.append(gf27_num(w))
        out.append(27)
        return tuple(out)

    gens = translations_f3cubed_gens()
    # SL(3,3) generated by elementary transvections.
    e = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    for i, j in ((0, 1), (1, 0), (1, 2), (2, 1), (0, 2), (2, 0)):
        m = [row[:] for row in e]
        m[i][j] = 1
        gens.append(lin_perm(m))
    return gens


def d27_apex_gens() -> List[Perm]:
    # Dihedral of order 54 on F27 as a cycle? User listed D_14 x C_2 separately.
    # D_27 on 27 points + apex: rotations and reflection x |-> -x, but 27 odd.
    g = gf27_primitive()
    # Use additive cycle of the underlying 27 labels? Better: affine x |-> x+1
    # together with a primitive multiplier of order 26 is AGL.  For dihedral,
    # treat F27 as Z/27Z only if we pick a cyclic identification.
    rot = tuple([(x + 1) % 27 for x in range(27)] + [27])
    ref = tuple([(-x) % 27 for x in range(27)] + [27])
    return [rot, ref]


# ---------------------------------------------------------------------------
# Block actions
# ---------------------------------------------------------------------------

def _block_index(nblocks: int, bsize: int, blk: int, pos: int) -> int:
    return blk * bsize + pos


def block_diag_affine_gens(nblocks: int, p: int, block_group: str, block_perm: str) -> List[Perm]:
    """nblocks blocks of prime size p.

    block_group:
      'C' cyclic, 'D' dihedral, 'AGL' affine, 'S' full symmetric on the block
    block_perm:
      'C' cyclic shift of blocks, 'D' dihedral on blocks, 'S' full S_{nblocks},
      'A' alternating, '1' no block permutation
    The non-block-permutation factor acts diagonally (same map on every block).
    """
    n = nblocks * p
    gens: List[Perm] = []

    def map_blocks(block_map, pos_maps) -> Perm:
        out = [0] * n
        for b in range(nblocks):
            for x in range(p):
                nb = block_map[b]
                nx = pos_maps[b][x]
                out[_block_index(nblocks, p, b, x)] = _block_index(nblocks, p, nb, nx)
        return tuple(out)

    ident_blocks = list(range(nblocks))
    ident_pos = [tuple(range(p)) for _ in range(nblocks)]

    def diag(pos_map) -> Perm:
        return map_blocks(ident_blocks, [pos_map] * nblocks)

    if block_group == "C":
        gens.append(diag(tuple((x + 1) % p for x in range(p))))
    elif block_group == "D":
        gens.append(diag(tuple((x + 1) % p for x in range(p))))
        gens.append(diag(tuple((-x) % p for x in range(p))))
    elif block_group == "AGL":
        gens.append(diag(tuple((x + 1) % p for x in range(p))))
        # primitive root mod p
        prim = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(1, p)}) == p - 1)
        gens.append(diag(tuple((prim * x) % p for x in range(p))))
    elif block_group == "S":
        # diagonal adjacent transposition and p-cycle generate S_p diagonally
        trans = list(range(p))
        trans[0], trans[1] = 1, 0
        gens.append(diag(tuple(trans)))
        gens.append(diag(tuple((x + 1) % p for x in range(p))))
    else:
        raise ValueError(block_group)

    if block_perm == "C":
        cyc = [(b + 1) % nblocks for b in range(nblocks)]
        gens.append(map_blocks(cyc, ident_pos))
    elif block_perm == "D":
        cyc = [(b + 1) % nblocks for b in range(nblocks)]
        gens.append(map_blocks(cyc, ident_pos))
        rev = [(-b) % nblocks for b in range(nblocks)]
        gens.append(map_blocks(rev, ident_pos))
    elif block_perm == "S":
        if nblocks >= 2:
            tr = list(range(nblocks))
            tr[0], tr[1] = 1, 0
            gens.append(map_blocks(tr, ident_pos))
        if nblocks >= 3:
            cyc = [(b + 1) % nblocks for b in range(nblocks)]
            gens.append(map_blocks(cyc, ident_pos))
    elif block_perm == "A":
        if nblocks >= 3:
            cyc3 = list(range(nblocks))
            cyc3[0], cyc3[1], cyc3[2] = 1, 2, 0
            gens.append(map_blocks(cyc3, ident_pos))
            cyc = [(b + 1) % nblocks for b in range(nblocks)]
            gens.append(map_blocks(cyc, ident_pos))
    elif block_perm != "1":
        raise ValueError(block_perm)
    return gens


def wreath_block_gens(nblocks: int, p: int, block_group: str, block_perm: str) -> List[Perm]:
    """Independent block_group on each block, plus permutation of blocks."""
    n = nblocks * p
    gens: List[Perm] = []

    def apply_on_block(b: int, pos_map) -> Perm:
        out = list(range(n))
        for x in range(p):
            out[_block_index(nblocks, p, b, x)] = _block_index(nblocks, p, b, pos_map[x])
        return tuple(out)

    def block_gens():
        gs = []
        if block_group in ("C", "D", "AGL", "S"):
            gs.append(tuple((x + 1) % p for x in range(p)))
        if block_group in ("D",):
            gs.append(tuple((-x) % p for x in range(p)))
        if block_group in ("AGL",):
            prim = next(g for g in range(2, p) if len({pow(g, k, p) for k in range(1, p)}) == p - 1)
            gs.append(tuple((prim * x) % p for x in range(p)))
        if block_group == "S":
            trans = list(range(p))
            trans[0], trans[1] = 1, 0
            gs.append(tuple(trans))
        return gs

    for g in block_gens():
        gens.append(apply_on_block(0, g))

    ident_pos = [tuple(range(p)) for _ in range(nblocks)]

    def map_blocks(block_map) -> Perm:
        out = [0] * n
        for b in range(nblocks):
            for x in range(p):
                out[_block_index(nblocks, p, b, x)] = _block_index(nblocks, p, block_map[b], x)
        return tuple(out)

    if block_perm == "C":
        gens.append(map_blocks([(b + 1) % nblocks for b in range(nblocks)]))
    elif block_perm == "S":
        tr = list(range(nblocks))
        tr[0], tr[1] = 1, 0
        gens.append(map_blocks(tr))
        gens.append(map_blocks([(b + 1) % nblocks for b in range(nblocks)]))
    elif block_perm == "D":
        gens.append(map_blocks([(b + 1) % nblocks for b in range(nblocks)]))
        gens.append(map_blocks([(-b) % nblocks for b in range(nblocks)]))
    return gens


def d14_times_c2_gens() -> List[Perm]:
    """D_14 x C_2 on 2 rows of 14.  D_14 acts diagonally on the 14 columns."""
    # 14 = 2*7, use cycle of 14 and reflection.
    n = 28
    gens = []
    # rotation of columns
    rot = [0] * n
    for r in range(2):
        for c in range(14):
            rot[r * 14 + c] = r * 14 + (c + 1) % 14
    gens.append(tuple(rot))
    ref = [0] * n
    for r in range(2):
        for c in range(14):
            ref[r * 14 + c] = r * 14 + ((-c) % 14)
    gens.append(tuple(ref))
    # swap rows
    sw = [0] * n
    for r in range(2):
        for c in range(14):
            sw[r * 14 + c] = (1 - r) * 14 + c
    gens.append(tuple(sw))
    return gens


def c2_wr_d14_or_grid() -> List[Perm]:
    return d14_times_c2_gens()


# ---------------------------------------------------------------------------
# Named catalogue
# ---------------------------------------------------------------------------

def catalogue_n28() -> List[dict]:
    """Target groups, roughly small-orbit-count first after a later census."""
    items = [
        dict(name="S8_pairs", n=28, gens=s8_pair_gens(), family="projective",
             note="S8 on unordered pairs of 8 points"),
        dict(name="PSL28_conj_pairs", n=28, gens=psl28_conj_pair_gens(), family="projective",
             note="PSL(2,8) on 28 conjugate pairs in GF(64)"),
        dict(name="PGL27_pairs", n=28, gens=pgl27_pair_gens(), family="projective",
             note="PGL(2,7) on unordered pairs of P^1(F7)"),
        dict(name="PSL27_pairs", n=28, gens=psl27_pair_gens(), family="projective",
             note="PSL(2,7) on unordered pairs of P^1(F7)"),
        dict(name="S7_pts_pairs", n=28, gens=s7_points_pairs_gens(), family="projective",
             note="S7 on 7 points plus 21 pairs"),
        dict(name="A7_pts_pairs", n=28, gens=a7_points_pairs_gens(), family="projective",
             note="A7 on 7 points plus 21 pairs"),
        dict(name="GL32_fano", n=28, gens=gl32_fano_gens(), family="projective",
             note="GL(3,2) on Fano nonzero vectors plus pairs"),
        dict(name="SL33_affine_apex", n=28, gens=f3cubed_rtimes_sl33_gens(), family="1+27",
             note="F3^3 rtimes SL(3,3) plus apex"),
        dict(name="AGL127_apex", n=28, gens=agl127_gens(), family="1+27",
             note="AGL(1,27) plus apex"),
        dict(name="AGL127_index2_apex", n=28, gens=agl127_index2_gens(), family="1+27",
             note="F3^3 rtimes C13 plus apex"),
        dict(name="F3cubed_translations_apex", n=28, gens=translations_f3cubed_gens(), family="1+27",
             note="27 translations plus apex"),
        dict(name="S4_wr_S7_blocks", n=28, gens=wreath_block_gens(4, 7, "S", "S"), family="4x7",
             note="S7 wr S4: independent S7 on 4 blocks of 7"),
        dict(name="S4_x_AGL17", n=28, gens=block_diag_affine_gens(4, 7, "AGL", "S"), family="4x7",
             note="S4 x AGL(1,7) diagonal on 4x7"),
        dict(name="S4_x_S7", n=28, gens=block_diag_affine_gens(4, 7, "S", "S"), family="4x7",
             note="S4 x S7 diagonal on 4x7"),
        dict(name="S4_x_D7", n=28, gens=block_diag_affine_gens(4, 7, "D", "S"), family="4x7",
             note="S4 x D7 diagonal on 4x7"),
        dict(name="S4_x_C7", n=28, gens=block_diag_affine_gens(4, 7, "C", "S"), family="4x7",
             note="S4 x C7 diagonal on 4x7"),
        dict(name="AGL17_wr_C4", n=28, gens=wreath_block_gens(4, 7, "AGL", "C"), family="4x7",
             note="AGL(1,7) wr C4 on 4 blocks of 7"),
        dict(name="AGL17_wr_S4", n=28, gens=wreath_block_gens(4, 7, "AGL", "S"), family="4x7",
             note="AGL(1,7) wr S4 on 4 blocks of 7"),
        dict(name="C4_x_AGL17", n=28, gens=block_diag_affine_gens(4, 7, "AGL", "C"), family="4x7",
             note="C4 x AGL(1,7) diagonal on 4x7"),
        dict(name="C4_x_D7", n=28, gens=block_diag_affine_gens(4, 7, "D", "C"), family="4x7",
             note="C4 x D7 diagonal on 4x7"),
        dict(name="C4_x_C7", n=28, gens=block_diag_affine_gens(4, 7, "C", "C"), family="4x7",
             note="C4 x C7 diagonal on 4x7"),
        dict(name="S7_x_S4_blocks", n=28, gens=block_diag_affine_gens(7, 4, "S", "S"), family="7x4",
             note="S7 x S4 diagonal on 7 blocks of 4"),
        dict(name="S7_wr_S4_blocks", n=28, gens=wreath_block_gens(7, 4, "S", "S"), family="7x4",
             note="S4 wr S7: independent S4 on 7 blocks of 4"),
        dict(name="D14_x_C2", n=28, gens=d14_times_c2_gens(), family="2x14",
             note="D14 x C2 on 2x14"),
        dict(name="S27_plus_fix", n=28, gens=_s_n_fix_last(27), family="symmetric",
             note="S27 on 27 points, last fixed; calibration-like"),
    ]
    return items


def _s_n_fix_last(n: int) -> List[Perm]:
    # S_n on first n points, extra fixed points to length 28 if needed
    N = 28
    trans = list(range(N))
    trans[0], trans[1] = 1, 0
    cyc = list(range(N))
    for i in range(n):
        cyc[i] = (i + 1) % n
    return [tuple(trans), tuple(cyc)]


def catalogue_n27() -> List[dict]:
    n = 27
    # S27
    trans = list(range(n))
    trans[0], trans[1] = 1, 0
    cyc = tuple((i + 1) % n for i in range(n))
    s27 = [tuple(trans), cyc]
    # AGL(1,27) on 27 points
    g = gf27_primitive()

    def agl(a, b):
        return tuple(gf27_add(gf27_mul(a, x), b) for x in range(27))

    agl_gens = [agl(1, 1), agl(1, 3), agl(1, 9), agl(g, 0)]
    # translations
    tr = [agl(1, 1), agl(1, 3), agl(1, 9)]
    # C27
    c27 = [tuple((x + 1) % 27 for x in range(27))]
    # squares
    g2 = gf27_mul(g, g)
    idx2 = [agl(1, 1), agl(1, 3), agl(1, 9), agl(g2, 0)]
    frob = [agl(1, 1), agl(1, 3), agl(1, 9), agl(1, 0)]
    # Frobenius x |-> x^3 together with translations.
    def frob_perm():
        return tuple(gf27_pow(x, 3) for x in range(27))
    d27 = [tuple((x + 1) % 27 for x in range(27)), tuple((-x) % 27 for x in range(27))]
    return [
        dict(name="S27", n=27, gens=s27, family="validation", note="full symmetric"),
        dict(name="AGL127", n=27, gens=agl_gens, family="validation", note="AGL(1,27)"),
        dict(name="AGL127_index2", n=27, gens=idx2, family="validation", note="index-2 squares"),
        dict(name="F3cubed_translations", n=27, gens=tr, family="validation", note="translations"),
        dict(name="C27", n=27, gens=c27, family="validation", note="cyclic"),
        dict(name="TransFrob", n=27, gens=tr + [frob_perm()], family="validation",
             note="translations plus Frobenius"),
        dict(name="D27", n=27, gens=d27, family="validation", note="dihedral on Z/27"),
    ]


def catalogue_n26() -> List[dict]:
    n = 26
    trans = list(range(n))
    trans[0], trans[1] = 1, 0
    cyc = tuple((i + 1) % n for i in range(n))
    # two orbits 13+13 with C13 x C2? keep S26 and C26 and AGL-like on 26=2*13
    gens_c13 = []
    # C13 x C2 on 2x13
    rot = [0] * n
    for r in range(2):
        for c in range(13):
            rot[r * 13 + c] = r * 13 + (c + 1) % 13
    sw = [0] * n
    for r in range(2):
        for c in range(13):
            sw[r * 13 + c] = (1 - r) * 13 + c
    return [
        dict(name="S26", n=26, gens=[tuple(trans), cyc], family="validation", note="full symmetric"),
        dict(name="C26", n=26, gens=[cyc], family="validation", note="cyclic"),
        dict(name="C13_x_C2", n=26, gens=[tuple(rot), tuple(sw)], family="validation",
             note="two 13-cycles with swap"),
    ]
