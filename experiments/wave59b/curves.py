"""Rational-point enumeration and Riemann-Roch bases for Wave 59B curves."""

from __future__ import annotations

from gf import GF


INF = "inf"


def hermitian_points(F: GF, q: int):
    """Hermitian curve y^q + y = x^{q+1} over F_{q^2}. F.q must be q^2."""
    if F.q != q * q:
        raise ValueError("Hermitian base field must be F_{q^2}")
    pts = []
    for x in range(F.q):
        rhs = F.pow_(x, q + 1)
        for y in range(F.q):
            lhs = F.add_(F.pow_(y, q), y)
            if lhs == rhs:
                pts.append((x, y))
    pts.append(INF)
    return pts


def hermitian_basis(q: int, m: int):
    """Monomial basis of L(m P_infty): x^i y^j with iq + j(q+1) <= m, j < q."""
    basis = []
    for j in range(q):
        i = 0
        while i * q + j * (q + 1) <= m:
            basis.append((i, j))
            i += 1
    return basis


def eval_hermitian_monomial(F: GF, mon, pt):
    if pt == INF:
        i, j = mon
        # only the constant is regular at infinity among? No: we evaluate only at affine points
        # for one-point codes one usually drops P_infty or uses a local parameter.
        raise ValueError("affine evaluation only")
    x, y = pt
    i, j = mon
    return F.mul_(F.pow_(x, i), F.pow_(y, j))


def suzuki_points(F: GF):
    """Suzuki curve y^8 + y = x^2 (x^8 + x) over F_8. Char 2: + equals -."""
    if F.q != 8:
        raise ValueError("this Suzuki model is over F_8")
    pts = []
    for x in range(8):
        rhs = F.mul_(F.pow_(x, 2), F.add_(F.pow_(x, 8), x))
        for y in range(8):
            lhs = F.add_(F.pow_(y, 8), y)
            if lhs == rhs:
                pts.append((x, y))
    pts.append(INF)
    return pts


def suzuki_monomials(r: int):
    """Spanning monomials x^i y^j with pole order 8i+10j <= r and j < 8."""
    mons = []
    for j in range(8):
        i = 0
        while 8 * i + 10 * j <= r:
            mons.append((i, j))
            i += 1
    return mons


def klein_points(F: GF):
    """Klein quartic X^3 Y + Y^3 Z + Z^3 X = 0 over F_8, projective points."""
    if F.q != 8:
        raise ValueError("Klein model used here is over F_8")
    pts = []
    seen = set()
    for X in range(8):
        for Y in range(8):
            for Z in range(8):
                if X == 0 and Y == 0 and Z == 0:
                    continue
                val = F.add_(
                    F.add_(F.mul_(F.pow_(X, 3), Y), F.mul_(F.pow_(Y, 3), Z)),
                    F.mul_(F.pow_(Z, 3), X),
                )
                if val != 0:
                    continue
                # normalize projective representative: first nonzero coord = 1
                coords = [X, Y, Z]
                for c in coords:
                    if c != 0:
                        inv = F.inv[c]
                        key = tuple(F.mul_(t, inv) for t in coords)
                        break
                if key not in seen:
                    seen.add(key)
                    pts.append(key)
    return pts


def klein_affine_xy(F: GF, pt):
    X, Y, Z = pt
    if Z == 0:
        return None
    inv = F.inv[Z]
    return F.mul_(X, inv), F.mul_(Y, inv)


def norm_trace_points(F: GF, q: int, r: int):
    """Norm-trace curve Tr_{F_{q^r}/F_q}(y) = Norm(x) over F_{q^r}."""
    if F.q != q ** r:
        raise ValueError("norm-trace field mismatch")
    # Norm exponent (q^r - 1)/(q - 1)
    nexp = (q ** r - 1) // (q - 1)
    pts = []
    for x in range(F.q):
        rhs = F.pow_(x, nexp)  # lands in F_q subset, encoded in F
        for y in range(F.q):
            # trace F_{q^r} -> F_q
            acc = 0
            t = y
            for _ in range(r):
                acc = F.add_(acc, t)
                t = F.pow_(t, q)
            if acc == rhs:
                pts.append((x, y))
    pts.append(INF)
    return pts


def norm_trace_basis(q: int, r: int, m: int):
    """Spanning monomials for L(m P_infty): i < (q^r-1)/(q-1), i q^{r-1} + j c <= m."""
    c = (q ** r - 1) // (q - 1)
    qr1 = q ** (r - 1)
    basis = []
    j = 0
    while j * c <= m:
        i = 0
        while i < c and i * qr1 + j * c <= m:
            basis.append((i, j))
            i += 1
        j += 1
    return basis


def gs_hermitian_level_points(F: GF, q: int):
    """GS first tower, level 2 = Hermitian, over F_{q^2}."""
    return hermitian_points(F, q)


def gs_level3_points(F: GF, q: int):
    """First Garcia-Stichtenoth tower, level 3, over F_{q^2}.

    z2^q + z2 = x1^{q+1}
    z3^q + z3 = x2^{q+1}    with x2 = z2 / x1   (when x1 != 0)
    Standard recursion: z_{i+1}^q + z_{i+1} = x_i^{q+1}, x_i = z_i / x_{i-1}.
    We enumerate affine solutions with all coordinates in F_{q^2}, plus a
    placeholder for points at infinity counted separately by the known formula
    only after affine enumeration; callers should treat the returned list as
    affine rational points of this model.
    """
    pts = []
    for x1 in range(F.q):
        rhs2 = F.pow_(x1, q + 1)
        z2s = [z for z in range(F.q) if F.add_(F.pow_(z, q), z) == rhs2]
        for z2 in z2s:
            if x1 == 0:
                # x2 = z2 / x1 is undefined in this affine chart; skip the
                # ramified chart and record nothing here. Affine points with
                # x1=0 are recovered from the known point-count check if needed.
                continue
            x2 = F.mul_(z2, F.inv[x1])
            rhs3 = F.pow_(x2, q + 1)
            for z3 in range(F.q):
                if F.add_(F.pow_(z3, q), z3) == rhs3:
                    pts.append((x1, z2, z3))
    return pts


def hermitian_variety_points(F: GF, q: int, nvars: int):
    """Projective Hermitian hypersurface sum_{i=0}^{nvars-1} x_i^{q+1} = 0 over F_{q^2}."""
    pts = []
    seen = set()
    # iterate all nonzero vectors, normalize
    from itertools import product

    for coords in product(range(F.q), repeat=nvars):
        if all(c == 0 for c in coords):
            continue
        s = 0
        for c in coords:
            s = F.add_(s, F.pow_(c, q + 1))
        if s != 0:
            continue
        key = None
        for c in coords:
            if c != 0:
                inv = F.inv[c]
                key = tuple(F.mul_(t, inv) for t in coords)
                break
        if key not in seen:
            seen.add(key)
            pts.append(key)
    return pts


def grassmannian_2_points(F: GF, n: int):
    """Points of Gr(2, n) over F: 2-dimensional subspaces of F^n.

    Represent each subspace by the RREF 2 x n matrix, flattened.
    """
    q = F.q
    points = []
    # choose two pivot columns i < j
    for i in range(n):
        for j in range(i + 1, n):
            free = [c for c in range(n) if c != i and c != j]
            # free entries: row0 on columns > i except j; row1 on columns > j
            # Standard RREF:
            # row0: pivot at i, 0 at j, free elsewhere after i except pivots
            # row1: 0 at i, pivot at j, free after j
            row0_free_cols = [c for c in range(n) if c > i and c != j]
            row1_free_cols = [c for c in range(n) if c > j]
            from itertools import product

            for vals0 in product(range(q), repeat=len(row0_free_cols)):
                for vals1 in product(range(q), repeat=len(row1_free_cols)):
                    M = [[0] * n for _ in range(2)]
                    M[0][i] = 1
                    M[1][j] = 1
                    for c, v in zip(row0_free_cols, vals0):
                        M[0][c] = v
                    for c, v in zip(row1_free_cols, vals1):
                        M[1][c] = v
                    points.append(tuple(M[0] + M[1]))
    return points


def riemann_roch_dim(deg: int, genus: int) -> int:
    if deg < 0:
        return 0
    if deg >= 2 * genus - 1:
        return deg - genus + 1
    # lower bound only
    return max(deg - genus + 1, 0)
