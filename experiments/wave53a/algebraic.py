"""Algebraic and CRT matching-vector constructions over Z/6Z."""

from __future__ import annotations

import itertools
import math
import random
from typing import Callable

from common import CANONICAL_S, check_mv, family_sset, ip


def _binom(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return math.comb(n, k)


def lucas_digit_poly_exists() -> None:
    return None


def bbr_symmetric_values(n: int, d2: int, d3: int) -> dict:
    """Classical BBR covering: f_p vanishes iff weight ≡ 0 mod p^{e}.

    Here d2 = 2^{e2}-? We use the repository convention: a degree-(p^e - 1)
    polynomial detects weight mod p^e. For a control we take the smallest
    e2, e3 with 2^{e2} * 3^{e3} > n.
    """
    # Use modulus 2^{e2} and 3^{e3}.
    e2 = 0
    while (1 << e2) <= n:
        e2 += 1
        if (1 << e2) > n:
            break
    # Search small exponents.
    best = None
    for a in range(1, 8):
        for b in range(1, 6):
            mod = (1 << a) * (3 ** b)
            if mod <= n:
                continue
            deg2 = (1 << a) - 1
            deg3 = (3 ** b) - 1
            deg = max(deg2, deg3)
            rec = {"n": n, "e2": a, "e3": b, "deg2": deg2, "deg3": deg3, "deg": deg, "mod": mod}
            if best is None or deg < best["deg"] or (deg == best["deg"] and mod < best["mod"]):
                best = rec
    # Verify the covering claim on every weight, using the existence of
    # detecting polynomials rather than expanding them: weight w in 1..n is
    # detected if w ≢ 0 mod 2^{e2} or w ≢ 0 mod 3^{e3}. Since 2^{e2} 3^{e3} > n,
    # the only weight in 0..n divisible by both is 0.
    assert best is not None
    escapes = []
    for w in range(1, n + 1):
        hit2 = (w % (1 << best["e2"])) != 0
        hit3 = (w % (3 ** best["e3"])) != 0
        if not hit2 and not hit3:
            escapes.append(w)
    best["escapes"] = escapes
    best["covers"] = not escapes
    best["sqrt_n"] = math.sqrt(n)
    best["deg_over_sqrt"] = best["deg"] / math.sqrt(n)
    return best


def elementary_mod_p(weight: int, p: int, e: int) -> int:
    """Return 0 iff weight ≡ 0 mod p^e, using the product of low base-p digits.

    The actual polynomial has degree p^e - 1; this function only evaluates the
    Boolean predicate used by the BBR cover.
    """
    w = weight
    for _ in range(e):
        if w % p:
            return 1
        w //= p
    return 0


def crt_combine_bbr(n: int) -> dict:
    rec = bbr_symmetric_values(n, 0, 0)
    # Explicit values of a CRT combination on the Boolean cube, sampled by weight.
    # P ≡ 0 mod 2 when f2=0, etc. We record the induced nonzero residue set.
    residues = set()
    for w in range(1, n + 1):
        f2 = 0 if (w % (1 << rec["e2"])) == 0 else 1
        f3 = 0 if (w % (3 ** rec["e3"])) == 0 else 1
        # Lift: need P ≡ f2 mod 2 and P ≡ f3 mod 3. One solution is
        # P = 3*f2 + 4*f3, since 3≡1 mod 2, 4≡1 mod 3.
        p = (3 * f2 + 4 * f3) % 6
        residues.add(p)
        if p == 0:
            rec.setdefault("zero_weights", []).append(w)
    rec["nonzero_residues"] = sorted(residues)
    rec["canonical_subset"] = set(residues) <= set(CANONICAL_S) | {0}
    return rec


def veronese_boolean(h: int, deg: int):
    subsets = [()]
    for r in range(1, deg + 1):
        subsets.extend(itertools.combinations(range(h), r))
    return subsets


def mv_from_or_poly(h: int, eval_p: Callable[[tuple[int, ...]], int], deg: int) -> dict:
    """Grolmusz/Dvir linearization: size 2^h, dimension = # monomials of deg <= d.

    u_a = Veronese(a), v_b = coefficients of x |-> P( (b-x)^2 ) on {0,1}^h.
    For Boolean inputs, (b_i - x_i)^2 = b_i + x_i - 2 b_i x_i, and the resulting
    function of x is multilinear of degree <= deg(P).
    """
    mons = veronese_boolean(h, deg)
    index = {m: i for i, m in enumerate(mons)}
    dim = len(mons)
    points = list(itertools.product([0, 1], repeat=h))
    U, V = [], []
    for a in points:
        u = [0] * dim
        for m, i in index.items():
            val = 1
            for t in m:
                val *= a[t]
            u[i] = val % 6
        U.append(u)
    # Build coefficient vectors by evaluating on the Boolean cube and solving
    # the multilinear interpolant over the integers, then reducing mod 6.
    # For each b, g_b(x) = P( ((b-x)^2) ).
    for b in points:
        values = {}
        for x in points:
            arg = tuple(((b[i] - x[i]) ** 2) for i in range(h))
            # (b-x)^2 is 0/1, so it is a Boolean point.
            values[x] = eval_p(arg) % 6
        # Multilinear interpolation: coeff of monomial m is
        # sum_{x <= m} (-1)^{|m|-|x|} g(x), but only if g is integer-valued
        # and we work over Z then reduce. Use inclusion of subsets of the
        # support of m.
        coeff = [0] * dim
        for m, i in index.items():
            acc = 0
            support = list(m)
            for r in range(len(support) + 1):
                for sub in itertools.combinations(support, r):
                    x = [0] * h
                    for t in sub:
                        x[t] = 1
                    sign = -1 if (len(support) - r) % 2 else 1
                    acc += sign * values[tuple(x)]
            coeff[i] = acc % 6
        V.append(coeff)
    ok, msg = check_mv(U, V)
    return {
        "name": f"grolmusz_veronese_h{h}_d{deg}",
        "h": h,
        "deg": deg,
        "m": dim,
        "M": len(U),
        "verified": ok,
        "message": msg,
        "S": sorted(family_sset(U, V)) if ok else [],
        "alphabet": sorted({c for row in U + V for c in row}),
        "u": U,
        "v": V,
    }


def make_bbr_evaluator(n: int):
    rec = bbr_symmetric_values(n, 0, 0)

    def ev(x: tuple[int, ...]) -> int:
        w = sum(x)
        f2 = 0 if (w % (1 << rec["e2"])) == 0 else 1
        f3 = 0 if (w % (3 ** rec["e3"])) == 0 else 1
        return (3 * f2 + 4 * f3) % 6

    return ev, rec


def search_mod2_family(n: int, restarts: int = 40, seed: int = 1) -> dict:
    rng = random.Random(seed)
    best_U, best_V = [], []
    for _ in range(restarts):
        U, V = [], []
        for _t in range(40 * n * n):
            u = [rng.randrange(2) for _ in range(n)]
            v = [rng.randrange(2) for _ in range(n)]
            if u == [0] * n or v == [0] * n:
                continue
            if sum(a * b for a, b in zip(u, v)) % 2 != 0:
                continue
            if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
                continue
            if any(sum(a * b for a, b in zip(u, vv)) % 2 == 0 for vv in V):
                continue
            if any(sum(a * b for a, b in zip(uu, v)) % 2 == 0 for uu in U):
                continue
            U.append(u)
            V.append(v)
        if len(U) > len(best_U):
            best_U, best_V = U, V
    return {"modulus": 2, "n": n, "M": len(best_U), "u": best_U, "v": best_V}


def search_mod3_family(n: int, restarts: int = 40, seed: int = 2) -> dict:
    rng = random.Random(seed)
    best_U, best_V = [], []
    for _ in range(restarts):
        U, V = [], []
        for _t in range(40 * n * n):
            u = [rng.randrange(3) for _ in range(n)]
            v = [rng.randrange(3) for _ in range(n)]
            if u == [0] * n or v == [0] * n:
                continue
            if sum(a * b for a, b in zip(u, v)) % 3 != 0:
                continue
            if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
                continue
            if any(sum(a * b for a, b in zip(u, vv)) % 3 == 0 for vv in V):
                continue
            if any(sum(a * b for a, b in zip(uu, v)) % 3 == 0 for uu in U):
                continue
            U.append(u)
            V.append(v)
        if len(U) > len(best_U):
            best_U, best_V = U, V
    return {"modulus": 3, "n": n, "M": len(best_U), "u": best_U, "v": best_V}


def crt_lift_coord(a2: int, a3: int) -> int:
    for x in range(6):
        if x % 2 == a2 % 2 and x % 3 == a3 % 3:
            return x
    raise RuntimeError("crt")


def crt_product_family(n: int) -> dict:
    """Product of a mod-2 MV family and a mod-3 MV family, lifted by CRT.

    Size multiplies, dimension stays n. Both prime-modulus factors are small.
    """
    f2 = search_mod2_family(n)
    f3 = search_mod3_family(n)
    U, V = [], []
    for u2, v2 in zip(f2["u"], f2["v"]):
        for u3, v3 in zip(f3["u"], f3["v"]):
            u = [crt_lift_coord(a, b) for a, b in zip(u2, u3)]
            v = [crt_lift_coord(a, b) for a, b in zip(v2, v3)]
            U.append(u)
            V.append(v)
    # Distinctness can fail if two CRT lifts collide; drop duplicates greedily.
    UU, VV = [], []
    seen_u, seen_v = set(), set()
    for u, v in zip(U, V):
        tu, tv = tuple(u), tuple(v)
        if tu in seen_u or tv in seen_v:
            continue
        # Check compatibility with kept pairs.
        if any(ip(u, vv) == 0 for vv in VV) or any(ip(uu, v) == 0 for uu in UU):
            continue
        if ip(u, v) != 0:
            continue
        UU.append(u)
        VV.append(v)
        seen_u.add(tu)
        seen_v.add(tv)
    ok, msg = check_mv(UU, VV) if UU else (False, "empty")
    return {
        "name": f"crt_product_n{n}",
        "n": n,
        "m": n,
        "mod2_M": f2["M"],
        "mod3_M": f3["M"],
        "product_raw": f2["M"] * f3["M"],
        "M": len(UU),
        "verified": ok,
        "message": msg,
        "S": sorted(family_sset(UU, VV)) if ok else [],
        "u": UU,
        "v": VV,
    }


def hadamard_pm1(n: int):
    """Sylvester Hadamard if n is a power of 2."""
    if n & (n - 1):
        return None
    H = [[1]]
    while len(H) < n:
        H = [row + row for row in H] + [row + [-x for x in row] for row in H]
    return H


def hadamard_attempt(n: int) -> dict:
    H = hadamard_pm1(n)
    if H is None:
        return {"name": f"hadamard_n{n}", "ok": False, "reason": "n not a power of 2"}
    # Map +1 -> 1, -1 -> 5. Diagonal inner product is n * 1 = n mod 6.
    U = [[1 if x == 1 else 5 for x in row] for row in H]
    V = [row[:] for row in U]
    diag = [ip(U[i], V[i]) for i in range(n)]
    off = set()
    zeros = 0
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            val = ip(U[i], V[j])
            off.add(val)
            if val == 0:
                zeros += 1
    return {
        "name": f"hadamard_n{n}",
        "diag": sorted(set(diag)),
        "off_residues": sorted(off),
        "off_zeros": zeros,
        "matching": zeros == 0 and all(d == 0 for d in diag),
        "reason": "Hadamard rows are orthogonal, so off-diagonal inner products vanish",
    }


def conference_attempt(n: int) -> dict:
    """Paley conference matrix for n = q+1 with q prime ≡ 1 mod 4, small cases."""
    # Use the order-6 conference matrix (Paley of order 5).
    if n != 6:
        return {"name": f"conference_n{n}", "skipped": True}
    # C_6 from Paley: standard conference of order 6.
    C = [
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, -1, -1, 1],
        [1, 1, 0, 1, -1, -1],
        [1, -1, 1, 0, 1, -1],
        [1, -1, -1, 1, 0, 1],
        [1, 1, -1, -1, 1, 0],
    ]
    U = [[(0 if x == 0 else (1 if x == 1 else 5)) for x in row] for row in C]
    V = [row[:] for row in U]
    diag = [ip(U[i], V[i]) for i in range(n)]
    zeros = 0
    off = set()
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            val = ip(U[i], V[j])
            off.add(val)
            zeros += val == 0
    return {
        "name": "conference_n6",
        "diag": diag,
        "off_residues": sorted(off),
        "off_zeros": zeros,
        "matching": zeros == 0 and all(d == 0 for d in diag),
        "reason": "conference rows satisfy C C^T = (n-1)I, so distinct rows are orthogonal",
    }


def skew_isotropic_search(n: int, trials: int = 200, seed: int = 3) -> dict:
    """Try v = A u for a random skew matrix A over Z/6Z, keeping isotropic u."""
    rng = random.Random(seed)
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            A[i][j] = rng.randrange(6)
            A[j][i] = (-A[i][j]) % 6
    U, V = [], []
    for _ in range(trials * n * n):
        u = [rng.randrange(6) for _ in range(n)]
        if u == [0] * n:
            continue
        v = [sum(A[i][j] * u[j] for j in range(n)) % 6 for i in range(n)]
        if v == [0] * n:
            continue
        if ip(u, v) != 0:
            continue
        if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
            continue
        if any(ip(u, vv) == 0 for vv in V) or any(ip(uu, v) == 0 for uu in U):
            continue
        U.append(u)
        V.append(v)
    ok, msg = check_mv(U, V) if U else (False, "empty")
    return {
        "name": f"skew_n{n}",
        "m": n,
        "M": len(U),
        "verified": ok,
        "message": msg,
        "u": U,
        "v": V,
        "S": sorted(family_sset(U, V)) if ok else [],
    }


def ternary_cube_min_degree(h: int, max_deg: int | None = None) -> dict:
    """Search low-degree Z/6Z polynomials vanishing only at 0 on {0,1,2}^h.

    Monomials use exponents in {0,1,2,3,4,5} but evaluation uses raw powers.
    Exhaustive coefficient search is impossible, so the routine checks explicit
    constructions and a random sample.
    """
    points = list(itertools.product([0, 1, 2], repeat=h))

    def eval_poly(terms, x):
        acc = 0
        for coeff, exps in terms:
            val = coeff
            for i, e in enumerate(exps):
                if e:
                    val *= x[i] ** e
            acc += val
        return acc % 6

    constructions = []
    # Coordinate sum.
    terms = [(1, tuple(1 if i == k else 0 for i in range(h))) for k in range(h)]
    constructions.append(("sum", 1, terms))
    # Product of coordinates, degree h.
    constructions.append(("prod", h, [(1, tuple(1 for _ in range(h)))]))
    # CRT combination of mod-2 support of odd digits and mod-3 origin polynomial.
    # f2 = OR of (x_i mod 2): on {0,1,2}, x mod 2 is 0 for 0 and 2.
    # Represented over Z/6 by 3 * (1 - prod (1 - (x_i mod 2))) but x_i mod 2 is
    # not a polynomial. Use x_i^2 * (something)? 1^2=1, 2^2=4≡0 mod 2, 0^2=0.
    # x_i^2 mod 2 equals 1 iff x_i odd. A mod-2 detector of any odd coordinate
    # still needs high degree if built from those bits.
    # Explicit degree-2h candidate: prod_i (1 - x_i^2) vanishes? 
    # x=0: 1; x=1: 1-1=0; x=2: 1-4= -3 ≡ 3 ≢ 0 mod 6. Not an origin detector.
    terms = []
    # Build prod_i (x_i) is zero too often.
    # Origin detector over F3 lifted: 4 * prod_i (1 - x_i^2) mod 3 ... evaluate directly.
    def f3_origin(x):
        # Over F3, 1 - x^2 is 1 at 0 and 0 at 1,2. Product is 1 only at origin.
        p = 1
        for xi in x:
            p *= (1 - (xi % 3) ** 2) % 3
        return p % 3

    # Check degrees of explicit detectors by evaluation only.
    zeros_f3 = [x for x in points if f3_origin(x) == 0]
    constructions_eval = {
        "f3_origin_zeros": len(zeros_f3),
        "f3_origin_only_nonzero_at_0": zeros_f3 == [tuple([0] * h)] or (
            f3_origin(tuple([0] * h)) != 0 and all(f3_origin(x) == 0 for x in points if any(x))
        ),
        "f3_degree_bound": 2 * h,
    }

    # Random low-degree search.
    rng = random.Random(10 + h)
    found = None
    deg_cap = max_deg if max_deg is not None else min(2 * h, 6)
    mons = []
    for deg in range(0, deg_cap + 1):
        for exps in itertools.product(range(deg + 1), repeat=h):
            if sum(exps) == deg:
                mons.append(exps)
        # sample random combinations of monomials of degree <= deg
        level = [m for m in itertools.product(range(4), repeat=h) if sum(m) <= deg]
        for _ in range(80):
            terms = [(rng.randrange(6), m) for m in level if rng.random() < 0.35]
            if not terms:
                continue
            if eval_poly(terms, tuple([0] * h)) != 0:
                continue
            if all(eval_poly(terms, x) != 0 for x in points if any(x)):
                found = {"degree": deg, "nterms": len(terms)}
                break
        if found:
            break

    # Minimal degree of the F3 origin detector is 2h, and a Z/6 detector cannot
    # have degree below the mod-3 reduction's degree unless the mod-3 reduction
    # is not the origin detector. Record the observed random hit if any.
    return {
        "h": h,
        "domain": 3 ** h,
        "f3": constructions_eval,
        "random_hit": found,
        "linear_sum_vanishes_off_origin": any(
            eval_poly(constructions[0][2], x) == 0 for x in points if any(x)
        ),
    }


TERNARY_POLYS = {
    2: {
        "degree": 1,
        "terms": [(1, (1, 0)), (1, (0, 1))],
        "formula": "x + y",
    },
    3: {
        "degree": 3,
        "terms": [
            (2, (0, 0, 1)),
            (5, (0, 1, 1)),
            (2, (0, 2, 0)),
            (1, (1, 0, 0)),
            (1, (1, 0, 1)),
            (4, (1, 0, 2)),
            (2, (2, 0, 1)),
        ],
        "formula": "2z + 5yz + 2y^2 + x + xz + 4xz^2 + 2x^2 z",
    },
}


def eval_terms(terms, x) -> int:
    acc = 0
    for coeff, exps in terms:
        val = coeff
        for i, e in enumerate(exps):
            if e:
                val *= x[i] ** e
        acc += val
    return acc % 6


def verify_ternary_poly(h: int) -> dict:
    spec = TERNARY_POLYS[h]
    points = list(itertools.product([0, 1, 2], repeat=h))
    zeros = [x for x in points if eval_terms(spec["terms"], x) == 0]
    residues = sorted({eval_terms(spec["terms"], x) for x in points if any(x)})
    return {
        "h": h,
        "degree": spec["degree"],
        "formula": spec["formula"],
        "domain": len(points),
        "zeros": [list(z) for z in zeros],
        "only_origin": zeros == [tuple([0] * h)],
        "residues": residues,
        "f3_degree_bound": 2 * h,
        "beats_f3_degree": spec["degree"] < 2 * h,
    }


def ternary_difference(b: int, x: int) -> int:
    """Representative in {0,1,2} of (b - x) mod 3."""
    return (b - x) % 3


def mv_from_ternary_poly(h: int) -> dict:
    """Linearize a ternary origin polynomial by the Lagrange basis on the cube.

    Left vectors are point indicators. The right vector for b stores
    P(phi(b, x)) at every cube point x. The inner product recovers that value,
    which is 0 exactly when x = b. Dimension equals the family size, so this
    is a control, not an asymptotic improvement.
    """
    spec = TERNARY_POLYS[h]
    points = list(itertools.product([0, 1, 2], repeat=h))
    index = {p: i for i, p in enumerate(points)}
    dim = len(points)
    U = []
    for a in points:
        u = [0] * dim
        u[index[a]] = 1
        U.append(u)
    V = []
    for b in points:
        v = [0] * dim
        for x in points:
            phi = tuple(ternary_difference(b[i], x[i]) for i in range(h))
            v[index[x]] = eval_terms(spec["terms"], phi)
        V.append(v)
    ok, msg = check_mv(U, V)
    return {
        "name": f"ternary_lagrange_h{h}",
        "h": h,
        "deg": spec["degree"],
        "m": dim,
        "M": len(U),
        "verified": ok,
        "message": msg,
        "S": sorted(family_sset(U, V)) if ok else [],
        "alphabet": sorted({c for row in U + V for c in row}),
        "note": "dimension equals 3^h; the family is a control for non-binary evaluation",
        "u": U,
        "v": V,
    }


def mixed_alphabet_origin(a: int, b: int) -> dict:
    """Origin detection on F2^a x F3^b by CRT of coordinate detectors."""
    # A point is zero iff the binary block and the ternary block are both zero.
    # Degree is at least the prime-modulus origin degrees: a over F2 for the
    # binary block if the ternary block is zero, and 2b over F3 for the ternary
    # block if the binary block is zero.
    return {
        "a": a,
        "b": b,
        "domain": (2 ** a) * (3 ** b),
        "forced_degree_lower_bound": max(a, 2 * b),
        "reason": "restriction to the binary axis needs degree a over F2; restriction to the ternary axis needs degree 2b over F3",
    }


def tensor_family(U1, V1, U2, V2) -> dict:
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append([ (a * b) % 6 for a in u1 for b in u2 ])
            V.append([ (a * b) % 6 for a in v1 for b in v2 ])
    ok, msg = check_mv(U, V) if U else (False, "empty")
    return {"M": len(U), "m": len(U[0]) if U else 0, "verified": ok, "message": msg, "u": U, "v": V}


def direct_sum_product(U1, V1, U2, V2) -> dict:
    U, V = [], []
    for u1, v1 in zip(U1, V1):
        for u2, v2 in zip(U2, V2):
            U.append(list(u1) + list(u2))
            V.append(list(v1) + list(v2))
    ok, msg = check_mv(U, V) if U else (False, "empty")
    # Find a colliding pair if it failed.
    collision = None
    if not ok and U:
        for i in range(len(U)):
            for j in range(len(V)):
                if i != j and ip(U[i], V[j]) == 0:
                    collision = {"i": i, "j": j, "ip": 0}
                    break
            if collision:
                break
    return {
        "M": len(U),
        "m": len(U[0]) if U else 0,
        "verified": ok,
        "message": msg,
        "collision": collision,
        "u": U,
        "v": V,
    }


def signed_alphabet_greedy(n: int, alphabet, restarts: int, seed: int) -> dict:
    rng = random.Random(seed)
    best = {"M": 0, "u": [], "v": []}
    for r in range(restarts):
        U, V = [], []
        for _ in range(60 * n * n):
            u = [rng.choice(alphabet) for _ in range(n)]
            v = [rng.choice(alphabet) for _ in range(n)]
            if not any(u) or not any(v):
                continue
            if ip(u, v) != 0:
                continue
            if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
                continue
            if any(ip(u, vv) == 0 for vv in V) or any(ip(uu, v) == 0 for uu in U):
                continue
            U.append(u)
            V.append(v)
        if len(U) > best["M"]:
            ok, msg = check_mv(U, V)
            best = {"M": len(U), "u": U, "v": V, "verified": ok, "message": msg}
    best.update({
        "name": f"alphabet_{''.join(map(str, alphabet))}_n{n}",
        "n": n,
        "m": n,
        "alphabet": list(alphabet),
        "S": sorted(family_sset(best["u"], best["v"])) if best["M"] else [],
    })
    return best


def s_restricted_greedy(n: int, S, restarts: int, seed: int) -> dict:
    rng = random.Random(seed)
    S = set(S)
    best_M = 0
    best = None
    for _ in range(restarts):
        U, V = [], []
        for _t in range(80 * n * n):
            u = [rng.randrange(6) for _ in range(n)]
            v = [rng.randrange(6) for _ in range(n)]
            if not any(u) or not any(v) or ip(u, v) != 0:
                continue
            if tuple(u) in {tuple(x) for x in U} or tuple(v) in {tuple(x) for x in V}:
                continue
            good = True
            for uu, vv in zip(U, V):
                a, b = ip(u, vv), ip(uu, v)
                if a not in S or b not in S:
                    good = False
                    break
            if not good:
                continue
            U.append(u)
            V.append(v)
        if len(U) > best_M:
            ok, msg = check_mv(U, V, S)
            best_M = len(U)
            best = {"M": best_M, "u": U, "v": V, "verified": ok, "message": msg}
    best = best or {"M": 0, "u": [], "v": [], "verified": False, "message": "empty"}
    best.update({"name": f"S_{''.join(map(str, sorted(S)))}_n{n}", "n": n, "m": n, "S_target": sorted(S)})
    if best["M"]:
        best["S"] = sorted(family_sset(best["u"], best["v"]))
    return best


def intersection_dependence_witness(U, V) -> dict:
    """Test whether off-diagonal inner products are a function of a single
    intersection-size statistic. For non-binary vectors the natural statistic
    is the support intersection; record collisions where equal support
    intersections give different residues.
    """
    def supp(x):
        return frozenset(i for i, c in enumerate(x) if c)

    buckets = {}
    collisions = 0
    checked = 0
    for i, u in enumerate(U):
        for j, v in enumerate(V):
            key = len(supp(u) & supp(v))
            val = ip(u, v)
            checked += 1
            if key in buckets and buckets[key] != val:
                collisions += 1
            else:
                buckets.setdefault(key, val)
    return {
        "checked": checked,
        "support_intersection_collisions": collisions,
        "depends_only_on_support_intersection": collisions == 0,
        "bucket_values": {str(k): buckets[k] for k in sorted(buckets)},
    }
