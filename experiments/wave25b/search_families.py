#!/usr/bin/env python3
"""Finite-geometry / quadratic / RM / bent family search for mod-6 weak-OR.

Each run is capped at 180 seconds. Prints FAMILY lines and CAPTURE lines.
"""
from __future__ import annotations

import itertools
import random
import sys
import time
from math import comb

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Minisat22

T0 = time.time()
CAP = 175.0
random.seed(25_02_2026)


def timed_out() -> bool:
    return time.time() - T0 > CAP


def popcnt(x: int) -> int:
    return x.bit_count()


def anf_eval(coeff: dict[int, int], x: int, mod: int) -> int:
    s = 0
    # enumerate submasks of x that appear in coeff; for dense, walk submasks
    m = x
    while True:
        c = coeff.get(m, 0)
        if c:
            s += c
        if m == 0:
            break
        m = (m - 1) & x
    return s % mod


def cube_bad(n: int, q: dict[int, int], f: dict[int, int]) -> int | None:
    for x in range(1, 1 << n):
        if anf_eval(q, x, 2) == 0 and anf_eval(f, x, 3) == 0:
            return x
    return None


def zeros_of(n: int, q: dict[int, int]) -> list[int]:
    z = [0]
    for x in range(1, 1 << n):
        if anf_eval(q, x, 2) == 0:
            z.append(x)
    return z


def monomials(n: int, d: int) -> list[int]:
    out = []
    for k in range(1, d + 1):
        for comb_bits in itertools.combinations(range(n), k):
            m = 0
            for b in comb_bits:
                m |= 1 << b
            out.append(m)
    return out


def separator_degree_at_most(n: int, zeros: list[int], k: int) -> bool:
    """True iff the origin indicator on `zeros` lies in the F3-span of
    monomials of degree <= k (constant allowed)."""
    mons = [0] + monomials(n, k)  # include constant
    # Gaussian elimination over F3. Rows = points of zeros.
    # Matrix is |zeros| x |mons|.
    cols = len(mons)
    rows = []
    for x in zeros:
        row = [0] * cols
        for j, m in enumerate(mons):
            if m & ~x == 0:
                row[j] = 1
        target = 1 if x == 0 else 0
        rows.append(row + [target])
    # eliminate
    r = 0
    pivots = [-1] * cols
    for c in range(cols):
        piv = None
        for i in range(r, len(rows)):
            if rows[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = 1 if rows[r][c] == 1 else 2  # inverse in F3
        for j in range(c, cols + 1):
            rows[r][j] = (rows[r][j] * inv) % 3
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                factor = rows[i][c]
                for j in range(c, cols + 1):
                    rows[i][j] = (rows[i][j] - factor * rows[r][j]) % 3
        pivots[c] = r
        r += 1
        if r == len(rows):
            break
    for i in range(len(rows)):
        if all(v % 3 == 0 for v in rows[i][:cols]) and rows[i][cols] % 3:
            return False
    return True


def origin_degree(n: int, zeros: list[int], kmax: int) -> int:
    for k in range(0, kmax + 1):
        if separator_degree_at_most(n, zeros, k):
            return k
    return kmax + 1


def sat_exists_F(n: int, zeros: list[int], d: int, timeout_s: float = 20.0) -> dict[int, int] | None:
    """Find F of degree <= d over F3, F(0)=0, F(x)!=0 on zeros\{0}."""
    mons = monomials(n, d)
    pool = IDPool()
    # two bits per ternary coeff: lo, hi representing 0,1,2 with禁止 3.
    lo = {m: pool.id(("lo", m)) for m in mons}
    hi = {m: pool.id(("hi", m)) for m in mons}
    cnf = CNF()
    for m in mons:
        # not both hi and ... allow 0,1,2: forbid hi&lo? encode:
        # val = lo + 2*hi, forbid val=3 i.e. lo&hi.
        cnf.append([-lo[m], -hi[m]])

    def add_nonzero(x: int) -> None:
        # sum of selected coeffs ≢ 0 mod 3
        involved = [m for m in mons if m & ~x == 0]
        # DP automata for sum mod 3, value in {1,2} at end
        # state s after i terms: vars st[i][s]
        st = [[pool.id(("st", x, i, s)) for s in range(3)] for i in range(len(involved) + 1)]
        cnf.append([st[0][0]])
        cnf.append([-st[0][1]])
        cnf.append([-st[0][2]])
        for i, m in enumerate(involved):
            for s in range(3):
                # coeff 0: lo=0,hi=0 -> stay
                # coeff 1: lo=1,hi=0 -> s+1
                # coeff 2: lo=0,hi=1 -> s+2
                # from st[i][s]:
                # if coeff0: st[i+1][s]
                # Use implications carefully via exhaustive encoding of (s, coeff)
                pass
            # Encode transition with auxiliary: for each s, the next state is determined
            for s in range(3):
                # st[i][s] & ~lo & ~hi -> st[i+1][s]
                cnf.append([-st[i][s], lo[m], hi[m], st[i + 1][s]])
                # st[i][s] & lo & ~hi -> st[i+1][s+1]
                cnf.append([-st[i][s], -lo[m], hi[m], st[i + 1][(s + 1) % 3]])
                # st[i][s] & ~lo & hi -> st[i+1][s+2]
                cnf.append([-st[i][s], lo[m], -hi[m], st[i + 1][(s + 2) % 3]])
        # exactly one state at each layer
        for i in range(len(involved) + 1):
            cnf.append(st[i])
            for a, b in itertools.combinations(range(3), 2):
                cnf.append([-st[i][a], -st[i][b]])
        last = len(involved)
        cnf.append([-st[last][0]])  # nonzero

    for x in zeros:
        if x:
            add_nonzero(x)

    solver = Minisat22(bootstrap_with=cnf.clauses)
    # MiniSat has no timeout easily; rely on instance size
    sat = solver.solve()
    if not sat:
        solver.delete()
        return None
    model = set(solver.get_model())
    solver.delete()
    F = {}
    for m in mons:
        val = (1 if lo[m] in model else 0) + (2 if hi[m] in model else 0)
        if val:
            F[m] = val
    return F


# ---------- family constructors ----------

def q_from_terms(terms: list[tuple[int, int]]) -> dict[int, int]:
    q: dict[int, int] = {}
    for mask, c in terms:
        q[mask] = q.get(mask, 0) ^ (c & 1)
        if q[mask] == 0:
            del q[mask]
    return q


def bent_matching(n: int) -> dict[int, int]:
    q = {}
    for i in range(0, n - 1, 2):
        q[(1 << i) | (1 << (i + 1))] = 1
    return q


def complete_quad(n: int) -> dict[int, int]:
    q = {}
    for i in range(n):
        for j in range(i + 1, n):
            q[(1 << i) | (1 << j)] = 1
    return q


def cycle_quad(n: int) -> dict[int, int]:
    q = {}
    for i in range(n):
        q[(1 << i) | (1 << ((i + 1) % n))] = 1
    return q


def path_quad(n: int) -> dict[int, int]:
    q = {}
    for i in range(n - 1):
        q[(1 << i) | (1 << (i + 1))] = 1
    return q


def maiorana_mcfarland(m: int) -> dict[int, int]:
    """Standard MM bent on 2m bits: sum_i x_i y_i. Degree 2."""
    q = {}
    for i in range(m):
        q[(1 << i) | (1 << (m + i))] = 1
    return q


def trace_quad_f2m(m: int) -> dict[int, int]:
    """Identify bits with a polynomial basis of F_{2^m}; quadratic trace form
    Tr(x * x^{2}) = Tr(x^3) is F2-linear, so use Tr(x^{2^k+1}) style pairings.
    Here: bits as coordinates, Tr(uv) with u = first ceil(m/2) wait.
    Simpler stand-in used in finite geometry: the symplectic form on F_2^{2t}.
    """
    return maiorana_mcfarland(m)


def rm_product_linear(n: int, r: int) -> dict[int, int]:
    """Product of r distinct coordinate linear forms x_0 ... x_{r-1}: RM min-weight style."""
    mask = (1 << r) - 1
    return {mask: 1}


def rm_simplex_parity_product(n: int) -> dict[int, int]:
    """q = x0 * (x0+x1+...+x_{n-1}) as ANF: x0 + sum_{j>=1} x0 xj. Degree 2."""
    q = {1: 1}
    for j in range(1, n):
        q[1 | (1 << j)] = 1
    return q


def cubic_disjoint_triples(n_triples: int) -> dict[int, int]:
    q = {}
    for t in range(n_triples):
        a, b, c = 3 * t, 3 * t + 1, 3 * t + 2
        q[(1 << a) | (1 << b) | (1 << c)] = 1
        # linear + quadratic within the triple, matching-style lift
        for i in (a, b, c):
            q[1 << i] = q.get(1 << i, 0) ^ 1
        for i, j in ((a, b), (a, c), (b, c)):
            mask = (1 << i) | (1 << j)
            q[mask] = q.get(mask, 0) ^ 1
    return {m: c for m, c in q.items() if c}


def triangle_parity_k(v: int) -> tuple[int, dict[int, int]]:
    """N = C(v,2) edge bits of K_v; q = number of triangles mod 2."""
    edges = [(i, j) for i in range(v) for j in range(i + 1, v)]
    idx = {e: k for k, e in enumerate(edges)}
    n = len(edges)
    q: dict[int, int] = {}
    for a, b, c in itertools.combinations(range(v), 3):
        mask = (1 << idx[(a, b)]) | (1 << idx[(a, c)]) | (1 << idx[(b, c)])
        q[mask] = q.get(mask, 0) ^ 1
    return n, {m: c for m, c in q.items() if c}


def projective_sum_zero_anf_not_single():
    return None


def random_quad(n: int, p: float = 0.5) -> dict[int, int]:
    q = {}
    for i in range(n):
        if random.random() < p:
            q[1 << i] = 1
        for j in range(i + 1, n):
            if random.random() < p:
                q[(1 << i) | (1 << j)] = 1
    return q


def grid_rowcol_quad(r: int, c: int) -> dict[int, int]:
    """N=r*c bits on a grid. q = sum of row-pair products plus column-pair products? degree 2."""
    n = r * c
    q = {}
    def bit(i, j):
        return i * c + j
    for i in range(r):
        for j1 in range(c):
            for j2 in range(j1 + 1, c):
                q[(1 << bit(i, j1)) | (1 << bit(i, j2))] = 1
    for j in range(c):
        for i1 in range(r):
            for i2 in range(i1 + 1, r):
                mask = (1 << bit(i1, j)) | (1 << bit(i2, j))
                q[mask] = q.get(mask, 0) ^ 1
    return {m: v for m, v in q.items() if v}


def try_family(name: str, n: int, q: dict[int, int], dF: int, use_sat: bool = True) -> None:
    if timed_out():
        return
    degq = max((popcnt(m) for m in q), default=0)
    # For n<=14 compute origin degree; for larger only SAT/cube if |Z| manageable
    zeros = None
    odeg = None
    if n <= 14:
        zeros = zeros_of(n, q)
        odeg = origin_degree(n, zeros, min(n, 2 * dF + 2))
        print(f"FAMILY {name} N={n} degQ={degq} zeros={len(zeros)} originDeg={odeg} dF={dF}")
        if odeg > 2 * dF:
            print(f"REJECT {name} N={n} separator degree {odeg} > 2*dF={2*dF}")
            return
    elif n <= 18:
        zeros = zeros_of(n, q)
        print(f"FAMILY {name} N={n} degQ={degq} zeros={len(zeros)} dF={dF}")
    else:
        print(f"FAMILY {name} N={n} degQ={degq} (skip zero enum)")
        return

    if not use_sat:
        return
    F = sat_exists_F(n, zeros, dF)
    if F is None:
        print(f"NO_F {name} N={n} dF={dF}")
        return
    bad = cube_bad(n, q, F)
    d = max(degq, dF)
    if bad is None:
        print(f"CAPTURE {name} N={n} d={d} degQ={degq} degF={dF} N_gt_d2={n > d*d}")
    else:
        print(f"SAT_BUG {name} witness={bad}")


def search_quadratic_small():
    print("== quadratic / bent / MM / trace / RM quadratic ==")
    families = []
    for n in range(6, 15):
        families.append((f"bent_matching", n, bent_matching(n)))
        families.append((f"complete_quad", n, complete_quad(n)))
        families.append((f"cycle_quad", n, cycle_quad(n)))
        families.append((f"path_quad", n, path_quad(n)))
        families.append((f"rm_simplex", n, rm_simplex_parity_product(n)))
        if n % 2 == 0:
            families.append((f"MM_bent", n, maiorana_mcfarland(n // 2)))
            families.append((f"trace_symplectic", n, trace_quad_f2m(n // 2)))
    for r, c in ((3, 3), (3, 4), (2, 5), (4, 3)):
        families.append((f"grid_{r}x{c}", r * c, grid_rowcol_quad(r, c)))
    for name, n, q in families:
        if timed_out():
            print("TIMEOUT quadratic block")
            return
        # try dF = 2,3,4 successively up to the quadratic cap
        for dF in (2, 3, 4):
            if timed_out():
                return
            try_family(name, n, q, dF)


def search_cubic_small():
    print("== cubic disjoint triples / triangle parity ==")
    for t in range(2, 6):
        if timed_out():
            return
        n = 3 * t
        q = cubic_disjoint_triples(t)
        try_family(f"triples_{t}", n, q, 3)
    for v in (5, 6, 7):
        if timed_out():
            return
        n, q = triangle_parity_k(v)
        if n <= 18:
            try_family(f"triangles_K{v}", n, q, 3)
            try_family(f"triangles_K{v}", n, q, 4)


def search_rm_products():
    print("== RM product-of-linear / low-weight codewords ==")
    for n in range(6, 15):
        for r in (2, 3, 4):
            if r <= n and not timed_out():
                try_family(f"rm_and_r{r}", n, rm_product_linear(n, r), max(2, r))


def random_quad_probe():
    print("== random quadratic probe ==")
    hits = 0
    for n in (10, 12, 14):
        for trial in range(12):
            if timed_out():
                print("TIMEOUT random quad")
                return
            q = random_quad(n, 0.4)
            zeros = zeros_of(n, q)
            odeg = origin_degree(n, zeros, 8)
            print(f"RANDQUAD N={n} trial={trial} zeros={len(zeros)} originDeg={odeg}")
            if odeg <= 4:
                F = sat_exists_F(n, zeros, 2)
                if F and cube_bad(n, q, F) is None:
                    hits += 1
                    print(f"CAPTURE randquad N={n} d=2")
    print(f"RANDQUAD_HITS {hits}")


def main():
    print("wave25b family search start")
    search_quadratic_small()
    if not timed_out():
        search_cubic_small()
    if not timed_out():
        search_rm_products()
    if not timed_out():
        random_quad_probe()
    print(f"DONE elapsed={time.time()-T0:.1f}s")


if __name__ == "__main__":
    main()
