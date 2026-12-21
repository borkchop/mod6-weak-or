"""Search for low-degree F3 partners and BBR sanity pairs.

A partner F of degree <= b satisfies F(0)=0 and F(x) != 0 on every
nonzero zero of q. Equivalently, the origin degree of Z(q) is at most 2b
when a partner of degree b exists, but the partner degree itself can be
smaller than the origin degree.
"""
from __future__ import annotations

import itertools
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENGINE = HERE / "engine"


def popcount(x: int) -> int:
    return x.bit_count()


def anf_eval_table(n: int, coeffs: dict[int, int], mod: int) -> list[int]:
    size = 1 << n
    vals = [0] * size
    for x in range(size):
        s = 0
        for mask, c in coeffs.items():
            if c and (x & mask) == mask:
                s += c
        vals[x] = s % mod
    return vals


def weight(x: int) -> int:
    return x.bit_count()


def q_parity(n: int) -> list[int]:
    return [weight(x) % 2 for x in range(1 << n)]


def q_mod(n: int, modulus: int) -> list[int]:
    return [0 if weight(x) % modulus == 0 else 1 for x in range(1 << n)]


def f_weight_mod3_is_zero(n: int) -> list[int]:
    """F = 0 iff 3 divides the weight, realised by a degree-2 polynomial?
    We only need the value table of some partner; degree is checked later.
    The standard lift: over F3, e1(x) equals weight mod 3 on Boolean inputs
    only for small weights. Direct table: 0 iff weight % 3 == 0.
    """
    return [0 if weight(x) % 3 == 0 else 1 for x in range(1 << n)]


def is_weak_pair(q: list[int], f: list[int]) -> bool:
    if q[0] or f[0]:
        return False
    for x in range(1, len(q)):
        if q[x] == 0 and f[x] == 0:
            return False
    return True


def monomials(n: int, deg: int) -> list[int]:
    return [m for m in range(1 << n) if 1 <= popcount(m) <= deg]


def partner_exists(q: list[int], n: int, deg: int) -> bool:
    """Exact F3 interpolation: F(0)=0 and F != 0 on Z(q)\\{0}.

    Enumerating values is impossible; solve by trying to hit a nonzero
    pattern is also large. Use Gaussian elimination only to test whether
    SOME degree-<=deg function vanishes on a prescribed nonempty zero set
    that includes every common zero. Here we need existence of F with
    no common zero, which is not a linear condition.

    For small n we search the origin-separator route: a partner of degree
    deg exists only if origin degree <= 2*deg is necessary? No: partner
    degree deg implies origin degree <= 2*deg, so if origin degree > 2*deg
    no partner exists. The converse is false. We therefore compute the
    exact minimal partner degree by incremental search on the value
    constraints with a SAT-free meet-in-the-middle only for tiny n, and
    otherwise report the origin-degree window.
    """
    raise NotImplementedError


def origin_degree_from_engine(n: int, family: str, seed: int, d: int) -> int:
    out = subprocess.check_output(
        [str(ENGINE), "one", str(n), family, str(seed), str(d)], text=True
    )
    line = out.strip().splitlines()[-1].split("\t")
    return int(line[6])


def symmetric_partner_degree_mod(n: int, q_mod: int, max_b: int) -> int | None:
    """For q = 0 iff weight ≡ 0 (mod q_mod), search symmetric F depending
    only on weight: F(w) in F3, F(0)=0, and F(w) != 0 whenever q_mod | w
    and w != 0. Degree is the least b such that the weight function on
    {0..n} interpolates with a polynomial of degree <= b over F3 in the
    elementary symmetric / binomial basis. We use the known BBR fact:
    the indicator that M does not divide the weight has degree M-1 over F3
    when M is a power of 3. Here we brute the value table of a candidate
    F(w) = 0 iff M | w, and compute its F3 degree by Mobius on the cube
    for small n.
    """
    best = None
    for M in range(2, n + 2):
        f = [0 if weight(x) % M == 0 else 1 for x in range(1 << n)]
        q = q_mod_table(n, q_mod)
        if not is_weak_pair(q, f):
            continue
        deg = f3_degree(f, n)
        if deg <= max_b and (best is None or deg < best):
            best = deg
    return best


def q_mod_table(n: int, modulus: int) -> list[int]:
    return q_mod(n, modulus)


def f3_degree(vals: list[int], n: int) -> int:
    a = vals[:]
    size = 1 << n
    for i in range(n):
        bit = 1 << i
        for x in range(size):
            if x & bit:
                a[x] = (a[x] - a[x ^ bit]) % 3
    deg = -1
    for mask, c in enumerate(a):
        if c:
            deg = max(deg, popcount(mask))
    return deg


def bbr_pair_degree(n: int) -> tuple[int, int, int, int] | None:
    """Return (L, M, deg_q, deg_F) for the first BBR moduli with L*M > n."""
    # L power of 2, M power of 3
    best = None
    L = 2
    while L <= n + 1:
        M = 3
        while M <= n + 1:
            if L * M > n:
                q = q_mod(n, L)
                f = [0 if weight(x) % M == 0 else 1 for x in range(1 << n)]
                if is_weak_pair(q, f):
                    dq = f2_degree(q, n)
                    df = f3_degree(f, n)
                    cand = (max(dq, df), L, M, dq, df)
                    if best is None or cand < best:
                        best = cand
            M *= 3
        L *= 2
    if best is None:
        return None
    _, L, M, dq, df = best
    return L, M, dq, df


def f2_degree(vals: list[int], n: int) -> int:
    a = vals[:]
    size = 1 << n
    for i in range(n):
        bit = 1 << i
        for x in range(size):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = -1
    for mask, c in enumerate(a):
        if c:
            deg = max(deg, popcount(mask))
    return deg


def quadratic_pair_scan(n: int = 10) -> None:
    """Scan a few quadratic families for a degree-2 partner at n=10."""
    families = {
        "parity": q_parity(n),
        "mod4": q_mod(n, 4),
        "e1e2": None,
    }
    # e1+e2 over F2: vanishes iff C(w,1)+C(w,2) even.
    e = []
    for x in range(1 << n):
        w = weight(x)
        e.append((w + (w * (w - 1) // 2)) % 2)
    families["e1e2"] = e
    print("quadratic/BBR sanity scan")
    for name, q in families.items():
        print(name, "deg", f2_degree(q, n), "zeros", q.count(0))
        for M in range(2, 8):
            f = [0 if weight(x) % M == 0 else 1 for x in range(1 << n)]
            if is_weak_pair(q, f):
                print("  partner weight%{} degF={} pair_deg={}".format(
                    M, f3_degree(f, n), max(f2_degree(q, n), f3_degree(f, n))
                ))


def main() -> None:
    print("BBR pairs")
    for n in (5, 10, 11, 12, 16, 27):
        got = bbr_pair_degree(n)
        print(f"  N={n} BBR={got}")
    print("N=5 parity vs weight-mod-3", is_weak_pair(q_parity(5), f_weight_mod3_is_zero(5)),
          "degF", f3_degree(f_weight_mod3_is_zero(5), 5))
    # N=27: q mod 4 (deg 3), F mod 7? 4*7=28>27, F=0 iff 7|weight.
    q = q_mod(27, 4)
    f = [0 if weight(x) % 7 == 0 else 1 for x in range(1 << 27)]
    print("N=27 mod4/mod7 pair", is_weak_pair(q, f),
          "degq", f2_degree(q, 27), "degF", f3_degree(f, 27))
    # The repo pair uses F = e2+2e3, degree 3, at N=27.
    quadratic_pair_scan(10)
    quadratic_pair_scan(9)


if __name__ == "__main__":
    main()
