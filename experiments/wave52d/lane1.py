"""Lane 1: small zero-subspace binary polynomials and ternary covers."""

from __future__ import annotations

import json
import math
import random
from pathlib import Path

math_comb = math.comb

from common import (
    anf_table,
    cover_decision,
    exact_zdim,
    f3_table,
    greedy_zdim,
    origin_degree_f3,
)

# Irreducible polynomials for F_2[x], bit k set means x^k.
IRR = {
    4: 0b10011,
    5: 0b100101,
    6: 0b1000011,
    8: 0b100011101,
}


def gf_mul(a: int, b: int, k: int) -> int:
    irr = IRR[k]
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & (1 << k):
            a ^= irr
    return out


def gf_pow(a: int, e: int, k: int) -> int:
    out = 1
    while e:
        if e & 1:
            out = gf_mul(out, a, k)
        a = gf_mul(a, a, k)
        e >>= 1
    return out


def gf_trace(a: int, k: int) -> int:
    t = 0
    x = a
    for _ in range(k):
        t ^= x
        x = gf_mul(x, x, k)
    return t & 1


def trace_monomial_table(k: int, exp: int, alpha: int = 1) -> bytes:
    """Boolean function x |-> Tr(alpha * x^exp) on F_{2^k}, identified with bit masks."""
    n = k
    h = bytearray(1 << n)
    for x in range(1 << n):
        h[x] = gf_trace(gf_mul(alpha, gf_pow(x, exp, k), k), k)
    # Force h(0)=0; trace forms already vanish at 0.
    return bytes(h)


def monomials_of_table(h: bytes, n: int) -> list[int]:
    a = bytearray(h)
    for i in range(n):
        step = 1 << i
        for mask in range(1 << n):
            if mask & step:
                a[mask] ^= a[mask ^ step]
    return [m for m in range(1, 1 << n) if a[m]]


def degree_of_mons(mons: list[int]) -> int:
    return max((m.bit_count() for m in mons), default=0)


def matching_quadratic(n: int) -> list[int]:
    return [(1 << i) | (1 << (i + 1)) for i in range(0, n - 1, 2)]


def random_mons(n: int, d: int, rng: random.Random, dens: float) -> list[int]:
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= d and rng.random() < dens]
    return mons or [1]


def e_sym(n: int, r: int) -> list[int]:
    mons = []
    for m in range(1, 1 << n):
        if m.bit_count() == r:
            mons.append(m)
    return mons


def product_linear(n: int) -> list[int]:
    """A cubic that is the product of three block sums, expanded over F2.

    (x0+..+xa)(xb+..)(xc+..) includes the triple products and lower terms after
    Boolean reduction. The ANF is recovered from the value table by the caller
    if a pure monomial list is inconvenient; here we return the value table via
    a sentinel handled outside. This function returns monomials of the product
    of three disjoint parities only when the blocks are single variables, so
    the general case is built as a table in cubic_product_table.
    """
    return [(1 << 0) | (1 << 1) | (1 << 2)]


def cubic_product_table(n: int) -> bytes:
    a = n // 3
    b = n // 3
    h = bytearray(1 << n)
    for x in range(1 << n):
        s1 = bin(x & ((1 << a) - 1)).count("1") & 1
        s2 = bin((x >> a) & ((1 << b) - 1)).count("1") & 1
        s3 = bin(x >> (a + b)).count("1") & 1
        h[x] = s1 & s2 & s3
    return bytes(h)


def mm_cubic_table(n: int) -> bytes:
    """Maiorana-McFarland style cubic: sum_i x_i * y_i * z_i on as many triples as fit."""
    h = bytearray(1 << n)
    triples = n // 3
    for x in range(1 << n):
        s = 0
        for t in range(triples):
            s ^= ((x >> (3 * t)) & 1) & ((x >> (3 * t + 1)) & 1) & ((x >> (3 * t + 2)) & 1)
        h[x] = s
    return bytes(h)


def bent_quadratic_table(n: int) -> bytes:
    # n even: sum x_{2i} x_{2i+1}
    return anf_table(n, matching_quadratic(n))


def record_candidate(name: str, n: int, d: int, h: bytes, z_timeout: float, cover_jobs: list[tuple[int, float]]) -> dict:
    mons = monomials_of_table(h, n)
    deg = degree_of_mons(mons)
    dim, exact, basis = exact_zdim(h, n, timeout_ms=z_timeout)
    row = {
        "name": name,
        "N": n,
        "d_target": d,
        "degree": deg,
        "zeros": sum(1 for b in h if b == 0),
        "zdim": dim,
        "zdim_exact": exact,
        "zbasis": basis,
        "covers": {},
    }
    for s, budget in cover_jobs:
        # A large zero subspace is not an automatic obstruction, but the
        # counting bound 2^zdim <= sum_{j<=2s} binom(N,j) is. Skip the SAT
        # call when even the lower bound already exceeds that count.
        limit = sum(math_comb(n, j) for j in range(2 * s + 1))
        if (1 << dim) > limit:
            row["covers"][str(s)] = {"status": "COUNTING_OBSTRUCTION", "limit": limit}
            continue
        status, terms = cover_decision(h, n, s, budget)
        entry = {"status": status}
        if terms is not None:
            f = f3_table(n, terms)
            entry["escapes"] = sum(1 for x in range(1, 1 << n) if h[x] == 0 and f[x] == 0)
            entry["terms"] = [{"mon": m, "c": c} for m, c in terms]
            entry["F_degree"] = max((m.bit_count() for m, _ in terms), default=0)
        row["covers"][str(s)] = entry
    row["h_mons"] = mons
    return row


def quadratic_floor(n: int) -> int:
    """Proved lower bound: every quadratic vanishes on a subspace of dimension >= N/2 - 1."""
    return n // 2 - 1


def run_lane1(out_dir: Path) -> dict:
    out_dir.mkdir(parents=True, exist_ok=True)
    rows = []
    witnesses = []

    # Control: the squares binary side at N=10, degree 2, known s=2 partner.
    n = 10
    h = bytearray(1 << n)
    for x in range(1 << n):
        w = (x & 255).bit_count()
        h[x] = (w * (w - 1) // 2) & 1
    rows.append(record_candidate("squares_e2_N10", 10, 2, bytes(h), 5000, [(2, 20)]))

    # Quadratic floor checks and N=11 cover attempts.
    rng = random.Random(52)
    quad_stats = []
    for n, samples in ((10, 24), (11, 36), (12, 16)):
        best = None
        dims = []
        for i in range(samples):
            mons = random_mons(n, 2, rng, 0.45)
            hh = anf_table(n, mons)
            dim, exact, basis = exact_zdim(hh, n, timeout_ms=8000)
            dims.append(dim)
            item = {"N": n, "i": i, "zdim": dim, "exact": exact, "floor": quadratic_floor(n), "mons": mons}
            # Cover only the minimum-floor candidates, and only at the open length N=11
            # plus the known length N=10.
            if n in (10, 11) and exact and dim <= quadratic_floor(n) + 1:
                status, terms = cover_decision(hh, n, 2, 25)
                item["cover_s2"] = status
                if status == "SAT" and terms is not None:
                    f = f3_table(n, terms)
                    esc = sum(1 for x in range(1, 1 << n) if hh[x] == 0 and f[x] == 0)
                    item["escapes"] = esc
                    if esc == 0:
                        wit = {
                            "kind": "weak_or",
                            "name": f"quad_N{n}_{i}",
                            "N": n,
                            "d": 2,
                            "s": 2,
                            "h_mons": mons,
                            "F_terms": [{"mon": m, "c": c} for m, c in terms],
                            "zdim": dim,
                            "zdim_exact": True,
                        }
                        witnesses.append(wit)
            if best is None or dim < best["zdim"]:
                best = item
        quad_stats.append({
            "N": n,
            "samples": samples,
            "min_zdim": min(dims),
            "max_zdim": max(dims),
            "floor": quadratic_floor(n),
            "below_floor": sum(1 for d in dims if d < quadratic_floor(n)),
            "best": {k: best[k] for k in best if k != "mons"},
        })

    # Structured and random cubics / quartics.
    structured = []
    for n in (12, 14, 15, 16):
        structured.append((f"e3_N{n}", n, 3, anf_table(n, e_sym(n, 3))))
        structured.append((f"mm_N{n}", n, 3, mm_cubic_table(n)))
        structured.append((f"prod3_N{n}", n, 3, cubic_product_table(n)))
        structured.append((f"e4_N{n}", n, 4, anf_table(n, e_sym(n, 4))))
        if n in IRR:
            for exp, tag in ((3, "tr_x3"), (7, "tr_x7"), (11, "tr_x11"), (5, "tr_x5")):
                ht = trace_monomial_table(n, exp)
                structured.append((f"{tag}_N{n}", n, degree_of_mons(monomials_of_table(ht, n)), ht))
        # a handful of random cubics
        for i in range(4 if n <= 14 else 2):
            structured.append((f"randcubic_N{n}_{i}", n, 3, anf_table(n, random_mons(n, 3, rng, 0.28))))

    for name, n, d, hh in structured:
        # s=2 is the open partner degree for the M(3,2) targets; s=3 for the W(3) direction.
        jobs = [(2, 80 if n >= 15 else 35)]
        if n <= 13:
            jobs.append((3, 45))
        row = record_candidate(name, n, d, hh, 25000 if n <= 14 else 40000, jobs)
        rows.append(row)
        for s, entry in row["covers"].items():
            if entry.get("status") == "SAT" and entry.get("escapes") == 0:
                witnesses.append({
                    "kind": "weak_or",
                    "name": f"{name}_s{s}",
                    "N": n,
                    "d": row["degree"],
                    "s": int(s),
                    "h_mons": row["h_mons"],
                    "F_terms": entry["terms"],
                    "zdim": row["zdim"],
                    "zdim_exact": row["zdim_exact"],
                })

    # Coverability gap versus zero-subspace dimension on a fixed sample at N=10 and N=12.
    gap = []
    for n, d, samples, s in ((10, 2, 16, 2), (10, 3, 10, 2), (12, 3, 8, 2)):
        for i in range(samples):
            hh = anf_table(n, random_mons(n, d, rng, 0.4))
            dim, exact, _ = exact_zdim(hh, n, timeout_ms=8000)
            status, terms = cover_decision(hh, n, s, 30)
            odeg = origin_degree_f3(hh, n, 2 * s + 1) if n <= 10 else None
            gap.append({
                "N": n,
                "d": d,
                "s": s,
                "zdim": dim,
                "zdim_exact": exact,
                "cover": status,
                "origin_degree": odeg,
                "zeros": sum(1 for b in hh if b == 0),
            })

    summary = {
        "quadratic_stats": quad_stats,
        "candidates": [{k: r[k] for k in r if k != "h_mons"} for r in rows],
        "gap": gap,
        "witness_names": [w["name"] for w in witnesses],
    }
    (out_dir / "lane1_summary.json").write_text(json.dumps(summary, indent=2))
    (out_dir / "lane1_witnesses.json").write_text(json.dumps(witnesses))
    (out_dir / "lane1_rows.json").write_text(json.dumps(rows))
    return summary
