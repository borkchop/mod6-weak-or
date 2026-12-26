#!/usr/bin/env python3
"""Independent exact verifier for bilinear matrix-multiplication schemes over GF(2).

Default target is <4,4,4>. The same checker accepts rectangular formats.

Checks:
  1. Exact rank = number of terms with all three factors nonzero.
  2. Every Brent equation over GF(2):
         sum_s U_s[i,j] * V_s[k,l] * W_s[a,b]  ==  [j==k] [i==a] [l==b]
     in the standard (W not transposed) convention.
  3. Random matrix products against schoolbook multiplication.
     For <4,4,4> the default is 10,000 products.

Exit status 0 iff the scheme is VALID.
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from typing import List, Sequence, Tuple

Term = Tuple[int, int, int]


def popcount(x: int) -> int:
    return x.bit_count()


def mat_to_bits(M: Sequence[Sequence[int]], rows: int, cols: int) -> int:
    if len(M) != rows or any(len(row) != cols for row in M):
        raise ValueError(f"expected {rows}x{cols} matrix, got {M!r}")
    bits = 0
    for i in range(rows):
        for j in range(cols):
            bits |= (int(M[i][j]) & 1) << (cols * i + j)
    return bits


def bits_to_mat(x: int, rows: int, cols: int) -> List[List[int]]:
    return [[(x >> (cols * i + j)) & 1 for j in range(cols)] for i in range(rows)]


def transpose_bits(x: int, rows: int, cols: int) -> int:
    y = 0
    for i in range(rows):
        for j in range(cols):
            if (x >> (cols * i + j)) & 1:
                y |= 1 << (rows * j + i)
    return y


def nonzero_terms(terms: Sequence[Term], umask: int, vmask: int, wmask: int) -> List[Term]:
    out: List[Term] = []
    for u, v, w in terms:
        u, v, w = u & umask, v & vmask, w & wmask
        if u and v and w:
            out.append((u, v, w))
    return out


def brent_residual(
    terms: Sequence[Term], n: int, m: int, p: int
) -> Tuple[int, int, Tuple | None]:
    """Return (bad_count, total_equations, first_failure)."""
    # Index order: i, j, k, l, a, b with
    # U bits: i * m + j, V bits: k * p + l, W bits: a * p + b
    # Target 1 iff j==k and i==a and l==b.
    bad = 0
    first = None
    total = n * m * m * p * n * p
    # Accumulate coefficient tensor sparsely via nested loops; n,m,p <= 4 here.
    # Use a dict for the reconstructed tensor to stay independent of any packed layout.
    got = {}
    for u, v, w in terms:
        ubits = [t for t in range(n * m) if (u >> t) & 1]
        vbits = [t for t in range(m * p) if (v >> t) & 1]
        wbits = [t for t in range(n * p) if (w >> t) & 1]
        for ij in ubits:
            for kl in vbits:
                for ab in wbits:
                    key = (ij, kl, ab)
                    got[key] = got.get(key, 0) ^ 1
    for i in range(n):
        for j in range(m):
            ij = i * m + j
            for k in range(m):
                for l in range(p):
                    kl = k * p + l
                    for a in range(n):
                        for b in range(p):
                            ab = a * p + b
                            want = 1 if (j == k and i == a and l == b) else 0
                            have = got.get((ij, kl, ab), 0)
                            if have != want:
                                bad += 1
                                if first is None:
                                    first = ((i, j, k, l, a, b), have, want)
    return bad, total, first


def schoolbook(A, B, n, m, p):
    C = [[0] * p for _ in range(n)]
    for i in range(n):
        for j in range(p):
            s = 0
            for k in range(m):
                s ^= A[i][k] & B[k][j]
            C[i][j] = s
    return C


def scheme_product(A, B, terms, n, m, p):
    Abits = mat_to_bits(A, n, m)
    Bbits = mat_to_bits(B, m, p)
    C = [[0] * p for _ in range(n)]
    for u, v, w in terms:
        if (popcount(u & Abits) & 1) and (popcount(v & Bbits) & 1):
            for a in range(n):
                for b in range(p):
                    if (w >> (a * p + b)) & 1:
                        C[a][b] ^= 1
    return C


def random_matrix(rng: random.Random, rows: int, cols: int):
    return [[rng.randrange(2) for _ in range(cols)] for _ in range(rows)]


def check_random_products(terms, n, m, p, count: int, seed: int) -> Tuple[bool, int]:
    rng = random.Random(seed)
    fails = 0
    for _ in range(count):
        A = random_matrix(rng, n, m)
        B = random_matrix(rng, m, p)
        if scheme_product(A, B, terms, n, m, p) != schoolbook(A, B, n, m, p):
            fails += 1
    return fails == 0, fails


def load_scheme(path: str):
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    text = raw.strip()
    if text.startswith("{"):
        d = json.loads(text)
        n = int(d.get("n", d.get("m", 4)))
        m = int(d.get("m", n))
        p = int(d.get("p", n))
        # Chen JSON uses m,n,p as A is m x n, B is n x p. Detect 4x4 default.
        if "u" in d and isinstance(d["u"], list) and d["u"] and isinstance(d["u"][0], list):
            # matrices: infer shapes
            n = len(d["u"][0])
            m = len(d["u"][0][0])
            p = len(d["v"][0][0])
            terms = []
            for U, V, W in zip(d["u"], d["v"], d["w"]):
                terms.append(
                    (
                        mat_to_bits(U, n, m),
                        mat_to_bits(V, m, p),
                        mat_to_bits(W, n, p),
                    )
                )
            return terms, n, m, p, d
        if "terms" in d:
            n = int(d.get("n", 4))
            m = int(d.get("m", n))
            p = int(d.get("p", n))
            terms = [(int(t[0]), int(t[1]), int(t[2])) for t in d["terms"]]
            return terms, n, m, p, d
        raise ValueError(f"unrecognized JSON scheme in {path}")
    # Compact text: first line "GF2SCH n m p r" or "r", then u v w hex/dec triples.
    lines = [ln.strip() for ln in text.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    n = m = p = 4
    start = 0
    base = 10
    parts = lines[0].split()
    if parts[0] == "GF2SCH":
        n, m, p = int(parts[1]), int(parts[2]), int(parts[3])
        start = 1
        base = 16
    elif len(parts) == 1 and parts[0].isdigit() and len(lines) == int(parts[0]) + 1:
        start = 1
        base = 10
    parsed = []
    for ln in lines[start:]:
        a, b, c = ln.split()
        parsed.append((int(a, base), int(b, base), int(c, base)))
    # If masks exceed 16 and n not given, keep inferred defaults only for 4x4.
    terms = parsed
    return terms, n, m, p, {"format": "text"}


def verify_terms(terms, n, m, p, random_count: int, seed: int):
    umask = (1 << (n * m)) - 1
    vmask = (1 << (m * p)) - 1
    wmask = (1 << (n * p)) - 1
    live = nonzero_terms(terms, umask, vmask, wmask)
    bad, total, first = brent_residual(live, n, m, p)
    ok_rand, fails = check_random_products(live, n, m, p, random_count, seed)
    valid = bad == 0 and ok_rand
    return {
        "valid": valid,
        "rank": len(live),
        "brent_bad": bad,
        "brent_total": total,
        "first_brent_failure": first,
        "random_products": random_count,
        "random_fails": fails,
        "n": n,
        "m": m,
        "p": p,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("scheme")
    ap.add_argument("--random", type=int, default=None)
    ap.add_argument("--seed", type=int, default=20261226)
    ap.add_argument("--transpose-w", action="store_true")
    args = ap.parse_args()
    terms, n, m, p, _meta = load_scheme(args.scheme)
    if args.transpose_w:
        terms = [(u, v, transpose_bits(w, n, p)) for u, v, w in terms]
    random_count = args.random
    if random_count is None:
        random_count = 10000 if (n, m, p) == (4, 4, 4) else 1000
    report = verify_terms(terms, n, m, p, random_count, args.seed)
    status = "VALID" if report["valid"] else "INVALID"
    print(
        f"{status} rank={report['rank']} brent_bad={report['brent_bad']}/{report['brent_total']} "
        f"random_fails={report['random_fails']}/{report['random_products']} "
        f"format=<{n},{m},{p}>"
    )
    if report["first_brent_failure"] is not None:
        print("first_brent_failure", report["first_brent_failure"])
    return 0 if report["valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
