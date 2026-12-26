#!/usr/bin/env python3
"""Independent exact verifier for bilinear 4x4 matmul schemes over GF(2).

Checks:
  1. All 4096 Brent equations over GF(2); residual must be 0/4096.
  2. 10000 random 4x4 matrix products against schoolbook multiply.
  3. Exact nonzero term count.

This checker does not import the C++ search engine.

Supported inputs: .sch hex schemes, JSON {u,v,w} or {terms:[[u,v,w],...]}.

Usage:
  python3 verify_gf2_444.py SCHEME [--json-out PATH] [--products 10000]
Exit 0 only when every scheme is a correct GF(2) bilinear algorithm.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import sys
from typing import List, Sequence, Tuple

N = 4
N3 = 4096
N_RANDOM_PRODUCTS = 10000

Term = Tuple[int, int, int]


def popcount16(x: int) -> int:
    return (x & 0xFFFF).bit_count()


def transpose16(x: int) -> int:
    y = 0
    for i in range(4):
        for j in range(4):
            if (x >> (i * 4 + j)) & 1:
                y |= 1 << (j * 4 + i)
    return y


def mat_to_bits(M: Sequence[Sequence[int]]) -> int:
    bits = 0
    for i in range(N):
        for j in range(N):
            if int(M[i][j]) & 1:
                bits |= 1 << (i * N + j)
    return bits


def bits_to_mat(bits: int) -> List[List[int]]:
    return [[(bits >> (i * N + j)) & 1 for j in range(N)] for i in range(N)]


def nonzero_terms(terms: Sequence[Term]) -> List[Term]:
    out = []
    for u, v, w in terms:
        u, v, w = int(u) & 0xFFFF, int(v) & 0xFFFF, int(w) & 0xFFFF
        if u and v and w:
            out.append((u, v, w))
    return out


def brent_tensor(terms: Sequence[Term]) -> List[int]:
    T = [0] * N3
    for u, v, w in terms:
        for ij in range(16):
            if not ((u >> ij) & 1):
                continue
            for kl in range(16):
                if not ((v >> kl) & 1):
                    continue
                base = (ij << 8) | (kl << 4)
                for ab in range(16):
                    if (w >> ab) & 1:
                        T[base | ab] ^= 1
    return T


def target_brent() -> List[int]:
    T = [0] * N3
    idx = 0
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            T[idx] = 1 if (j == k and i == a and l == b) else 0
                            idx += 1
    return T


TARGET = target_brent()


def check_brent(terms: Sequence[Term]) -> Tuple[bool, int]:
    got = brent_tensor(terms)
    bad = sum(1 for i in range(N3) if got[i] != TARGET[i])
    return bad == 0, bad


def matmul_schoolbook(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    C = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = 0
            for k in range(4):
                s ^= A[i][k] & B[k][j]
            C[i][j] = s
    return C


def matmul_scheme(A: List[List[int]], B: List[List[int]], terms: Sequence[Term]) -> List[List[int]]:
    C = [[0] * 4 for _ in range(4)]
    Abits = mat_to_bits(A)
    Bbits = mat_to_bits(B)
    for u, v, w in terms:
        pu = popcount16(u & Abits) & 1
        pv = popcount16(v & Bbits) & 1
        if pu & pv:
            for a in range(4):
                for b in range(4):
                    if (w >> (4 * a + b)) & 1:
                        C[a][b] ^= 1
    return C


def random_matrix(rng: random.Random) -> List[List[int]]:
    return [[rng.randrange(2) for _ in range(4)] for _ in range(4)]


def check_random_products(
    terms: Sequence[Term], n: int = N_RANDOM_PRODUCTS, seed: int = 20261226
) -> Tuple[bool, int]:
    rng = random.Random(seed)
    fails = 0
    for _ in range(n):
        A = random_matrix(rng)
        B = random_matrix(rng)
        if matmul_scheme(A, B, terms) != matmul_schoolbook(A, B):
            fails += 1
    return fails == 0, fails


def load_sch(path: str) -> List[Term]:
    terms: List[Term] = []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] == "#" or line.startswith("GF2SCH"):
                continue
            a, b, c = line.split()
            terms.append((int(a, 16), int(b, 16), int(c, 16)))
    return nonzero_terms(terms)


def load_json(path: str) -> List[Term]:
    with open(path) as f:
        d = json.load(f)
    if "terms" in d:
        terms = [(int(t[0]), int(t[1]), int(t[2])) for t in d["terms"]]
    elif "u" in d:
        terms = [
            (mat_to_bits(d["u"][s]), mat_to_bits(d["v"][s]), mat_to_bits(d["w"][s]))
            for s in range(len(d["u"]))
        ]
        if d.get("convention") == "cyclic":
            terms = [(u, v, transpose16(w)) for u, v, w in terms]
    else:
        raise ValueError(f"unrecognised JSON in {path}")
    live = nonzero_terms(terms)
    ok, _ = check_brent(live)
    if ok:
        return live
    flipped = [(u, v, transpose16(w)) for u, v, w in live]
    ok2, _ = check_brent(flipped)
    return flipped if ok2 else live


def load_any(path: str) -> List[Term]:
    if path.endswith(".sch"):
        return load_sch(path)
    return load_json(path)


def verify_terms(terms: Sequence[Term], products: int) -> dict:
    live = nonzero_terms(terms)
    rank = len(live)
    brent_ok, nbad = check_brent(live)
    prod_ok, nfail = check_random_products(live, n=products)
    valid = brent_ok and prod_ok and rank == len(live)
    return {
        "valid": valid,
        "rank": rank,
        "brent_ok": brent_ok,
        "brent_residual": nbad,
        "brent_checked": N3,
        "random_products_ok": prod_ok,
        "random_product_fails": nfail,
        "n_random_products": products,
    }


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="+")
    ap.add_argument("--json-out", default="")
    ap.add_argument("--products", type=int, default=N_RANDOM_PRODUCTS)
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    all_ok = True
    reports = []
    for path in args.paths:
        if not os.path.exists(path):
            print(f"MISSING {path}", file=sys.stderr)
            all_ok = False
            continue
        rec = verify_terms(load_any(path), args.products)
        rec["path"] = path
        reports.append(rec)
        status = "VALID" if rec["valid"] else "INVALID"
        if not rec["valid"]:
            all_ok = False
        if not args.quiet or not rec["valid"]:
            print(
                f"{status} rank={rec['rank']} brent_residual={rec['brent_residual']}/4096 "
                f"products={rec['n_random_products'] - rec['random_product_fails']}/{rec['n_random_products']} "
                f"{path}"
            )
    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(reports if len(reports) != 1 else reports[0], f, indent=2)
            f.write("\n")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
