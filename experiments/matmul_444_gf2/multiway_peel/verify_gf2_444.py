#!/usr/bin/env python3
"""Independent exact verifier for bilinear 4x4 matmul schemes over GF(2).

Checks, for a candidate scheme with r terms (U_s, V_s, W_s):

  1. All 4096 cubic Brent equations
       sum_s U_s[i,j] V_s[k,l] W_s[a,b]  ==  [j==k and i==a and l==b]
     over GF(2).
  2. 1000 random 4x4 matrix products over GF(2) against schoolbook multiply.
  3. Exact term count (rank upper bound of the presented decomposition).

The checker is intentionally independent of the C++ search engines: it rebuilds
the Brent tensor from the definition of matrix multiplication and never imports
search code.

Supported inputs: JSON {u,v,w} in the Chen / standard convention, or a .sch
hex scheme written by the engines.

Usage:
  python3 verify_gf2_444.py SCHEME [--json-out PATH] [--products 1000]
Exit 0 only when the scheme is a correct GF(2) bilinear algorithm.
"""

from __future__ import annotations

import argparse
import json
import os
import random
import sys
from typing import List, Sequence, Tuple

N = 4
DIM = 16
BRENT = 4096


def popcount(x: int) -> int:
    return x.bit_count()


def mat_to_bits(M: Sequence[Sequence[int]]) -> int:
    if len(M) != N or any(len(row) != N for row in M):
        raise ValueError("expected a 4x4 matrix")
    bits = 0
    for i in range(N):
        for j in range(N):
            v = int(M[i][j]) & 1
            if v:
                bits |= 1 << (i * N + j)
    return bits


def bits_to_mat(bits: int) -> List[List[int]]:
    return [[(bits >> (i * N + j)) & 1 for j in range(N)] for i in range(N)]


def load_json(path: str) -> Tuple[List[int], List[int], List[int], dict]:
    with open(path) as f:
        d = json.load(f)
    if d.get("field", "Z2") not in ("Z2", "GF2", "F2", 2, "2"):
        raise ValueError(f"unsupported field {d.get('field')!r}")
    conv = d.get("convention", "standard")
    U = [mat_to_bits(M) for M in d["u"]]
    V = [mat_to_bits(M) for M in d["v"]]
    Wraw = d["w"]
    if conv == "cyclic":
        # cyclic stores W transposed: W_cyc[b,a] corresponds to C[a,b]
        W = []
        for M in Wraw:
            bits = 0
            for a in range(N):
                for b in range(N):
                    if int(M[b][a]) & 1:
                        bits |= 1 << (a * N + b)
            W.append(bits)
    elif conv == "standard":
        W = [mat_to_bits(M) for M in Wraw]
    else:
        raise ValueError(f"unknown convention {conv!r}")
    meta = {k: d[k] for k in d if k not in ("u", "v", "w")}
    return U, V, W, meta


def load_sch(path: str) -> Tuple[List[int], List[int], List[int], dict]:
    U, V, W = [], [], []
    rank_hdr = None
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split()
            if parts[0] == "GF2SCH":
                # GF2SCH m n p rank
                if len(parts) >= 5:
                    rank_hdr = int(parts[4])
                continue
            if len(parts) != 3:
                raise ValueError(f"bad .sch line: {line}")
            U.append(int(parts[0], 16))
            V.append(int(parts[1], 16))
            W.append(int(parts[2], 16))
    meta = {"format": "sch", "rank_header": rank_hdr}
    return U, V, W, meta


def load_scheme(path: str) -> Tuple[List[int], List[int], List[int], dict]:
    if path.endswith(".json"):
        return load_json(path)
    if path.endswith(".sch") or path.endswith(".txt"):
        # .txt may be sch or a JSON dump; sniff
        with open(path) as f:
            head = f.read(32).lstrip()
        if head.startswith("{") or head.startswith("["):
            return load_json(path)
        return load_sch(path)
    # sniff
    with open(path) as f:
        head = f.read(32).lstrip()
    if head.startswith("{"):
        return load_json(path)
    return load_sch(path)


def brent_check(U: List[int], V: List[int], W: List[int]) -> Tuple[bool, int, tuple | None]:
    """Return (ok, n_bad, first_failure)."""
    r = len(U)
    bad = 0
    first = None
    # Reconstruct T[ij, kl, ab] by accumulating rank-1 terms, then compare.
    # 16 x 16 slices of 16-bit W masks.
    T = [[0] * DIM for _ in range(DIM)]
    for s in range(r):
        u, v, w = U[s], V[s], W[s]
        uu = u
        while uu:
            ib = (uu & -uu).bit_length() - 1
            uu ^= 1 << ib
            vv = v
            row = T[ib]
            while vv:
                jb = (vv & -vv).bit_length() - 1
                vv ^= 1 << jb
                row[jb] ^= w
    for i in range(N):
        for j in range(N):
            ij = i * N + j
            for k in range(N):
                for l in range(N):
                    kl = k * N + l
                    got = T[ij][kl]
                    want = 0
                    if j == k:
                        # C[i, l] i.e. a=i, b=l
                        want = 1 << (i * N + l)
                    if got != want:
                        # count each wrong output bit, but also report equation failures
                        diff = got ^ want
                        # each of 16 output coordinates is one Brent equation
                        for ab in range(DIM):
                            g = (got >> ab) & 1
                            wbit = (want >> ab) & 1
                            if g != wbit:
                                bad += 1
                                if first is None:
                                    a, b = divmod(ab, N)
                                    first = (i, j, k, l, a, b, g, wbit)
    return bad == 0, bad, first


def schoolbook(A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    C = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            s = 0
            for k in range(N):
                s ^= A[i][k] & B[k][j]
            C[i][j] = s
    return C


def apply_scheme(U: List[int], V: List[int], W: List[int],
                 A: List[List[int]], B: List[List[int]]) -> List[List[int]]:
    Ab = mat_to_bits(A)
    Bb = mat_to_bits(B)
    Cb = 0
    for u, v, w in zip(U, V, W):
        left = popcount(u & Ab) & 1
        right = popcount(v & Bb) & 1
        if left & right:
            Cb ^= w
    return bits_to_mat(Cb)


def random_product_check(U, V, W, nprod: int, seed: int) -> Tuple[bool, int]:
    rng = random.Random(seed)
    fails = 0
    for _ in range(nprod):
        A = [[rng.randrange(2) for _ in range(N)] for _ in range(N)]
        B = [[rng.randrange(2) for _ in range(N)] for _ in range(N)]
        if apply_scheme(U, V, W, A, B) != schoolbook(A, B):
            fails += 1
    return fails == 0, fails


def scheme_rank(U, V, W) -> int:
    if not (len(U) == len(V) == len(W)):
        raise ValueError("U,V,W length mismatch")
    # Drop identically zero terms for the reported exact rank of the list,
    # but a zero term does not change correctness. Rank is the number of
    # nonzero rank-1 terms actually used.
    r = 0
    for u, v, w in zip(U, V, W):
        if u == 0 or v == 0 or w == 0:
            continue
        if u > 0xFFFF or v > 0xFFFF or w > 0xFFFF:
            raise ValueError("factor exceeds 16 bits")
        r += 1
    return r


def verify(path: str, nprod: int = 1000, seed: int = 20261226) -> dict:
    U, V, W, meta = load_scheme(path)
    if not (len(U) == len(V) == len(W)):
        raise ValueError("term lists have different lengths")
    r = scheme_rank(U, V, W)
    ok_b, nbad, first = brent_check(U, V, W)
    ok_p, nfails = random_product_check(U, V, W, nprod, seed)
    ok = ok_b and ok_p
    return {
        "path": os.path.abspath(path),
        "valid": ok,
        "rank": r,
        "n_terms_listed": len(U),
        "brent_equations": BRENT,
        "brent_ok": ok_b,
        "brent_failures": nbad,
        "brent_first_failure": first,
        "random_products": nprod,
        "random_products_ok": ok_p,
        "random_product_failures": nfails,
        "meta": meta,
    }


def scheme_to_json(U, V, W, rank: int | None = None) -> dict:
    return {
        "m": 4, "n": 4, "p": 4,
        "field": "Z2",
        "rank": rank if rank is not None else scheme_rank(U, V, W),
        "convention": "standard",
        "u": [bits_to_mat(x) for x in U],
        "v": [bits_to_mat(x) for x in V],
        "w": [bits_to_mat(x) for x in W],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("scheme")
    ap.add_argument("--products", type=int, default=1000)
    ap.add_argument("--seed", type=int, default=20261226)
    ap.add_argument("--json-out", default="")
    args = ap.parse_args()
    try:
        result = verify(args.scheme, nprod=args.products, seed=args.seed)
    except Exception as e:
        print(f"ERROR: {e}")
        return 2
    status = "VALID" if result["valid"] else "INVALID"
    print(
        f"{status} rank {result['rank']}  "
        f"Brent {result['brent_equations'] - result['brent_failures']}/{result['brent_equations']}  "
        f"products {result['random_products'] - result['random_product_failures']}/{result['random_products']}"
    )
    if not result["brent_ok"]:
        print(f"  first Brent failure: {result['brent_first_failure']}")
    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(result, f, indent=2)
            f.write("\n")
    return 0 if result["valid"] else 1


if __name__ == "__main__":
    sys.exit(main())
