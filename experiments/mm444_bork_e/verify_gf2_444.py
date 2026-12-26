#!/usr/bin/env python3
"""Independent exact verifier for bilinear <4,4,4> schemes over GF(2).

Checks, for a candidate scheme of r terms (U_s, V_s, W_s):
  1. Exact rank: number of terms with all three factors nonzero.
  2. All 4,096 cubic Brent equations over GF(2), bit-for-bit:
         sum_s U_s[i][j] * V_s[k][l] * W_s[a][b]  ==  [j==k] [i==a] [l==b]
     in the standard (W not transposed) convention.
  3. Random 4x4 matrix products over GF(2) against schoolbook multiply
     (default 1,000; rank-46 certificates use 10,000).

Accepted inputs:
  - JSON with keys u,v,w as r lists of 4x4 0/1 matrices (Chen / standard).
  - JSON with scheme_bitmasks: r triples of 16-bit integers (FastMatrixF2).
  - Compact seed JSON with terms: [[u,v,w], ...] as 16-bit integers.
  - JSONL: one scheme object per line.
  - GF2SCH text: header `GF2SCH 4 4 4 R` then hex triples.
  - whitespace triples of decimal or hex 16-bit factors.

Usage:
  python3 verify_gf2_444.py SCHEME.json
  python3 verify_gf2_444.py --products 10000 SCHEME.json
Exit 0 iff every scheme is VALID.
"""
from __future__ import annotations

import argparse
import json
import os
import random
import sys
from typing import Iterable, List, Sequence, Tuple

N = 4
N2 = 16
N3 = 4096
N_RANDOM_PRODUCTS = 1000

Term = Tuple[int, int, int]


def popcount16(x: int) -> int:
    return bin(x & 0xFFFF).count("1")


def mat_to_bits(M: Sequence[Sequence[int]]) -> int:
    if len(M) != 4 or any(len(row) != 4 for row in M):
        raise ValueError(f"expected 4x4 matrix, got {M!r}")
    bits = 0
    for i in range(4):
        for j in range(4):
            bits |= (int(M[i][j]) & 1) << (4 * i + j)
    return bits


def bits_to_mat(x: int) -> List[List[int]]:
    x &= 0xFFFF
    return [[(x >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]


def transpose16(x: int) -> int:
    y = 0
    for i in range(4):
        for j in range(4):
            if (x >> (4 * i + j)) & 1:
                y |= 1 << (4 * j + i)
    return y


def nonzero_terms(terms: Sequence[Term]) -> List[Term]:
    out = []
    for u, v, w in terms:
        u, v, w = u & 0xFFFF, v & 0xFFFF, w & 0xFFFF
        if u and v and w:
            out.append((u, v, w))
    return out


def brent_tensor(terms: Sequence[Term]) -> List[int]:
    """Return 4096 GF(2) coefficients T[i,j,k,l,a,b] packed as a list of 0/1."""
    T = [0] * N3
    for u, v, w in terms:
        ub = [(u >> t) & 1 for t in range(16)]
        vb = [(v >> t) & 1 for t in range(16)]
        wb = [(w >> t) & 1 for t in range(16)]
        for ij in range(16):
            if not ub[ij]:
                continue
            for kl in range(16):
                if not vb[kl]:
                    continue
                base = (ij << 8) | (kl << 4)
                for ab in range(16):
                    if wb[ab]:
                        T[base | ab] ^= 1
    return T


def target_brent() -> List[int]:
    T = [0] * N3
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            want = 1 if (j == k and i == a and l == b) else 0
                            idx = (((((i * 4 + j) * 4 + k) * 4 + l) * 4 + a) * 4 + b)
                            T[idx] = want
    return T


TARGET = target_brent()


def check_brent(terms: Sequence[Term]) -> Tuple[bool, int, Tuple | None]:
    got = brent_tensor(terms)
    bad = 0
    first = None
    for idx in range(N3):
        if got[idx] != TARGET[idx]:
            bad += 1
            if first is None:
                ab = idx & 15
                rest = idx >> 4
                kl = rest & 15
                ij = rest >> 4
                i, j = divmod(ij, 4)
                k, l = divmod(kl, 4)
                aa, bcol = divmod(ab, 4)
                first = ((i, j, k, l, aa, bcol), got[idx], TARGET[idx])
    return bad == 0, bad, first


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
        # parity of the bitwise AND equals the GF(2) linear form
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


def check_random_products(terms: Sequence[Term], n: int = N_RANDOM_PRODUCTS, seed: int = 20261226) -> Tuple[bool, int]:
    rng = random.Random(seed)
    fails = 0
    for _ in range(n):
        A = random_matrix(rng)
        B = random_matrix(rng)
        if matmul_scheme(A, B, terms) != matmul_schoolbook(A, B):
            fails += 1
    return fails == 0, fails


def load_terms_from_obj(d: dict, try_transpose_w: bool = True) -> Tuple[List[Term], str]:
    """Parse a scheme object. If Brent fails and try_transpose_w, retry W^T."""
    terms: List[Term]
    if "terms" in d:
        terms = [(int(t[0]) & 0xFFFF, int(t[1]) & 0xFFFF, int(t[2]) & 0xFFFF) for t in d["terms"]]
        src = "terms"
    elif "scheme_bitmasks" in d:
        terms = [(int(t[0]) & 0xFFFF, int(t[1]) & 0xFFFF, int(t[2]) & 0xFFFF) for t in d["scheme_bitmasks"]]
        src = "scheme_bitmasks"
    elif "u" in d and "v" in d and "w" in d:
        U, V, W = d["u"], d["v"], d["w"]
        if not (len(U) == len(V) == len(W)):
            raise ValueError("u,v,w lengths differ")
        terms = [(mat_to_bits(U[s]), mat_to_bits(V[s]), mat_to_bits(W[s])) for s in range(len(U))]
        src = "uvw"
    else:
        raise ValueError("unrecognised scheme object; need terms, scheme_bitmasks, or u/v/w")

    terms = nonzero_terms(terms)
    ok, _, _ = check_brent(terms)
    if ok:
        return terms, src
    if try_transpose_w:
        terms_t = [(u, v, transpose16(w)) for u, v, w in terms]
        ok_t, _, _ = check_brent(terms_t)
        if ok_t:
            return terms_t, src + "+W^T"
    return terms, src


def maybe_transpose_w(terms: Sequence[Term]) -> List[Term]:
    live = nonzero_terms(terms)
    ok, _, _ = check_brent(live)
    if ok:
        return live
    tt = [(u, v, transpose16(w)) for u, v, w in live]
    ok_t, _, _ = check_brent(tt)
    return tt if ok_t else live


def verify_terms(terms: Sequence[Term], claimed_rank: int | None = None, n_products: int = N_RANDOM_PRODUCTS) -> dict:
    live = nonzero_terms(terms)
    rank = len(live)
    brent_ok, nbad, first = check_brent(live)
    prod_ok, nfail = check_random_products(live, n=n_products)
    rank_ok = claimed_rank is None or claimed_rank == rank
    valid = brent_ok and prod_ok and rank_ok and rank == len(live)
    return {
        "valid": valid,
        "rank": rank,
        "claimed_rank": claimed_rank,
        "brent_ok": brent_ok,
        "brent_bad": nbad,
        "brent_first": first,
        "random_products_ok": prod_ok,
        "random_product_fails": nfail,
        "n_random_products": n_products,
        "rank_ok": rank_ok,
    }


def parse_factor(tok: str) -> int:
    tok = tok.strip().lower()
    if tok.startswith("0x"):
        return int(tok, 16) & 0xFFFF
    if any(c in tok for c in "abcdef"):
        return int(tok, 16) & 0xFFFF
    # GF2SCH stores 4 hex digits; plain decimal dumps also occur.
    if len(tok) == 4 and all(c in "0123456789abcdef" for c in tok):
        return int(tok, 16) & 0xFFFF
    return int(tok, 10) & 0xFFFF


def load_sch_or_txt(path: str) -> List[Term]:
    terms: List[Term] = []
    with open(path) as f:
        lines = [ln.strip() for ln in f if ln.strip() and not ln.strip().startswith("#")]
    if lines and lines[0].startswith("GF2SCH"):
        lines = lines[1:]
    elif lines and lines[0].isdigit() and " " not in lines[0]:
        lines = lines[1:]
    hex_mode = path.endswith(".sch") or (lines and all(len(p) == 4 for p in lines[0].split()[:3]))
    for ln in lines:
        parts = ln.split()
        if len(parts) < 3:
            continue
        if hex_mode:
            terms.append((int(parts[0], 16) & 0xFFFF, int(parts[1], 16) & 0xFFFF, int(parts[2], 16) & 0xFFFF))
        else:
            terms.append((parse_factor(parts[0]), parse_factor(parts[1]), parse_factor(parts[2])))
    return nonzero_terms(terms)


def verify_file(path: str) -> List[dict]:
    results = []
    if path.endswith(".sch") or path.endswith(".txt"):
        terms = maybe_transpose_w(load_sch_or_txt(path))
        rec = verify_terms(terms, n_products=N_PRODUCTS_CLI)
        rec["label"] = path
        rec["source_parse"] = "sch/txt"
        rec["name"] = os.path.basename(path)
        results.append(rec)
        return results
    if path.endswith(".jsonl"):
        with open(path) as f:
            for lineno, line in enumerate(f, 1):
                line = line.strip()
                if not line:
                    continue
                d = json.loads(line)
                rec = _verify_obj(d, f"{path}:{lineno}")
                results.append(rec)
    else:
        with open(path) as f:
            d = json.load(f)
        if isinstance(d, list):
            for i, obj in enumerate(d):
                results.append(_verify_obj(obj, f"{path}[{i}]"))
        else:
            results.append(_verify_obj(d, path))
    return results


N_PRODUCTS_CLI = N_RANDOM_PRODUCTS


def _verify_obj(d: dict, label: str) -> dict:
    terms, src = load_terms_from_obj(d)
    claimed = d.get("rank")
    rec = verify_terms(terms, claimed_rank=claimed if isinstance(claimed, int) else None, n_products=N_PRODUCTS_CLI)
    rec["label"] = label
    rec["source_parse"] = src
    rec["name"] = d.get("name") or d.get("meta", {}).get("source") if isinstance(d.get("meta"), dict) else d.get("name")
    return rec


def format_rec(rec: dict) -> str:
    status = "VALID" if rec["valid"] else "INVALID"
    extra = ""
    if not rec["brent_ok"]:
        extra += f" brent_bad={rec['brent_bad']} first={rec['brent_first']}"
    if not rec["random_products_ok"]:
        extra += f" product_fails={rec['random_product_fails']}"
    if not rec["rank_ok"]:
        extra += f" claimed_rank={rec['claimed_rank']}"
    return f"{status} rank={rec['rank']} {rec['label']} parse={rec['source_parse']}{extra}"


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths", nargs="+", help="scheme JSON / JSONL / SCH / TXT files")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--products", type=int, default=N_RANDOM_PRODUCTS)
    args = ap.parse_args(argv)
    global N_PRODUCTS_CLI
    N_PRODUCTS_CLI = args.products
    all_ok = True
    n = 0
    for path in args.paths:
        if not os.path.exists(path):
            print(f"MISSING {path}", file=sys.stderr)
            all_ok = False
            continue
        for rec in verify_file(path):
            n += 1
            if not rec["valid"]:
                all_ok = False
            if not args.quiet or not rec["valid"]:
                print(format_rec(rec))
    if not args.quiet:
        print(f"checked {n} scheme(s); {'ALL VALID' if all_ok else 'FAILURES PRESENT'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
