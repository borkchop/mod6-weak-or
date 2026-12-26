#!/usr/bin/env python3
"""Independent exact verifier for bilinear <4,4,4> schemes over GF(2).

A candidate is accepted only when all of the following hold:
  * every retained term has three nonzero 16-bit factors;
  * all 4096 Brent equations hold over GF(2);
  * 10,000 random 4x4 matrix products match schoolbook multiplication.

Brent convention (W not transposed):
    sum_s U_s[i,j] V_s[k,l] W_s[a,b]  ==  [j==k] [i==a] [l==b]

Usage:
    python3 verify_gf2_444.py SCHEME
    python3 verify_gf2_444.py --jsonl POOL.jsonl
"""
from __future__ import annotations

import argparse
import json
import random
import sys
from typing import Iterable, List, Sequence, Tuple

N = 4
N3 = 4096
N_RANDOM = 10000

Term = Tuple[int, int, int]


def popcount16(x: int) -> int:
    return (x & 0xFFFF).bit_count()


def mat_to_bits(M: Sequence[Sequence[int]]) -> int:
    if len(M) != 4 or any(len(row) != 4 for row in M):
        raise ValueError("expected a 4x4 matrix")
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
    out: List[Term] = []
    for u, v, w in terms:
        u, v, w = int(u) & 0xFFFF, int(v) & 0xFFFF, int(w) & 0xFFFF
        if u and v and w:
            out.append((u, v, w))
    return out


def brent_residual_weight(terms: Sequence[Term]) -> int:
    got = [0] * N3
    for u, v, w in terms:
        for ij in range(16):
            if ((u >> ij) & 1) == 0:
                continue
            for kl in range(16):
                if ((v >> kl) & 1) == 0:
                    continue
                base = (ij << 8) | (kl << 4)
                ww = w
                ab = 0
                while ww:
                    if ww & 1:
                        got[base | ab] ^= 1
                    ww >>= 1
                    ab += 1
    bad = 0
    for i in range(4):
        for j in range(4):
            for k in range(4):
                for l in range(4):
                    for a in range(4):
                        for b in range(4):
                            want = 1 if (j == k and i == a and l == b) else 0
                            idx = (((((i * 4 + j) * 4 + k) * 4 + l) * 4 + a) * 4 + b)
                            if got[idx] != want:
                                bad += 1
    return bad


def matmul_schoolbook(A, B):
    C = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = 0
            for k in range(4):
                s ^= A[i][k] & B[k][j]
            C[i][j] = s
    return C


def matmul_scheme(A, B, terms: Sequence[Term]):
    C = [[0] * 4 for _ in range(4)]
    Abits = mat_to_bits(A)
    Bbits = mat_to_bits(B)
    for u, v, w in terms:
        if (popcount16(u & Abits) & 1) and (popcount16(v & Bbits) & 1):
            for ab in range(16):
                if (w >> ab) & 1:
                    C[ab // 4][ab % 4] ^= 1
    return C


def random_matrix(rng: random.Random):
    return [[rng.randrange(2) for _ in range(4)] for _ in range(4)]


def check_random_products(terms: Sequence[Term], n: int = N_RANDOM, seed: int = 20261226) -> int:
    rng = random.Random(seed)
    fails = 0
    for _ in range(n):
        A = random_matrix(rng)
        B = random_matrix(rng)
        if matmul_scheme(A, B, terms) != matmul_schoolbook(A, B):
            fails += 1
    return fails


def parse_sch(text: str) -> List[Term]:
    terms: List[Term] = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("GF2SCH"):
            continue
        parts = line.split()
        if len(parts) != 3:
            raise ValueError(f"bad .sch line: {line}")
        terms.append((int(parts[0], 16), int(parts[1], 16), int(parts[2], 16)))
    return terms


def terms_from_obj(obj: dict) -> List[Term]:
    if "terms" in obj:
        return [(int(t[0]) & 0xFFFF, int(t[1]) & 0xFFFF, int(t[2]) & 0xFFFF) for t in obj["terms"]]
    if "scheme_bitmasks" in obj:
        return [(int(t[0]) & 0xFFFF, int(t[1]) & 0xFFFF, int(t[2]) & 0xFFFF) for t in obj["scheme_bitmasks"]]
    if "u" in obj and "v" in obj and "w" in obj:
        if obj["u"] and isinstance(obj["u"][0], list):
            return [
                (mat_to_bits(u), mat_to_bits(v), mat_to_bits(w))
                for u, v, w in zip(obj["u"], obj["v"], obj["w"])
            ]
        return [
            (int(u) & 0xFFFF, int(v) & 0xFFFF, int(w) & 0xFFFF)
            for u, v, w in zip(obj["u"], obj["v"], obj["w"])
        ]
    raise ValueError("unrecognized scheme object")


def load_scheme(path: str) -> List[Term]:
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    stripped = text.lstrip()
    if stripped.startswith("{") or stripped.startswith("["):
        obj = json.loads(text)
        if isinstance(obj, list):
            raise ValueError("JSON list is not a single scheme; use --jsonl")
        return terms_from_obj(obj)
    return parse_sch(text)


def verify_terms(terms: Sequence[Term], n_random: int = N_RANDOM) -> dict:
    live = nonzero_terms(terms)
    brent_bad = brent_residual_weight(live)
    used_transpose = False
    if brent_bad:
        flipped = [(u, v, transpose16(w)) for u, v, w in live]
        brent_flip = brent_residual_weight(flipped)
        if brent_flip == 0:
            live = flipped
            brent_bad = 0
            used_transpose = True
    prod_fails = check_random_products(live, n=n_random) if brent_bad == 0 else n_random
    ok = brent_bad == 0 and prod_fails == 0 and len(live) == len(nonzero_terms(terms))
    return {
        "valid": ok,
        "rank": len(live),
        "brent_bad": brent_bad,
        "brent_total": N3,
        "random_products": n_random,
        "random_fails": prod_fails,
        "used_transpose_w": used_transpose,
    }


def iter_jsonl(path: str) -> Iterable[Tuple[str, List[Term]]]:
    with open(path, "r", encoding="utf-8") as f:
        for i, line in enumerate(f):
            line = line.strip()
            if not line:
                continue
            obj = json.loads(line)
            name = obj.get("name", f"line{i}")
            yield name, terms_from_obj(obj)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("path")
    ap.add_argument("--jsonl", action="store_true")
    ap.add_argument("--random", type=int, default=N_RANDOM)
    args = ap.parse_args()

    reports = []
    if args.jsonl or args.path.endswith(".jsonl"):
        for name, terms in iter_jsonl(args.path):
            rep = verify_terms(terms, n_random=args.random)
            rep["name"] = name
            reports.append(rep)
            status = "VALID" if rep["valid"] else "INVALID"
            print(
                f"{status} {name} rank={rep['rank']} "
                f"brent_bad={rep['brent_bad']}/{N3} "
                f"random_fails={rep['random_fails']}/{args.random}"
            )
    else:
        terms = load_scheme(args.path)
        rep = verify_terms(terms, n_random=args.random)
        rep["name"] = args.path
        reports.append(rep)
        status = "VALID" if rep["valid"] else "INVALID"
        print(
            f"{status} {args.path} rank={rep['rank']} "
            f"brent_bad={rep['brent_bad']}/{N3} "
            f"random_fails={rep['random_fails']}/{args.random}"
        )

    return 0 if reports and all(r["valid"] for r in reports) else 1


if __name__ == "__main__":
    sys.exit(main())
