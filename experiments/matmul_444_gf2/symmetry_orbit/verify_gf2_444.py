#!/usr/bin/env python3
"""Independent exact verifier for 4x4 matrix-multiplication schemes over GF(2).

Checks, in order:
  1. scheme shape and exact rank (nonzero triples; duplicate triples reported)
  2. all 4096 cubic Brent equations
        sum_s U_s[i][j] * V_s[k][l] * W_s[a][b]  ==  [j==k and i==a and l==b]
  3. 1000 random 4x4 x 4x4 products over GF(2) against schoolbook multiply

Standard (non-cyclic) convention: W is stored as the output matrix, not W^T.
JSON input uses the Chen / PROBLEM.md layout (u, v, w lists of 4x4 matrices).
A compact text layout is also accepted: first line rank, then rank lines
"u v w" with each factor a 16-bit integer, row-major idx = 4*row + col.

Exit status 0 iff every check passes.
"""

from __future__ import annotations

import argparse
import json
import random
import sys
from typing import Iterable, List, Sequence, Tuple

N = 4
BITS = 16
NEQ = 4096
N_RANDOM = 1000

Matrix = List[List[int]]
Term = Tuple[int, int, int]


def _bit(x: int) -> int:
    return 1 if (int(x) & 1) else 0


def mat_to_bits(M: Sequence[Sequence[int]]) -> int:
    if len(M) != N or any(len(row) != N for row in M):
        raise ValueError("expected a 4x4 matrix")
    x = 0
    for i in range(N):
        for j in range(N):
            if _bit(M[i][j]):
                x |= 1 << (N * i + j)
    return x


def bits_to_mat(x: int) -> Matrix:
    return [[(x >> (N * i + j)) & 1 for j in range(N)] for i in range(N)]


def load_scheme(path: str) -> Tuple[List[Term], dict]:
    with open(path, "r", encoding="utf-8") as f:
        raw = f.read()
    stripped = raw.lstrip()
    meta: dict = {"path": path}
    terms: List[Term] = []
    if stripped.startswith("{"):
        d = json.loads(raw)
        meta.update({k: d[k] for k in ("field", "rank", "convention", "m", "n", "p") if k in d})
        if d.get("field") not in (None, "Z2", "GF2", "F2", 2, "2"):
            raise ValueError(f"verifier is GF(2)-only, got field={d.get('field')!r}")
        conv = d.get("convention", "standard")
        if conv != "standard":
            raise ValueError(f"verifier expects standard convention, got {conv!r}")
        U, V, W = d["u"], d["v"], d["w"]
        if not (len(U) == len(V) == len(W)):
            raise ValueError("u/v/w lengths differ")
        if "rank" in d and int(d["rank"]) != len(U):
            raise ValueError(f"rank field {d['rank']} != number of terms {len(U)}")
        for s, (u, v, w) in enumerate(zip(U, V, W)):
            terms.append((mat_to_bits(u), mat_to_bits(v), mat_to_bits(w)))
        meta["format"] = "json"
    else:
        lines = [ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith("#")]
        if not lines:
            raise ValueError("empty scheme file")
        rank = int(lines[0].split()[0])
        body = lines[1:]
        if len(body) != rank:
            raise ValueError(f"text rank {rank} != {len(body)} term lines")
        for ln in body:
            parts = ln.replace(",", " ").split()
            if len(parts) != 3:
                raise ValueError(f"bad term line: {ln!r}")
            terms.append((int(parts[0], 0) & 0xFFFF, int(parts[1], 0) & 0xFFFF, int(parts[2], 0) & 0xFFFF))
        meta["format"] = "text"
        meta["rank"] = rank
        meta["field"] = "Z2"
        meta["convention"] = "standard"
    return terms, meta


def nonzero_terms(terms: Sequence[Term]) -> List[Term]:
    return [t for t in terms if t[0] and t[1] and t[2]]


def brent_residual(terms: Sequence[Term]) -> Tuple[int, List[Tuple[int, ...]]]:
    """Return (Hamming weight of unsatisfied Brent equations, first few failures)."""
    acc = [0] * NEQ  # 0/1 over GF(2)
    for u, v, w in terms:
        if not (u and v and w):
            continue
        for ij in range(BITS):
            if ((u >> ij) & 1) == 0:
                continue
            for kl in range(BITS):
                if ((v >> kl) & 1) == 0:
                    continue
                base = (ij * BITS + kl) * BITS
                ww = w
                ab = 0
                while ww:
                    if ww & 1:
                        acc[base + ab] ^= 1
                    ww >>= 1
                    ab += 1
    bad = 0
    first: List[Tuple[int, ...]] = []
    for i in range(N):
        for j in range(N):
            for k in range(N):
                for l in range(N):
                    for a in range(N):
                        for b in range(N):
                            ij = N * i + j
                            kl = N * k + l
                            ab = N * a + b
                            idx = (ij * BITS + kl) * BITS + ab
                            want = 1 if (j == k and i == a and l == b) else 0
                            if acc[idx] != want:
                                bad += 1
                                if len(first) < 8:
                                    first.append((i, j, k, l, a, b, acc[idx], want))
    return bad, first


def schoolbook(A: Matrix, B: Matrix) -> Matrix:
    C = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(N):
            s = 0
            for k in range(N):
                s ^= A[i][k] & B[k][j]
            C[i][j] = s
    return C


def apply_scheme(terms: Sequence[Term], A: Matrix, B: Matrix) -> Matrix:
    C = [[0] * N for _ in range(N)]
    Ab = mat_to_bits(A)
    Bb = mat_to_bits(B)
    for u, v, w in terms:
        pu = bin(u & Ab).count("1") & 1
        pv = bin(v & Bb).count("1") & 1
        if pu & pv:
            for a in range(N):
                for b in range(N):
                    if (w >> (N * a + b)) & 1:
                        C[a][b] ^= 1
    return C


def random_multiplications(terms: Sequence[Term], n: int, seed: int) -> Tuple[int, int]:
    rng = random.Random(seed)
    fails = 0
    for _ in range(n):
        A = [[rng.randrange(2) for _ in range(N)] for _ in range(N)]
        B = [[rng.randrange(2) for _ in range(N)] for _ in range(N)]
        if apply_scheme(terms, A, B) != schoolbook(A, B):
            fails += 1
    return n - fails, fails


def verify(path: str, n_random: int = N_RANDOM, seed: int = 1) -> dict:
    terms, meta = load_scheme(path)
    live = nonzero_terms(terms)
    unique = len(set(live))
    report = {
        "path": path,
        "n_listed": len(terms),
        "rank": len(live),
        "unique_triples": unique,
        "duplicate_triples": len(live) - unique,
        "zero_triples": len(terms) - len(live),
        "meta": meta,
    }
    bad, first = brent_residual(live)
    report["brent_unsatisfied"] = bad
    report["brent_ok"] = bad == 0
    report["brent_first_failures"] = first
    ok_mm, fail_mm = random_multiplications(live, n_random, seed)
    report["random_mm_checked"] = n_random
    report["random_mm_ok"] = ok_mm
    report["random_mm_fail"] = fail_mm
    report["valid"] = bool(report["brent_ok"] and fail_mm == 0 and report["rank"] == len(live))
    return report


def format_report(r: dict) -> str:
    lines = [
        f"file: {r['path']}",
        f"listed_terms: {r['n_listed']}",
        f"exact_rank: {r['rank']}",
        f"unique_triples: {r['unique_triples']}",
        f"duplicate_triples: {r['duplicate_triples']}",
        f"zero_triples: {r['zero_triples']}",
        f"brent_unsatisfied: {r['brent_unsatisfied']} / {NEQ}",
        f"brent_ok: {r['brent_ok']}",
        f"random_mm: {r['random_mm_ok']}/{r['random_mm_checked']} matched, {r['random_mm_fail']} failed",
        f"VALID: {r['valid']}",
    ]
    if r["brent_first_failures"]:
        lines.append("first_brent_failures (i j k l a b got want):")
        for row in r["brent_first_failures"]:
            lines.append("  " + " ".join(str(x) for x in row))
    return "\n".join(lines)


def main(argv: Iterable[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("scheme", nargs="+", help="scheme JSON or compact text file")
    ap.add_argument("--random", type=int, default=N_RANDOM, help="random multiplications (default 1000)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--json-out", action="store_true")
    args = ap.parse_args(list(argv) if argv is not None else None)
    status = 0
    reports = []
    for path in args.scheme:
        try:
            r = verify(path, n_random=args.random, seed=args.seed)
        except Exception as e:
            print(f"ERROR {path}: {e}", file=sys.stderr)
            status = 1
            continue
        reports.append(r)
        if args.json_out:
            print(json.dumps(r, indent=2))
        else:
            print(format_report(r))
            if len(args.scheme) > 1:
                print("---")
        if not r["valid"]:
            status = 1
    return status


if __name__ == "__main__":
    sys.exit(main())
