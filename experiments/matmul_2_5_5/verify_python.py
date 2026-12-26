#!/usr/bin/env python3
"""Standalone exact verifier for <2,5,5> bilinear matrix-multiplication schemes.

Independent of the C++ checker: different language, different accumulation
order, and an explicit reconstruction of every Brent equation over Z.

Tensor convention (Leaps in Bounds / Kauers):
    <2,5,5> = sum_{i,j,k} a_{i j} ⊗ b_{j k} ⊗ c_{k i}
with
    U : 2 x 5   (10 entries, row-major)
    V : 5 x 5   (25 entries, row-major)
    W : 5 x 2   (10 entries, row-major; W[k,i] multiplies into C[i,k])

A scheme of rank R is three integer arrays
    U[R][10], V[R][25], W[R][10]
and is valid iff for every (i,j,j2,k,k2,i2)
    sum_r U[r, i,j] * V[r, j2,k] * W[r, k2,i2]
      == 1  if j==j2 and k==k2 and i==i2
      == 0  otherwise.

Usage:
    python3 verify_python.py scheme.json
    python3 verify_python.py scheme.yml
    python3 verify_python.py --self-test
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import List, Sequence, Tuple

N, M, P = 2, 5, 5
DIM_U, DIM_V, DIM_W = N * M, M * P, P * N  # 10, 25, 10
N_BRENT = DIM_U * DIM_V * DIM_W  # 2500


def parse_coeff(tok: str) -> int:
    tok = tok.strip()
    if "/" in tok:
        num, den = tok.split("/", 1)
        n, d = int(num), int(den)
        if d == 0 or n % d != 0:
            raise ValueError(f"non-integer coefficient {tok!r}")
        return n // d
    return int(tok)


def load_yaml_matmul(path: str) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    lines = text.splitlines()
    data_lines: List[str] = []
    in_data = False
    for raw in lines:
        if raw.strip().startswith("data:"):
            rest = raw.split("data:", 1)[1].strip()
            in_data = True
            if rest and rest != "|":
                data_lines.append(rest)
            continue
        if in_data:
            if raw.startswith(" ") or raw.startswith("\t") or raw.strip() == "":
                if ";" in raw:
                    data_lines.append(raw.strip())
                continue
            break
    if not data_lines:
        # bare data file: every non-empty line with two semicolons
        data_lines = [ln.strip() for ln in lines if ln.count(";") == 2]
    U, V, W = [], [], []
    for t, line in enumerate(data_lines, start=1):
        parts = line.split(";")
        if len(parts) != 3:
            raise ValueError(f"term {t}: expected 3 matrices separated by ';'")
        u = [parse_coeff(x) for x in parts[0].split()]
        v = [parse_coeff(x) for x in parts[1].split()]
        w = [parse_coeff(x) for x in parts[2].split()]
        if len(u) != DIM_U or len(v) != DIM_V or len(w) != DIM_W:
            raise ValueError(
                f"term {t}: shapes {len(u)},{len(v)},{len(w)} != {DIM_U},{DIM_V},{DIM_W}"
            )
        U.append(u)
        V.append(v)
        W.append(w)
    return U, V, W


def load_json(path: str) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    with open(path, "r", encoding="utf-8") as fh:
        obj = json.load(fh)
    if "terms" in obj:
        U, V, W = [], [], []
        for t in obj["terms"]:
            U.append([int(x) for x in t["u"]])
            V.append([int(x) for x in t["v"]])
            W.append([int(x) for x in t["w"]])
        return U, V, W
    U = [[int(x) for x in row] for row in obj["U"]]
    V = [[int(x) for x in row] for row in obj["V"]]
    W = [[int(x) for x in row] for row in obj["W"]]
    return U, V, W


def load_scheme(path: str):
    if path.endswith(".json"):
        return load_json(path)
    return load_yaml_matmul(path)


def flatten_ok(U, V, W) -> None:
    r = len(U)
    if not (len(V) == r and len(W) == r):
        raise ValueError("U, V, W rank mismatch")
    for i in range(r):
        if len(U[i]) != DIM_U or len(V[i]) != DIM_V or len(W[i]) != DIM_W:
            raise ValueError(f"term {i}: wrong factor length")


def reconstruct(U, V, W) -> List[int]:
    """Return the 2500 Brent coefficients in order (a, b, c) with
    a = i*M+j, b = j2*P+k, c = k2*N+i2, each factor row-major.
    Accumulation is term-major, then sparse nonzeros — independent of the
    C++ checker, which walks the 2500 equations outermost.
    """
    total = [0] * N_BRENT
    for r in range(len(U)):
        u, v, w = U[r], V[r], W[r]
        nz_u = [(a, u[a]) for a in range(DIM_U) if u[a] != 0]
        nz_v = [(b, v[b]) for b in range(DIM_V) if v[b] != 0]
        nz_w = [(c, w[c]) for c in range(DIM_W) if w[c] != 0]
        for a, ua in nz_u:
            for b, vb in nz_v:
                uv = ua * vb
                base = (a * DIM_V + b) * DIM_W
                for c, wc in nz_w:
                    total[base + c] += uv * wc
    return total


def expected_coeff(a: int, b: int, c: int) -> int:
    i, j = divmod(a, M)
    j2, k = divmod(b, P)
    k2, i2 = divmod(c, N)
    return 1 if (j == j2 and k == k2 and i == i2) else 0


def verify(U, V, W) -> dict:
    flatten_ok(U, V, W)
    # drop identically-zero terms for the reported rank, but they do not
    # change the tensor
    live = [
        r
        for r in range(len(U))
        if any(U[r]) and any(V[r]) and any(W[r])
    ]
    U2 = [U[r] for r in live]
    V2 = [V[r] for r in live]
    W2 = [W[r] for r in live]
    total = reconstruct(U2, V2, W2)
    discrepancies = []
    max_abs = 0
    n_bad = 0
    # scan equations in reverse order so the walk differs from C++
    for idx in range(N_BRENT - 1, -1, -1):
        a = idx // (DIM_V * DIM_W)
        rem = idx % (DIM_V * DIM_W)
        b = rem // DIM_W
        c = rem % DIM_W
        exp = expected_coeff(a, b, c)
        got = total[idx]
        diff = got - exp
        if diff != 0:
            n_bad += 1
            ad = abs(diff)
            if ad > max_abs:
                max_abs = ad
            if len(discrepancies) < 12:
                discrepancies.append(
                    {"a": a, "b": b, "c": c, "got": got, "expected": exp, "diff": diff}
                )
    return {
        "rank_input": len(U),
        "rank_live": len(live),
        "brent_equations": N_BRENT,
        "discrepancy_count": n_bad,
        "max_abs_discrepancy": max_abs,
        "ok": n_bad == 0,
        "sample_discrepancies": discrepancies,
        "field": "Z",
    }


def naive_scheme():
    """Standard algorithm: 50 products, one per (i,j,k)."""
    U, V, W = [], [], []
    for i in range(N):
        for j in range(M):
            for k in range(P):
                u = [0] * DIM_U
                v = [0] * DIM_V
                w = [0] * DIM_W
                u[i * M + j] = 1
                v[j * P + k] = 1
                w[k * N + i] = 1
                U.append(u)
                V.append(v)
                W.append(w)
    return U, V, W


def self_test() -> int:
    U, V, W = naive_scheme()
    res = verify(U, V, W)
    if not res["ok"] or res["rank_live"] != 50:
        print("SELF-TEST FAIL naive", res)
        return 1
    # corrupt one coefficient and demand a discrepancy
    U[0][0] = 2
    bad = verify(U, V, W)
    if bad["ok"] or bad["discrepancy_count"] == 0:
        print("SELF-TEST FAIL corruption not detected", bad)
        return 1
    print("SELF-TEST OK: naive rank-50 accepted, corruption rejected")
    return 0


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Exact Z verifier for <2,5,5> schemes")
    ap.add_argument("scheme", nargs="?", help="JSON or YAML/matmul scheme")
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--max-rank", type=int, default=None)
    args = ap.parse_args(argv)
    if args.self_test:
        rc = self_test()
        if rc != 0 or not args.scheme:
            return rc
    if not args.scheme:
        ap.error("scheme path required unless --self-test")
    U, V, W = load_scheme(args.scheme)
    res = verify(U, V, W)
    res["path"] = args.scheme
    print(json.dumps(res, indent=2))
    if args.max_rank is not None and res["rank_live"] > args.max_rank:
        print(f"RANK {res['rank_live']} exceeds max-rank {args.max_rank}", file=sys.stderr)
        return 2
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
