#!/usr/bin/env python3
"""Independent verifier for B_3 primal/dual witnesses and F_3 separators.

Checks
  * primal: A_{K+3} v = 1 (mod 3)
  * dual:   A_{K+2}^T w = 0 (mod 3) and 1^T w != 0 (mod 3)
  * separator P of degree <= K+2 with P(0)=1 and P=0 on Z(q)\\{0}
  * tampered witnesses are rejected
"""
from __future__ import annotations

import argparse
import sys
from pathlib import Path


def popcnt(x: int) -> int:
    return x.bit_count()


def load_q(path: Path) -> tuple[int, list[int]]:
    lines = path.read_text().strip().splitlines()
    n = int(lines[0])
    bits = lines[1].strip()
    if len(bits) != (1 << n):
        raise SystemExit(f"q length {len(bits)} != 2^{n}")
    q = [1 if c == "1" else 0 for c in bits]
    if q[0] != 0:
        raise SystemExit("q(0) != 0")
    return n, q


def load_sparse(path: Path) -> tuple[str, int, dict[int, int]]:
    lines = path.read_text().strip().splitlines()
    tag, n_s, cnt_s = lines[0].split()
    n, cnt = int(n_s), int(cnt_s)
    vals: dict[int, int] = {}
    for line in lines[1:]:
        i_s, v_s = line.split()
        i, v = int(i_s), int(v_s)
        if v not in (1, 2):
            raise SystemExit(f"bad sparse value {v} in {path}")
        vals[i] = v
    if len(vals) != cnt:
        raise SystemExit(f"sparse count mismatch in {path}")
    return tag, n, vals


def is_column(q: list[int], t: int) -> bool:
    return t != 0 and popcnt(t) % 3 == 0 and q[t] == 1


def check_primal(n: int, q: list[int], k: int, v: dict[int, int]) -> None:
    L = 1 << n
    M = k + 3
    for t, val in v.items():
        if not (0 <= t < L):
            raise SystemExit(f"primal index {t} out of range")
        if not is_column(q, t):
            raise SystemExit(f"primal support {t} is not a column")
        if val not in (1, 2):
            raise SystemExit("primal value")
    # zeta down
    f = [0] * L
    for t, val in v.items():
        f[t] = val
    for i in range(n):
        bit = 1 << i
        for m in range(L):
            if m & bit:
                f[m] = (f[m] + f[m ^ bit]) % 3
    for u in range(L):
        if popcnt(u) >= M and f[u] != 1:
            raise SystemExit(f"primal fail at row {u}: got {f[u]}")


def check_dual(n: int, q: list[int], k_star: int, w: dict[int, int]) -> None:
    """Dual is for matrix A_{K*+2}, i.e. rows with weight >= K*+2."""
    L = 1 << n
    M = k_star + 2
    ww = [0] * L
    for u, val in w.items():
        if not (0 <= u < L):
            raise SystemExit(f"dual index {u} out of range")
        if popcnt(u) < M:
            raise SystemExit(f"dual support {u} has weight < {M}")
        ww[u] = val
    total = sum(ww) % 3
    if total == 0:
        raise SystemExit("dual pairs to 0 against 1")
    up = ww[:]
    for i in range(n):
        bit = 1 << i
        for m in range(L):
            if (m & bit) == 0:
                up[m] = (up[m] + up[m | bit]) % 3
    for t in range(1, L):
        if is_column(q, t) and up[t] != 0:
            raise SystemExit(f"dual fail at column {t}: {up[t]}")


def mobius_f3(vals: list[int], n: int) -> list[int]:
    a = vals[:]
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] = (a[m] - a[m ^ bit]) % 3
    return a


def degree_f3(vals: list[int], n: int) -> int:
    mu = mobius_f3(vals, n)
    d = 0
    for m, c in enumerate(mu):
        if c:
            d = max(d, popcnt(m))
    return d


def check_separator(n: int, q: list[int], k: int, p: list[int]) -> None:
    L = 1 << n
    if len(p) != L:
        raise SystemExit("separator length")
    if any(x not in (0, 1, 2) for x in p):
        raise SystemExit("separator value")
    if p[0] != 1:
        raise SystemExit("separator P(0) != 1")
    for x in range(1, L):
        if q[x] == 0 and p[x] != 0:
            raise SystemExit(f"separator nonzero on zero {x}")
    deg = degree_f3(p, n)
    if deg > k + 2:
        raise SystemExit(f"separator degree {deg} > {k + 2}")


def tamper_rejected(n: int, q: list[int], k: int, v: dict[int, int], w: dict[int, int], p: list[int] | None) -> None:
    # Flip one primal value if possible, else a legal column coefficient.
    vt = dict(v)
    if vt:
        t0 = next(iter(vt))
        vt[t0] = 1 if vt[t0] != 1 else 2
    else:
        # insert an illegal or wrong coefficient on the first column
        for t in range(1, 1 << n):
            if is_column(q, t):
                vt[t] = 1
                break
    try:
        check_primal(n, q, k, vt)
    except SystemExit:
        pass
    else:
        raise SystemExit("tampered primal was accepted")

    if k >= 1:
        wt = dict(w)
        if not wt:
            raise SystemExit("empty dual for K>=1")
        u0 = next(iter(wt))
        wt[u0] = 1 if wt[u0] != 1 else 2
        try:
            check_dual(n, q, k, wt)
        except SystemExit:
            pass
        else:
            raise SystemExit("tampered dual was accepted")

    if p is not None:
        pt = p[:]
        pt[0] = 0 if pt[0] != 0 else 1
        try:
            check_separator(n, q, k, pt)
        except SystemExit:
            pass
        else:
            raise SystemExit("tampered separator was accepted")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("prefix")
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--sep", default="")
    args = ap.parse_args()
    prefix = Path(args.prefix)
    n, q = load_q(Path(str(prefix) + ".q"))
    tag, n2, v = load_sparse(Path(str(prefix) + ".v"))
    if tag != "PRIMAL" or n2 != n:
        raise SystemExit("bad primal header")
    check_primal(n, q, args.k, v)
    w: dict[int, int] = {}
    if args.k >= 1:
        tag, n2, w = load_sparse(Path(str(prefix) + ".w"))
        if tag != "DUAL" or n2 != n:
            raise SystemExit("bad dual header")
        check_dual(n, q, args.k, w)
    p = None
    if args.sep:
        raw = Path(args.sep).read_text().strip().split()
        # origin_f3 output: degree, then a concatenated 2^n-digit separator table.
        deg = int(raw[0])
        table = raw[1]
        if len(table) < (1 << n):
            raise SystemExit("separator table too short")
        p = [int(c) for c in table[: 1 << n]]
        if deg > args.k + 2:
            raise SystemExit(f"reported separator degree {deg} > K+2")
        check_separator(n, q, args.k, p)
    tamper_rejected(n, q, args.k, v, w, p)
    print(f"VERIFIED N={n} B3={args.k} primal=ok dual={'ok' if args.k >= 1 else 'n/a'} sep={'ok' if p is not None else 'skipped'} tamper=rejected")


if __name__ == "__main__":
    main()
