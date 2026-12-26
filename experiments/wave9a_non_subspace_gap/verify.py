#!/usr/bin/env python3
"""Standalone Wave 9A verifier.

Rebuilds the locked prototype truth tables, checks every stored dim_max
witness basis, rejects a tampered basis, and runs the BBR and b-sum gates.
Does not import the search prototypes. Does not recompute origin degree.
"""
from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def e123(n: int) -> str:
    return "".join("0" if x.bit_count() % 4 == 0 else "1" for x in range(1 << n))


def dickson(n: int) -> str:
    r = n // 2
    out = []
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        out.append(str(s))
    return "".join(out)


def bent_cubic(n: int) -> str:
    m = n // 2
    out = []
    for x in range(1 << n):
        y = x & ((1 << m) - 1)
        z = x >> m
        s = (y & z).bit_count() & 1
        if n % 2:
            s ^= (x >> (n - 1)) & 1
        s ^= (x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1)
        out.append(str(s))
    return "".join(out)


def proto_rand(n: int, seed: int) -> str:
    """Prototype cubic used only for the locked N=12 pilot row."""
    s = seed if seed else 1
    mask = (1 << 64) - 1

    def rnd() -> int:
        nonlocal s
        s ^= (s << 7) & mask
        s ^= s >> 9
        s ^= (s << 8) & mask
        s &= mask
        return s

    anf = [0] * (1 << n)
    for m in range(1, 1 << n):
        if m.bit_count() <= 3:
            anf[m] = rnd() & 1
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                anf[x] ^= anf[x ^ bit]
    anf[0] = 0
    return "".join(str(v) for v in anf)


def rebuild(family: str, n: int, seed: int) -> str:
    if family == "e123":
        return e123(n)
    if family == "dickson":
        return dickson(n)
    if family == "bent_cubic":
        return bent_cubic(n)
    if family == "proto_rand":
        return proto_rand(n, seed)
    raise KeyError(family)


def rank_f2(vectors: list[int]) -> int:
    basis: list[int] = []
    for v in vectors:
        x = v
        for b in basis:
            x = min(x, x ^ b)
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def check_basis(q: str, basis: list[int], dim: int) -> None:
    nspan = 1 << len(basis)
    require(len(basis) == dim, "basis length")
    require(rank_f2(basis) == dim, "basis not independent")
    for mask in range(nspan):
        x = 0
        for i, v in enumerate(basis):
            if mask & (1 << i):
                x ^= v
        require(q[x] == "0", f"span point {x} is not a zero")


def load_rows() -> list[dict[str, str]]:
    lines = (ART / "locked.tsv").read_text().splitlines()
    header = lines[0].split("\t")
    return [dict(zip(header, ln.split("\t"))) for ln in lines[1:] if ln.strip()]


def tamper_check(row: dict[str, str]) -> None:
    n = int(row["N"])
    q = rebuild(row["family"], n, int(row["seed"]))
    basis = [int(v) for v in row["basis"].split(",") if v]
    bad = basis[:]
    # Replace the last basis vector by a point outside Z, if one exists.
    victim = next(x for x in range(1, 1 << n) if q[x] == "1")
    bad[-1] = victim
    rejected = False
    try:
        check_basis(q, bad, int(row["dim_max"]))
    except AssertionError:
        rejected = True
    require(rejected, "tampered basis was accepted")


def bbr_gate() -> None:
    # Classical BBR scale: e1+e2+e3 at N=23 has a symmetric separator of degree 5.
    # Weight system over F3: f(w) = sum_{j<=5} c_j * binom(w,j) mod 3.
    from math import comb

    zeros = [w for w in range(1, 24) if w % 4 == 0]
    # Known Wave 6D/8A separator coefficients are not required; existence of
    # some degree-<=5 symmetric separator is the sanity check.
    nvar = 6
    rows = [[0] * (nvar + 1) for _ in range(1 + len(zeros))]
    rows[0][0] = 1
    rows[0][-1] = 1
    for i, w in enumerate(zeros):
        for j in range(6):
            rows[i + 1][j] = comb(w, j) % 3
    # Gaussian elimination over F3.
    piv = [-1] * nvar
    r = 0
    for c in range(nvar):
        sel = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if sel is None:
            continue
        rows[r], rows[sel] = rows[sel], rows[r]
        if rows[r][c] == 2:
            rows[r] = [(2 * v) % 3 for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                f = rows[i][c]
                rows[i] = [(rows[i][j] - f * rows[r][j]) % 3 for j in range(nvar + 1)]
        piv[c] = r
        r += 1
    for row in rows:
        if all(v == 0 for v in row[:-1]):
            require(row[-1] == 0, "e123 N=23 has no degree-5 symmetric separator")
    require(int(load_rows()[0]["dim_max"]) == 4, "e123 N=8 locked dim")
    print("BBR_SANITY_OK")


def b_sum_gate() -> None:
    for n in (8, 9, 12):
        q = "".join("0" if x.bit_count() % 3 == 0 else "1" for x in range(1 << n))
        require(q[0] == "0", "b-sum origin")
        # Explicit gate H = 1 - b^2, b = wt mod 3, vanishes on q=1 and has degree 2.
        h = []
        for x in range(1 << n):
            b = x.bit_count() % 3
            h.append((1 - b * b) % 3)
        require(h[0] == 1, "b-sum gate origin")
        for x in range(1 << n):
            if q[x] == "1":
                require(h[x] == 0, "b-sum gate support")
        # Mobius degree over F3.
        a = h[:]
        for i in range(n):
            bit = 1 << i
            for m in range(1 << n):
                if m & bit:
                    a[m] = (a[m] - a[m ^ bit]) % 3
        deg = max(m.bit_count() for m in range(1 << n) if a[m])
        require(deg == 2, f"b-sum gate degree N={n}")
        require(n - deg >= n // 3, f"b-sum floor N={n}")
    print("B_SUM_GATE_OK")


def main() -> None:
    rows = load_rows()
    require(len(rows) == 8, f"expected 8 locked rows, got {len(rows)}")
    checked = 0
    for row in rows:
        require(row["status"] == "EXACT", row["name"])
        n = int(row["N"])
        q = rebuild(row["family"], n, int(row["seed"]))
        require(len(q) == (1 << n) and q[0] == "0", row["name"])
        require(q.count("0") == int(row["zeros"]), f"{row['name']} zero count")
        basis = [int(v) for v in row["basis"].split(",") if v]
        check_basis(q, basis, int(row["dim_max"]))
        checked += 1
    tamper_check(rows[2])
    print("TAMPER_REJECTED")
    bbr_gate()
    b_sum_gate()
    print(f"VERIFIED {checked}/{checked}")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFY_FAIL {exc}", file=sys.stderr)
        sys.exit(1)
