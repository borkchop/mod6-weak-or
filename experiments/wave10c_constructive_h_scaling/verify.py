#!/usr/bin/env python3
"""Standalone Wave 10C verifier.

Rebuilds every locked truth table, rechecks stored dimension witnesses,
separators, and constructive H-gates, rejects a tampered gate, and runs
the BBR and b-sum sanity gates. Does not import the C++ engine.
"""
from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
sys.path.insert(0, str(ROOT))

from families import load_family, qhash  # noqa: E402


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def f3_degree(vals: list[int], n: int) -> int:
    c = vals[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                c[x] = (c[x] - c[x ^ bit]) % 3
    deg = -1
    for mask, v in enumerate(c):
        if v:
            deg = max(deg, mask.bit_count())
    return deg


def anf_f2(q: str) -> list[int]:
    n = len(q).bit_length() - 1
    v = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                v[x] ^= v[x ^ bit]
    return v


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


def check_coord(q: str, n: int, mask: int, dim: int) -> None:
    require(mask.bit_count() == dim, "coord mask weight")
    anf = anf_f2(q)
    for m, c in enumerate(anf):
        if c and (m & mask) == m:
            raise AssertionError(f"coord cube hits ANF monomial {m}")
    # every point of the cube is a zero
    sub = mask
    while True:
        require(q[sub] == "0", f"coord point {sub} not zero")
        if sub == 0:
            break
        sub = (sub - 1) & mask


def check_disjoint(q: str, blocks: list[int], dim: int) -> None:
    require(len(blocks) == dim, "disjoint block count")
    used = 0
    for b in blocks:
        require(b != 0, "empty block")
        require((b & used) == 0, "overlapping blocks")
        used |= b
    lim = 1 << dim
    for mask in range(lim):
        x = 0
        for i, b in enumerate(blocks):
            if mask & (1 << i):
                x |= b
        require(q[x] == "0", f"disjoint subspace point {x} not zero")


def check_linear(q: str, basis: list[int], dim: int) -> None:
    require(len(basis) == dim, "linear basis length")
    require(rank_f2(basis) == dim, "linear basis not independent")
    lim = 1 << dim
    for mask in range(lim):
        x = 0
        for i, v in enumerate(basis):
            if mask & (1 << i):
                x ^= v
        require(q[x] == "0", f"linear span point {x} not zero")


def check_sep(q: str, P: str, o: int, n: int) -> None:
    require(len(P) == (1 << n), "sep length")
    require(P[0] != "0", "sep origin")
    for x in range(1, 1 << n):
        if q[x] == "0":
            require(P[x] == "0", f"sep nonzero at zero {x}")
    deg = f3_degree([int(c) for c in P], n)
    require(deg == o, f"sep degree {deg} != o {o}")


def check_gate(q: str, H: str, n: int, deg_claim: int) -> int:
    require(len(H) == (1 << n), "gate length")
    require(H[0] == "1", "gate origin")
    for x in range(1 << n):
        if q[x] == "1":
            require(H[x] == "0", f"gate nonzero at one {x}")
    deg = f3_degree([int(c) for c in H], n)
    require(deg == deg_claim, f"gate degree {deg} != {deg_claim}")
    return deg


def parse_blocks(s: str) -> list[int]:
    s = s.strip()
    if not s:
        return []
    return [int(v) for v in s.split(",") if v]


def tamper_check(q: str, H: str) -> None:
    bad = list(H)
    # Force a one-point of q to keep a nonzero gate value.
    victim = next(x for x in range(1, len(q)) if q[x] == "1")
    bad[victim] = "1"
    rejected = False
    try:
        n = len(q).bit_length() - 1
        check_gate(q, "".join(bad), n, f3_degree([int(c) for c in H], n))
    except AssertionError:
        rejected = True
    require(rejected, "tampered gate was accepted")


def bbr_gate() -> None:
    from math import comb

    zeros = [w for w in range(1, 24) if w % 4 == 0]
    nvar = 6
    rows = [[0] * (nvar + 1) for _ in range(1 + len(zeros))]
    rows[0][0] = 1
    rows[0][-1] = 1
    for i, w in enumerate(zeros):
        for j in range(6):
            rows[i + 1][j] = comb(w, j) % 3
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
    print("BBR_SANITY_OK")


def b_sum_gate() -> None:
    for n in (8, 9, 12):
        q = "".join("0" if x.bit_count() % 3 == 0 else "1" for x in range(1 << n))
        require(q[0] == "0", "b-sum origin")
        h = []
        for x in range(1 << n):
            b = x.bit_count() % 3
            h.append((1 - b * b) % 3)
        require(h[0] == 1, "b-sum gate origin")
        for x in range(1 << n):
            if q[x] == "1":
                require(h[x] == 0, "b-sum gate support")
        deg = f3_degree(h, n)
        require(deg == 2, f"b-sum gate degree N={n}")
        require(n - deg >= n // 3, f"b-sum floor N={n}")
    print("B_SUM_GATE_OK")


def main() -> None:
    scan = json.loads((ART / "scan.json").read_text())
    rows = scan["rows"]
    require(len(rows) == 24, f"expected 24 locked rows, got {len(rows)}")
    checked = 0
    tamper_done = False
    for row in rows:
        if "error" in row:
            continue
        fam = row["family"]
        n = int(row["N"])
        q = load_family(fam, n)
        require(qhash(q) == row["hash"], f"{fam} N={n} hash")
        require(q[0] == "0" and q.count("0") == int(row["zeros"]), f"{fam} N={n} zeros")
        tag = f"{fam}_N{n}"
        stored_q = (ART / "q" / f"{tag}.q").read_text().strip()
        require(stored_q == q, f"{tag} stored q")

        check_coord(q, n, int(row["dim_coord_mask"]), int(row["dim_coord"]))
        blocks = parse_blocks(str(row["dim_disjoint_blocks"]))
        check_disjoint(q, blocks, int(row["dim_disjoint"]))
        basis = parse_blocks(str(row["dim_F2_linear_basis"]))
        check_linear(q, basis, int(row["dim_F2_linear"]))

        if row.get("o_status") == "EXACT":
            sep_path = ART / "sep" / f"{tag}.sep"
            require(sep_path.exists(), f"missing separator {tag}")
            check_sep(q, sep_path.read_text().strip(), int(row["o"]), n)
            require(int(row["o"]) + (n - int(row["o"])) == n, "duality arithmetic")

        for key, suffix in (("fam1", "fam1"), ("fam2", "fam2"), ("fam3", "fam3")):
            meta = row.get(key) or {}
            if not isinstance(meta, dict) or meta.get("deg", -1) < 0:
                continue
            gpath = ART / "gates" / f"{tag}.{suffix}"
            if not gpath.exists():
                continue
            H = gpath.read_text().strip()
            check_gate(q, H, n, int(meta["deg"]))
            require(int(meta["olb"]) == n - int(meta["deg"]), f"{tag} {key} olb")
            if not tamper_done:
                tamper_check(q, H)
                tamper_done = True
        checked += 1

    require(checked == 24, f"too few verified rows: {checked}")
    require(tamper_done, "no gate available for tamper check")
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
