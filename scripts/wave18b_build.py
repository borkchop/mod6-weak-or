#!/usr/bin/env python3
"""Build Wave 18B generator-matrix witnesses from the two M=18 cyclic seeds.

The seeds are the Wave 13F cyclic codes. This script punctures, direct-sums
with the identity or the simplex code, and shortens. Every emitted matrix is
checked for rank before it is written. Weight certification is left to
scripts/verify_wave18b.py.
"""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data" / "wave18b" / "codes.json"

SEEDS = {
    "c42": {"n": 42, "g": 0x7776C7},
    "c46": {"n": 46, "g": 0x1104155},
}


def deg(g: int) -> int:
    return g.bit_length() - 1


def cyclic_columns(n: int, g: int) -> tuple[list[int], int]:
    k = n - deg(g)
    cols = []
    for j in range(n):
        col = 0
        for i in range(k):
            e = j - i
            if e >= 0 and (g >> e) & 1:
                col |= 1 << i
        cols.append(col)
    return cols, k


def rank(cols: list[int]) -> int:
    piv: dict[int, int] = {}
    r = 0
    for v in cols:
        x = v
        while x:
            p = x.bit_length() - 1
            if p in piv:
                x ^= piv[p]
            else:
                piv[p] = x
                r += 1
                break
    return r


def puncture(cols: list[int], drop: list[int]) -> list[int]:
    banned = set(drop)
    return [c for i, c in enumerate(cols) if i not in banned]


def shorten_once(cols: list[int]) -> list[int]:
    pos = next(i for i, c in enumerate(cols) if c != 0)
    piv = cols[pos]
    b = (piv & -piv).bit_length() - 1
    out = []
    for j, c in enumerate(cols):
        if j == pos:
            continue
        if (c >> b) & 1:
            c ^= piv
        low = c & ((1 << b) - 1)
        high = c >> (b + 1)
        out.append(low | (high << b))
    return out


def shorten_to(cols: list[int], dim: int, target: int) -> tuple[list[int], int]:
    cur = list(cols)
    d = dim
    while d > target:
        cur = shorten_once(cur)
        d -= 1
        if rank(cur) != d:
            raise RuntimeError(f"shorten dropped rank to {rank(cur)} expected {d}")
    return cur, d


def identity(a: int) -> tuple[list[int], int]:
    return [1 << i for i in range(a)], a


def simplex(k: int) -> tuple[list[int], int]:
    return list(range(1, 1 << k)), k


def direct_sum(parts: list[tuple[list[int], int]]) -> tuple[list[int], int]:
    cols: list[int] = []
    offset = 0
    for pcols, dim in parts:
        for c in pcols:
            cols.append(c << offset)
        offset += dim
    return cols, offset


def emit(codes: list[dict], cid: str, M: int, cols: list[int], N: int, construction: dict) -> None:
    if rank(cols) != N:
        raise RuntimeError(f"{cid}: rank {rank(cols)} != {N}")
    codes.append(
        {
            "id": cid,
            "M": M,
            "N": N,
            "s": len(cols),
            "columns": [format(c, "x") for c in cols],
            "construction": construction,
        }
    )


def main() -> None:
    codes: list[dict] = []
    built = {}
    for name, spec in SEEDS.items():
        cols, k = cyclic_columns(spec["n"], spec["g"])
        built[name] = (cols, k)
        emit(
            codes,
            name,
            18,
            cols,
            k,
            {"type": "cyclic", "n": spec["n"], "generator": format(spec["g"], "x")},
        )
        pcols = puncture(cols, [0])
        built[name + "p"] = (pcols, k)
        emit(
            codes,
            name + "p",
            18,
            pcols,
            k,
            {
                "type": "puncture",
                "parent": name,
                "drop": [0],
            },
        )

    # Best length-45 parent: punctured [46,22].
    base_cols, base_dim = built["c46p"]
    i1, d1 = identity(1)
    s6, d6 = simplex(6)

    sum23, n23 = direct_sum([(base_cols, base_dim), (i1, d1)])
    emit(
        codes,
        "m18_n23",
        18,
        sum23,
        n23,
        {"type": "direct_sum", "parts": ["c46p", "I1"]},
    )

    sum28, n28 = direct_sum([(base_cols, base_dim), (s6, d6)])
    emit(
        codes,
        "m18_n28",
        18,
        sum28,
        n28,
        {"type": "direct_sum", "parts": ["c46p", "S6"]},
    )

    sum29, n29 = direct_sum([(base_cols, base_dim), (s6, d6), (i1, d1)])
    emit(
        codes,
        "m18_n29",
        18,
        sum29,
        n29,
        {"type": "direct_sum", "parts": ["c46p", "S6", "I1"]},
    )

    for N in range(24, 28):
        cols, dim = shorten_to(sum28, n28, N)
        emit(
            codes,
            f"m18_n{N}",
            18,
            cols,
            dim,
            {"type": "shorten", "parent": "m18_n28", "target_N": N},
        )

    # Weak but explicit bounds for N=30..32, by shortening S_12 plus the base.
    s12, d12 = simplex(12)
    sum34, n34 = direct_sum([(base_cols, base_dim), (s12, d12)])
    emit(
        codes,
        "m18_n34_weak",
        18,
        sum34,
        n34,
        {"type": "direct_sum", "parts": ["c46p", "S12"]},
    )
    for N in (30, 31, 32):
        cols, dim = shorten_to(sum34, n34, N)
        emit(
            codes,
            f"m18_n{N}_weak",
            18,
            cols,
            dim,
            {"type": "shorten", "parent": "m18_n34_weak", "target_N": N},
        )

    OUT.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "wave": "18B",
        "seeds": {k: {"n": v["n"], "generator": format(v["g"], "x")} for k, v in SEEDS.items()},
        "codes": codes,
    }
    OUT.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"wrote {len(codes)} codes to {OUT}")
    for c in codes:
        print(f"  {c['id']}: M={c['M']} N={c['N']} s={c['s']}")


if __name__ == "__main__":
    main()
