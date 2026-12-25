#!/usr/bin/env python3
"""Exact completion of a frozen matching-vector core by enumerating survivors.

Used when SA leaves a handful of bad pairs: freeze the clean core, list every
left/right vector that still matches the core, and search for a maximum set of
new isotropic pairs among those survivors.
"""

from __future__ import annotations

import argparse
import itertools
from pathlib import Path


def load_txt(path: Path):
    lines = path.read_text(encoding="utf-8").strip().splitlines()
    n, m = map(int, lines[0].split())
    u = [tuple(map(int, lines[1 + i].split())) for i in range(m)]
    v = [tuple(map(int, lines[1 + m + i].split())) for i in range(m)]
    return n, u, v


def save_txt(path: Path, u, v) -> None:
    n = len(u[0])
    lines = [f"{n} {len(u)}"]
    for row in u:
        lines.append(" ".join(str(x) for x in row))
    for row in v:
        lines.append(" ".join(str(x) for x in row))
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def ip(a, b) -> int:
    return sum(x * y for x, y in zip(a, b)) % 6


def decode(idx: int, n: int) -> tuple[int, ...]:
    out = []
    for _ in range(n):
        out.append(idx % 6)
        idx //= 6
    return tuple(out)


def survivors(n: int, U, V):
    nvec = 6 ** n
    good_u = []
    good_v = []
    for idx in range(nvec):
        vec = decode(idx, n)
        ok_u = all(ip(vec, V[j]) != 0 for j in range(len(V)))
        ok_v = all(ip(U[i], vec) != 0 for i in range(len(U)))
        if ok_u:
            good_u.append(vec)
        if ok_v:
            good_v.append(vec)
    return good_u, good_v


def candidate_pairs(good_u, good_v):
    pairs = []
    for u in good_u:
        for v in good_v:
            if ip(u, v) == 0:
                pairs.append((u, v))
    return pairs


def pair_ok(p, q) -> bool:
    u1, v1 = p
    u2, v2 = q
    return ip(u1, v2) != 0 and ip(u2, v1) != 0


def max_pair_set(cands, target: int, node_limit: int = 2_000_000):
    """Maximum matching-compatible subset of candidate pairs, up to target."""
    best = []
    nodes = 0

    def rec(start: int, chosen: list) -> bool:
        nonlocal best, nodes
        nodes += 1
        if nodes > node_limit:
            return False
        if len(chosen) > len(best):
            best = chosen[:]
            if len(best) >= target:
                return True
        if len(chosen) + (len(cands) - start) <= len(best):
            return False
        for i in range(start, len(cands)):
            p = cands[i]
            if all(pair_ok(p, q) for q in chosen):
                chosen.append(p)
                if rec(i + 1, chosen):
                    return True
                chosen.pop()
        return False

    rec(0, [])
    return best, nodes


def complete(src: Path, drop: list[int], target_extra: int, dst: Path) -> dict:
    n, U, V = load_txt(src)
    keep = [i for i in range(len(U)) if i not in set(drop)]
    Uf = [U[i] for i in keep]
    Vf = [V[i] for i in keep]
    good_u, good_v = survivors(n, Uf, Vf)
    cands = candidate_pairs(good_u, good_v)
    chosen, nodes = max_pair_set(cands, target_extra)
    rec = {
        "n": n,
        "frozen": len(Uf),
        "drop": drop,
        "goodU": len(good_u),
        "goodV": len(good_v),
        "cands": len(cands),
        "added": len(chosen),
        "nodes": nodes,
        "M": len(Uf) + len(chosen),
    }
    if chosen:
        Un = Uf + [p[0] for p in chosen]
        Vn = Vf + [p[1] for p in chosen]
        save_txt(dst, Un, Vn)
        rec["saved"] = str(dst)
    return rec


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("dst")
    ap.add_argument("--drop", required=True, help="comma-separated indices to free")
    ap.add_argument("--target-extra", type=int, default=0)
    args = ap.parse_args()
    drop = [int(x) for x in args.drop.split(",") if x != ""]
    target = args.target_extra or len(drop)
    rec = complete(Path(args.src), drop, target, Path(args.dst))
    print(rec)


if __name__ == "__main__":
    main()
