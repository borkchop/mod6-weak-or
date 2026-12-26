#!/usr/bin/env python3
"""Exact B_3 scan of structured cubic families. Calls the compiled solver."""
from __future__ import annotations

import argparse
import random
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOLVER = Path("/tmp/b3_solver")


def popcnt(x: int) -> int:
    return x.bit_count()


def bits(q: list[int]) -> str:
    return "".join("1" if v else "0" for v in q)


def b3(n: int, q: list[int]) -> int:
    p = subprocess.run(
        [str(SOLVER), "b3", str(n)],
        input=bits(q),
        text=True,
        capture_output=True,
        check=True,
    )
    return int(p.stdout.strip())


def anf_degree(q: list[int], n: int) -> int:
    a = q[:]
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] ^= a[m ^ bit]
    d = 0
    for m, c in enumerate(a):
        if c:
            d = max(d, popcnt(m))
    return d


def e123(n: int) -> list[int]:
    return [0 if popcnt(x) % 4 == 0 else 1 for x in range(1 << n)]


def subcube(n: int, codim: int) -> list[int]:
    mask = (1 << codim) - 1
    return [0 if (x & mask) == 0 else 1 for x in range(1 << n)]


def disjoint(n: int, blocks: int) -> list[int]:
    bs = max(1, n // blocks)
    q = [0] * (1 << n)
    for x in range(1, 1 << n):
        s = 0
        for b in range(blocks):
            prod = 1
            for i in range(3):
                bit = b * bs + i
                if bit >= n:
                    prod = 0
                    break
                prod &= (x >> bit) & 1
            s ^= prod
        q[x] = s
    return q


def bent_pairs(n: int) -> list[int]:
    q = [0] * (1 << n)
    for x in range(1 << n):
        v = 0
        for i in range(0, n - 1, 2):
            v ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1)
        q[x] = v
    return q


def flip_mon(q: list[int], mon: int) -> None:
    for x in range(mon, len(q)):
        if x & mon == mon:
            q[x] ^= 1
    q[0] = 0


def cubic_mons(n: int) -> list[int]:
    mons = []
    for i in range(n):
        mons.append(1 << i)
    for i in range(n):
        for j in range(i + 1, n):
            mons.append((1 << i) | (1 << j))
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                mons.append((1 << i) | (1 << j) | (1 << k))
    return mons


def rand_cubic(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    mons = cubic_mons(n)
    coef = [rng.randrange(2) for _ in mons]
    if not any(c and popcnt(m) == 3 for m, c in zip(mons, coef)):
        for i, m in enumerate(mons):
            if popcnt(m) == 3:
                coef[i] = 1
                break
    q = [0] * (1 << n)
    for m, c in zip(mons, coef):
        if c:
            flip_mon(q, m)
    return q


def lowrank(n: int, r: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    forms = [rng.randrange(1 << n) for _ in range(r)]
    ac = [0] * (1 << r)
    for m in range(1, 1 << r):
        if popcnt(m) <= 3:
            ac[m] = rng.randrange(2)
    tab = [0] * (1 << r)
    for y in range(1 << r):
        v = 0
        for m in range(1, 1 << r):
            if ac[m] and (y & m) == m:
                v ^= 1
        tab[y] = v
    q = [0] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, f in enumerate(forms):
            if popcnt(x & f) & 1:
                y |= 1 << i
        q[x] = tab[y]
    q[0] = 0
    return q


def blocksym(n: int) -> list[int]:
    mid = n // 2
    q = [0] * (1 << n)
    for x in range(1 << n):
        w1 = popcnt(x & ((1 << mid) - 1))
        w2 = popcnt(x >> mid)
        q[x] = ((w1 % 4) != 0) ^ ((w2 % 4) != 0)
    return q


def families(n: int) -> list[tuple[str, list[int]]]:
    out = [
        ("e123", e123(n)),
        ("subcube3", subcube(n, 3)),
        ("disjoint4", disjoint(n, 4)),
        ("blocksym_e123_xor", blocksym(n)),
        ("bent_pairs", bent_pairs(n)),
    ]
    rng = random.Random(1000 + n)
    mons = cubic_mons(n)
    cubs = [m for m in mons if popcnt(m) == 3]
    q = bent_pairs(n)
    for _ in range(3):
        flip_mon(q, cubs[rng.randrange(len(cubs))])
    out.append(("bent_plus_3cubics", q))
    q = e123(n)
    for _ in range(4):
        flip_mon(q, mons[rng.randrange(len(mons))])
    out.append(("e123_plus_4", q))
    q = e123(n)
    for m in mons:
        if (m & 1) and popcnt(m) == 3:
            flip_mon(q, m)
    out.append(("e123_hyperplane_cubics_x0", q))
    for seed in range(3):
        out.append((f"rand_{seed}", rand_cubic(n, seed)))
    for r in (3, 4, 5):
        q = lowrank(n, r, 50 + r)
        if anf_degree(q, n) <= 3:
            out.append((f"lowrank_r{r}", q))
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmin", type=int, default=12)
    ap.add_argument("--nmax", type=int, default=16)
    ap.add_argument("--out", default=str(ROOT / "artifacts" / "family_scan.tsv"))
    args = ap.parse_args()
    if not SOLVER.exists():
        raise SystemExit("compile /tmp/b3_solver first")
    rows = ["N\tfamily\tdeg\tzeros\tB3\te123_B3"]
    for n in range(args.nmin, args.nmax + 1):
        base = None
        for name, q in families(n):
            deg = anf_degree(q, n)
            if deg > 3:
                continue
            val = b3(n, q)
            if name == "e123":
                base = val
            zeros = sum(1 for v in q if v == 0)
            rows.append(f"{n}\t{name}\t{deg}\t{zeros}\t{val}\t{base}")
            print(rows[-1], flush=True)
    Path(args.out).write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
