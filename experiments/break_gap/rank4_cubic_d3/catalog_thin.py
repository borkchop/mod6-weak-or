#!/usr/bin/env python3
"""Local-search catalog of thin full-rank cubics, then max-N probes."""
from __future__ import annotations

import argparse
import hashlib
import random
import subprocess
from pathlib import Path


def eval_poly(coeff, mons, R):
    Q = 3**R
    vals = []
    zeros = []
    for i in range(Q):
        y = []
        t = i
        for _ in range(R):
            y.append(t % 3)
            t //= 3
        s = 0
        for c, exp in zip(coeff, mons):
            if not c:
                continue
            v = 1
            for e, x in zip(exp, y):
                if e == 1:
                    v *= x
                elif e == 2:
                    v *= x * x
            s += c * v
        s %= 3
        vals.append(s)
        if s == 0:
            zeros.append(tuple(y))
    return vals, zeros


def monomials(R, homog):
    mons = []
    def rec(prefix):
        if len(prefix) == R:
            deg = sum(prefix)
            if deg == 0:
                return
            if homog:
                if deg in (1, 3):
                    mons.append(tuple(prefix))
            elif deg <= 3:
                mons.append(tuple(prefix))
            return
        for e in range(3):
            rec(prefix + [e])
    rec([])
    return mons


def full_rank(vals, R):
    Q = 3**R
    pts = []
    for i in range(Q):
        y = []
        t = i
        for _ in range(R):
            y.append(t % 3)
            t //= 3
        pts.append(tuple(y))
    index = {p: i for i, p in enumerate(pts)}
    for v in pts:
        if all(x == 0 for x in v):
            continue
        first = next(x for x in v if x)
        if first != 1:
            continue
        periodic = True
        for p in pts:
            q = tuple((p[i] + v[i]) % 3 for i in range(R))
            if vals[index[p]] != vals[index[q]]:
                periodic = False
                break
        if periodic:
            return False
    return True


def local_search(R, homog, seed, steps=800):
    rng = random.Random(seed)
    mons = monomials(R, homog)
    n = len(mons)
    while True:
        coeff = [rng.randrange(3) for _ in range(n)]
        if any(coeff):
            break
    vals, zeros = eval_poly(coeff, mons, R)
    z = len(zeros)
    for _ in range(steps):
        i = rng.randrange(n)
        old = coeff[i]
        neu = rng.randrange(3)
        if neu == old:
            continue
        coeff[i] = neu
        vals2, zeros2 = eval_poly(coeff, mons, R)
        z2 = len(zeros2)
        if z2 < z or (z2 == z and rng.random() < 0.15) or (z2 <= z + 3 and rng.random() < 0.02):
            vals, zeros, z = vals2, zeros2, z2
        else:
            coeff[i] = old
    vals, zeros = eval_poly(coeff, mons, R)
    return coeff, mons, vals, zeros


def zero_fingerprint(zeros):
    # canonical-ish: sorted zeros; not GL-invariant, but dedups identical sets
    return hashlib.sha1(repr(sorted(zeros)).encode()).hexdigest()[:12]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--R", type=int, default=4)
    ap.add_argument("--trials", type=int, default=80)
    ap.add_argument("--hom", action="store_true")
    ap.add_argument("--maxz", type=int, default=15)
    ap.add_argument("--out", default="thin_catalog.txt")
    args = ap.parse_args()

    catalog = []
    seen = set()
    for seed in range(1, args.trials + 1):
        coeff, mons, vals, zeros = local_search(args.R, args.hom, seed)
        z = len(zeros)
        fr = full_rank(vals, args.R)
        fp = zero_fingerprint(zeros)
        rec = {
            "seed": seed,
            "z": z,
            "full": fr,
            "fp": fp,
            "vals": vals,
            "zeros": zeros,
        }
        if fr and z <= args.maxz and fp not in seen:
            seen.add(fp)
            catalog.append(rec)
            print(f"seed={seed} |Z|={z} full=1 fp={fp} zeros={zeros}", flush=True)
        elif seed % 10 == 0:
            print(f"seed={seed} last |Z|={z} full={int(fr)} catalog={len(catalog)}", flush=True)

    catalog.sort(key=lambda r: (r["z"], r["fp"]))
    with open(args.out, "w") as f:
        for i, rec in enumerate(catalog):
            bfile = f"B_cat_{args.R}_{i}_z{rec['z']}.txt"
            Path(bfile).write_text(" ".join(map(str, rec["vals"])) + "\n")
            f.write(f"{i} z={rec['z']} fp={rec['fp']} file={bfile} zeros={rec['zeros']}\n")
    print(f"wrote {len(catalog)} templates to {args.out}")


if __name__ == "__main__":
    main()
