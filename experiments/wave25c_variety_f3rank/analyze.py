#!/usr/bin/env python3
"""Wave 25C analysis: restriction-free F3 origin degree on F2 varieties."""
from __future__ import annotations

import json
import os
import random
import subprocess
import sys
import time
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
ENGINE = os.path.join(HERE, "engine")
OUT = os.path.join(HERE, "certificates.json")
T0 = time.time()
LIMIT = 170.0


def left() -> float:
    return LIMIT - (time.time() - T0)


def run_engine(args, payload: str) -> str:
    proc = subprocess.run(
        [ENGINE, *map(str, args)],
        input=payload,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(proc.stderr or proc.stdout or "engine failed")
    return proc.stdout


def degree_of(n: int, anf: str) -> int:
    return int(run_engine(["degree", n], anf + "\n").strip())


def stats(n: int, anf: str) -> dict:
    return json.loads(run_engine(["stats", n], anf + "\n"))


def batch(n: int, anfs: list[str]) -> list[dict]:
    out = run_engine(["batch", n], "\n".join(anfs) + "\n")
    rows = []
    for line in out.splitlines():
        parts = line.split()
        rec = {parts[i]: int(parts[i + 1]) for i in range(0, len(parts), 2)}
        rows.append(rec)
    return rows


def anf_from(mons) -> str:
    mons = sorted(set(int(s) for s in mons))
    return ",".join(map(str, mons)) if mons else "1"


def elementary(n, d):
    return anf_from(s for s in range(1, 1 << n) if bin(s).count("1") == d)


def e1e2(n):
    return anf_from(s for s in range(1, 1 << n) if bin(s).count("1") in (1, 2))


def matching(n):
    return anf_from((1 << i) | (1 << (i + 1)) for i in range(0, n - 1, 2))


def parity(n):
    return anf_from(1 << i for i in range(n))


def or_bits(n, d):
    return anf_from(range(1, 1 << min(d, n)))


def disjoint(n, d):
    mons, i = [], 0
    while i + d <= n:
        mask = 0
        for k in range(d):
            mask |= 1 << (i + k)
        mons.append(mask)
        i += d
    return anf_from(mons or [1])


def tb_quad(n):
    mons = [1 << i for i in range(n)]
    mons += [(1 << i) | (1 << (n - 1 - i)) for i in range(n // 2)]
    return anf_from(mons)


def random_anf(rng, n, d, p=0.22):
    mons = [s for s in range(1, 1 << n) if bin(s).count("1") <= d and rng.random() < p]
    degd = [s for s in range(1, 1 << n) if bin(s).count("1") == d]
    if degd and not any(bin(s).count("1") == d for s in mons):
        mons.append(rng.choice(degd))
    if not mons:
        mons = [degd[0] if degd else 1]
    return anf_from(mons)


def tb_table():
    def s_block(j, d, q):
        imax = min(j, d - 1)
        return 1 + (q - 1) * sum(comb(j, i) * (d - i) for i in range(imax + 1))

    def threshold(d, q_restrict, k_blocks):
        return sum(s_block(j, d, q_restrict) for j in range(k_blocks))

    return [
        {"d": d, "Tmin": min(threshold(d, 2, 2 * d + 1), threshold(d, 3, d + 1))}
        for d in range(1, 9)
    ]


def reynolds(rng, n, d):
    anf = random_anf(rng, n, d)
    mons = [int(x) for x in anf.split(",")]

    def rot(mask):
        b0, b1, b2 = mask & 1, (mask >> 1) & 1, (mask >> 2) & 1
        mask &= ~0b111
        return mask | (b2 << 0) | (b0 << 1) | (b1 << 2)

    acc, cur = {}, list(mons)
    for _ in range(3):
        for m in cur:
            acc[m] = acc.get(m, 0) ^ 1
        cur = [rot(m) for m in cur]
    avg = anf_from(m for m, v in acc.items() if v)
    raw_od = degree_of(n, anf)
    avg_od = degree_of(n, avg)
    return {
        "N": n, "d": d, "raw_anf": anf, "avg_anf": avg,
        "raw_od": raw_od, "avg_od": avg_od,
    }


def subspace_dim(n, anf):
    m = 1 << n
    a = [0] * m
    for tok in anf.split(","):
        if tok:
            a[int(tok)] ^= 1
    for i in range(n):
        bit = 1 << i
        for mask in range(m):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    Z = set(x for x in range(m) if a[x] == 0)
    basis = []
    for x in range(1, m):
        if x not in Z:
            continue
        span = [0]
        for b in basis:
            span += [y ^ b for y in span]
        if x in span:
            continue
        if all((y ^ x) in Z for y in span):
            basis.append(x)
    return len(basis)


def main():
    rng = random.Random(2503)
    cert = {
        "tb": tb_table(),
        "families": [],
        "random": [],
        "reynolds": [],
        "subspaces": [],
        "largeN": [],
        "duals": [],
        "ranks": [],
    }

    family_builders = [
        ("e_d", lambda n, d: elementary(n, d)),
        ("e1e2", lambda n, d: e1e2(n)),
        ("matching", lambda n, d: matching(n)),
        ("parity", lambda n, d: parity(n)),
        ("or_bits", lambda n, d: or_bits(n, d)),
        ("disjoint", lambda n, d: disjoint(n, d)),
        ("tb_quad", lambda n, d: tb_quad(n)),
    ]

    for n, d in [(8, 2), (8, 3), (8, 4), (10, 2), (10, 3), (10, 4), (12, 2), (12, 3), (12, 4)]:
        for name, builder in family_builders:
            if name in {"e1e2", "matching", "parity", "tb_quad"} and d != 2:
                continue
            anf = builder(n, d)
            rec = stats(n, anf) if n == 8 else None
            od = rec["origin_degree"] if rec else degree_of(n, anf)
            row = rec or {"N": n, "origin_degree": od}
            if rec is None:
                b = batch(n, [anf])[0]
                row.update(b)
                row["origin_degree"] = od
                row["N"] = n
            row["family"] = name
            row["anf"] = anf
            row["target_d"] = d
            row["rm_ok"] = row["zeros"] >= (1 << (n - row["deg"]) if row["deg"] < n else 1)
            cert["families"].append(row)

    # Duals immediately, while the clock still has room.
    for rec in cert["families"]:
        if rec["N"] > 8:
            continue
        if rec["family"] not in {"e_d", "or_bits", "e1e2"}:
            continue
        od = rec["origin_degree"]
        if od <= 0:
            continue
        out = run_engine(["dual", rec["N"], od - 1], rec["anf"] + "\n")
        lines = out.strip().splitlines()
        cert["duals"].append({
            "N": rec["N"], "family": rec["family"], "target_d": rec["target_d"],
            "anf": rec["anf"], "K": od - 1, "found": lines[0].startswith("DUAL"),
            "lines": lines,
        })

    for n, d, samples in [(8, 2, 6), (8, 3, 6), (8, 4, 4), (10, 2, 4), (10, 3, 4),
                          (10, 4, 3), (12, 2, 2), (12, 3, 2), (12, 4, 2)]:
        for i in range(samples):
            if left() < 20:
                break
            anf = random_anf(rng, n, d)
            od = degree_of(n, anf)
            b = batch(n, [anf])[0]
            rec = {
                "N": n, "deg": b["deg"], "zeros": b["zeros"], "cube": b["cube"],
                "origin_degree": od, "family": "random", "anf": anf, "sample": i,
                "target_d": d,
            }
            rec["rm_ok"] = rec["zeros"] >= (1 << (n - rec["deg"]) if rec["deg"] < n else 1)
            cert["random"].append(rec)

    for n, d in [(8, 3), (10, 3), (10, 4)]:
        if left() < 15:
            break
        cert["reynolds"].append(reynolds(rng, n, d))

    for rec in cert["families"]:
        if rec["N"] > 10 or left() < 12:
            continue
        if rec["family"] in {"e_d", "e1e2", "or_bits", "parity", "tb_quad"}:
            cert["subspaces"].append({
                "N": rec["N"], "family": rec["family"], "anf": rec["anf"],
                "subspace_dim": subspace_dim(rec["N"], rec["anf"]),
                "origin_degree": rec["origin_degree"],
            })

    # Rank snapshots on a few N=8 instances.
    for rec in cert["families"]:
        if rec["N"] != 8:
            continue
        if rec["family"] in {"e_d", "or_bits", "parity", "matching"} and "xor_rank" in rec:
            cert["ranks"].append({
                "family": rec["family"], "target_d": rec["target_d"],
                "origin_degree": rec["origin_degree"], "zeros": rec["zeros"],
                "xor_rank": rec["xor_rank"], "union_rank": rec["union_rank"],
                "eval_rank": rec["eval_rank"], "eval_K": rec["eval_K"],
            })

    for n, d, samples in [(16, 2, 1), (16, 3, 1), (16, 4, 1),
                          (20, 3, 1), (20, 4, 1),
                          (24, 2, 1), (24, 3, 1), (24, 4, 1)]:
        if left() < 8:
            break
        anfs = [random_anf(rng, n, d) for _ in range(samples)]
        names = ["random"] * samples
        extras = [("e_d", elementary(n, d)), ("e1e2", e1e2(n)), ("or_bits", or_bits(n, d))]
        for name, anf in extras:
            anfs.append(anf)
            names.append(name)
        rows = batch(n, anfs)
        for name, anf, rec in zip(names, anfs, rows):
            rec = dict(rec)
            rec.update({"N": n, "target_d": d, "family": name, "anf": anf})
            rec["rm_ok"] = rec["zeros"] >= (1 << (n - rec["deg"]) if rec["deg"] < n else 1)
            cert["largeN"].append(rec)

    def min_od(n, dmax):
        vals = [r["origin_degree"] for r in cert["families"] + cert["random"]
                if r["N"] == n and r.get("deg", 99) <= dmax and r.get("origin_degree", -1) >= 0]
        return min(vals) if vals else None

    cert["summary"] = {
        "elapsed_s": round(time.time() - T0, 2),
        "min_od": [
            {"N": n, "d": d, "min_od": min_od(n, d)}
            for n, d in [(8, 2), (8, 3), (8, 4), (10, 2), (10, 3), (10, 4),
                         (12, 2), (12, 3), (12, 4)]
        ],
        "rm_failures": sum(1 for r in cert["families"] + cert["random"] + cert["largeN"]
                           if not r.get("rm_ok", True)),
        "reynolds_decreases": sum(1 for r in cert["reynolds"] if r["avg_od"] < r["raw_od"]),
        "largeN_count": len(cert["largeN"]),
        "n24_count": sum(1 for r in cert["largeN"] if r["N"] == 24),
    }

    with open(OUT, "w", encoding="utf-8") as fh:
        json.dump(cert, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print("ANALYZE_OK", cert["summary"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
