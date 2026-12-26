#!/usr/bin/env python3
"""Equivariant alternating linear solves for rank-46 C3 and Z2 ansatzes."""
from __future__ import annotations

import json
import os
import random
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
from mm_lib import cycle_term_444, save_scheme, scheme_brent_bad_444, transpose_bits
from symmetry_search import c3_fixed_terms, solve_w_terms, z2_fixed_terms
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))


def als_c3(n_fixed, n_orbits, trials, seed):
    rng = random.Random(seed)
    catalog = c3_fixed_terms()
    solvable = 0
    best = 4096
    hit = None
    t0 = time.time()
    for _ in range(trials):
        uv = []
        for _i in range(n_fixed):
            term = rng.choice(catalog)
            uv.append((term[0], term[1]))
        for _i in range(n_orbits):
            u = rng.randrange(1, 1 << 16)
            v = rng.randrange(1, 1 << 16)
            term = (u, v, 1)
            for _p in range(3):
                uv.append((term[0], term[1]))
                term = cycle_term_444(term)
        scheme = solve_w_terms(uv)
        if scheme is None:
            continue
        solvable += 1
        bad = scheme_brent_bad_444(scheme)
        if bad < best:
            best = bad
            hit = scheme
        if bad == 0:
            break
    return {
        "family": "c3",
        "n_fixed": n_fixed,
        "n_orbits": n_orbits,
        "rank": n_fixed + 3 * n_orbits,
        "trials": trials,
        "solvable_uv": solvable,
        "best_brent_bad": best if solvable else None,
        "exact": bool(hit) and scheme_brent_bad_444(hit) == 0,
        "seconds": time.time() - t0,
        "scheme": hit if hit and scheme_brent_bad_444(hit) == 0 else None,
    }


def als_z2(n_fixed, n_pairs, trials, seed):
    rng = random.Random(seed)
    # Do not materialize the 67e6 catalog; sample fixed terms directly.
    solvable = 0
    best = 4096
    hit = None
    t0 = time.time()
    for _ in range(trials):
        uv = []
        for _i in range(n_fixed):
            u = rng.randrange(1, 1 << 16)
            v = transpose_bits(u, 4, 4)
            uv.append((u, v))
        for _i in range(n_pairs):
            u = rng.randrange(1, 1 << 16)
            v = rng.randrange(1, 1 << 16)
            # pair with transpose image (V^T, U^T)
            uv.append((u, v))
            uv.append((transpose_bits(v, 4, 4), transpose_bits(u, 4, 4)))
        scheme = solve_w_terms(uv)
        if scheme is None:
            continue
        solvable += 1
        bad = scheme_brent_bad_444(scheme)
        if bad < best:
            best = bad
            hit = scheme
        if bad == 0:
            break
    return {
        "family": "z2",
        "n_fixed": n_fixed,
        "n_pairs": n_pairs,
        "rank": n_fixed + 2 * n_pairs,
        "trials": trials,
        "solvable_uv": solvable,
        "best_brent_bad": best if solvable else None,
        "exact": bool(hit) and scheme_brent_bad_444(hit) == 0,
        "seconds": time.time() - t0,
        "scheme": hit if hit and scheme_brent_bad_444(hit) == 0 else None,
    }


def main() -> int:
    outdir = os.path.join(HERE, "logs")
    os.makedirs(outdir, exist_ok=True)
    reports = []
    jobs = [
        ("c3", 1, 15, 20000, 11),
        ("c3", 4, 14, 20000, 14),
        ("z2", 2, 22, 20000, 22),
        ("z2", 4, 21, 20000, 24),
        ("z2", 0, 23, 2000, 20),
    ]
    certificate = None
    for kind, a, b, trials, seed in jobs:
        print("running", kind, a, b, trials, flush=True)
        rec = als_c3(a, b, trials, seed) if kind == "c3" else als_z2(a, b, trials, seed)
        print({k: rec[k] for k in rec if k != "scheme"}, flush=True)
        if rec["scheme"]:
            path = os.path.join(HERE, "certificates", "rank46_als.json")
            save_scheme(path, rec["scheme"], name="rank46_als")
            rep = verify_terms(rec["scheme"], 4, 4, 4, 10000, 20261226)
            rec["verification"] = rep
            if rep["valid"] and rep["rank"] <= 46:
                certificate = path
        rec.pop("scheme", None)
        reports.append(rec)
    summary = {"runs": reports, "certificate": certificate}
    with open(os.path.join(outdir, "als_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
