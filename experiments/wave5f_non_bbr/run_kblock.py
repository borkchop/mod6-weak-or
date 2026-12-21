#!/usr/bin/env python3
"""Parallel exact k-block census driver."""
from __future__ import annotations

import argparse
import json
import os
import sys
import time
from multiprocessing import Pool

import kblock_sat as kb


def check_part(part):
    t0 = time.time()
    enc = kb.Encoder(part)
    sat, qcoeff, bcoeff = enc.solve()
    rec = {
        "part": list(part),
        "sat": bool(sat),
        "nmons": enc.nm,
        "clauses": len(enc.cnf.clauses),
        "time": time.time() - t0,
    }
    if sat:
        ok, msg = kb.verify_model(part, qcoeff, bcoeff)
        rec["verify"] = msg
        rec["qcoeff"] = qcoeff
        rec["bcoeff"] = bcoeff
        rec["mons"] = [list(m) for m in enc.mons]
        if not ok:
            rec["sat"] = False
            rec["false_sat"] = True
    return rec


def census_N(N, k, workers):
    parts = list(kb.partitions(N, k))
    t0 = time.time()
    sat_parts = []
    witness = None
    checked = []
    if workers <= 1:
        it = (check_part(p) for p in parts)
        pool = None
    else:
        pool = Pool(workers)
        it = pool.imap_unordered(check_part, parts, chunksize=1)
    try:
        for rec in it:
            checked.append({k2: rec[k2] for k2 in rec if k2 not in ("qcoeff", "bcoeff", "mons")})
            flag = "SAT" if rec["sat"] else "UNSAT"
            print(
                f"  part {tuple(rec['part'])} {flag} t={rec['time']:.3f} clauses={rec['clauses']}",
                flush=True,
            )
            if rec["sat"]:
                sat_parts.append(rec["part"])
                if witness is None:
                    witness = rec
    finally:
        if pool is not None:
            pool.close()
            pool.join()
    status = "SAT" if sat_parts else "UNSAT"
    return {
        "N": N,
        "k": k,
        "status": status,
        "nparts": len(parts),
        "sat_parts": sat_parts,
        "witness": witness,
        "checked": checked,
        "time": time.time() - t0,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--nmin", type=int, required=True)
    ap.add_argument("--nmax", type=int, required=True)
    ap.add_argument("--workers", type=int, default=max(1, os.cpu_count() or 1))
    ap.add_argument("--out", type=str, required=True)
    args = ap.parse_args()
    results = []
    t0 = time.time()
    max_sat = None
    for N in range(args.nmin, args.nmax + 1):
        print(f"=== k={args.k} N={N} ===", flush=True)
        r = census_N(N, args.k, args.workers)
        print(
            f"k={args.k} N={N} {r['status']} sat_parts={r['sat_parts']} "
            f"nparts={r['nparts']} time={r['time']:.3f}",
            flush=True,
        )
        results.append(r)
        if r["status"] == "SAT":
            max_sat = N
        with open(args.out, "w") as f:
            json.dump({"max_sat": max_sat, "results": results, "elapsed": time.time() - t0}, f)
    print(f"MAX_SAT {max_sat} elapsed {time.time()-t0:.3f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
