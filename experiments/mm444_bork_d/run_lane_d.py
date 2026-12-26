#!/usr/bin/env python3
"""Lane D driver: subspace-locked k=11..14 SAT/XOR-SAT LNS for <4,4,4> over GF(2)."""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from typing import Dict, List, Optional, Sequence, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from sat_rank import decide_core, parse_core_hex  # noqa: E402
from scheme_io import dump_json  # noqa: E402
from verify_gf2_444 import nonzero_terms, verify_terms  # noqa: E402

Term = Tuple[int, int, int]


def load_pool_txt(path: str) -> Dict[str, List[Term]]:
    pool: Dict[str, List[Term]] = {}
    name = None
    terms: List[Term] = []
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line.startswith("SCHEME "):
                name = line.split()[1]
                terms = []
            elif line == "END" and name is not None:
                pool[name] = terms
                name = None
            elif name is not None and line:
                u, v, w = line.split()
                terms.append((int(u, 16), int(v, 16), int(w, 16)))
    return pool


def apply_basis(basis: Sequence[int], coords: int) -> int:
    x = 0
    for i, b in enumerate(basis):
        if (coords >> i) & 1:
            x ^= int(b)
    return x


def coords_of_span(basis: Sequence[int], ambient: int) -> Optional[int]:
    """Return coordinates of ambient in the span of basis, or None."""
    # Gaussian solve.
    rows = [(int(b), 1 << i) for i, b in enumerate(basis)]
    # Represent ambient with combination bits in the high part. Use elimination on 16-bit.
    # Simpler: brute the 2^r combinations for r<=12.
    r = len(basis)
    if r <= 12:
        for mask in range(1 << r):
            if apply_basis(basis, mask) == ambient:
                return mask
        return None
    return None


def lift_terms(core_obj: dict, core_terms: Sequence[Tuple[int, int, int]]) -> List[Term]:
    out = []
    for u, v, w in core_terms:
        out.append(
            (
                apply_basis(core_obj["basisU"], u),
                apply_basis(core_obj["basisV"], v),
                apply_basis(core_obj["basisW"], w),
            )
        )
    return out


def replace_subset(scheme: Sequence[Term], idx: Sequence[int], repl: Sequence[Term]) -> List[Term]:
    drop = set(idx)
    out = [t for i, t in enumerate(scheme) if i not in drop]
    out.extend(repl)
    return nonzero_terms(out)


def u_library(core_obj: dict, scheme: Sequence[Term]) -> List[int]:
    lib = set()
    rU = core_obj["rU"]
    # All nonzero vectors if the U-core is tiny; otherwise original deleted U
    # coordinates plus basis vectors and pairwise sums.
    if rU <= 6:
        lib.update(range(1, 1 << rU))
    else:
        for i in range(rU):
            lib.add(1 << i)
        for i in range(rU):
            for j in range(i + 1, rU):
                lib.add((1 << i) | (1 << j))
        for t in core_obj["idx"]:
            u = scheme[t][0]
            c = coords_of_span(core_obj["basisU"], u)
            if c:
                lib.add(c)
    return sorted(lib)


def solve_one(payload: dict) -> dict:
    bits = parse_core_hex(payload["core"], payload["rU"] * payload["rV"] * payload["rW"])
    res = decide_core(
        bits,
        payload["rU"],
        payload["rV"],
        payload["rW"],
        payload["target"],
        time_limit=payload["time_limit"],
        solver=payload["solver"],
        lock_u_library=payload.get("lock_u_library"),
        symmetry=payload.get("lock_u_library") is None,
    )
    res["scheme"] = payload["scheme"]
    res["k"] = payload["k"]
    res["idx"] = payload["idx"]
    res["vol"] = payload["vol"]
    res["flat"] = payload["flat"]
    res["job"] = payload["job"]
    return res


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-engine", action="store_true")
    ap.add_argument("--sat-limit", type=int, default=96)
    ap.add_argument("--modefixed-limit", type=int, default=24)
    ap.add_argument("--workers", type=int, default=4)
    args = ap.parse_args()

    os.chdir(HERE)
    os.makedirs("logs", exist_ok=True)
    os.makedirs("cores", exist_ok=True)
    os.makedirs("certificates", exist_ok=True)

    t_all = time.time()
    if not args.skip_engine:
        subprocess.check_call([sys.executable, "build_pool.py"])
        subprocess.check_call(["make", "-s"])
        subprocess.check_call(
            [
                "./lns_engine",
                "--pool",
                "seeds/pool_rank47.txt",
                "--out",
                ".",
                "--mode",
                "all",
                "--samples",
                "1800",
                "--keep",
                "16",
                "--walks",
                "74",
                "--steps",
                "250",
            ]
        )

    # Merge flip schemes into the working pool text if present.
    pool = load_pool_txt("seeds/pool_rank47.txt")
    if os.path.exists("seeds/flip_rank47.txt"):
        pool.update(load_pool_txt("seeds/flip_rank47.txt"))

    cores = []
    with open("cores/mined_cores.jsonl", "r", encoding="utf-8") as f:
        for line in f:
            cores.append(json.loads(line))

    # Flattening lower bound: if max flattening == k, rank <= k-1 is impossible.
    flattening_unsat = 0
    sat_jobs = []
    for obj in cores:
        mx = max(obj["flat"])
        if mx >= obj["k"]:
            flattening_unsat += 1
            continue
        sat_jobs.append(obj)
    sat_jobs.sort(key=lambda o: (min(o["flat"]), o["vol"], max(o["flat"]), o["k"]))

    # Prefer the smallest cores, but keep coverage of every k.
    selected = []
    per_k = {11: 0, 12: 0, 13: 0, 14: 0}
    quota = max(8, args.sat_limit // 4)
    for obj in sat_jobs:
        if per_k[obj["k"]] >= quota and len(selected) >= args.sat_limit:
            continue
        if len(selected) >= args.sat_limit and per_k[obj["k"]] >= quota:
            continue
        if per_k[obj["k"]] < quota or len(selected) < args.sat_limit:
            selected.append(obj)
            per_k[obj["k"]] += 1
        if len(selected) >= args.sat_limit and all(per_k[k] >= quota for k in per_k):
            break
    selected = selected[: args.sat_limit]

    def timeout_for(obj: dict) -> float:
        vol = obj["vol"]
        if vol <= 216:
            return 12.0
        if vol <= 400:
            return 8.0
        if vol <= 729:
            return 6.0
        return 4.0

    payloads = []
    for i, obj in enumerate(selected):
        payloads.append(
            {
                **obj,
                "time_limit": timeout_for(obj),
                "solver": "cms",
                "job": f"free-{i}",
            }
        )

    results = []
    print(f"SAT free jobs: {len(payloads)} (flattening-UNSAT skipped cores: {flattening_unsat})", flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(solve_one, p) for p in payloads]
        for fut in as_completed(futs):
            res = fut.result()
            results.append(res)
            print(
                f"{res['job']} {res['status']} k={res['k']} core={res['rU']}x{res['rV']}x{res['rW']} "
                f"target={res['rank_target']} {res['seconds']:.2f}s scheme={res['scheme']}",
                flush=True,
            )

    # Mode-fixed jobs on the smallest free cores.
    mode_payloads = []
    for i, obj in enumerate(selected[: args.modefixed_limit]):
        scheme = pool.get(obj["scheme"])
        if scheme is None:
            continue
        lib = u_library(obj, scheme)
        mode_payloads.append(
            {
                **obj,
                "time_limit": min(6.0, timeout_for(obj)),
                "solver": "cms",
                "lock_u_library": lib,
                "job": f"modeU-{i}",
            }
        )
    mode_results = []
    print(f"SAT mode-fixed jobs: {len(mode_payloads)}", flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        futs = [ex.submit(solve_one, p) for p in mode_payloads]
        for fut in as_completed(futs):
            res = fut.result()
            mode_results.append(res)
            print(
                f"{res['job']} {res['status']} k={res['k']} core={res['rU']}x{res['rV']}x{res['rW']} "
                f"{res['seconds']:.2f}s",
                flush=True,
            )

    # Cross-check a handful of free UNSAT results with Kissat and CaDiCaL.
    cross = []
    unsat_free = [r for r in results if r["status"] == "UNSAT"]
    unsat_free.sort(key=lambda r: r["vol"])
    for r in unsat_free[:6]:
        obj = next(o for o in selected if o["scheme"] == r["scheme"] and o["idx"] == r["idx"] and o["k"] == r["k"])
        bits = parse_core_hex(obj["core"], obj["rU"] * obj["rV"] * obj["rW"])
        for solver in ("kissat404", "cadical195"):
            cres = decide_core(
                bits, obj["rU"], obj["rV"], obj["rW"], obj["target"], time_limit=8.0, solver=solver
            )
            cross.append(
                {
                    "scheme": obj["scheme"],
                    "k": obj["k"],
                    "solver": solver,
                    "status": cres["status"],
                    "seconds": cres["seconds"],
                    "cms": "UNSAT",
                }
            )
            print(f"cross {solver} {cres['status']} k={obj['k']} {cres['seconds']:.2f}s", flush=True)

    # SAT sanity: one compressed core must admit its original k-term decomposition.
    sanity = None
    if selected:
        obj = selected[0]
        scheme = pool[obj["scheme"]]
        bits = parse_core_hex(obj["core"], obj["rU"] * obj["rV"] * obj["rW"])
        sanity = decide_core(bits, obj["rU"], obj["rV"], obj["rW"], obj["k"], time_limit=8.0, solver="cms")
        print("sanity rank<=k", sanity["status"], flush=True)

    best_rank = 47
    certificate = None
    hits = []
    for res in results + mode_results:
        if res["status"] != "SAT" or not res.get("terms"):
            continue
        obj = next(
            o
            for o in cores
            if o["scheme"] == res["scheme"] and o["k"] == res["k"] and o["idx"] == res["idx"]
        )
        scheme = pool[obj["scheme"]]
        lifted = lift_terms(obj, [tuple(t) for t in res["terms"]])
        neu = replace_subset(scheme, obj["idx"], lifted)
        # Drop cancelled duplicates already handled by nonzero_terms only; parity cancel:
        # replace_subset uses nonzero_terms, which does not cancel duplicates. Normalize.
        neu = normalize_parity(neu)
        ver = verify_terms(neu, n_random=10000)
        hit = {
            "scheme": obj["scheme"],
            "k": obj["k"],
            "idx": obj["idx"],
            "new_rank": len(neu),
            "verify": ver,
            "job": res["job"],
        }
        hits.append(hit)
        if ver["valid"] and len(neu) < best_rank:
            best_rank = len(neu)
            certificate = f"certificates/rank{best_rank}_{obj['scheme']}.json"
            dump_json(certificate, neu, f"rank{best_rank}", extra=hit)
            print("VERIFIED IMPROVEMENT", hit, flush=True)

    def tally(rows: List[dict]) -> dict:
        out = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "OTHER": 0}
        by_k = {}
        for r in rows:
            st = r["status"] if r["status"] in out else "OTHER"
            out[st] += 1
            by_k.setdefault(str(r["k"]), {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "OTHER": 0})
            by_k[str(r["k"])][st] += 1
        out["by_k"] = by_k
        out["n"] = len(rows)
        return out

    # Core dimension report.
    dims = []
    for obj in cores:
        dims.append((obj["k"], obj["rU"], obj["rV"], obj["rW"], obj["vol"], min(obj["flat"])))
    best_by_k = {}
    for k in (11, 12, 13, 14):
        rows = [d for d in dims if d[0] == k]
        if not rows:
            continue
        best = min(rows, key=lambda d: (d[5], d[4], max(d[1:4])))
        best_by_k[str(k)] = {
            "n_cores": len(rows),
            "best_min_flat": best[5],
            "best_core": [best[1], best[2], best[3]],
            "best_vol": best[4],
            "min_flat_le7": sum(1 for d in rows if d[5] <= 7),
            "min_flat_le6": sum(1 for d in rows if d[5] <= 6),
        }

    repair = {}
    if os.path.exists("logs/repair23.json"):
        repair = json.load(open("logs/repair23.json"))
    flip = {}
    if os.path.exists("logs/flip_walk.json"):
        flip = json.load(open("logs/flip_walk.json"))
    bench = {}
    if os.path.exists("logs/core_benchmarks.json"):
        bench = json.load(open("logs/core_benchmarks.json"))

    summary = {
        "best_rank": best_rank,
        "certificate": certificate,
        "pool_schemes_including_flips": len(pool),
        "flip_walk": flip,
        "repair23": repair,
        "core_benchmarks": bench,
        "best_cores_by_k": best_by_k,
        "flattening_unsat_cores": flattening_unsat,
        "free_sat": tally(results),
        "mode_fixed_sat": tally(mode_results),
        "cross_checks": cross,
        "sanity_rank_le_k": None if sanity is None else sanity["status"],
        "sat_hits_checked": hits,
        "elapsed_sec": time.time() - t_all,
    }
    with open("logs/sat_results.jsonl", "w", encoding="utf-8") as f:
        for r in results + mode_results:
            rr = dict(r)
            rr.pop("terms", None)
            f.write(json.dumps(rr) + "\n")
    with open("logs/lane_d_summary.json", "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print(json.dumps({k: summary[k] for k in summary if k != "sat_hits_checked"}, indent=2))
    return 0


def normalize_parity(terms: Sequence[Term]) -> List[Term]:
    live = sorted(nonzero_terms(terms))
    out: List[Term] = []
    i = 0
    while i < len(live):
        j = i + 1
        while j < len(live) and live[j] == live[i]:
            j += 1
        if (j - i) % 2 == 1:
            out.append(live[i])
        i = j
    return out


if __name__ == "__main__":
    raise SystemExit(main())
