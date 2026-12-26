#!/usr/bin/env python3
"""Decide open compressed cores whose Koszul lower bound still allows rank k-1."""
from __future__ import annotations

import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

from als_search import residual_weight, search_core  # noqa: E402
from run_lane_d import (  # noqa: E402
    apply_basis,
    lift_terms,
    load_pool_txt,
    normalize_parity,
    replace_subset,
    u_library,
)
from sat_rank import decide_core, parse_core_hex  # noqa: E402
from scheme_io import dump_json  # noqa: E402
from verify_gf2_444 import verify_terms  # noqa: E402


def solve_job(payload: dict) -> dict:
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
    res.update({k: payload[k] for k in ("scheme", "k", "idx", "vol", "flat", "job", "koszul_lb")})
    return res


def main() -> int:
    os.chdir(HERE)
    cores = [json.loads(l) for l in open("cores/mined_cores.jsonl")]
    kos = [json.loads(l) for l in open("logs/koszul_bounds.jsonl")]
    pool = load_pool_txt("seeds/pool_rank47.txt")
    if os.path.exists("seeds/extra_rank47.txt"):
        pool.update(load_pool_txt("seeds/extra_rank47.txt"))

    open_idx = []
    proved = 0
    for i, (c, k) in enumerate(zip(cores, kos)):
        if k["koszul_lb"] >= c["k"]:
            proved += 1
        else:
            open_idx.append(i)

    # ALS on every open core; SAT on the smallest open cores.
    als_hits = []
    als_tried = 0
    t0 = time.time()
    for i in open_idx:
        c = cores[i]
        bits = parse_core_hex(c["core"], c["rU"] * c["rV"] * c["rW"])
        als_tried += 1
        if c["k"] > 12:
            continue
        restarts = 4 if c["k"] == 11 else 2
        hit = search_core(bits, c["rU"], c["rV"], c["rW"], c["k"] - 1, restarts=restarts, seed=1000 + i)
        if hit is not None and residual_weight(bits, hit, c["rU"], c["rV"], c["rW"]) == 0:
            als_hits.append({"index": i, "scheme": c["scheme"], "k": c["k"], "terms": hit})
            print("ALS HIT", c["scheme"], c["k"], flush=True)
    print(f"ALS tried {als_tried} hits {len(als_hits)} in {time.time()-t0:.1f}s", flush=True)

    open_cores = [cores[i] for i in open_idx]
    open_cores.sort(key=lambda o: (o["k"], o["vol"], min(o["flat"])))
    # Keep coverage: up to 10 smallest open cores per k, plus any with min flat <= 6.
    selected = []
    per_k = {11: 0, 12: 0, 13: 0, 14: 0}
    for c in open_cores:
        if per_k[c["k"]] < 10 or min(c["flat"]) <= 6:
            if c not in selected:
                selected.append(c)
                per_k[c["k"]] += 1
    # Cap total free SAT jobs.
    selected = selected[:48]

    payloads = []
    for n, c in enumerate(selected):
        koszul_lb = next(k["koszul_lb"] for cc, k in zip(cores, kos) if cc["scheme"] == c["scheme"] and cc["idx"] == c["idx"] and cc["k"] == c["k"])
        payloads.append({
            **c,
            "koszul_lb": koszul_lb,
            "time_limit": 20.0 if c["vol"] <= 500 else 12.0,
            "solver": "cms",
            "job": f"open-free-{n}",
        })
        scheme = pool.get(c["scheme"])
        if scheme is not None and n < 24:
            payloads.append({
                **c,
                "koszul_lb": koszul_lb,
                "time_limit": 15.0,
                "solver": "cms",
                "lock_u_library": u_library(c, scheme),
                "job": f"open-modeU-{n}",
            })

    results = []
    print(f"SAT jobs {len(payloads)} on open cores; koszul-proved {proved}", flush=True)
    with ProcessPoolExecutor(max_workers=4) as ex:
        futs = [ex.submit(solve_job, p) for p in payloads]
        for fut in as_completed(futs):
            res = fut.result()
            results.append(res)
            print(
                f"{res['job']} {res['status']} k={res['k']} "
                f"{res['rU']}x{res['rV']}x{res['rW']} lb={res['koszul_lb']} {res['seconds']:.2f}s",
                flush=True,
            )

    # Cross-check UNSAT with Kissat.
    cross = []
    for r in [x for x in results if x["status"] == "UNSAT"][:4]:
        c = next(cc for cc in cores if cc["scheme"] == r["scheme"] and cc["idx"] == r["idx"] and cc["k"] == r["k"])
        bits = parse_core_hex(c["core"], c["rU"] * c["rV"] * c["rW"])
        cres = decide_core(bits, c["rU"], c["rV"], c["rW"], c["target"], time_limit=15.0, solver="kissat404")
        cross.append({"job": r["job"], "kissat": cres["status"], "seconds": cres["seconds"]})
        print("cross", r["job"], cres["status"], flush=True)

    best_rank = 47
    certificate = None
    verified_hits = []

    def consider(scheme_name, idx, core_obj, core_terms, source):
        nonlocal best_rank, certificate
        scheme = pool[scheme_name]
        lifted = lift_terms(core_obj, [tuple(t) for t in core_terms])
        neu = normalize_parity(replace_subset(scheme, idx, lifted))
        ver = verify_terms(neu, n_random=10000)
        verified_hits.append({"source": source, "rank": len(neu), "verify": ver, "scheme": scheme_name})
        if ver["valid"] and len(neu) < best_rank:
            best_rank = len(neu)
            certificate = f"certificates/rank{best_rank}.json"
            dump_json(certificate, neu, f"rank{best_rank}", extra={"source": source, "verify": ver})
            print("VERIFIED", best_rank, certificate, flush=True)

    for hit in als_hits:
        c = cores[hit["index"]]
        consider(c["scheme"], c["idx"], c, hit["terms"], "als")
    for r in results:
        if r["status"] == "SAT" and r.get("terms"):
            c = next(cc for cc in cores if cc["scheme"] == r["scheme"] and cc["idx"] == r["idx"] and cc["k"] == r["k"])
            consider(c["scheme"], c["idx"], c, r["terms"], r["job"])

    def tally(rows):
        out = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "OTHER": 0, "n": len(rows)}
        by_k = {}
        for r in rows:
            st = r["status"] if r["status"] in ("SAT", "UNSAT", "TIMEOUT") else "OTHER"
            out[st] += 1
            by_k.setdefault(str(r["k"]), {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "OTHER": 0})
            by_k[str(r["k"])][st] += 1
        out["by_k"] = by_k
        return out

    free = [r for r in results if r["job"].startswith("open-free")]
    mode = [r for r in results if r["job"].startswith("open-mode")]
    summary = {
        "koszul_proved_cannot_drop": proved,
        "open_cores": len(open_idx),
        "als_tried": als_tried,
        "als_hits": len(als_hits),
        "free_sat": tally(free),
        "mode_fixed_sat": tally(mode),
        "cross_checks": cross,
        "best_rank": best_rank,
        "certificate": certificate,
        "verified_hits": verified_hits,
    }
    with open("logs/open_decide.json", "w") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    with open("logs/open_sat.jsonl", "w") as f:
        for r in results:
            rr = dict(r)
            rr.pop("terms", None)
            f.write(json.dumps(rr) + "\n")
    print(json.dumps({k: summary[k] for k in summary if k != "verified_hits"}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
