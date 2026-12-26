#!/usr/bin/env python3
"""Positive controls and rank-46 searches for GL(4,2) conjugation families."""
from __future__ import annotations

import json
import os
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gl_conj import (
    cancel_terms,
    decompose,
    family_action,
    naive_terms,
    order_of,
    reynolds,
    P7,
    Q3A,
    Q3B,
    K1,
    K2,
)
from gl_sat import decode_terms, encode_equivariant, solve_cms, solve_external
from mm_lib import save_scheme, scheme_brent_bad_444
from verify_gf2_444 import verify_terms

HERE = os.path.dirname(os.path.abspath(__file__))
LOGS = os.path.join(HERE, "logs")
CERTS = os.path.join(HERE, "certificates")
WORK = "/tmp/mm444_gl_cnf"


def control_scheme(family: str):
    action = family_action(family)
    if family in ("klein", "d4"):
        terms = naive_terms()
        # Naive is closed under these permutation groups.
        dec = decompose(terms, action)
        if scheme_brent_bad_444(terms) != 0:
            raise RuntimeError("naive control failed Brent")
        return action, terms, dec, "naive"
    live = reynolds(naive_terms(), action)
    if scheme_brent_bad_444(live) != 0:
        raise RuntimeError(f"{family} Reynolds control failed Brent")
    return action, live, decompose(live, action), "reynolds_naive"


def forced_control(family: str, timeout: float = 60) -> dict:
    action, terms, dec, source = control_scheme(family)
    force = {"fixed": dec["fixed"], "orbit_reps": dec["orbit_reps"]}
    t0 = time.time()
    cnf, meta = encode_equivariant(action, dec["n_fixed"], dec["n_orbits"], force=force)
    encode_s = time.time() - t0
    os.makedirs(WORK, exist_ok=True)
    dimacs = os.path.join(WORK, f"{family}_forced.cnf")
    nv, ncl = cnf.write_dimacs(dimacs)
    rec = {
        "family": family,
        "source": source,
        "control_rank": len(terms),
        "control_brent_bad": scheme_brent_bad_444(terms),
        "n_fixed": dec["n_fixed"],
        "n_orbits": dec["n_orbits"],
        "orbit_sizes": dec["sizes"],
        "encode_seconds": encode_s,
        "vars": meta["vars"],
        "clauses": meta["clauses"],
        "xors": meta["xors"],
        "dimacs_vars": nv,
        "dimacs_clauses": ncl,
        "solvers": {},
    }
    status, sol, elapsed = solve_cms(cnf, timeout)
    item = {"status": status, "seconds": elapsed}
    if status == "SAT" and sol is not None:
        decoded = cancel_terms(decode_terms(sol, meta))
        item["verification"] = verify_terms(decoded, 4, 4, 4, 10000, 20261226)
    rec["solvers"]["cryptominisat-xor"] = item
    for solver in ("kissat", "cadical"):
        st, model, sec, _out = solve_external(dimacs, solver, int(timeout))
        item = {"status": st, "seconds": sec}
        if st == "SAT" and model is not None:
            decoded = cancel_terms(decode_terms(model, meta))
            item["verification"] = verify_terms(decoded, 4, 4, 4, 10000, 20261226)
        rec["solvers"][solver] = item
    try:
        os.remove(dimacs)
    except OSError:
        pass

    # Negative control: flip one bit of the first orbit representative and force it.
    bad_reps = [list(t) for t in dec["orbit_reps"]]
    bad_reps[0][0] ^= 1
    if bad_reps[0][0] == 0:
        bad_reps[0][0] = 2
    bad_force = {
        "fixed": dec["fixed"],
        "orbit_reps": [tuple(t) for t in bad_reps],
    }
    bad_cnf, _bad_meta = encode_equivariant(action, dec["n_fixed"], dec["n_orbits"], force=bad_force)
    bad_status, _sol, bad_elapsed = solve_cms(bad_cnf, timeout)
    rec["negative_control"] = {
        "mutation": "flip bit 0 of the first orbit representative U factor",
        "status": bad_status,
        "seconds": bad_elapsed,
    }
    return rec


def run_cpp(family: str, n_fixed: int, n_orbits: int, trials: int, als: int, hill: int, seed: int) -> dict:
    binary = os.path.join(HERE, "gl_search")
    cert = os.path.join(CERTS, f"{family}_f{n_fixed}_o{n_orbits}_hit.json")
    cmd = [
        binary,
        "--family", family,
        "--fixed", str(n_fixed),
        "--orbits", str(n_orbits),
        "--trials", str(trials),
        "--als", str(als),
        "--hill", str(hill),
        "--seed", str(seed),
        "--cert", cert,
    ]
    t0 = time.time()
    proc = subprocess.run(cmd, capture_output=True, text=True)
    elapsed = time.time() - t0
    line = proc.stdout.strip().splitlines()[-1]
    rec = json.loads(line)
    rec["seconds"] = elapsed
    rec["returncode"] = proc.returncode
    if rec.get("hits"):
        from mm_lib import load_terms_json
        terms = load_terms_json(cert)
        rec["verification"] = verify_terms(terms, 4, 4, 4, 10000, 20261226)
        if not (rec["verification"]["valid"] and rec["verification"]["rank"] <= 46):
            rec["hits"] = 0
            rec["rejected_false_positive"] = True
    return rec


def sat_job(family: str, n_fixed: int, n_orbits: int, timeout: float) -> dict:
    from gl_sat import run_instance
    rec = run_instance(family, n_fixed, n_orbits, timeout, None, WORK, ["cms", "kissat", "cadical"])
    slim = {k: rec[k] for k in rec if k != "solvers"}
    slim["solvers"] = {}
    for name, srec in rec["solvers"].items():
        item = {k: srec[k] for k in srec if k != "terms"}
        if srec.get("status") == "SAT" and "terms" in srec:
            terms = cancel_terms(srec["terms"])
            item["verification"] = verify_terms(terms, 4, 4, 4, 10000, 20261226)
            if item["verification"]["valid"] and item["verification"]["rank"] <= 46:
                path = os.path.join(CERTS, f"rank{item['verification']['rank']}_{family}_sat.json")
                save_scheme(path, terms, name=os.path.basename(path))
                item["certificate"] = path
        slim["solvers"][name] = item
    return slim


def main() -> int:
    os.makedirs(LOGS, exist_ok=True)
    os.makedirs(CERTS, exist_ok=True)
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    summary = {
        "generators": {
            "c7_order": order_of(P7),
            "klein_orders": [order_of(K1), order_of(K2)],
            "c3a_order": order_of(Q3A),
            "c3b_order": order_of(Q3B),
        }
    }
    if mode in ("all", "controls"):
        summary["controls"] = []
        for family in ("c7", "klein", "c3a", "c3b"):
            print("control", family, flush=True)
            rec = forced_control(family)
            summary["controls"].append(rec)
            print(json.dumps({
                "family": family,
                "rank": rec["control_rank"],
                "solvers": {k: v["status"] for k, v in rec["solvers"].items()},
                "negative": rec["negative_control"]["status"],
            }), flush=True)
        with open(os.path.join(LOGS, "gl_controls.json"), "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)
            f.write("\n")
    if mode in ("all", "search"):
        jobs = [
            ("klein", 2, 11, 2000000, 20000, 400000, 21),
            ("klein", 6, 10, 2000000, 20000, 400000, 22),
            ("d4", 2, 11, 400000, 4000, 80000, 23),
            ("c3a", 1, 15, 2000000, 20000, 400000, 31),
            ("c3a", 4, 14, 2000000, 20000, 400000, 32),
            ("c3a", 7, 13, 2000000, 20000, 400000, 33),
            ("c3b", 1, 15, 2000000, 20000, 400000, 34),
            ("c3b", 4, 14, 2000000, 20000, 400000, 35),
            ("c3b", 7, 13, 2000000, 20000, 400000, 36),
        ]
        summary["cpp"] = []
        for job in jobs:
            print("cpp", job[0], job[1], job[2], flush=True)
            rec = run_cpp(*job)
            summary["cpp"].append(rec)
            print(rec, flush=True)
            with open(os.path.join(LOGS, "gl_cpp_search.json"), "w", encoding="utf-8") as f:
                json.dump(summary["cpp"], f, indent=2)
                f.write("\n")
        sat_jobs = [
            ("klein", 2, 11, 40),
            ("klein", 6, 10, 40),
            ("c3a", 1, 15, 40),
            ("c3a", 4, 14, 40),
            ("c3a", 7, 13, 40),
            ("c3b", 1, 15, 40),
            ("c3b", 4, 14, 40),
            ("c3b", 7, 13, 40),
        ]
        summary["sat"] = []
        for family, nf, no, timeout in sat_jobs:
            print("sat", family, nf, no, flush=True)
            rec = sat_job(family, nf, no, timeout)
            summary["sat"].append(rec)
            print({k: rec["solvers"][k]["status"] for k in rec["solvers"]}, flush=True)
            with open(os.path.join(LOGS, "gl_sat_search.json"), "w", encoding="utf-8") as f:
                json.dump(summary["sat"], f, indent=2)
                f.write("\n")
    with open(os.path.join(LOGS, "gl_campaign_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
