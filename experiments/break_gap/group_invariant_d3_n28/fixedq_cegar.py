#!/usr/bin/env python3
"""Search a non-symmetric C27-invariant ternary partner for q = e1+e2+e3 at N=27."""
from __future__ import annotations

import json
import time
from pathlib import Path

from cegar import Master, compile_checkers, enumerate_profiles, independent_verify, run_checker
from groups import catalogue_n27
from orbits import expand_coeffs, monomial_orbits, profile_of_point
from polyio import is_fully_symmetric, write_poly

ROOT = Path(__file__).resolve().parent
N = 27


def main():
    t0 = time.time()
    fast, ver = compile_checkers()
    item = [x for x in catalogue_n27() if x["name"] == "C27"][0]
    orbit_of, reps, counts = monomial_orbits(N, item["gens"])
    m = sum(counts)
    print("M", m, "orbits", counts, flush=True)
    master = Master(m, with_proof=False)
    # Fix q to the all-ones symmetric cubic.
    for v in master.q:
        master.add_clause([v])
    # Require b not fully constant on pair or triple orbits.
    nd = master.require_nonsymmetric(reps)
    print("nonsym witnesses", nd, flush=True)
    rows, note = enumerate_profiles(N, item["gens"], orbit_of, m)
    print("enum", note, flush=True)
    added = 0
    for mask, c2, c3 in rows:
        # q is symmetric all-ones, so q(x)=0 iff weight divisible by 4.
        if mask.bit_count() % 4 == 0:
            if master.add_profile(mask, c2, c3):
                added += 1
    # also seed low weights where q vanishes: weight 4
    print("forced/weight profiles", added, "total", len(master.seen), flush=True)

    poly = ROOT / "artifacts" / "fixedq_c27.poly"
    for it in range(1, 200):
        sat = master.solve()
        if not sat:
            print("UNSAT", it, "profiles", len(master.seen), flush=True)
            return
        q_orb, b_orb = master.decode()
        q, b = expand_coeffs(N, orbit_of, q_orb, b_orb)
        write_poly(poly, N, q, b)
        nviol, viols, _ = run_checker(fast, poly, hunt=512)
        print(f"iter={it} profiles={len(master.seen)} viol={nviol} b={''.join(map(str,b_orb))}", flush=True)
        if nviol == 0:
            ok, vout = independent_verify(ver, poly)
            print("independent", vout, "sym", is_fully_symmetric(N, q, b), flush=True)
            if ok and "violations=0" in vout and not is_fully_symmetric(N, q, b):
                witness = {
                    "n": N, "d": 3, "group": "C27",
                    "q_orbit": q_orb, "b_orbit": b_orb,
                    "orbit_reps": reps,
                    "q": {str(k): v for k, v in q.items() if v},
                    "b": {str(k): v for k, v in b.items() if v},
                    "independent": vout, "symmetric": False,
                }
                path = ROOT / "artifacts" / "WITNESS_C27_n27_nonsym.json"
                path.write_text(json.dumps(witness, indent=2))
                print("wrote", path, "time", round(time.time() - t0, 3), flush=True)
            return
        new = 0
        for x in viols:
            if master.add_profile(x, *profile_of_point(x, orbit_of, m)):
                new += 1
        print("  added", new, flush=True)
        if new == 0:
            print("STUCK", flush=True)
            return
    print("iteration cap", flush=True)


if __name__ == "__main__":
    main()
