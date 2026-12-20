"""Exact block-hierarchy maxima at low degree d (same CNF encoder, CaDiCaL, verified witnesses).

N_k(d) = max N such that some profile with <= k blocks admits a block-symmetric pair.
Monotonicity used: a valid pair restricts to any sub-box (smaller block sizes, blocks of size 0
dropped), so if every <=k-block profile of size N is UNSAT then so is every one of size > N.
"""
import json
import sys

import cnf_solve
from scan import partitions


def nsym(d):
    n = 1
    while cnf_solve.solve((n,), d=d)["status"] == "SAT":
        n += 1
    return n - 1


def level_max(d, k, start, cap, tmax=120):
    best = start
    N = start + 1
    while True:
        found, unknown = None, []
        for kk in range(1, k + 1):
            for p in partitions(N, kk, 1, cap):
                r = cnf_solve.solve(p, d=d, timeout=tmax)
                if r["status"] == "SAT":
                    assert r["violations"] == 0
                    found = p
                    break
                if r["status"] != "UNSAT":
                    unknown.append(p)
            if found:
                break
        if found:
            best, N = N, N + 1
            wit = found
            continue
        return best, (wit if best > start else None), unknown, N


if __name__ == "__main__":
    for d in [int(v) for v in sys.argv[1].split(",")]:
        s = nsym(d)
        print(f"d={d} N_sym={s}", flush=True)
        prev = s
        for k in range(2, int(sys.argv[2]) + 1):
            b, wit, unk, firstfail = level_max(d, k, prev, s)
            print(json.dumps({"d": d, "k": k, "N_k": b, "witness_profile": wit,
                              "unresolved_at_N_k+1": unk}), flush=True)
            prev = b
