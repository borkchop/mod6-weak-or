#!/usr/bin/env python3
"""Recompute symmetric BBR N_sym(d) and classical CRT N_crt(d)."""
from __future__ import annotations

import argparse
import time

from common import ART, N_SYM, Timeout, arm_alarm, disarm_alarm, dump_json, n_sym_search


def n_crt(d: int) -> int:
    best = 0
    r = 0
    while (1 << r) - 1 <= d:
        s = 0
        while 3 ** s - 1 <= d:
            if r or s:
                best = max(best, (1 << r) * (3 ** s) - 1)
            s += 1
        r += 1
    return best


def run(alarm=180):
    arm_alarm(alarm)
    t0 = time.time()
    try:
        rows = []
        for d in range(1, 9):
            ns, wit = n_sym_search(d, nmax=90)
            row = {
                "d": d,
                "N_crt": n_crt(d),
                "N_sym": ns,
                "N_sym_cached": N_SYM.get(d),
                "match_cache": ns == N_SYM.get(d),
                "q_elem": None if wit is None else wit[0],
                "b_elem": None if wit is None else wit[1],
            }
            rows.append(row)
            print(row, flush=True)
        out = {"elapsed_s": round(time.time() - t0, 3), "rows": rows}
        dump_json(ART / "baseline.json", out)
        if not all(r["match_cache"] for r in rows if r["d"] in N_SYM):
            raise SystemExit("N_sym cache mismatch")
        print("BASELINE done", out["elapsed_s"], "s", flush=True)
        return out
    except Timeout as e:
        dump_json(ART / "baseline.json", {"timeout": str(e)})
        print("BASELINE TIMEOUT", e, flush=True)
        return None
    finally:
        disarm_alarm()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--alarm", type=int, default=180)
    args = ap.parse_args()
    run(args.alarm)
