#!/usr/bin/env python3
"""Family 1 driver: batch C search of weighted residue maps."""
from __future__ import annotations

import argparse
import subprocess
import time
from itertools import product
from pathlib import Path

from common import ART, N_SYM, WIT, Timeout, arm_alarm, disarm_alarm, dump_json

HERE = Path(__file__).resolve().parent
SCAN = HERE / "qb_scan"


def compile_scan():
    src = HERE / "qb_scan.c"
    subprocess.check_call(["gcc", "-O3", "-o", str(SCAN), str(src)])


def compositions(N, k):
    if k == 1:
        yield (N,)
        return
    for i in range(N + 1):
        for rest in compositions(N - i, k - 1):
            yield (i,) + rest


def candidates(N, alphabet):
    k = len(alphabet)
    for counts in compositions(N, k):
        classes = []
        for (v, w), c in zip(alphabet, counts):
            if c:
                classes.append((c, v, w))
        if classes:
            yield classes


def batch_search(d, N, alphabet, moduli2, moduli3, deadline):
    queries = []
    meta = []
    for classes in candidates(N, alphabet):
        for mod2, mod3 in product(moduli2, moduli3):
            enumB = 1 if mod3 <= 9 else 0
            queries.append((d, classes, mod2, mod3, enumB))
            meta.append((classes, mod2, mod3, enumB))
    # chunk to keep pipes reasonable
    hits = []
    checked = 0
    chunk = 40
    for i in range(0, len(queries), chunk):
        if time.time() > deadline:
            return hits, checked, True
        part = queries[i:i + chunk]
        lines = []
        for d_, classes, mod2, mod3, enumB in part:
            lines.append(f"{d_} {len(classes)} {mod2} {mod3} {enumB}")
            for sz, v, w in classes:
                lines.append(f"{sz} {v} {w}")
        p = subprocess.run([str(SCAN)], input="\n".join(lines) + "\n",
                           text=True, capture_output=True, check=True)
        outs = [ln.strip() for ln in p.stdout.splitlines() if ln.strip()]
        if len(outs) != len(part):
            raise RuntimeError(f"qb_scan output mismatch {len(outs)} vs {len(part)}: {p.stderr}")
        for out, info in zip(outs, meta[i:i + chunk]):
            checked += 1
            if out.startswith("HIT"):
                hits.append((out, info))
                return hits, checked, False
    return hits, checked, False


def parse_hit(out, info, d, N):
    # HIT degq degb Q... | B...
    left, right = out.split("|")
    toks = left.split()
    dq, db = int(toks[1]), int(toks[2])
    Q = [int(x) for x in toks[3:]]
    B = [int(x) for x in right.split()]
    classes, mod2, mod3, enumB = info
    v, w, cl_ids = [], [], []
    idx = 0
    desc = []
    for sz, vv, ww in classes:
        ids = list(range(idx, idx + sz))
        cl_ids.append(ids)
        v.extend([vv] * sz)
        w.extend([ww] * sz)
        desc.append({"v": vv, "w": ww, "size": sz})
        idx += sz
    wit = {
        "kind": "weighted",
        "N": N,
        "d": d,
        "v_weights": v,
        "w_weights": w,
        "mod2": mod2,
        "mod3": mod3,
        "Q": {str(r): int(Q[r]) for r in range(mod2)},
        "B": {str(r): int(B[r]) for r in range(mod3)},
        "classes": cl_ids,
        "verify_mode": "orbits" if N > 16 else "full",
        "family": "weighted_projection",
        "deg_q": dq,
        "deg_b": db,
        "enumB": enumB,
    }
    return wit, desc


def run(alarm=180):
    arm_alarm(alarm)
    compile_scan()
    t0 = time.time()
    deadline = t0 + alarm - 3
    summary = {}
    timed_out = False
    try:
        alphabets = {
            "w12": [(1, 1), (1, 2)],
            "v12_w1": [(1, 1), (2, 1)],
            "both12": [(1, 1), (1, 2), (2, 1), (2, 2)],
        }
        moduli2 = [2, 4, 8, 16]
        moduli3 = [3, 9, 27]
        for d in range(2, 8):
            summary[str(d)] = {"N_sym": N_SYM[d]}
            for name, alph in alphabets.items():
                if time.time() > deadline:
                    timed_out = True
                    break
                # both12 at large N is C(N+3,3) patterns; cap the beat window
                n_hi = N_SYM[d] + 2
                if name == "both12":
                    n_hi = min(N_SYM[d] + 1, 38)
                beat = None
                checked = 0
                tried = []
                # calibration: N_sym itself must be recovered for w12/uniform
                for N in [N_SYM[d]] + list(range(N_SYM[d] + 1, n_hi + 1)):
                    if time.time() > deadline:
                        timed_out = True
                        break
                    hits, c, cut = batch_search(d, N, alph, moduli2, moduli3, deadline)
                    checked += c
                    tried.append(N)
                    if cut:
                        timed_out = True
                        break
                    if hits:
                        wit, desc = parse_hit(hits[0][0], hits[0][1], d, N)
                        dump_json(WIT / f"family1_{name}_d{d}_N{N}.json", wit)
                        if N > N_SYM[d]:
                            beat = {"N": N, "desc": desc, "witness": wit}
                            break
                        # recovered baseline; continue to beat window
                        summary[str(d)].setdefault(name + "_baseline", N)
                summary[str(d)][name] = {
                    "tried_N": tried,
                    "checked": checked,
                    "beat": beat,
                    "beat_sym": beat is not None,
                }
                print(
                    f"d={d} {name} tried={tried} checked={checked} "
                    f"beat={None if beat is None else beat['N']}",
                    flush=True,
                )
            if timed_out:
                break
        out = {
            "family": 1,
            "elapsed_s": round(time.time() - t0, 3),
            "timed_out": timed_out,
            "summary": summary,
            "note": "mod3<=9 enumerates every B; mod3=27 tries structured B only. mod2<=8 enumerates every Q; mod2=16 uses a short mask list.",
        }
        dump_json(ART / "family1.json", out)
        print("FAMILY1 done", out["elapsed_s"], "s timeout", timed_out, flush=True)
        return out
    except Timeout as e:
        dump_json(ART / "family1.json", {"family": 1, "timeout": str(e), "partial": summary})
        print("FAMILY1 TIMEOUT", e, flush=True)
        return None
    finally:
        disarm_alarm()


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--alarm", type=int, default=180)
    args = ap.parse_args()
    run(args.alarm)
