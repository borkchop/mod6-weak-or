#!/usr/bin/env python3
"""Exact unrestricted enlarged-set dual search on small cubes.

S(q, K) is computed from unrestricted F3 origin degrees of D_a q.
No symmetry-restricted separator space is used. Fully symmetric families
only reuse one unrestricted derivative degree per weight, which is valid
because origin degree is invariant under coordinate permutation.
"""
from __future__ import annotations

import argparse
import os
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

from families import (
    derivative,
    e1e2e3,
    is_symmetric,
    q_string,
    random_poly,
    trace_xk,
    weight_mod,
)
from verify import check_dual, self_test, tamper_and_reject

ROOT = Path(__file__).resolve().parent
ORIGIN = ROOT / "origin_tool"
DUAL = ROOT / "dual_engine"
RESULTS = ROOT / "results.tsv"
ARTIFACTS = ROOT / "artifacts"


def build():
    subprocess.check_call(
        ["g++", "-O3", "-std=c++17", str(ROOT / "origin_tool.cpp"), "-o", str(ORIGIN)]
    )
    subprocess.check_call(
        ["gcc", "-O3", "-std=c11", str(ROOT / "dual_engine.c"), "-o", str(DUAL)]
    )


def origin_degree(q):
    n = len(q).bit_length() - 1
    proc = subprocess.run(
        [str(ORIGIN), "degree"],
        input=f"{n} {q_string(q)}\n",
        text=True,
        capture_output=True,
        check=True,
    )
    parts = proc.stdout.split()
    return int(parts[0]), [int(c) for c in parts[1]]


def has_sep(q, k):
    n = len(q).bit_length() - 1
    proc = subprocess.run(
        [str(ORIGIN), "sep"],
        input=f"{n} {k} {q_string(q)}\n",
        text=True,
        capture_output=True,
        check=True,
    )
    return proc.stdout.split()[0] == "1"


def _one_hard(args):
    q, a, thresh = args
    Da = derivative(q, a)
    n = len(q).bit_length() - 1
    # S membership is exactly the failure of a degree-(thresh-1) separator.
    # This is the unrestricted F3 test; it does not compute a symmetry-restricted degree.
    proc = subprocess.run(
        [str(ORIGIN), "sep"],
        input=f"{n} {thresh - 1} {q_string(Da)}\n",
        text=True,
        capture_output=True,
        check=True,
    )
    has = proc.stdout.split()[0] == "1"
    return a, thresh - 1 if has else thresh, (not has)


def compute_S(q, K, workers=1):
    n = len(q).bit_length() - 1
    thresh = 2 * K + 2
    S = []
    degrees = {}
    if is_symmetric(q):
        for w in range(1, n + 1):
            a = (1 << w) - 1
            if q[a] != 1:
                continue
            _, oa, hard = _one_hard((q, a, thresh))
            degrees[w] = oa
            if hard:
                for x in range(1, 1 << n):
                    if x.bit_count() == w:
                        S.append(x)
        return S, degrees, "orbit-unrestricted"
    jobs = [(q, a, thresh) for a in range(1, 1 << n) if q[a] == 1]
    if workers <= 1 or len(jobs) < 32:
        for job in jobs:
            a, oa, hard = _one_hard(job)
            degrees[a] = oa
            if hard:
                S.append(a)
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            futs = [pool.submit(_one_hard, job) for job in jobs]
            for fut in as_completed(futs):
                a, oa, hard = fut.result()
                degrees[a] = oa
                if hard:
                    S.append(a)
        S.sort()
    return S, degrees, "pointwise-unrestricted"


def zeros(q):
    return [x for x, v in enumerate(q) if v == 0]


def run_dual_cmd(cmd, n, k, points):
    payload = f"{n} {k} {len(points)} " + " ".join(map(str, points)) + "\n"
    proc = subprocess.run(
        [str(DUAL), cmd],
        input=payload,
        text=True,
        capture_output=True,
        check=True,
    )
    return proc.stdout


def rank_on(n, k, points):
    out = run_dual_cmd("rank", n, k, points).split()
    return int(out[1])


def origin_span(n, k, points):
    out = run_dual_cmd("span", n, k, points).split()
    return int(out[1])


def solve_dual(n, k, points):
    out = run_dual_cmd("dual", n, k, points).splitlines()
    header = out[0].split()
    if header[1] == "0":
        return None
    mu = {}
    for line in out[1:]:
        x, w = line.split()
        mu[int(x)] = int(w)
    return mu


def max_cube(n, allowed):
    bits = "".join("1" if x in allowed else "0" for x in range(1 << n))
    proc = subprocess.run(
        [str(DUAL), "cube", str(n)],
        input=bits,
        text=True,
        capture_output=True,
    )
    parts = proc.stdout.split()
    best = int(parts[1])
    complete = "complete=1" in proc.stdout
    return best, complete, proc.stdout.strip()


def save_dual(name, n, k, mu):
    ARTIFACTS.mkdir(exist_ok=True)
    path = ARTIFACTS / f"{name}.dual"
    with path.open("w") as fh:
        fh.write(f"DUAL {len(mu)} N {n} K {k}\n")
        for x in sorted(mu):
            fh.write(f"{x} {mu[x]}\n")
    return path


def scan_one(family, n, q, workers):
    t0 = time.time()
    K, sep = origin_degree(q)
    S, deriv_deg, how = compute_S(q, K, workers=workers)
    Z = zeros(q)
    E = sorted(set(Z) | set(S))
    Z_nonzero = [x for x in Z if x]
    E_nonzero = [x for x in E if x]
    allowed_Z = set(Z)
    allowed_E = set(E)

    rank_Z = rank_on(n, K, Z)
    rank_E = rank_on(n, K, E)
    rank_jump = rank_E - rank_Z
    span_Z = origin_span(n, K, Z)
    span_E = origin_span(n, K, E)

    cube_Z, cube_Z_ok, _ = max_cube(n, allowed_Z)
    cube_E, cube_E_ok, _ = max_cube(n, allowed_E)

    # Separator of degree K must vanish on S.
    vanish_fail = [a for a in S if sep[a] != 0]

    dual_K = None
    dual_Km1 = None
    verified = 0
    tamper_ok = 0
    status_K = "not_attempted"
    if K >= 1:
        dual_Km1 = solve_dual(n, K - 1, E)
        if dual_Km1 is not None:
            check_dual(q, n, K - 1, dual_Km1, allowed_E)
            tamper_and_reject(q, n, K - 1, dual_Km1, allowed_E)
            verified += 1
            tamper_ok += 1
            save_dual(f"{family}_N{n}_K{K-1}", n, K - 1, dual_Km1)

    need_dual = bool(S) and cube_E < K + 1
    if need_dual:
        dual_K = solve_dual(n, K, E)
        if dual_K is None:
            status_K = "unsat"
        else:
            check_dual(q, n, K, dual_K, allowed_E)
            tamper_and_reject(q, n, K, dual_K, allowed_E)
            verified += 1
            tamper_ok += 1
            save_dual(f"{family}_N{n}_K{K}", n, K, dual_K)
            status_K = "sat"
    elif not S:
        status_K = "S_empty"
    else:
        status_K = "cube_kill"

    row = {
        "family": family,
        "N": n,
        "K": K,
        "S": len(S),
        "how": how,
        "rank_Z": rank_Z,
        "rank_E": rank_E,
        "rank_jump": rank_jump,
        "span_Z": span_Z,
        "span_E": span_E,
        "cube_Z": cube_Z,
        "cube_E": cube_E,
        "cube_complete": int(cube_Z_ok and cube_E_ok),
        "need_K1": K + 1,
        "dual_K": status_K,
        "dual_Km1": int(dual_Km1 is not None),
        "vanish_fail": len(vanish_fail),
        "verified": verified,
        "tamper": tamper_ok,
        "sec": round(time.time() - t0, 2),
        "S_sample": ",".join(map(str, S[:8])),
    }
    return row


def family_iter(nmax, random_samples):
    for n in range(8, nmax + 1):
        yield "e123", n, e1e2e3(n)
        yield "bbr_mod4", n, weight_mod(n, 4)
        yield "bbr_mod8", n, weight_mod(n, 8)
        if n >= 8:
            yield "tr_x3", n, trace_xk(n, 3)
            if n >= 8:
                yield "tr_x7", n, trace_xk(n, 7)
        for s in range(random_samples):
            yield f"rand_d3_{s}", n, random_poly(n, 3, 20261220 + 100 * n + s)
            yield f"rand_d4_{s}", n, random_poly(n, 4, 20261221 + 100 * n + s)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nmax", type=int, default=16)
    ap.add_argument("--nmin", type=int, default=8)
    ap.add_argument("--random-samples", type=int, default=2)
    ap.add_argument("--workers", type=int, default=max(1, os.cpu_count() or 1))
    ap.add_argument("--families", default="")
    ap.add_argument("--append", action="store_true")
    args = ap.parse_args()
    build()
    self_test()
    ARTIFACTS.mkdir(exist_ok=True)
    header = [
        "family", "N", "K", "S", "how", "rank_Z", "rank_E", "rank_jump",
        "span_Z", "span_E", "cube_Z", "cube_E", "cube_complete", "need_K1",
        "dual_K", "dual_Km1", "vanish_fail", "verified", "tamper", "sec",
        "S_sample",
    ]
    rows = []
    write_header = not (args.append and RESULTS.exists())
    done = set()
    if args.append and RESULTS.exists():
        for line in RESULTS.read_text().splitlines()[1:]:
            if not line.strip():
                continue
            fam, n_s, *_ = line.split("\t")
            done.add((fam, int(n_s)))
    with RESULTS.open("a" if args.append else "w") as fh:
        if write_header:
            fh.write("\t".join(header) + "\n")
        for family, n, q in family_iter(args.nmax, args.random_samples):
            if n < args.nmin:
                continue
            if args.families and family not in args.families.split(","):
                continue
            if (family, n) in done:
                print(f"SKIP {family} N={n}", flush=True)
                continue
            print(f"SCAN {family} N={n}", flush=True)
            row = scan_one(family, n, q, workers=args.workers)
            rows.append(row)
            fh.write("\t".join(str(row[h]) for h in header) + "\n")
            fh.flush()
            print(
                f"  K={row['K']} S={row['S']} jump={row['rank_jump']} "
                f"spanE={row['span_E']} cubeE={row['cube_E']}/{row['need_K1']} "
                f"dualK={row['dual_K']} dualKm1={row['dual_Km1']} "
                f"vanish_fail={row['vanish_fail']} sec={row['sec']}",
                flush=True,
            )
            if row["vanish_fail"]:
                raise SystemExit("separator failed to vanish on unrestricted S")
    print(f"WROTE {RESULTS} rows={len(rows)}")


if __name__ == "__main__":
    main()
