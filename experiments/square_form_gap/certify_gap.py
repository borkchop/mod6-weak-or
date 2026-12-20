#!/usr/bin/env python3
"""Independent certification of strict gaps d_3^sq > ceil(o/2) at D = 2, and
obstruction extraction.

For every instance whose SAT log says UNSAT@2, rerun the exhaustive ANF DFS
(deg2_dfs.c, no SAT) and require UNSAT.  Then shrink a sign-pattern obstruction:
an unsatisfiable core Z' of Z\\{0} (points where b != 0 is demanded), obtained by
assumption cores from glucose and iterated core re-solving; Z' is rechecked by
the DFS (q restricted so that only Z' are zeros) and its weight profile reported.
"""
from __future__ import annotations

import signal
import subprocess
import sys
from collections import Counter

from pysat.solvers import Solver

import run_gap
from sq_sat import encode

DFS = "/tmp/deg2_dfs"


def dfs(n, q):
    out = subprocess.run([DFS], input=f"{n}\n{''.join(map(str, q))}\n", capture_output=True,
                         text=True, timeout=60).stdout
    return out.split()[0], out.split()[1]


def core(q, n, D=2, rounds=4):
    zs = [x for x in range(1, 1 << n) if q[x] == 0]
    qq = [1] * (1 << n)
    qq[0] = 0
    e, F = encode(qq, n, D)  # no zero constraints; add them under selectors
    sel = {}
    for x in zs:
        e.n += 1
        sel[x] = e.n
        e.cl.append([-e.n, -F[x][0]])
    cur = zs
    with Solver(name="glucose4", bootstrap_with=e.cl) as s:
        for _ in range(rounds):
            assert not s.solve(assumptions=[sel[x] for x in cur])
            c = set(s.get_core())
            nxt = [x for x in cur if sel[x] in c]
            if len(nxt) == len(cur):
                break
            cur = nxt
    return cur


def main():
    signal.alarm(180)
    subprocess.check_call(["gcc", "-O2", "-o", DFS, "deg2_dfs.c"], stderr=subprocess.DEVNULL)
    todo = []
    for which in ("cubic", "quad"):  # same RNG stream as run_gap --ns 6,8,...
        for name, n, q, _ in run_gap.instances(which, [6, 8]):
            if n == 8:
                todo.append((name, n, q))
    print("name\tN\tDFS_deg<=2\tnodes\tcore_size\t|Z\\0|\tcore_weights\tcore_DFS", flush=True)
    for name, n, q in todo:
        r, nodes = dfs(n, q)
        if r != "UNSAT":
            print(f"{name}\t{n}\t{r}\t{nodes}", flush=True)
            continue
        cz = core(q, n)
        qc = [1] * (1 << n)
        qc[0] = 0
        for x in cz:
            qc[x] = 0
        rc, _ = dfs(n, qc)
        prof = dict(sorted(Counter(bin(x).count("1") for x in cz).items()))
        print(f"{name}\t{n}\t{r}\t{nodes}\t{len(cz)}\t{sum(1 for x in q[1:] if x == 0)}\t{prof}\t{rc}",
              flush=True)
        if name == "tr_x7_m8":
            print("# tr_x7_m8 core masks:", sorted(cz), flush=True)


if __name__ == "__main__":
    sys.exit(main())
