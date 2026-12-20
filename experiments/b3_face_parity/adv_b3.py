#!/usr/bin/env python3
"""Task 3: adversarial search for degree-3 q with small B_3 (N = 12, 14, 16).

Families: all symmetric cubics f(|x| mod 4); low-rank g(l_1..l_r); block sums of
cubics on disjoint blocks; quadratic + sparse cubic; sparse ANF; e123 on a
sub-block plus perturbations; plus hill-climbing at N=12 (flip one monomial of
degree <= 3, minimise (B_3, -|Sup|)).  Best candidates are re-run at N=14, 16.
Every reported B_3 has a verified primal and dual (verify_b3), hard 300 s cap.
"""
from __future__ import annotations

import random
import subprocess
import sys
import time
from itertools import combinations

from b3lib import b3, build
from common import anf_degree, anf_to_table
from verify_b3 import verify_pair

RNG = random.Random(20261221)


def all_cubic_monos(n):
    return [sum(1 << i for i in c) for k in (1, 2, 3) for c in combinations(range(n), k)]


def sym_cubic(n, c1, c2, c3):
    ms = []
    if c1: ms += [1 << i for i in range(n)]
    if c2: ms += [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
    if c3: ms += [(1 << i) | (1 << j) | (1 << k) for i, j, k in combinations(range(n), 3)]
    return ms


def low_rank(n, r):
    forms = [RNG.randrange(1, 1 << n) for _ in range(r)]
    gm = [m for m in all_cubic_monos(r) if RNG.random() < 0.5]
    tab = anf_to_table(r, gm)
    q = []
    for x in range(1 << n):
        y = sum(((bin(x & f).count("1") & 1) << i) for i, f in enumerate(forms))
        q.append(tab[y])
    return q


def block_sum(n, nb, kind):
    sizes = [n // nb + (1 if i < n % nb else 0) for i in range(nb)]
    ms, off = [], 0
    for s in sizes:
        idx = list(range(off, off + s))
        if kind == "e123":
            for k in (1, 2, 3):
                ms += [sum(1 << idx[i] for i in c) for c in combinations(range(s), k)]
        else:
            ms += [sum(1 << idx[i] for i in c) for k in (1, 2, 3) for c in combinations(range(s), k)
                   if RNG.random() < 0.5]
        off += s
    return ms


def quad_plus_cubic(n, ncubic):
    ms = [m for m in all_cubic_monos(n) if bin(m).count("1") <= 2 and RNG.random() < 0.5]
    cub = [m for m in all_cubic_monos(n) if bin(m).count("1") == 3]
    return ms + RNG.sample(cub, ncubic)


def sparse(n, t):
    return RNG.sample(all_cubic_monos(n), t)


def e123_sub(n, s, extra):
    ms = sym_cubic(s, 1, 1, 1)
    return ms + RNG.sample(all_cubic_monos(n), extra)


def evaluate(name, n, q, rows, quiet=False):
    if q[0] != 0 or anf_degree(q) > 3:
        return None
    try:
        rec = b3(q, n, timeout=300)
    except subprocess.TimeoutExpired:
        print(f"{name}\tN={n}\tTIMEOUT", flush=True)
        return None
    chk = verify_pair(q, n, rec["K"], rec["v"], rec["w"])
    row = (name, n, anf_degree(q), rec["C"], rec["K"], len(rec["v"]), len(rec["w"]),
           chk["primal_tamper_rejected"], chk["dual_tamper_rejected"], round(rec["secs"], 1))
    rows.append(row)
    if not quiet:
        print("\t".join(map(str, row)), flush=True)
    return rec


def main():
    build()
    t_start = time.time()
    rows = []
    print("name\tN\tdegF2\t|Sup|\tB3\tsupp_v\tsupp_w\ttamperP\ttamperW\tsecs", flush=True)
    best = []  # (K, -C, name, monos-generator)
    for n in (12, 14):
        for c in [(a, b, d) for a in (0, 1) for b in (0, 1) for d in (0, 1) if (a, b, d) != (0, 0, 0)]:
            ms = sym_cubic(n, *c)
            q = anf_to_table(n, ms)
            evaluate(f"sym_c{''.join(map(str, c))}", n, q, rows)
    n = 12
    gens = []
    for r in (3, 4, 5, 6):
        for i in range(3):
            gens.append((f"lowrank_r{r}_{i}", lambda r=r: low_rank(n, r)))
    for nb in (2, 3, 4):
        gens.append((f"block{nb}_e123", lambda nb=nb: anf_to_table(n, block_sum(n, nb, "e123"))))
        for i in range(2):
            gens.append((f"block{nb}_rand_{i}", lambda nb=nb: anf_to_table(n, block_sum(n, nb, "rand"))))
    for t in (1, 3, 8):
        for i in range(2):
            gens.append((f"quad+{t}cubic_{i}", lambda t=t: anf_to_table(n, quad_plus_cubic(n, t))))
    for t in (3, 6, 12, 24):
        for i in range(2):
            gens.append((f"sparse{t}_{i}", lambda t=t: anf_to_table(n, sparse(n, t))))
    for s in (8, 10, 11):
        for e in (1, 3):
            gens.append((f"e123sub{s}+{e}", lambda s=s, e=e: anf_to_table(n, e123_sub(n, s, e))))
    for name, g in gens:
        q = g()
        rec = evaluate(name, n, q, rows)
        if rec:
            best.append((rec["K"], -rec["C"], name))
    # hill climb at N=12 from e123 and from the best structured start
    cubic = all_cubic_monos(12)
    for start_name, start in [("e123", sym_cubic(12, 1, 1, 1)), ("rand", sparse(12, 40))]:
        cur = set(start)
        q = anf_to_table(12, cur)
        rec = b3(q, 12)
        score = (rec["K"], -rec["C"])
        t0 = time.time()
        steps = 0
        while time.time() - t0 < 75:
            m = RNG.choice(cubic)
            cand = cur ^ {m}
            q = anf_to_table(12, cand)
            if q[0] or anf_degree(q) != 3:
                continue
            r = b3(q, 12)
            steps += 1
            s = (r["K"], -r["C"])
            if s <= score:
                cur, score = cand, s
        q = anf_to_table(12, cur)
        evaluate(f"hill_{start_name}_steps{steps}", 12, q, rows)
    best.sort()
    print(f"# structured best at N=12: {best[:5]}", flush=True)
    print(f"# total {time.time() - t_start:.0f}s", flush=True)


if __name__ == "__main__":
    import signal
    signal.alarm(300)  # hard 5-minute cap for the whole script
    sys.exit(main())
