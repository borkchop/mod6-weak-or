#!/usr/bin/env python3
"""Gate the enlarged vanishing set Z(q)\\{0} ∪ S.

S = {a : q(a)=1 and o(Z(D_a q)) >= 2K+2}, where K = o(Z(q)).
The derivative construction forces every degree-K separator to vanish on S.
A disjoint-support cube of dimension K+1 inside Z∪S would then be a
contradiction. This script measures that cube on the three required families.
"""
from __future__ import annotations

import os
import random
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
INTERP = os.path.join(ROOT, ".lake", "work", "origin_interpolate")


def ask(proc, q):
    n = len(q).bit_length() - 1
    proc.stdin.write(f"{n} {''.join(map(str, q))}\n")
    proc.stdin.flush()
    line = proc.stdout.readline().split()
    return int(line[0]), list(map(int, line[1]))


def e123(n):
    return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << n)]


def bbr(n):
    r = 0
    while (1 << r) ** 2 <= n:
        r += 1
    mod = 1 << max(r, 1)
    return [0 if x.bit_count() % mod == 0 else 1 for x in range(1 << n)]


def deriv_weight(q, w):
    a = (1 << w) - 1
    return [q[x ^ a] ^ q[x] ^ q[a] for x in range(len(q))]


def max_weight_cube(allowed, n):
    """Largest m with weights w1..wm whose nonempty subsums all lie in allowed."""
    allowed = set(allowed)
    opts = sorted(w for w in allowed if 1 <= w <= n)

    def exists(m):
        def bt(chosen):
            if len(chosen) == m:
                return True
            for w in opts:
                if chosen and w < chosen[-1]:
                    continue
                if sum(chosen) + w > n:
                    continue
                old = [0]
                for c in chosen:
                    old += [s + c for s in old]
                if all((s + w) in allowed for s in old):
                    chosen.append(w)
                    if bt(chosen):
                        return True
                    chosen.pop()
            return False

        return bt([])

    best = 0
    witness_m = 0
    for m in range(1, n + 1):
        if exists(m):
            best = m
            witness_m = m
        else:
            break
    return best


def scan_symmetric(proc, name, q, n):
    K, P = ask(proc, q)
    thresh = 2 * K + 2
    allowed = set()
    hard = []
    print(f"== {name} N={n} K={K} thresh={thresh} ==")
    for w in range(1, n + 1):
        oa, _ = ask(proc, deriv_weight(q, w))
        positive = q[(1 << w) - 1] == 1
        in_s = positive and oa >= thresh
        if q[(1 << w) - 1] == 0 or in_s:
            allowed.add(w)
        if in_s:
            hard.append(w)
            if P[(1 << w) - 1] != 0:
                raise SystemExit(f"separator fails to vanish on hard weight {w}")
        print(f"  wt={w:2} q={q[(1 << w) - 1]} o(Da)={oa:2} P={P[(1 << w) - 1]}"
              f"{' S' if in_s else ''}")
    cube = max_weight_cube(allowed, n)
    print(f"  hard weights={hard} max disjoint cube={cube} need>={K + 1} "
          f"kill={cube >= K + 1}")
    return cube >= K + 1


def random_eval(n, d, rng):
    anf = [0] * (1 << n)
    tops = [m for m in range(1 << n) if m.bit_count() == d]
    for m in range(1, 1 << n):
        if m.bit_count() <= d:
            anf[m] = rng.randrange(2)
    if tops and all(anf[t] == 0 for t in tops):
        anf[rng.choice(tops)] = 1
    a = anf[:]
    b = 1
    N = 1 << n
    while b < N:
        for start in range(b, N, 2 * b):
            for x in range(start, start + b):
                a[x] = (a[x] + a[x - b]) % 2
        b *= 2
    return a


def scan_random(proc, n, d, rng, samples=60):
    q = random_eval(n, d, rng)
    K, P = ask(proc, q)
    thresh = 2 * K + 2
    pos = [a for a in range(1, 1 << n) if q[a] == 1]
    sample = pos if len(pos) <= samples else rng.sample(pos, samples)
    hard = []
    mx = 0
    for a in sample:
        Qa = [q[x ^ a] ^ q[x] ^ q[a] for x in range(1 << n)]
        oa, _ = ask(proc, Qa)
        mx = max(mx, oa)
        if oa >= thresh:
            hard.append(a)
            if P[a] != 0:
                raise SystemExit("random separator fails to vanish on a hard shift")
    print(f"== rand d={d} N={n} K={K} thresh={thresh} sample={len(sample)} "
          f"max_o={mx} hard_in_sample={len(hard)} ==")


def main():
    if not os.path.exists(INTERP):
        raise SystemExit("build experiments/origin_interpolate.cpp first")
    rng = random.Random(20261220)
    with subprocess.Popen([INTERP], text=True, stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as proc:
        for n in range(12, 16):
            scan_symmetric(proc, "e123", e123(n), n)
            scan_symmetric(proc, "bbr", bbr(n), n)
        for d in (3, 4, 5):
            scan_random(proc, 12, d, rng)
        proc.stdin.close()
        proc.wait()


if __name__ == "__main__":
    main()
