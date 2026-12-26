"""Constructive and local search for sparse weak-OR pairs."""

from __future__ import annotations

import random
from typing import Iterable

from lib import eval_anf, popcount


def common_zeros(n: int, q: dict[int, int], f: dict[int, int]) -> list[int]:
    bad = []
    for x in range(1, 1 << n):
        if eval_anf(q, x, 2) == 0 and eval_anf(f, x, 3) == 0:
            bad.append(x)
    return bad


def all_linear(n: int, qcoeff: int = 1, fcoeff: int = 1) -> tuple[dict[int, int], dict[int, int]]:
    q = {1 << i: qcoeff % 2 for i in range(n) if qcoeff % 2}
    f = {1 << i: fcoeff % 3 for i in range(n) if fcoeff % 3}
    return q, f


def greedy_repair(n: int, seed: int = 1, max_extra: int | None = None, degree: int = 4) -> dict:
    """Start from a linear pair and add low-degree monomials that kill zeros."""
    rng = random.Random(seed)
    q, f = all_linear(n, 1, 1)
    extras = 0
    limit = max_extra if max_extra is not None else 4 * n
    candidates = [m for m in range(1, 1 << n) if 2 <= popcount(m) <= degree]
    while extras < limit:
        bad = common_zeros(n, q, f)
        if not bad:
            return {"ok": True, "q": q, "F": f, "zeros": 0, "extra": extras}
        x = bad[0]
        # Prefer a monomial supported in x that is not yet used.
        opts = [m for m in candidates if (x & m) == m and (m not in q and m not in f)]
        if not opts:
            opts = [m for m in candidates if (x & m) == m]
        if not opts:
            break
        m = rng.choice(opts)
        # Try coefficient choices and keep the one that reduces zero count most.
        best = None
        for cq in (0, 1):
            for cf in (0, 1, 2):
                if cq == 0 and cf == 0:
                    continue
                q2 = dict(q)
                f2 = dict(f)
                if cq:
                    q2[m] = cq
                if cf:
                    f2[m] = cf
                z = len(common_zeros(n, q2, f2))
                if best is None or z < best[0]:
                    best = (z, q2, f2)
        q, f = best[1], best[2]
        extras += 1
    bad = common_zeros(n, q, f)
    return {"ok": not bad, "q": q, "F": f, "zeros": len(bad), "extra": extras}


def anneal_sparse(n: int, steps: int = 4000, seed: int = 1, degree: int = 4) -> dict:
    rng = random.Random(seed)
    # Seed with linear terms plus a random handful of low-degree monomials.
    q, f = all_linear(n, 1, 1)
    pool = [m for m in range(1, 1 << n) if 2 <= popcount(m) <= degree]
    for m in rng.sample(pool, min(len(pool), n)):
        if rng.random() < 0.5:
            q[m] = 1
        else:
            f[m] = rng.choice((1, 2))

    def score(qq, ff):
        z = len(common_zeros(n, qq, ff))
        supp = len(set(qq) | set(ff))
        return z * 1000 + supp

    cur = score(q, f)
    best_pair = (dict(q), dict(f), cur)
    for step in range(steps):
        qq, ff = dict(q), dict(f)
        m = rng.choice(pool + [1 << i for i in range(n)])
        side = rng.choice(("q", "F", "drop"))
        if side == "q":
            qq[m] = 1 - qq.get(m, 0)
            if qq[m] == 0:
                qq.pop(m, None)
        elif side == "F":
            ff[m] = (ff.get(m, 0) + rng.choice((1, 2))) % 3
            if ff[m] == 0:
                ff.pop(m, None)
        else:
            qq.pop(m, None)
            ff.pop(m, None)
        # Keep every coordinate visible.
        ok_cover = True
        for i in range(n):
            bit = 1 << i
            if qq.get(bit, 0) == 0 and ff.get(bit, 0) == 0:
                ok_cover = False
                break
        if not ok_cover:
            continue
        sc = score(qq, ff)
        temp = max(0.05, 1.0 - step / steps)
        if sc <= cur or rng.random() < temp * 0.02:
            q, f, cur = qq, ff, sc
            if sc < best_pair[2]:
                best_pair = (dict(q), dict(f), sc)
        if best_pair[2] < 1000 and step > steps // 2:
            # already a cover; keep sparsifying
            pass
    bq, bf, _ = best_pair
    bad = common_zeros(n, bq, bf)
    return {
        "ok": not bad,
        "q": bq,
        "F": bf,
        "zeros": len(bad),
        "union": len(set(bq) | set(bf)),
    }


def sparsify(n: int, q: dict[int, int], f: dict[int, int], rounds: int = 8) -> tuple[dict[int, int], dict[int, int]]:
    """Drop monomials while the pair remains weak-OR."""
    q, f = dict(q), dict(f)
    improved = True
    while improved:
        improved = False
        mons = sorted(set(q) | set(f), key=lambda m: -popcount(m))
        for m in mons:
            q2, f2 = dict(q), dict(f)
            q2.pop(m, None)
            f2.pop(m, None)
            if eval_anf(q2, 0, 2) or eval_anf(f2, 0, 3):
                continue
            if not common_zeros(n, q2, f2):
                # also keep coordinate coverage
                cover = True
                for i in range(n):
                    bit = 1 << i
                    if q2.get(bit, 0) == 0 and f2.get(bit, 0) == 0:
                        cover = False
                        break
                if cover:
                    q, f = q2, f2
                    improved = True
    return q, f
