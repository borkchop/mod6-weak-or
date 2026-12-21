#!/usr/bin/env python3
"""Repair near-miss degree-2 pairs at N=11 and dump remaining common zeros."""
from itertools import combinations
import random

N = 11
PAIRS = list(combinations(range(N), 2))
PIDX = {p: i for i, p in enumerate(PAIRS)}


def eval_pair(m, ql, qp, fl, fp):
    bits = [i for i in range(N) if (m >> i) & 1]
    q = 0
    f = 0
    for i in bits:
        q ^= ql[i]
        f += fl[i]
    for a, b in combinations(bits, 2):
        idx = PIDX[(a, b)]
        q ^= qp[idx]
        f += fp[idx]
    return q & 1, f % 3


def zeros(ql, qp, fl, fp):
    out = []
    for m in range(1, 1 << N):
        q, f = eval_pair(m, ql, qp, fl, fp)
        if q == 0 and f == 0:
            out.append(m)
    return out


def tb_seed():
    ql = [1 if i < 10 else 0 for i in range(N)]
    fl = [1 if i < 10 else 0 for i in range(N)]
    qp = [0] * len(PAIRS)
    fp = [0] * len(PAIRS)
    for i in range(5):
        a, b = i, 9 - i
        idx = PIDX[(min(a, b), max(a, b))]
        qp[idx] = 1
        fp[idx] = 2
    return ql, qp, fl, fp


def try_all_single_flips(ql, qp, fl, fp):
    best = zeros(ql, qp, fl, fp)
    best_state = None
    # q linear
    for i in range(N):
        ql[i] ^= 1
        z = zeros(ql, qp, fl, fp)
        if len(z) < len(best):
            best, best_state = z, ("ql", i, list(ql), list(qp), list(fl), list(fp))
        ql[i] ^= 1
    for i in range(len(PAIRS)):
        qp[i] ^= 1
        z = zeros(ql, qp, fl, fp)
        if len(z) < len(best):
            best, best_state = z, ("qp", i, list(ql), list(qp), list(fl), list(fp))
        qp[i] ^= 1
    for i in range(N):
        old = fl[i]
        for v in range(3):
            if v == old:
                continue
            fl[i] = v
            z = zeros(ql, qp, fl, fp)
            if len(z) < len(best):
                best, best_state = z, ("fl", i, list(ql), list(qp), list(fl), list(fp))
        fl[i] = old
    for i in range(len(PAIRS)):
        old = fp[i]
        for v in range(3):
            if v == old:
                continue
            fp[i] = v
            z = zeros(ql, qp, fl, fp)
            if len(z) < len(best):
                best, best_state = z, ("fp", i, list(ql), list(qp), list(fl), list(fp))
        fp[i] = old
    return best, best_state


def main():
    ql, qp, fl, fp = tb_seed()
    z = zeros(ql, qp, fl, fp)
    print("TB+idle extra zeros", len(z), z[:8])
    best, state = try_all_single_flips(ql, qp, fl, fp)
    print("best after all single flips", len(best), best[:8])
    if state:
        print("improving flip", state[0], state[1])

    # random restarts with hill climb on zero count
    rng = random.Random(0)
    global_best = len(z)
    for r in range(40):
        if r == 0:
            ql, qp, fl, fp = tb_seed()
        else:
            ql = [rng.randrange(2) for _ in range(N)]
            fl = [rng.randrange(3) for _ in range(N)]
            qp = [rng.randrange(2) for _ in PAIRS]
            fp = [rng.randrange(3) for _ in PAIRS]
        cur = zeros(ql, qp, fl, fp)
        for s in range(200):
            if not cur:
                print("CAPTURE restart", r)
                print(ql, qp, fl, fp)
                return
            # flip a random coeff, accept if not worse
            kind = rng.randrange(4)
            if kind == 0:
                i = rng.randrange(N)
                ql[i] ^= 1
                nxt = zeros(ql, qp, fl, fp)
                if len(nxt) <= len(cur) or rng.random() < 0.05:
                    cur = nxt
                else:
                    ql[i] ^= 1
            elif kind == 1:
                i = rng.randrange(len(PAIRS))
                qp[i] ^= 1
                nxt = zeros(ql, qp, fl, fp)
                if len(nxt) <= len(cur) or rng.random() < 0.05:
                    cur = nxt
                else:
                    qp[i] ^= 1
            elif kind == 2:
                i = rng.randrange(N)
                old = fl[i]
                fl[i] = (old + 1 + rng.randrange(2)) % 3
                nxt = zeros(ql, qp, fl, fp)
                if len(nxt) <= len(cur) or rng.random() < 0.05:
                    cur = nxt
                else:
                    fl[i] = old
            else:
                i = rng.randrange(len(PAIRS))
                old = fp[i]
                fp[i] = (old + 1 + rng.randrange(2)) % 3
                nxt = zeros(ql, qp, fl, fp)
                if len(nxt) <= len(cur) or rng.random() < 0.05:
                    cur = nxt
                else:
                    fp[i] = old
            if len(cur) < global_best:
                global_best = len(cur)
                print("repair best", global_best, "restart", r, "step", s, "zeros", cur[:6])
    print("NO_CAPTURE global_best", global_best)


if __name__ == "__main__":
    main()
