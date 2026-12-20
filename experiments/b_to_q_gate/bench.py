"""Exact d_2(b) benchmark with independent verification and tamper rejection.
usage: bench.py FAMILY NMIN NMAX COUNT SEED OUT.jsonl     (hard alarm(180))"""
import json, random, signal, sys, time
import numpy as np
signal.alarm(180)
from lib import S_of, d2
from verify import check_primal, check_dual
import fam


def tamper_q(N, bco, q, d):
    q2 = q.copy()
    mons = [int(m) for m in np.nonzero(q2)[0]]
    m = min(mons, key=lambda m: bin(m).count('1'))
    q2[m] ^= 1
    return not check_primal(N, bco, q2, d)[0]


def tamper_u(N, bco, u, k, S):
    u2 = u.copy()
    pts = np.nonzero(u2)[0]
    others = np.nonzero(S & (u2 == 0))[0]
    if len(others) == 0:
        u2[pts[0]] = 0  # even size
    else:
        u2[pts[0]] = 0; u2[others[0]] = 1
    return not check_dual(N, bco, u2, k)[0]


def run(N, label, bco, out, deg):
    S = S_of(N, bco)
    t = time.time(); d, q, u = d2(N, S); ms = (time.time() - t) * 1000
    p = check_primal(N, bco, q, d) if d > 0 else (True, 'S empty')
    du = check_dual(N, bco, u, d - 1) if d >= 2 else (True, 'trivial (d<=1)')
    tq = tamper_q(N, bco, q, d) if d > 0 else None
    tu = tamper_u(N, bco, u, d - 1, S) if d >= 2 else None
    upts = np.nonzero(u)[0] if d >= 2 else []
    wh = {}
    for x in upts:
        w = bin(int(x)).count('1'); wh[w] = wh.get(w, 0) + 1
    row = dict(family=label, N=N, degb=deg, S=int(S.sum()), d2=d, ms=round(ms, 1), primal_ok=p[0],
               dual_ok=du[0], u_size=len(upts), u_weights=dict(sorted(wh.items())),
               tamper_q_rejected=tq, tamper_u_rejected=tu,
               qdeg_terms=int(np.count_nonzero(q)), b=sorted(bco.items()) if len(bco) <= 40 else f'{len(bco)} terms')
    out.write(json.dumps(row) + '\n'); out.flush()
    print(label, N, 'S', row['S'], 'd2', d, f'{ms:.0f}ms', p[0], du[0], tq, tu, flush=True)


if __name__ == '__main__':
    F, n0, n1, cnt, seed, path = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), sys.argv[6]
    rng = random.Random(seed)
    with open(path, 'a') as out:
        for N in range(n0, n1 + 1):
            if F in ('sym2', 'sym3'):
                deg = int(F[-1])
                for a in fam.sym_classes(deg):
                    run(N, f'{F}:a={a}', fam.symmetric(N, a), out, deg)
            else:
                kind, deg = F.split(':'); deg = int(deg)
                for _ in range(cnt):
                    if kind == 'rand': b = fam.rand_poly(N, deg, rng)
                    elif kind == 'sparse': b = fam.rand_poly(N, deg, rng, density=min(1, 2.0 / N))
                    elif kind == 'lowrank': b = fam.low_rank(N, deg, rng)
                    elif kind == 'block': b = fam.block_sum(N, deg, rng)
                    run(N, f'{kind}{deg}', b, out, deg)
