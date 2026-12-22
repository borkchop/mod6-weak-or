"""Rank dichotomy, empirical side.
mode fam  N : o2 / hitting threshold / Boolean rank for planted-rank, structured and mixed quadratics, and a check of
              the low-rank lemma  o2(Z(F)) >= floor(N / (2r + 3))  (r = Boolean rank).
mode sa N R secs seed : simulated annealing minimising o2 over quadratics with Boolean rank >= R."""
import sys, json, time
import numpy as np
from f3lib import *

def planted(N, r, rng, sparse=False):
    lin = [int(v) for v in rng.integers(0, 3, size=N)]; Q = {}
    for _ in range(r):
        u = rng.integers(0, 3, size=N)
        if sparse: u = u * (rng.random(N) < 0.35)
        c = int(rng.integers(1, 3))
        for i in range(N):
            lin[i] = (lin[i] + c * u[i] * u[i]) % 3
            for j in range(i + 1, N): Q[(i, j)] = (Q.get((i, j), 0) + 2 * c * u[i] * u[j]) % 3
    return lin, Q

def sq_blocks(N, sizes, coefs):
    lin = [0] * N; Q = {}; i0 = 0
    for z, c in zip(sizes, coefs):
        B = range(i0, i0 + z); i0 += z
        for i in B:
            lin[i] = (lin[i] + c) % 3
            for j in B:
                if i < j: Q[(i, j)] = (Q.get((i, j), 0) + 2 * c) % 3
    return lin, Q

def measure(N, lin, Q):
    v = zeta3(quad_coeffs(N, lin, Q), N); Z = v == 0
    r = brank(N, Q); o = o2(N, Z)
    return dict(rank=r, o2=o, hit=hit(N, Z), lemma=N // (2 * r + 3), lemma_ok=o >= N // (2 * r + 3))

def fam(N):
    rng = np.random.default_rng(7)
    rows = []
    for r in range(0, 7):
        for sp in (False, True):
            for _ in range(3):
                m = measure(N, *planted(N, r, rng, sp)); m.update(kind=f'planted r={r}' + (' sparse' if sp else '')); rows.append(m)
    for _ in range(3):
        m = measure(N, *random_quad(N, rng)); m.update(kind='uniform random'); rows.append(m)
    for sizes, cf in [((N - 2, 2), (1, 1)), ((N - 4, 2, 2), (1, 1, 1)), ((N // 2, N - N // 2), (1, 1)), ((4, 4, N - 8), (1, 1, 1)), ((N,), (1,))]:
        m = measure(N, *sq_blocks(N, sizes, cf)); m.update(kind=f'sum of squares of block sums {sizes}'); rows.append(m)
    h = N // 2   # matching form
    m = measure(N, [0] * N, {(i, i + h): 1 for i in range(h)}); m.update(kind='matching sum x_i y_i'); rows.append(m)
    # mixture: norm family on the first 7 variables + uniform random quadratic on the rest
    l1, Q1 = sq_blocks(7, (5, 2), (1, 1)); l2, Q2 = random_quad(N - 7, rng)
    Q = dict(Q1); Q.update({(i + 7, j + 7): v for (i, j), v in Q2.items()})
    m = measure(N, l1 + l2, Q); m.update(kind='mixture: norm(5,2) + random on the rest'); rows.append(m)
    for x in rows: print(json.dumps(x), flush=True)

def sa(N, R, secs, seed):
    rng = np.random.default_rng(seed); t_end = time.time() + secs; best = (99, None)
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    def score(lin, Q):
        r = brank(N, Q)
        if r < R: return 50 + (R - r), r
        return o2(N, zeta3(quad_coeffs(N, lin, Q), N) == 0), r
    while time.time() < t_end:
        lin, Q = random_quad(N, rng); lin = [int(v) for v in lin]
        cur, r = score(lin, Q); T = 1.0
        for step in range(400):
            if time.time() > t_end: break
            if rng.random() < 0.25:
                i = int(rng.integers(N)); old = lin[i]; lin[i] = (old + int(rng.integers(1, 3))) % 3; undo = ('l', i, old)
            else:
                e = pairs[int(rng.integers(len(pairs)))]; old = Q[e]; Q[e] = (old + int(rng.integers(1, 3))) % 3; undo = ('q', e, old)
            v, rr = score(lin, Q)
            if v <= cur or rng.random() < np.exp((cur - v) / T): cur, r = v, rr
            elif undo[0] == 'l': lin[undo[1]] = undo[2]
            else: Q[undo[1]] = undo[2]
            if cur < best[0]: best = (cur, dict(rank=r, lin=list(lin), Q={f'{i},{j}': v for (i, j), v in Q.items() if v}))
            T = max(0.05, T * 0.99)
    print(json.dumps(dict(N=N, min_rank=R, best_o2=best[0], witness=best[1])), flush=True)

if __name__ == '__main__':
    if sys.argv[1] == 'fam': fam(int(sys.argv[2]))
    else: sa(int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]))
