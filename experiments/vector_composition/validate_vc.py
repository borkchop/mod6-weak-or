"""Cross-check the free-gadget joint CEGAR against exhaustive enumeration on tiny classes.

Brute force: enumerate every gadget (all coefficient choices of every coordinate of every block)
and every outer pair (Q, B) in the class, evaluate the composed pair on all 2^N inputs directly
(numpy), and decide feasibility.  Compare with vc.cegar.  Also brute-force-check every SAT witness.
"""
import itertools, random, sys, time
import numpy as np
from vc import Block, cegar, outer_monomials, compose_explicit


def coord_choices(n, tag, p):
    mons = [(j,) for j in range(n)] + ([(i, j) for i in range(n) for j in range(i + 1, n)] if tag >= 2 else [])
    for coeffs in itertools.product(range(p), repeat=len(mons)):
        yield {m: c for m, c in zip(mons, coeffs) if c}


def eval_poly_all(n, P, p):
    xs = np.array([[(y >> j) & 1 for j in range(n)] for y in range(1 << n)], dtype=np.int64)
    v = np.zeros(1 << n, dtype=np.int64)
    for m, c in P.items():
        v += c * np.prod(xs[:, list(m)], axis=1)
    return v % p


def brute(blocks, d, r):
    qm, bm = outer_monomials(blocks, d, r)
    N = sum(B.n for B in blocks)
    offs = np.cumsum([0] + [B.n for B in blocks])
    # per-block list of (u-values array, v-values array) over local inputs
    per = []
    for B in blocks:
        opts = []
        for us in itertools.product(*[list(coord_choices(B.n, t, 2)) for t in B.utags]):
            for vs in itertools.product(*[list(coord_choices(B.n, t, 3)) for t in B.vtags]):
                if any(vs[k].get((0,), 0) == 2 for k in range(len(vs))):
                    continue  # same normalisation as the engine (sound by v -> 2v)
                opts.append(([eval_poly_all(B.n, P, 2) for P in us], [eval_poly_all(B.n, P, 3) for P in vs]))
        per.append(opts)
    ys = np.arange(1 << N)
    loc = [((ys >> offs[i]) & ((1 << B.n) - 1)) for i, B in enumerate(blocks)]
    qvecs_all = list(itertools.product(range(2), repeat=len(qm)))
    bvecs_all = list(itertools.product(range(3), repeat=len(bm)))
    for choice in itertools.product(*per):
        U = {(i, k): choice[i][0][k][loc[i]] for i in range(len(blocks)) for k in range(blocks[i].a)}
        V = {(i, k): choice[i][1][k][loc[i]] for i in range(len(blocks)) for k in range(blocks[i].b)}
        QM = np.array([np.prod([U[i, k] for i, k in M], axis=0) for M in qm]).reshape(len(qm), -1)
        BM = np.array([np.prod([V[i, k] ** e for i, k, e in M], axis=0) for M in bm]).reshape(len(bm), -1)
        qv = (np.array(qvecs_all) @ QM) % 2  # (#Q, inputs)
        bv = (np.array(bvecs_all) @ BM) % 3
        qz = (qv[:, 1:] == 0)
        bz = (bv[:, 1:] == 0)
        # feasible iff some Q, B with no input where both vanish
        hit = (qz.astype(np.int64) @ bz.T.astype(np.int64))  # (#Q, #B) counts common zeros
        if (hit == 0).any():
            return True
    return False


def check_witness(blocks, M, sol, d):
    qc, bc, gad, images = sol
    offs = [0]
    for B in blocks:
        offs.append(offs[-1] + B.n)
    gad = [g if g is not None else gad[B.shared] for g, B in zip(gad, blocks)]
    q, b = compose_explicit(blocks, offs, M.qm, M.bm, qc, bc, gad)
    N = offs[-1]
    assert all(len(s) <= d for s in q) and all(len(s) <= d for s in b)
    assert frozenset() not in q and frozenset() not in b
    for y in range(1, 1 << N):
        xs = {j for j in range(N) if y >> j & 1}
        qv = sum(c for s, c in q.items() if s <= xs) % 2
        bv = sum(c for s, c in b.items() if s <= xs) % 3
        if qv == 0 and bv == 0:
            return False
    return True


CASES = [
    # (block specs [(n, utags, vtags)], d, r)
    ([(2, [1], [1])], 1, 1), ([(3, [1], [1])], 1, 1), ([(2, [2], [2])], 2, 1),
    ([(3, [2], [1])], 2, 1), ([(1, [1], [1]), (1, [1], [1])], 2, 2),
    ([(2, [1], [1]), (1, [1], [1])], 2, 2), ([(2, [1], [1]), (2, [1], [1])], 2, 2),
    ([(2, [1], [1]), (2, [1], [1])], 1, 1), ([(3, [1], [1]), (1, [1], [1])], 2, 2),
    ([(2, [1, 1], [1])], 2, 2), ([(3, [1], [1, 1])], 2, 2), ([(2, [2], [1]), (1, [1], [1])], 3, 2),
    ([(3, [1], [1]), (2, [1], [1])], 2, 2), ([(1, [1], [1])] * 3, 2, 2),
    # expected UNSAT: linear pairs on 6 sites (N <= 4d+1 = 5)
    ([(5, [1], [1])], 1, 1), ([(6, [1], [1])], 1, 1), ([(3, [1], [1]), (3, [1], [1])], 1, 1),
    ([(2, [1], [1])] * 3, 1, 1), ([(4, [1], [1]), (2, [1], [1])], 1, 1),
    # outer degree 1 on two linear blocks of sizes (3,2) / (3,3): decides the k_v <= r lemma regime
    ([(3, [1], [1]), (2, [1], [1])], 2, 1), ([(3, [1], [1]), (3, [1], [1])], 2, 1),
    ([(3, [1, 1], [1]), (2, [1], [1])], 2, 1),
    # quadratic coordinate, outer degree 1 on 2 blocks
    ([(3, [2], [1]), (2, [1], [1])], 2, 1), ([(3, [1], [2]), (3, [1], [1])], 2, 1),
]
MAX_OUTER = 2 ** 11 * 3 ** 7

if __name__ == '__main__':
    mism = 0
    for spec, d, r in CASES:
        blocks = [Block(n, ut, vt) for n, ut, vt in spec]
        qm_, bm_ = outer_monomials(blocks, d, r)
        if 2 ** len(qm_) * 3 ** len(bm_) > MAX_OUTER:
            print(spec, 'skipped (brute force too large)'); continue
        t = time.time()
        res, M, sol = cegar(blocks, d, r, log=lambda s: None, time_limit=600)
        tb = time.time()
        bf = brute([Block(n, ut, vt) for n, ut, vt in spec], d, r)
        wit = check_witness(blocks, M, sol, d) if res == 'SAT' else None
        ok = (res == 'SAT') == bf and wit is not False
        mism += not ok
        print(f"{spec} d={d} r={r}: engine {res} ({tb-t:.2f}s), brute {'SAT' if bf else 'UNSAT'} "
              f"({time.time()-tb:.2f}s), witness brute-checked={wit} {'OK' if ok else 'MISMATCH'}", flush=True)
    print('mismatches', mism)
    sys.exit(1 if mism else 0)
