"""Positive-witness hunt: outer-only CEGAR with CryptoMiniSat (native XOR for Q(t)), fixed gadgets.

Blocks are fixed: symmetric digit blocks (block-symmetric core) and/or explicit vector gadgets
(random gadgets meeting origin separation, from find_gadget.py).  The master unknowns are the
outer coefficients of Q (bits) and B (trits); for every counterexample image tuple t we add
    XOR(Q-coefficients alive at t) = z,   z OR B(t) != 0.
No proof files are written.  Any SAT result is exported and must pass verify_orbit/verify_explicit.
Result labels: 'gadget-restricted' (the fixed gadgets) -- a SAT witness is unconditional.

usage: hunt.py NAME d SPEC... [--seed S] [--time T]
  SPEC = digit:n          symmetric digit block of n sites
       = g:n:utags:vtags  random vector gadget (tags as digit strings), e.g. g:8:12:122
"""
import itertools, json, math, random, sys, time
import numpy as np
import pycryptosat
from cnf import CNF
from vc import Block, outer_monomials, eval_outer, oracle, export_witness
from digits import digit_block
from find_gadget import find, fixed_block


class CMSMaster:
    def __init__(self, blocks, d, r):
        self.blocks = blocks
        self.qm, self.bm = outer_monomials(blocks, d, r)
        self.cnf = CNF()
        self.qc = [self.cnf.var() for _ in self.qm]
        self.bc = [self.cnf.trit_var() for _ in self.bm]
        self.s = pycryptosat.Solver(threads=1)
        self.sent = 0
        self.n_ce = 0
        # precompute coordinate values per block image
        self.gam = [{g: B.gamma_of(g) for g in [0] + list(B.fixed_images)} for B in blocks]

    def add_tuple(self, t):
        c = self.cnf
        gam = [self.gam[i][t[i]] for i in range(len(t))]
        qv = [self.qc[n] for n, M in enumerate(self.qm) if all(gam[i][0][k] for i, k in M)]
        trits = []
        for n, M in enumerate(self.bm):
            p = 1
            for i, k, e in M:
                p = p * pow(gam[i][1][k], e, 3) % 3
                if not p:
                    break
            if p:
                trits.append(CNF.trit_scale(self.bc[n], p))
        bs = c.trit_sum(trits)
        z = c.var()
        self._flush()
        self.s.add_xor_clause(qv + [z], False)  # z = XOR(qv)
        if bs[0] is True:
            c.add([z])
        elif bs[0] is not False:
            c.add([z, -bs[0]])
        self.n_ce += 1

    def _flush(self):
        for cl in self.cnf.clauses[self.sent:]:
            self.s.add_clause(cl)
        self.sent = len(self.cnf.clauses)

    def solve(self):
        self._flush()
        sat, m = self.s.solve()
        if not sat:
            return None
        qc = [int(bool(m[v])) for v in self.qc]
        bc = [next(k for k in range(3) if t[k] is True or (t[k] is not False and m[t[k]])) for t in self.bc]
        return qc, bc


def brute_oracle(blocks, qm, bm, qc, bc, limit):
    """Vectorised exhaustive search over the image product space."""
    m = len(blocks)
    choices = [[0] + sorted(B.fixed_images) for B in blocks]
    gam = [[B.gamma_of(g) for g in ch] for B, ch in zip(blocks, choices)]
    shape = [len(ch) for ch in choices]
    Q = np.zeros(shape, dtype=np.int8)
    Bv = np.zeros(shape, dtype=np.int16)

    def factor(i, k, field, e=1):
        vals = np.array([g[field][k] for g in gam[i]], dtype=np.int16) ** e
        sh = [1] * m
        sh[i] = shape[i]
        return vals.reshape(sh)

    for M, c in zip(qm, qc):
        if c:
            term = np.ones([1] * m, dtype=np.int16)
            for i, k in M:
                term = term * factor(i, k, 0)
            Q ^= np.broadcast_to(term, shape).astype(np.int8) & 1
    for M, c in zip(bm, bc):
        if c:
            term = np.full([1] * m, c, dtype=np.int16)
            for i, k, e in M:
                term = (term * factor(i, k, 1, e)) % 3
            Bv = (Bv + np.broadcast_to(term, shape)) % 3
    bad = np.argwhere((Q == 0) & (Bv == 0))
    out = []
    for idx in bad:
        if any(idx):
            out.append(tuple(choices[i][j] for i, j in enumerate(idx)))
            if len(out) >= limit:
                break
    return out


def hunt(blocks, d, r, time_limit, ce_per_round=16, log=print):
    t0 = time.time()
    M = CMSMaster(blocks, d, r)
    space = math.prod(len(B.fixed_images) + 1 for B in blocks)
    log(f"  {len(M.qm)} Q-mon, {len(M.bm)} B-mon, image space {space}")
    it = 0
    while time.time() - t0 < time_limit:
        sol = M.solve()
        if sol is None:
            return 'UNSAT', M, None, it
        qc, bc = sol
        if space <= 3_000_000:
            ces = brute_oracle(blocks, M.qm, M.bm, qc, bc, ce_per_round)
        else:
            ces = oracle(blocks, [set(B.fixed_images) for B in blocks], M.qm, M.bm, qc, bc, limit=ce_per_round)
        it += 1
        if not ces:
            return 'SAT', M, (qc, bc), it
        # diversify: keep the first few plus random others
        for t in ces:
            M.add_tuple(t)
        if it % 50 == 0:
            log(f"    round {it}: {M.n_ce} tuples, {time.time()-t0:.0f}s")
    return 'UNKNOWN', M, None, it


def make_blocks(specs, d, seed):
    rng = random.Random(seed)
    blocks = []
    for s in specs:
        p = s.split(':')
        if p[0] == 'digit':
            blocks.append(digit_block(int(p[1]), d))
        else:
            n, ut, vt = int(p[1]), [int(x) for x in p[2]], [int(x) for x in p[3]]
            for _try in range(8):  # find() can return a gadget failing origin separation (seen at n = 10)
                polys = find(n, ut, vt, seed=rng.randrange(10 ** 9))
                if polys is None:
                    raise SystemExit(f'NO_GADGET {s}')
                try:
                    blocks.append(fixed_block(n, ut, vt, polys))
                    break
                except AssertionError:
                    print(f'  rejected non-separating gadget for {s}', flush=True)
            else:
                raise SystemExit(f'NO_VALID_GADGET {s}')
    return blocks


if __name__ == '__main__':
    args = sys.argv[1:]
    seed = int(args[args.index('--seed') + 1]) if '--seed' in args else 0
    tl = int(args[args.index('--time') + 1]) if '--time' in args else 600
    r = int(args[args.index('--r') + 1]) if '--r' in args else None
    clean = [a for i, a in enumerate(args) if not a.startswith('--') and not (i and args[i - 1].startswith('--'))]
    name, d, specs = clean[0], int(clean[1]), clean[2:]
    r = r or d
    blocks = make_blocks(specs, d, seed)
    N = sum(B.n for B in blocks)
    t = time.time()
    res, M, sol, it = hunt(blocks, d, r, tl, log=lambda s: print(s, flush=True))
    row = dict(name=name, d=d, r=r, specs=specs, N=N, seed=seed, result=res, rounds=it, tuples=M.n_ce,
               seconds=round(time.time() - t, 1), label='gadget-restricted (fixed gadgets); SAT is unconditional')
    print(json.dumps(row), flush=True)
    open('results/hunt.jsonl', 'a').write(json.dumps(row) + '\n')
    if res == 'SAT':
        qc, bc = sol
        gad = [None] * len(blocks)
        w = export_witness(f"witnesses/{name}_s{seed}.json", blocks, d, r, M, (qc, bc, gad, None), meta=row)
        print('WITNESS EXPORTED', f"witnesses/{name}_s{seed}.json", flush=True)
