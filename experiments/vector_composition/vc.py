"""Vector composition (VC) engine: exact joint CEGAR over gadgets, image sets and outer polynomials.

Class VC(d, r; blocks).  The N input sites are split into disjoint blocks.  Block i carries a
gadget g_i = (u_i, v_i):  u_i = (u_i1..u_ia) binary polynomials and v_i = (v_i1..v_ib) ternary
polynomials in the block's own bits, each coordinate of degree <= its tag (1 or 2), all with zero
constant term.  The composed pair is

    q(x) = Q(u_1(x^1), ..., u_m(x^m))   over F_2,
    b(x) = B(v_1(x^1), ..., v_m(x^m))   over F_3,

where Q is a multilinear F_2 polynomial in the binary coordinates, B is an F_3 polynomial in the
ternary coordinates with every exponent <= 2, both with zero constant, *outer degree* (number of
coordinate factors, with multiplicity) <= r, and *composed degree* (sum over the factors of the
tags) <= d.  Hence deg q, deg b <= d, q(0) = b(0) = 0.

The weak-OR condition (no nonzero x with q(x) = 0 = b(x)) depends only on the tuple of block
images t = (g_1(x^1), ..., g_m(x^m)) in prod_i G_i, G_i = F_2^a_i x F_3^b_i.  The engine keeps a
Boolean in_i(gamma) per block and image value ("gamma may occur as an image of a nonzero input"),
forces every actual image to be marked, and lazily adds, for every counterexample tuple t != 0,

    OR_{i: t_i != 0} not in_i(t_i)   OR   Q(t) = 1   OR   B(t) != 0 .

This is exact: a master model whose gadgets have image sets S_i and which satisfies the clauses of
every tuple in prod (S_i u {0}) is a valid pair, and conversely every valid pair in the class is a
model of every clause.  So master UNSAT (on any subset of tuple clauses) refutes the whole class.

Blocks can also be *fixed*: then their image set is given (e.g. symmetric 'digit' gadgets that
realise block-symmetric pairs) and in_i is constant.
"""
import itertools
import json
import math
import random
import time

from pysat.solvers import Solver

from cnf import CNF


# ---------------------------------------------------------------------------------------------
# Blocks and images
# ---------------------------------------------------------------------------------------------
class Block:
    """utags/vtags: degree tag (1 or 2, or larger for fixed digit gadgets) of each coordinate.

    Free block: gadget coefficients are master variables.  Fixed block: pass `images`, a list of
    (gamma, multiplicity) with gamma = (ubits tuple, vtrits tuple) for the nonzero inputs.
    """

    def __init__(self, n, utags, vtags, images=None, shared=None, name=None, polys=None):
        self.n, self.utags, self.vtags = n, list(utags), list(vtags)
        self.polys = polys  # explicit (upolys, vpolys) of a fixed gadget, for witness export
        self.fixed_images = images
        self.shared = shared  # index of an earlier block whose gadget this block copies
        self.name = name

    @property
    def a(self):
        return len(self.utags)

    @property
    def b(self):
        return len(self.vtags)

    def gamma_index(self, ub, vt):
        i = 0
        for k, bit in enumerate(ub):
            i |= (bit & 1) << k
        m = 1 << self.a
        p = 1
        for t in vt:
            i += m * p * (t % 3)
            p *= 3
        return i

    def gamma_of(self, idx):
        ub = tuple((idx >> k) & 1 for k in range(self.a))
        r = idx >> self.a
        vt = []
        for _ in range(self.b):
            vt.append(r % 3)
            r //= 3
        return ub, tuple(vt)

    @property
    def size(self):
        return (1 << self.a) * 3 ** self.b


def gadget_images(block, upolys, vpolys):
    """Evaluate explicit gadget polynomials on all inputs of the block.

    upolys[k] : set of monomials (tuples of local indices) with coefficient 1 over F_2.
    vpolys[k] : dict monomial -> coefficient in {1,2}.
    Returns dict image_index -> count over nonzero inputs, and the index of the zero input.
    """
    n = block.n
    counts = {}
    zero_idx = None
    for y in range(1 << n):
        ub = tuple(sum(all(y >> j & 1 for j in mono) for mono in P) & 1 for P in upolys)
        vt = tuple(sum(c for mono, c in P.items() if all(y >> j & 1 for j in mono)) % 3 for P in vpolys)
        g = block.gamma_index(ub, vt)
        if y == 0:
            zero_idx = g
        else:
            counts[g] = counts.get(g, 0) + 1
    return counts, zero_idx


# ---------------------------------------------------------------------------------------------
# Outer monomials
# ---------------------------------------------------------------------------------------------
def outer_monomials(blocks, d, r):
    gu = [(i, k, t) for i, B in enumerate(blocks) for k, t in enumerate(B.utags)]
    gv = [(i, k, t) for i, B in enumerate(blocks) for k, t in enumerate(B.vtags)]
    qm = []
    for s in range(1, r + 1):
        for combo in itertools.combinations(range(len(gu)), s):
            if sum(gu[c][2] for c in combo) <= d:
                qm.append(tuple(gu[c][:2] for c in combo))
    bm = []

    def rec(start, cur, deg, wdeg):
        if cur:
            bm.append(tuple(cur))
        for c in range(start, len(gv)):
            for e in (1, 2):
                if deg + e <= r and wdeg + e * gv[c][2] <= d:
                    cur.append((gv[c][0], gv[c][1], e))
                    rec(c + 1, cur, deg + e, wdeg + e * gv[c][2])
                    cur.pop()

    rec(0, [], 0, 0)
    return qm, bm


def eval_outer(blocks, qm, bm, qc, bc, t):
    """Q(t) in F_2 and B(t) in F_3 for a tuple of image indices t (python ints)."""
    gam = [blocks[i].gamma_of(t[i]) for i in range(len(blocks))]
    q = 0
    for M, c in zip(qm, qc):
        if c and all(gam[i][0][k] for i, k in M):
            q ^= 1
    bv = 0
    for M, c in zip(bm, bc):
        if c:
            p = c
            for i, k, e in M:
                p = p * pow(gam[i][1][k], e, 3) % 3
            bv += p
    return q, bv % 3


# ---------------------------------------------------------------------------------------------
# Master encoding
# ---------------------------------------------------------------------------------------------
class Master:
    def __init__(self, blocks, d, r, symmetry=True, tau_one=False):
        self.blocks, self.d, self.r = blocks, d, r
        self.tau_one = tau_one
        self.cnf = CNF()
        self.qm, self.bm = outer_monomials(blocks, d, r)
        c = self.cnf
        self.qc = [c.var() for _ in self.qm]
        self.bc = [c.trit_var() for _ in self.bm]
        # in_i(gamma) literals / constants
        self.inlit = []
        self.gvars = []
        for i, B in enumerate(blocks):
            if B.fixed_images is not None:
                S = set(B.fixed_images)
                self.inlit.append({g: (g in S) for g in range(1, B.size)})
                self.gvars.append(None)
            elif B.shared is not None:
                self.inlit.append(self.inlit[B.shared])
                self.gvars.append(self.gvars[B.shared])
            else:
                self.inlit.append({g: c.var() for g in range(1, B.size)})
                self.gvars.append(self._encode_gadget(i, B))
        if symmetry:
            self._symmetry()
        self.solver = Solver('cadical195', bootstrap_with=c.clauses)
        self.flushed = len(c.clauses)
        self.n_ce = 0

    # -- free gadget: coefficients, images of all nonzero inputs, membership implications
    def _encode_gadget(self, i, B):
        c = self.cnf
        n = B.n
        ucoef, vcoef = [], []
        uval, vval = [], []
        for tag in B.utags:
            lin = [c.var() for _ in range(n)]
            quad = {(p, q_): c.var() for p in range(n) for q_ in range(p + 1, n)} if tag >= 2 else {}
            ucoef.append((lin, quad))
            uval.append(self._eval_all_f2(n, lin, quad))
        for tag in B.vtags:
            lin = [c.trit_var() for _ in range(n)]
            quad = {(p, q_): c.trit_var() for p in range(n) for q_ in range(p + 1, n)} if tag >= 2 else {}
            vcoef.append((lin, quad))
            vval.append(self._eval_all_f3(n, lin, quad))
        inl = self.inlit[i]
        if self.tau_one:
            # implied constraint (Lemma 3 refinement, tight case): some ternary linear form c of
            # the v-coordinates equals 2 at every nonzero y with u(y) = 0.
            cv = [c.trit_var() for _ in range(B.b)]
            for y in range(1, 1 << n):
                w = c.trit_sum([self._tmul(cv[k], vval[k][y]) for k in range(B.b)])
                c.add([uval[k][y] for k in range(B.a)] + ([w[2]] if w[2] is not True else []))
        for y in range(1, 1 << n):
            # image of y is nonzero
            cl = [uval[k][y] for k in range(B.a)] + [-vval[k][y][0] for k in range(B.b)]
            c.add(cl)
            # image of y is marked
            for g in range(1, B.size):
                ub, vt = B.gamma_of(g)
                cl = [(uval[k][y] if ub[k] == 0 else -uval[k][y]) for k in range(B.a)]
                cl += [-vval[k][y][vt[k]] for k in range(B.b)]
                cl.append(inl[g])
                c.add(cl)
        return (ucoef, vcoef)

    def _tmul(self, x, y):
        c = self.cnf
        out = (c.var(), c.var(), c.var())
        for p in range(3):
            for q in range(p + 1, 3):
                c.add([-out[p], -out[q]])
        for p in range(3):
            for q in range(3):
                cl = [out[p * q % 3]]
                ok = True
                for lit in (x[p], y[q]):
                    if lit is False:
                        ok = False
                    elif lit is not True:
                        cl.append(-lit)
                if ok:
                    c.add(cl)
        return out

    def _eval_all_f2(self, n, lin, quad):
        c = self.cnf
        val = [False] * (1 << n)
        # L[j][y'] = XOR_{p in y'} quad[p, j] for y' subset of {0..j-1}
        for y in range(1, 1 << n):
            j = y.bit_length() - 1
            yp = y ^ (1 << j)
            val[y] = c.xor2(c.xor2(val[yp], lin[j]), self._L2(n, quad, j, yp))
        return val

    def _L2(self, n, quad, j, yp, _cache={}):
        key = (id(quad), j, yp)
        if key in _cache:
            return _cache[key]
        if yp == 0 or not quad:
            res = False
        else:
            p = yp.bit_length() - 1
            res = self.cnf.xor2(self._L2(n, quad, j, yp ^ (1 << p)), quad[(p, j)])
        _cache[key] = res
        return res

    def _eval_all_f3(self, n, lin, quad):
        c = self.cnf
        val = [CNF.trit_const(0)] * (1 << n)
        cache = {}

        def L3(j, yp):
            if yp == 0 or not quad:
                return CNF.trit_const(0)
            key = (j, yp)
            if key not in cache:
                p = yp.bit_length() - 1
                cache[key] = c.trit_add(L3(j, yp ^ (1 << p)), quad[(p, j)])
            return cache[key]

        for y in range(1, 1 << n):
            j = y.bit_length() - 1
            yp = y ^ (1 << j)
            val[y] = c.trit_add(c.trit_add(val[yp], lin[j]), L3(j, yp))
        return val

    def _symmetry(self):
        """Light, sound symmetry breaking for free gadgets.

        * Negating a ternary coordinate (v -> 2v) and replacing B accordingly preserves the class,
          so the first nonzero linear coefficient pattern can be normalised: we only require the
          ternary coefficient of x_0 in each coordinate to be 0 or 1.
        """
        c = self.cnf
        for gv in self.gvars:
            if gv is None:
                continue
            for lin, quad in gv[1]:
                c.add([-lin[0][2]])

    # -- counterexample clause
    def add_tuple(self, t):
        c = self.cnf
        blocks = self.blocks
        gam = [blocks[i].gamma_of(t[i]) for i in range(len(blocks))]
        lits = []
        for i, g in enumerate(t):
            if g:
                l = self.inlit[i][g]
                if l is True:
                    continue
                if l is False:
                    return  # tuple impossible, clause satisfied
                lits.append(-l)
        qterms = [self.qc[n] for n, M in enumerate(self.qm) if all(gam[i][0][k] for i, k in M)]
        qlit = c.xor_list(qterms)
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
        if qlit is True or bs[0] is False:
            return
        if qlit is not False:
            lits.append(qlit)
        if bs[0] is not True:
            lits.append(-bs[0])
        c.add(lits)
        self.n_ce += 1

    def flush(self):
        for cl in self.cnf.clauses[self.flushed:]:
            self.solver.add_clause(cl)
        self.flushed = len(self.cnf.clauses)

    def solve(self):
        self.flush()
        return self.solver.solve()

    def model(self):
        m = self.solver.get_model()
        val = {}
        for x in m:
            val[abs(x)] = x > 0

        def tv(t):
            for k in range(3):
                l = t[k]
                if l is True or (l is not False and val.get(l, False)):
                    return k
            raise RuntimeError

        qc = [int(val.get(x, False)) for x in self.qc]
        bc = [tv(t) for t in self.bc]
        gad = []
        for i, B in enumerate(self.blocks):
            gv = self.gvars[i]
            if gv is None:
                gad.append(None)
                continue
            up = []
            for lin, quad in gv[0]:
                P = {(j,) for j in range(B.n) if val.get(lin[j], False)}
                P |= {pq for pq, l in quad.items() if val.get(l, False)}
                up.append(P)
            vp = []
            for lin, quad in gv[1]:
                P = {(j,): tv(lin[j]) for j in range(B.n) if tv(lin[j])}
                P.update({pq: tv(t) for pq, t in quad.items() if tv(t)})
                vp.append(P)
            gad.append((up, vp))
        return qc, bc, gad


# ---------------------------------------------------------------------------------------------
# Oracle: find tuple t != 0 in prod(S_i u {0}) with Q(t) = 0 and B(t) = 0
# ---------------------------------------------------------------------------------------------
def oracle(blocks, images, qm, bm, qc, bc, limit=1, brute_limit=200000):
    m = len(blocks)
    choices = [[0] + sorted(images[i]) for i in range(m)]
    total = math.prod(len(ch) for ch in choices)
    found = []
    if total <= brute_limit:
        for t in itertools.product(*choices):
            if any(t):
                q, b = eval_outer(blocks, qm, bm, qc, bc, t)
                if q == 0 and b == 0:
                    found.append(t)
                    if len(found) >= limit:
                        break
        return found
    c = CNF()
    sel = []
    for i in range(m):
        s = [c.var() for _ in choices[i]]
        c.add(s)
        for x, y in itertools.combinations(s, 2):
            c.add([-x, -y])
        sel.append(s)
    c.add([-sel[i][0] for i in range(m)])
    ubit, vtr = {}, {}
    for i, B in enumerate(blocks):
        gams = [B.gamma_of(g) for g in choices[i]]
        for k in range(B.a):
            ubit[i, k] = c.or_list([sel[i][n] for n, gm in enumerate(gams) if gm[0][k]])
        for k in range(B.b):
            vtr[i, k] = tuple(c.or_list([sel[i][n] for n, gm in enumerate(gams) if gm[1][k] == val])
                              for val in range(3))
    qterms = [c.and_list([ubit[i, k] for i, k in M]) for M, cc in zip(qm, qc) if cc]
    ql = c.xor_list(qterms)
    if ql is True:
        return []
    if ql is not False:
        c.add([-ql])

    def tmul(x, y):
        out = (c.var(), c.var(), c.var())
        for p in range(3):
            for q in range(p + 1, 3):
                c.add([-out[p], -out[q]])
        for p in range(3):
            for q in range(3):
                cl = [out[p * q % 3]]
                ok = True
                for lit in (x[p], y[q]):
                    if lit is False:
                        ok = False
                    elif lit is not True:
                        cl.append(-lit)
                if ok:
                    c.add(cl)
        return out

    terms = []
    for M, cc in zip(bm, bc):
        if not cc:
            continue
        acc = CNF.trit_const(cc)
        for i, k, e in M:
            f = vtr[i, k]
            if e == 2:
                f = (f[0], c.or_list([f[1], f[2]]), False)
            acc = tmul(acc, f)
        terms.append(acc)
    bs = c.trit_sum(terms)
    if bs[0] is False:
        return []
    if bs[0] is not True:
        c.add([bs[0]])
    with Solver('cadical195', bootstrap_with=c.clauses) as s:
        while len(found) < limit and s.solve():
            mdl = set(x for x in s.get_model() if x > 0)
            t = tuple(choices[i][next(n for n, v in enumerate(sel[i]) if v in mdl)] for i in range(m))
            found.append(t)
            s.add_clause([-sel[i][choices[i].index(t[i])] for i in range(m)])
    return found


# ---------------------------------------------------------------------------------------------
# CEGAR driver
# ---------------------------------------------------------------------------------------------
def cegar(blocks, d, r, time_limit=3600, ce_per_round=8, seed_tuples=(), log=print, symmetry=True,
          full_limit=20000, verbose=False, tau_one=False):
    t0 = time.time()
    for i, B in enumerate(blocks):
        if B.fixed_images is not None and 0 in B.fixed_images:
            # a nonzero input of block i has the origin image: with every other block at zero,
            # q = Q(0) = 0 and b = B(0) = 0.  Trivial common zero, no solver needed.
            log(f"  UNSAT: fixed block {i} maps a nonzero input to the origin image")
            M = Master.__new__(Master)
            M.n_ce = 0
            return 'UNSAT-trivial', M, None
    M = Master(blocks, d, r, symmetry=symmetry, tau_one=tau_one)
    log(f"  master: {len(M.qm)} Q-monomials, {len(M.bm)} B-monomials, vars={M.cnf.nv}, "
        f"clauses={len(M.cnf.clauses)}, build {time.time()-t0:.1f}s")
    for t in seed_tuples:
        M.add_tuple(t)
    if all(B.fixed_images is not None for B in blocks):
        space = math.prod(len(B.fixed_images) + 1 for B in blocks)
        if space <= full_limit:
            # small image space: add every tuple clause up front (exact, no CEGAR needed)
            for t in itertools.product(*[[0] + sorted(B.fixed_images) for B in blocks]):
                if any(t):
                    M.add_tuple(t)
            log(f"  full encoding: {M.n_ce} tuple clauses")
    it = 0
    while True:
        if time.time() - t0 > time_limit:
            return 'UNKNOWN', M, None
        if not M.solve():
            log(f"  UNSAT after {it} rounds, {M.n_ce} tuple clauses, {time.time()-t0:.1f}s")
            return 'UNSAT', M, None
        qc, bc, gad = M.model()
        images = []
        for i, B in enumerate(blocks):
            if B.fixed_images is not None:
                images.append(set(B.fixed_images))
            else:
                up, vp = gad[i] if gad[i] is not None else gad[B.shared]
                cnt, z = gadget_images(B, up, vp)
                assert z == 0 and 0 not in cnt, "origin separation violated"
                images.append(set(cnt))
        ces = oracle(blocks, images, M.qm, M.bm, qc, bc, limit=ce_per_round)
        it += 1
        if not ces:
            log(f"  SAT after {it} rounds, {M.n_ce} tuple clauses, {time.time()-t0:.1f}s")
            return 'SAT', M, (qc, bc, gad, images)
        for t in ces:
            M.add_tuple(t)
        if it % 25 == 0 or verbose:
            log(f"    round {it}: {M.n_ce} tuple clauses, {time.time()-t0:.0f}s")


# ---------------------------------------------------------------------------------------------
# Witness export: explicit composed polynomials (only for free/explicit gadgets)
# ---------------------------------------------------------------------------------------------
def compose_explicit(blocks, offsets, qm, bm, qc, bc, gad):
    """Multilinear expansion of Q(u) over F_2 and B(v) over F_3 on global site indices."""

    def poly_u(i, k):
        up = gad[i][0] if gad[i] is not None else gad[blocks[i].shared][0]
        return {frozenset(offsets[i] + j for j in mono): 1 for mono in up[k]}

    def poly_v(i, k):
        vp = gad[i][1] if gad[i] is not None else gad[blocks[i].shared][1]
        return {frozenset(offsets[i] + j for j in mono): c for mono, c in vp[k].items()}

    def mul(P, R, p):
        out = {}
        for s1, c1 in P.items():
            for s2, c2 in R.items():
                s = s1 | s2
                out[s] = (out.get(s, 0) + c1 * c2) % p
        return {s: c for s, c in out.items() if c}

    q = {}
    for M, c in zip(qm, qc):
        if not c:
            continue
        P = {frozenset(): 1}
        for i, k in M:
            P = mul(P, poly_u(i, k), 2)
        for s, cc in P.items():
            q[s] = (q.get(s, 0) + cc) % 2
    b = {}
    for M, c in zip(bm, bc):
        if not c:
            continue
        P = {frozenset(): c}
        for i, k, e in M:
            for _ in range(e):
                P = mul(P, poly_v(i, k), 3)
        for s, cc in P.items():
            b[s] = (b.get(s, 0) + cc) % 3
    return ({s: c for s, c in q.items() if c}, {s: c for s, c in b.items() if c})


def export_witness(path, blocks, d, r, M, sol, meta=None):
    qc, bc, gad, images = sol
    offsets = []
    o = 0
    for B in blocks:
        offsets.append(o)
        o += B.n
    gad_full = [g if g is not None else (gad[B.shared] if B.shared is not None else B.polys)
                for g, B in zip(gad, blocks)]
    out = {
        'N': o, 'd': d, 'outer_degree': r,
        'blocks': [{'n': B.n, 'offset': off, 'utags': B.utags, 'vtags': B.vtags} for B, off in zip(blocks, offsets)],
        'gadgets': [None if g is None else {
            'u': [sorted(list(m) for m in P) for P in g[0]],
            'v': [sorted([list(m), c] for m, c in P.items()) for P in g[1]]} for g in gad_full],
        'Q': [[list(map(list, Mm)), 1] for Mm, c in zip(M.qm, qc) if c],
        'B': [[list(map(list, Mm)), c] for Mm, c in zip(M.bm, bc) if c],
        'meta': meta or {},
    }
    if all(g is not None for g in gad_full):
        q, b = compose_explicit(blocks, offsets, M.qm, M.bm, qc, bc, gad_full)
        out['q_explicit'] = sorted([sorted(s), c] for s, c in q.items())
        out['b_explicit'] = sorted([sorted(s), c] for s, c in b.items())
    with open(path, 'w') as f:
        json.dump(out, f)
    return out
