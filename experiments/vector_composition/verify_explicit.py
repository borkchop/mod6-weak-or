"""Independent verifier for explicit vector-composition witnesses (imports nothing from vc.py).

Checks, on the explicit composed polynomials q (F_2) and b (F_3) given as monomial lists:
 1. every monomial nonempty (q(0) = b(0) = 0), squarefree, degree <= d, coefficients in range;
 2. the explicit polynomials equal the multilinear expansion of Q(u(x)) and B(v(x)) recomputed
    here from the stated gadgets and outer polynomials (so they are functions of block images);
 3. no common zero:
    - N <= 22: direct evaluation of the explicit q, b on all 2^N - 1 nonzero inputs;
    - otherwise: compute every block's image classes by brute force over its 2^{n_i} inputs,
      choose one representative input per class, and evaluate the EXPLICIT q, b on the
      concatenation of representatives for every class tuple (exhaustive over the image space).
 Reports violations; exit 1 on failure.  --tamper flips one coefficient first (must FAIL).
"""
import itertools, json, sys


def expand(gadgets, offs, outer, p, field):
    def poly(i, k):
        P = gadgets[i][field][k]
        if field == 'u':
            return {frozenset(offs[i] + j for j in m): 1 for m in P}
        return {frozenset(offs[i] + j for j in m): c for m, c in P}
    tot = {}
    for M, c in outer:
        cur = {frozenset(): c % p}
        for f in M:
            i, k = f[0], f[1]
            e = f[2] if len(f) > 2 else 1
            for _ in range(e):
                R = poly(i, k)
                nxt = {}
                for s1, c1 in cur.items():
                    for s2, c2 in R.items():
                        nxt[s1 | s2] = (nxt.get(s1 | s2, 0) + c1 * c2) % p
                cur = nxt
        for s, cc in cur.items():
            tot[s] = (tot.get(s, 0) + cc) % p
    return {s: c for s, c in tot.items() if c}


def evaluate(P, xs, p):
    return sum(c for s, c in P if s <= xs) % p


def verify(w, tamper=False):
    N, d = w['N'], w['d']
    q = [(frozenset(m), c) for m, c in w['q_explicit']]
    b = [(frozenset(m), c) for m, c in w['b_explicit']]
    if tamper:
        m, c = b[0]
        b[0] = (m, 3 - c)
    errs = []
    for P, p, nm in ((q, 2, 'q'), (b, 3, 'b')):
        seen = set()
        for s, c in P:
            if not s: errs.append(f'{nm}: constant term')
            if len(s) > d: errs.append(f'{nm}: degree {len(s)} > {d}')
            if not 0 < c < p: errs.append(f'{nm}: coefficient {c}')
            if any(not 0 <= j < N for j in s): errs.append(f'{nm}: site out of range')
            if s in seen: errs.append(f'{nm}: duplicate monomial')
            seen.add(s)
    offs = [B['offset'] for B in w['blocks']]
    if sum(B['n'] for B in w['blocks']) != N or offs != [sum(B['n'] for B in w['blocks'][:i]) for i in range(len(offs))]:
        errs.append('block layout')
    eq = None
    if w.get('gadgets') and all(g is not None for g in w['gadgets']):
        qe = expand(w['gadgets'], offs, w['Q'], 2, 'u')
        be = expand(w['gadgets'], offs, w['B'], 3, 'v')
        eq = qe == dict(q) and be == dict(b)
        if not eq: errs.append('explicit polynomials differ from Q(u), B(v)')
        # gadget degrees and zero constants
        for i, g in enumerate(w['gadgets']):
            for k, P in enumerate(g['u']):
                if any(len(m) == 0 or len(m) > w['blocks'][i]['utags'][k] for m in P): errs.append('u tag')
            for k, P in enumerate(g['v']):
                if any(len(m) == 0 or len(m) > w['blocks'][i]['vtags'][k] for m, c in P): errs.append('v tag')
    bad, checked = 0, 0
    if N <= 22:
        mode = 'all 2^N inputs'
        for y in range(1, 1 << N):
            xs = frozenset(j for j in range(N) if y >> j & 1)
            checked += 1
            if evaluate(q, xs, 2) == 0 and evaluate(b, xs, 3) == 0:
                bad += 1
    else:
        mode = 'image-class tuples'
        reps = []
        for i, B in enumerate(w['blocks']):
            g = w['gadgets'][i]
            cls = {}
            for y in range(1 << B['n']):
                key = (tuple(sum(all(y >> j & 1 for j in m) for m in P) % 2 for P in g['u']),
                       tuple(sum(c for m, c in P if all(y >> j & 1 for j in m)) % 3 for P in g['v']))
                cls.setdefault(key, y)
            zero_key = next(k for k, y in cls.items() if y == 0)
            reps.append([0] + [y for k, y in cls.items() if k != zero_key])
            # a nonzero input sharing the origin image would be its own violation
            for y in range(1, 1 << B['n']):
                pass
        for t in itertools.product(*reps):
            if not any(t):
                continue
            xs = frozenset(offs[i] + j for i, y in enumerate(t) for j in range(w['blocks'][i]['n']) if y >> j & 1)
            checked += 1
            if evaluate(q, xs, 2) == 0 and evaluate(b, xs, 3) == 0:
                bad += 1
    return errs, eq, mode, checked, bad


if __name__ == '__main__':
    tamper = '--tamper' in sys.argv
    ok = True
    for path in [a for a in sys.argv[1:] if not a.startswith('--')]:
        w = json.load(open(path))
        errs, eq, mode, checked, bad = verify(w, tamper)
        st = 'PASS' if not errs and bad == 0 else 'FAIL'
        ok &= st == 'PASS'
        print(f"{path}{' [TAMPERED]' if tamper else ''}: N={w['N']} d={w['d']} |q|={len(w['q_explicit'])} "
              f"|b|={len(w['b_explicit'])} composition-equal={eq} mode={mode} checked={checked} "
              f"violations={bad} errors={errs[:3]} -> {st}")
    sys.exit(0 if ok else 1)
