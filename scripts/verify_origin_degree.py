#!/usr/bin/env python3
"""Independent certificate check for exact ternary origin degrees o3(Z(q)).

Shares no code with experiments/wave46_origin/o3.c.

For a binary q (ANF given as hex monomial masks, q(0) = 0) and a claimed value K:
  * upper bound: solve for a ternary P of degree <= K with P(0) = 1 and P = 0 on
    Z(q) minus {0}; evaluate P on every point of the cube by direct monomial sums.
  * lower bound (K >= 1): solve for a dual y supported on Z(q) with y(0) = 1 and
    sum_{x in Z, x >= A} y(x) = 0 for every |A| <= K-1. Such a y means no separator
    of degree K-1 exists, because sum_x y(x) P(x) = P(0) * 1 for any P vanishing on
    Z minus {0}, yet the pairing is 0 for every monomial of degree <= K-1.
Both certificates are checked by recomputation from scratch.

Tamper test: corrupt the certificates (one coefficient / one dual entry) and the
polynomial (flip one monomial); a corrupted certificate must be rejected.

usage: verify_origin_degree.py N K MONOMIALS
       verify_origin_degree.py            (built-in controls)
"""
import sys
from itertools import combinations
import numpy as np


def truth_table(n, monos):
    t = np.zeros(1 << n, dtype=np.uint8)
    xs = np.arange(1 << n)
    for m in monos:
        t ^= ((xs & m) == m).astype(np.uint8)
    return t


def monomials(n, k):
    return [sum(1 << i for i in c) for d in range(k + 1) for c in combinations(range(n), d)]


def solve_mod3(A, b):
    """Return x with A x = b (mod 3), or None."""
    A = A.astype(np.int64) % 3
    b = b.astype(np.int64) % 3
    M = np.concatenate([A, b[:, None]], axis=1)
    rows, cols = A.shape
    piv_cols = []
    r = 0
    for c in range(cols):
        if r == rows:
            break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        M[[r, p]] = M[[p, r]]
        M[r] = (M[r] * M[r, c]) % 3  # entries 1,2 are self-inverse mod 3
        f = M[:, c].copy()
        f[r] = 0
        M = (M - np.outer(f, M[r])) % 3
        piv_cols.append(c)
        r += 1
    if np.any(M[r:, -1] % 3):
        return None
    x = np.zeros(cols, dtype=np.int64)
    for i, c in enumerate(piv_cols):
        x[c] = M[i, -1]
    return x


def eval_poly(n, mons, coef):
    xs = np.arange(1 << n)
    v = np.zeros(1 << n, dtype=np.int64)
    for m, c in zip(mons, coef):
        if c % 3:
            v += c * ((xs & m) == m)
    return v % 3


def check_separator(n, Z, mons, coef):
    v = eval_poly(n, mons, coef)
    return v[0] == 1 and not np.any(v[Z[Z != 0]])


def check_dual(n, Z, k, y):
    """y: dict point -> value. Must be supported on Z, y(0)=1, superset sums zero for |A|<=k."""
    zs = set(int(z) for z in Z)
    if y.get(0, 0) % 3 != 1 or any(p not in zs for p, val in y.items() if val % 3):
        return False
    pts = np.array(list(y.keys()), dtype=np.int64)
    vals = np.array([y[p] for p in y], dtype=np.int64)
    for A in monomials(n, k):
        if int(vals[(pts & A) == A].sum()) % 3:
            return False
    return True


def certify(n, K, monos):
    t = truth_table(n, monos)
    assert t[0] == 0, "q(0) must be 0"
    Z = np.nonzero(t == 0)[0]
    Zn = Z[Z != 0]
    # upper bound
    mons = monomials(n, K)
    E = np.array([[1 if (x & m) == m else 0 for m in mons] for x in [0] + list(Zn)], dtype=np.int64)
    rhs = np.zeros(len(E), dtype=np.int64)
    rhs[0] = 1
    coef = solve_mod3(E, rhs)
    sep = None if coef is None else (mons, coef)
    up = sep is not None and check_separator(n, Z, mons, coef)
    # lower bound
    dual = None
    lo = K == 0
    if K >= 1:
        mk = monomials(n, K - 1)
        # unknowns y(z) for z in Zn; equations: for each A, sum_{z >= A} y(z) = -[A empty]
        A = np.array([[1 if (z & m) == m else 0 for z in Zn] for m in mk], dtype=np.int64)
        b = np.array([2 if m == 0 else 0 for m in mk], dtype=np.int64)  # -1 = 2 mod 3
        sol = solve_mod3(A, b) if len(Zn) else None
        if sol is not None:
            dual = {0: 1}
            for z, v in zip(Zn, sol):
                if v % 3:
                    dual[int(z)] = int(v)
            lo = check_dual(n, Z, K - 1, dual)
    return up, lo, sep, dual, Z


def tamper(n, K, monos, sep, dual, Z):
    """Every corrupted certificate must be rejected. Returns (ok, detail)."""
    rejected, tried = 0, 0
    rng = np.random.default_rng(12345)
    if sep is not None:
        mons, coef = sep
        for _ in range(8):
            c2 = coef.copy()
            j = int(rng.integers(len(c2)))
            c2[j] = (c2[j] + 1 + int(rng.integers(2))) % 3
            tried += 1
            # a corrupted coefficient vector can still be a separator only by accident:
            # count it rejected iff it fails; accidental survivors are reported, not hidden
            rejected += not check_separator(n, Z, mons, c2)
    if dual is not None:
        keys = [p for p in dual if p != 0]
        for _ in range(8):
            d2 = dict(dual)
            if keys and rng.integers(2):
                p = keys[int(rng.integers(len(keys)))]
                d2[p] = (d2[p] + 1) % 3
            else:
                d2[0] = 2
            tried += 1
            rejected += not check_dual(n, Z, K - 1, d2)
    # polynomial tamper: flip monomials until the zero set changes; the old certificates
    # must not certify the new zero set as having origin degree exactly K unless they still fit
    tq = 0
    for m in list(monos)[:6]:
        mono2 = [x for x in monos if x != m]
        t2 = truth_table(n, mono2)
        if t2[0]:
            continue
        Z2 = np.nonzero(t2 == 0)[0]
        if set(Z2.tolist()) == set(Z.tolist()):
            continue
        ok_up = sep is not None and check_separator(n, Z2, *sep)
        ok_lo = dual is not None and check_dual(n, Z2, K - 1, dual)
        tq += 1
        rejected += not (ok_up and ok_lo)
        tried += 1
    return rejected, tried, tq


def main():
    if len(sys.argv) == 4:
        n, K = int(sys.argv[1]), int(sys.argv[2])
        monos = [int(s, 16) for s in sys.argv[3].split(',') if s and s != '-']
        cases = [(n, K, monos, 'input')]
    else:
        sym = lambda n, ds: [m for m in range(1, 1 << n) if bin(m).count('1') in ds]
        cases = [(8, 2, sym(8, (1, 2, 3)), 'e1+e2+e3 N=8 (known o=2)'),
                 (6, 1, sym(6, (1, 2, 3)), 'e1+e2+e3 N=6 (known o=1)'),
                 (8, 3, sym(8, (1, 2, 3)), 'false claim o=3 on N=8')]
    bad = 0
    for n, K, monos, name in cases:
        up, lo, sep, dual, Z = certify(n, K, monos)
        verdict = 'VERIFIED' if up and lo else 'NOT_VERIFIED'
        print(f'{name}: N={n} claim o3={K} upper={up} lower={lo} -> {verdict}')
        if up and lo:
            rej, tried, tq = tamper(n, K, monos, sep, dual, Z)
            print(f'  tamper: rejected {rej}/{tried} corrupted certificates ({tq} polynomial flips) -> '
                  + ('TAMPER_REJECTED' if rej == tried else 'TAMPER_SURVIVOR'))
            bad += rej != tried
        elif name.startswith('false'):
            print('  (expected: false claim rejected)')
        else:
            bad += 1
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
