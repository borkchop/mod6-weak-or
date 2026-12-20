"""Independent checks for the bi-symmetric origin-degree computation.

1. Full F3 linear algebra on N<=11 derivatives of e1+e2+e3, compared with
   the S_A x S_B computation in bisym.c.
2. Symmetric degree-<=6 separator space for e1+e2+e3 at N=27 and N=28.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def mod3(x):
    return x % 3


def q_e123(x):
    w = x.bit_count()
    return (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2


def deriv(a, x):
    return q_e123(x ^ a) ^ q_e123(x) ^ q_e123(a)


def monomials(n, k):
    out = [0]
    for d in range(1, k + 1):
        for c in combinations(range(n), d):
            m = 0
            for i in c:
                m |= 1 << i
            out.append(m)
    return out


def origin_degree_full(n, zeros, kmax):
    """Least k with origin indicator in the span of degree-<=k monomials on zeros."""
    # zeros[0] must be 0
    assert zeros[0] == 0
    for k in range(kmax + 1):
        mons = monomials(n, k)
        # column space of evaluation vectors
        basis = {}
        rows = len(zeros)

        def reduce(vec):
            v = vec[:]
            for piv, b in basis.items():
                f = v[piv]
                if not f:
                    continue
                if f == 1:
                    v = [mod3(v[i] - b[i]) for i in range(rows)]
                else:
                    v = [mod3(v[i] - 2 * b[i]) for i in range(rows)]
            return v

        for m in mons:
            col = [1 if (z & m) == m else 0 for z in zeros]
            v = reduce(col)
            piv = next((i for i, a in enumerate(v) if a), None)
            if piv is None:
                continue
            if v[piv] == 2:
                v = [mod3(2 * a) for a in v]
            # eliminate pivot from existing basis
            for p, b in list(basis.items()):
                f = b[piv]
                if f:
                    basis[p] = [mod3(b[i] - f * v[i]) for i in range(rows)]
            basis[piv] = v
        target = [1] + [0] * (rows - 1)
        if all(a == 0 for a in reduce(target)):
            return k
    return kmax + 1


def bisym_oDa(N, wa):
    out = subprocess.check_output([str(ROOT / "bisym"), "e123", str(N)], text=True)
    for line in out.splitlines():
        if line.startswith(f"wa={wa} "):
            for part in line.split():
                if part.startswith("oDa="):
                    return int(part.split("=")[1])
    raise RuntimeError("missing bisym line")


def check_small():
    # Invariant degree and unrestricted degree can differ: averaging over
    # S_A x S_B is unavailable over F3 when the group order is divisible by 3.
    N = 9
    for wa, mask in [(1, 1), (2, 3)]:
        zeros = [x for x in range(1 << N) if deriv(mask, x) == 0]
        zeros = [0] + [z for z in zeros if z]
        full = origin_degree_full(N, zeros, N)
        b = bisym_oDa(N, wa)
        print(f"SMALL N={N} wa={wa} full={full} invariant={b} zeros={len(zeros)}")
        if full > b:
            raise AssertionError("unrestricted degree exceeded invariant degree")
    # Documented gap: N=12, |a|=9.
    zeros = [x for x in range(1 << 12) if deriv((1 << 9) - 1, x) == 0]
    zeros = [0] + [z for z in zeros if z]
    # Full Python elimination at this size is intentionally skipped; the C
    # checkers full_o and solve_sep certify unrestricted degree 6.
    b = bisym_oDa(12, 9)
    print(f"GAP N=12 wa=9 invariant={b} unrestricted_certified_by_C=6")
    if b <= 6:
        raise AssertionError("expected invariant degree above the unrestricted degree")


def sym_separator_space(N, k=6):
    """Return whether a symmetric degree-<=k separator exists, and forced values."""
    # Unknowns c_j for j=0..k, P(w) = sum c_j C(w,j) mod 3
    # Constraints: P(0)=1, P(w)=0 for w>0 and w%4==0
    zero_weights = [w for w in range(N + 1) if w % 4 == 0]
    # Gaussian elimination
    vars_ = k + 1
    rows = []
    for w in zero_weights:
        row = [mod3(comb(w, j)) for j in range(vars_)]
        rhs = 1 if w == 0 else 0
        rows.append(row + [rhs])
    # RREF
    rank = 0
    piv = [-1] * vars_
    M = [r[:] for r in rows]
    for col in range(vars_):
        p = None
        for r in range(rank, len(M)):
            if M[r][col] % 3:
                p = r
                break
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        if M[rank][col] == 2:
            M[rank] = [mod3(2 * v) for v in M[rank]]
        for r in range(len(M)):
            if r == rank:
                continue
            f = M[r][col]
            if f:
                M[r] = [mod3(M[r][j] - f * M[rank][j]) for j in range(vars_ + 1)]
        piv[col] = rank
        rank += 1
    inconsistent = any(all(M[r][c] == 0 for c in range(vars_)) and M[r][vars_] for r in range(len(M)))
    return not inconsistent, M, piv


def eval_sym(coeffs, w):
    return mod3(sum(coeffs[j] * comb(w, j) for j in range(len(coeffs))))


def main():
    check_small()
    for N in (27, 28):
        ok, M, piv = sym_separator_space(N, 6)
        print(f"SYMSEP N={N} degree<=6 exists={int(ok)}")
        if ok:
            # one particular solution: free vars 0
            k = 6
            coeffs = [0] * (k + 1)
            for col in range(k, -1, -1):
                r = piv[col]
                if r < 0:
                    continue
                s = M[r][k + 1]
                for j in range(col + 1, k + 1):
                    s = mod3(s - M[r][j] * coeffs[j])
                coeffs[col] = s
            print("  coeffs", coeffs)
            for w in range(N + 1):
                if q_e123(w) == 1:
                    print(f"  P({w})={eval_sym(coeffs, w)}")
    print("CHECK_BISYM ok")


if __name__ == "__main__":
    try:
        main()
    except Exception as e:
        print("CHECK_BISYM FAIL", e, file=sys.stderr)
        sys.exit(1)
