#!/usr/bin/env python3
"""Independent exact checker for F_3 null certificates.

Shares no code with nullcert.c. Builds the monomial evaluation matrix over
ordinary Python integers, row-reduces modulo 3, and decides whether the
origin row lies in the span of the nonzero zero rows. A printed certificate
is rechecked by a zeta transform on the full cube.

Negative controls, each of which must be rejected:
  * mu(0) = 0
  * a support point outside Z(h)
  * a moment tamper (one nonzero coordinate of mu flipped)
"""
import sys


def parse_anf(N, text):
    L = 1 << N
    anf = [0] * L
    text = text.strip()
    if text and text != "-":
        for tok in text.split(","):
            m = int(tok, 16)
            if m >= L:
                raise SystemExit("monomial out of range")
            anf[m] ^= 1
    tt = anf[:]
    for i in range(N):
        bit = 1 << i
        for m in range(L):
            if m & bit:
                tt[m] ^= tt[m ^ bit]
    if tt[0]:
        raise SystemExit("h(0) != 0")
    return tt


def monomials(N, k):
    out = []
    for mask in range(1 << N):
        if bin(mask).count("1") <= k:
            out.append(mask)
    out.sort(key=lambda m: (bin(m).count("1"), m))
    return out


def rref3(rows, ncols):
    A = [row[:] for row in rows]
    pivots = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(A)):
            if A[i][c] % 3:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = A[r][c] % 3  # 1 or 2, self-inverse
        if inv == 2:
            A[r] = [(2 * v) % 3 for v in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] % 3:
                f = A[i][c] % 3
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(ncols)]
        pivots.append(c)
        r += 1
        if r == len(A):
            break
    return A, pivots


def origin_in_span(N, tt, k):
    mons = monomials(N, k)
    zeros = [x for x in range(1, 1 << N) if tt[x] == 0]
    if not zeros:
        return False
    try:
        import numpy as np
    except ImportError:
        np = None
    if np is None:
        rows = [[1 if (x & m) == m else 0 for m in mons] for x in zeros]
        origin = [1 if m == 0 else 0 for m in mons]
        A, pivots = rref3(rows, len(mons))
        v = origin[:]
        for i, c in enumerate(pivots):
            if v[c] % 3:
                f = v[c] % 3
                v = [(v[j] - f * A[i][j]) % 3 for j in range(len(mons))]
        return all(t % 3 == 0 for t in v)
    A = np.array([[1 if (x & m) == m else 0 for m in mons] for x in zeros], dtype=np.int64)
    origin = np.array([1 if m == 0 else 0 for m in mons], dtype=np.int64)
    # Row-reduce the zero rows over F_3, then reduce the origin row.
    R, C = A.shape
    pivots = []
    r = 0
    for c in range(C):
        piv = None
        for i in range(r, R):
            if A[i, c] % 3:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[[r, piv]] = A[[piv, r]]
        if A[r, c] % 3 == 2:
            A[r] = (2 * A[r]) % 3
        col = A[:, c].copy()
        for i in range(R):
            if i != r and col[i] % 3:
                A[i] = (A[i] - col[i] * A[r]) % 3
        pivots.append(c)
        r += 1
        if r == R:
            break
    v = origin.copy()
    for i, c in enumerate(pivots):
        if v[c] % 3:
            v = (v - v[c] * A[i]) % 3
    return bool(np.all(v % 3 == 0))


def zeta_moments(N, mu_map, k):
    L = 1 << N
    v = [0] * L
    for x, val in mu_map.items():
        v[x] = (v[x] + val) % 3
    for i in range(N):
        bit = 1 << i
        for m in range(L):
            if not (m & bit):
                v[m] = (v[m] + v[m | bit]) % 3
    return all(v[m] == 0 for m in range(L) if bin(m).count("1") <= k), v[0]


def check_mu(N, tt, k, mu_map):
    if 0 not in mu_map or mu_map[0] % 3 == 0:
        return False
    for x, val in mu_map.items():
        if x < 0 or x >= (1 << N) or tt[x] != 0 or val % 3 == 0 and val != 0:
            return False
        if val % 3 not in (0, 1, 2):
            return False
    ok, _ = zeta_moments(N, {x: val % 3 for x, val in mu_map.items()}, k)
    return ok


def run_decision(N, k, anf):
    tt = parse_anf(N, anf)
    cert = origin_in_span(N, tt, k)
    print(("CERT" if cert else "NOCERT"), f"N={N}", f"k={k}")
    return cert


def run_controls():
    fails = 0
    # Singleton zero set: no certificate at degree 0.
    N = 4
    tt = [1] * (1 << N)
    tt[0] = 0
    if origin_in_span(N, tt, 0):
        print("FAIL singleton accepted")
        fails += 1
    # Full cube, degree N-1: certificate exists; tampered certificates fail.
    N = 3
    tt = [0] * (1 << N)
    if not origin_in_span(N, tt, N - 1):
        print("FAIL full cube missing certificate")
        fails += 1
    if origin_in_span(N, tt, N):
        print("FAIL full cube degree N accepted a certificate")
        fails += 1
    # Explicit alternating certificate on the full 2-cube through degree 1:
    # mu(00)=1, mu(01)=2, mu(10)=2, mu(11)=1. Moments: total 1+2+2+1=6=0,
    # and each coordinate superset sums to 0.
    mu = {0: 1, 1: 2, 2: 2, 3: 1}
    tt2 = [0, 0, 0, 0]
    if not check_mu(2, tt2, 1, mu):
        print("FAIL explicit full-cube certificate")
        fails += 1
    bad = dict(mu)
    bad[0] = 0
    if check_mu(2, tt2, 1, bad):
        print("FAIL mu(0)=0 accepted")
        fails += 1
    bad = dict(mu)
    bad[1] = 1
    if check_mu(2, tt2, 1, bad):
        print("FAIL moment tamper accepted")
        fails += 1
    # Support tamper: put mass on a point outside a proper zero set.
    tt_h = [0, 1, 1, 1]  # only the origin
    if check_mu(2, tt_h, 0, {0: 1, 1: 1}):
        print("FAIL outside-support tamper accepted")
        fails += 1
    print("CONTROLS", "OK" if fails == 0 else f"FAILS={fails}")
    return fails


def main():
    if len(sys.argv) >= 2 and sys.argv[1] == "controls":
        sys.exit(run_controls())
    if len(sys.argv) >= 5 and sys.argv[1] == "check":
        N, k, anf = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
        run_decision(N, k, anf)
        return
    raise SystemExit("usage: verify_nullcert.py controls | check N k ANF")


if __name__ == "__main__":
    main()
