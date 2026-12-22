"""Shared helpers: ternary polynomials on {0,1}^N, their zero sets, and the exact F2 origin degree."""
import ctypes, os, itertools, random
import numpy as np
_lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'o2lib.so'))
_lib.o2.restype = ctypes.c_int
_lib.o2.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int]

def o2(N, zmask, kmax=64):
    """zmask: bool array over 2^N points (index = bitmask), origin included."""
    m = np.ascontiguousarray(zmask.astype(np.uint8))
    assert m[0] == 1
    r = _lib.o2(N, m.tobytes(), kmax)
    return r

def zeta3(c, N):
    """coefficient array (by monomial bitmask) -> values on the cube, mod 3."""
    a = c.astype(np.int64) % 3
    for i in range(N):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] += a[:, 0, :]
        a = a.reshape(-1)
    return a % 3

def mobius3(v, N):
    a = v.astype(np.int64) % 3
    for i in range(N):
        a = a.reshape(-1, 2, 1 << i)
        a[:, 1, :] -= a[:, 0, :]
        a = a.reshape(-1)
    return a % 3

POP = {}
def popcounts(N):
    if N not in POP:
        POP[N] = np.array([bin(x).count('1') for x in range(1 << N)])
    return POP[N]

def degree3(v, N):
    c = mobius3(v, N); p = popcounts(N)
    nz = p[c != 0]
    return int(nz.max()) if len(nz) else -1

def rand_coeffs(N, s, rng, homog=False, density=1.0):
    p = popcounts(N)
    c = np.zeros(1 << N, dtype=np.int64)
    sel = (p == s) if homog else ((p >= 1) & (p <= s))
    idx = np.nonzero(sel)[0]
    vals = rng.integers(0, 3, size=len(idx))
    if density < 1.0:
        vals = vals * (rng.random(len(idx)) < density)
    c[idx] = vals
    return c

# ---- F_{3^s} norm form (anisotropic degree-s form in s variables) ----
def _irreducible(s):
    for coeffs in itertools.product(range(3), repeat=s):
        poly = list(coeffs) + [1]           # monic, low -> high
        if poly[0] == 0: continue
        # no roots / factors: brute force check that x^(3^s) = x mod poly and no smaller subfield issue
        ok = True
        for d in range(1, s):
            if s % d == 0:
                pass
        # test irreducibility by checking no factor of degree <= s//2 (brute force)
        def mod(a, b):
            a = a[:]
            while len(a) >= len(b):
                if a[-1] % 3:
                    f = a[-1] * pow(b[-1], 1, 3) % 3
                    sh = len(a) - len(b)
                    for i, bi in enumerate(b): a[sh + i] = (a[sh + i] - f * bi) % 3
                a.pop()
            return a
        for dd in range(1, s // 2 + 1):
            for cf in itertools.product(range(3), repeat=dd):
                q = list(cf) + [1]
                if not any(mod(poly, q)): ok = False; break
            if not ok: break
        if ok: return poly
    raise ValueError

def norm_table(s):
    """table T[w_0 + 3 w_1 + ...] = Norm(sum w_k t^k) in F_3."""
    if s == 1: return np.array([0, 1, 2])
    poly = _irreducible(s)
    def mul(a, b):
        r = [0] * (2 * s)
        for i in range(s):
            for j in range(s): r[i + j] = (r[i + j] + a[i] * b[j]) % 3
        for k in range(2 * s - 1, s - 1, -1):
            f = r[k]
            if f:
                for i in range(s + 1): r[k - s + i] = (r[k - s + i] - f * poly[i]) % 3
        return r[:s]
    e = sum(3 ** i for i in range(s))
    T = np.zeros(3 ** s, dtype=np.int64)
    for idx in range(3 ** s):
        a = [(idx // 3 ** k) % 3 for k in range(s)]
        r = [1] + [0] * (s - 1); base = a[:]; n = e
        while n:
            if n & 1: r = mul(r, base)
            base = mul(base, base); n >>= 1
        assert all(v == 0 for v in r[1:]), "norm not in base field"
        T[idx] = r[0]
    return T

def block_weights(N, blocks):
    """blocks: list of lists of variable indices; returns w_k(x) mod 3 arrays."""
    x = np.arange(1 << N)
    out = []
    for B in blocks:
        w = np.zeros(1 << N, dtype=np.int64)
        for i in B: w += (x >> i) & 1
        out.append(w % 3)
    return out

_lib.hit.restype = ctypes.c_int
_lib.hit.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_int]
def hit(N, zmask, kmax=64):
    """largest k with no nonzero degree-<=k F2 polynomial vanishing on Z minus the origin."""
    m = np.ascontiguousarray(zmask.astype(np.uint8))
    return _lib.hit(N, m.tobytes(), kmax)

def quad_coeffs(N, lin, Q):
    """coefficient array from linear list and dict {(i,j): q}."""
    c = np.zeros(1 << N, dtype=np.int64)
    for i, v in enumerate(lin): c[1 << i] = v % 3
    for (i, j), v in Q.items(): c[(1 << i) | (1 << j)] = v % 3
    return c

def random_quad(N, rng):
    lin = list(rng.integers(0, 3, size=N))
    Q = {(i, j): int(rng.integers(0, 3)) for i in range(N) for j in range(i + 1, N)}
    return lin, Q

def max_zero_cube(N, vals):
    """largest T such that F vanishes on all unions of T disjoint nonempty blocks (quadratic F only)."""
    cand = [S for S in range(1, 1 << N) if vals[S] == 0]
    nb = [0] * len(cand)
    for a, S in enumerate(cand):
        for b in range(a + 1, len(cand)):
            T = cand[b]
            if S & T == 0 and vals[S | T] == 0: nb[a] |= 1 << b; nb[b] |= 1 << a
    best = [0]
    def rec(P, size):
        if size > best[0]: best[0] = size
        while P:
            if size + bin(P).count('1') <= best[0]: return
            a = P.bit_length() - 1; P &= ~(1 << a)
            rec(P & nb[a], size + 1)
    rec((1 << len(cand)) - 1, 0)
    return best[0]

_br = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'brank.so'))
_br.brank.restype = ctypes.c_int
_br.brank.argtypes = [ctypes.c_int, ctypes.c_char_p]
def brank(N, Q):
    """Boolean rank: min over diagonal completions of the F3-rank of the quadratic part."""
    a = np.zeros((N, N), dtype=np.int8)
    for (i, j), v in Q.items(): a[i, j] = a[j, i] = v % 3
    return _br.brank(N, a.tobytes())
