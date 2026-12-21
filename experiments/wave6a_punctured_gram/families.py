"""Wave 6A families. Wave 5B/5E reference cubics are loaded from stored qbits."""
from __future__ import annotations

from math import comb
from pathlib import Path
import random

ROOT = Path(__file__).resolve().parent
REF = ROOT / "artifacts" / "reference"

IRRED = {
    4: 0x13, 5: 0x25, 6: 0x43, 7: 0x83, 8: 0x11B, 9: 0x211,
    10: 0x409, 11: 0x805, 12: 0x1053, 13: 0x201B, 14: 0x402B,
    15: 0x8003, 16: 0x1002D, 20: 0x100009,
}


def bits(q) -> str:
    if isinstance(q, str):
        return q
    return "".join("1" if v else "0" for v in q)


def parse_bits(s: str) -> list[int]:
    return [1 if c == "1" else 0 for c in s.strip()]


def load_ref(name: str) -> str:
    return (REF / f"{name}.qbits").read_text().strip()


def e123(n: int) -> list[int]:
    return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << n)]


def weight_mod(n: int, modulus: int) -> list[int]:
    return [0 if x.bit_count() % modulus == 0 else 1 for x in range(1 << n)]


def dickson(r: int) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        q[x] = s
    return q


def elliptic(r: int) -> list[int]:
    n = 2 * r
    q = [0] * (1 << n)
    for x in range(1 << n):
        s = 0
        for i in range(r - 1):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        s ^= a ^ b ^ (a & b)
        q[x] = s
    return q


def pad_zero(q: list[int], n: int) -> list[int]:
    """Extend a truth table by unused high coordinates."""
    old = len(q).bit_length() - 1
    out = [0] * (1 << n)
    mask = (1 << old) - 1
    for x in range(1 << n):
        out[x] = q[x & mask]
    return out


def gf_mul(a: int, b: int, m: int, poly: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & (1 << m):
            a ^= poly
    return r


def gf_pow(a: int, e: int, m: int, poly: int) -> int:
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, m, poly)
        a = gf_mul(a, a, m, poly)
        e >>= 1
    return r


def gf_trace(a: int, m: int, poly: int) -> int:
    t = 0
    x = a
    for _ in range(m):
        t ^= x
        x = gf_mul(x, x, m, poly)
    return t & 1


def trace_cubic(n: int, exp: int = 7) -> list[int]:
    poly = IRRED[n]
    return [gf_trace(gf_pow(x, exp, n, poly), n, poly) for x in range(1 << n)]


def anf_eval_table(n: int, coeffs: dict[int, int]) -> list[int]:
    size = 1 << n
    q = [0] * size
    for m, c in coeffs.items():
        if c:
            q[m] = 1
    for i in range(n):
        bit = 1 << i
        for x in range(size):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return q


def random_poly(n: int, degree: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= degree]
    coeffs = {m: rng.randrange(2) for m in mons}
    tops = [m for m in mons if m.bit_count() == degree]
    if tops and all(coeffs[t] == 0 for t in tops):
        coeffs[rng.choice(tops)] = 1
    return anf_eval_table(n, coeffs)


def apply_linear(q: list[int], n: int, rows: list[int]) -> list[int]:
    out = [0] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, row in enumerate(rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[x] = q[y]
    return out


def random_gl(n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        basis = []
        ok = True
        for v in rows:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                ok = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if ok:
            return rows


def cube_dim_of_q(q: list[int]) -> int:
    n = len(q).bit_length() - 1
    L = 1 << n
    full = [False] * L
    full[0] = True
    best = 0
    for m in range(1, L):
        ok = q[m] == 0
        if ok:
            mm = m
            while mm and ok:
                b = mm & -mm
                if not full[m ^ b]:
                    ok = False
                mm ^= b
        full[m] = ok
        if ok:
            best = max(best, m.bit_count())
    return best


def hillclimb_low_cube(n: int, seed: int, steps: int) -> list[int]:
    rng = random.Random(seed)
    q = random_poly(n, 3, seed)
    best_q = q
    best_cube = cube_dim_of_q(q)
    mons = [m for m in range(1, 1 << n) if m.bit_count() <= 3]

    def anf(truth):
        a = truth[:]
        for i in range(n):
            bit = 1 << i
            for m in range(1 << n):
                if m & bit:
                    a[m] ^= a[m ^ bit]
        return a

    for _ in range(steps):
        a = anf(best_q)
        m = rng.choice(mons)
        a[m] ^= 1
        if all(a[t] == 0 for t in mons if t.bit_count() == 3):
            continue
        cand = a[:]
        for i in range(n):
            bit = 1 << i
            for x in range(1 << n):
                if x & bit:
                    cand[x] ^= cand[x ^ bit]
        cand[0] = 0
        c = cube_dim_of_q(cand)
        if c < best_cube or (c == best_cube and rng.random() < 0.2):
            best_q, best_cube = cand, c
    return best_q


def gl_cubic(n: int) -> list[int]:
    # Wave 5B formula: apply_linear(random_poly(n,3,57), n, random_gl(n, 4007))
    return apply_linear(random_poly(n, 3, 57), n, random_gl(n, 4007))


def restrict_coords(qbits: str, keep: int) -> str:
    return qbits[: 1 << keep]


def binom_mod3(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        nd, kd = n % 3, k % 3
        if kd > nd:
            return 0
        c = 1
        for i in range(kd):
            c = c * (nd - i) // (i + 1)
        res = (res * c) % 3
        n //= 3
        k //= 3
    return res


def symmetric_separator_coeffs(n: int, max_deg: int | None = None):
    """Return (degree, coeffs c_0..c_D) of a symmetric e123 separator, or (None, None)."""
    if max_deg is None:
        max_deg = n
    zeros = [w for w in range(4, n + 1, 4)]
    if not zeros:
        return 0, [1]

    def solvable(D: int):
        # rows: bad zero weights; cols k=1..D; rhs = 2 because c0=1 and C(w,0)=1
        A = [[binom_mod3(w, k) for k in range(1, D + 1)] for w in zeros]
        rhs = [2] * len(zeros)
        # Gaussian elimination over F3
        m, cols = len(A), D
        row = 0
        pivots = [-1] * cols
        for col in range(cols):
            piv = None
            for r in range(row, m):
                if A[r][col] % 3:
                    piv = r
                    break
            if piv is None:
                continue
            A[row], A[piv] = A[piv], A[row]
            rhs[row], rhs[piv] = rhs[piv], rhs[row]
            inv = 1 if A[row][col] % 3 == 1 else 2
            for j in range(col, cols):
                A[row][j] = (A[row][j] * inv) % 3
            rhs[row] = (rhs[row] * inv) % 3
            for r in range(m):
                if r == row or A[r][col] % 3 == 0:
                    continue
                f = A[r][col] % 3
                for j in range(col, cols):
                    A[r][j] = (A[r][j] - f * A[row][j]) % 3
                rhs[r] = (rhs[r] - f * rhs[row]) % 3
            pivots[col] = row
            row += 1
            if row == m:
                break
        for r in range(m):
            if all(A[r][j] % 3 == 0 for j in range(cols)) and rhs[r] % 3:
                return None
        coeff = [0] * (D + 1)
        coeff[0] = 1
        for col in range(cols):
            if pivots[col] >= 0:
                coeff[col + 1] = rhs[pivots[col]] % 3
        return coeff

    for D in range(1, max_deg + 1):
        coeff = solvable(D)
        if coeff is None:
            continue
        return D, coeff
    return None, None


def symmetric_eval(coeff: list[int], weight: int) -> int:
    s = 0
    for k, ck in enumerate(coeff):
        s += ck * (comb(weight, k) % 3)
    return s % 3


def symmetric_separator_e123(n: int, max_deg: int | None = None):
    """Return (degree, values mod 3) for n <= 23, else (degree, None)."""
    D, coeff = symmetric_separator_coeffs(n, max_deg)
    if D is None:
        return None, None
    if n > 23:
        return D, None
    vals = [symmetric_eval(coeff, x.bit_count()) for x in range(1 << n)]
    return D, vals
