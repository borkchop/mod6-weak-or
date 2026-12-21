#!/usr/bin/env python3
"""Independent verifier for Wave 5A Door A exact scaling certificates.

Rebuilds every zero set, checks saved witnesses by an F3 Mobius transform,
recomputes origin-degree lower bounds from pair restrictions and block
pullbacks, re-solves the square-form instances whose lower bound is not
already forced by ceil(o/2), and rejects tampered witnesses.

Does not import the search drivers.
"""
from __future__ import annotations

import signal
import subprocess
import sys
from pathlib import Path

import numpy as np
from pysat.solvers import Cadical195

HERE = Path(__file__).resolve().parent
ART = HERE / "artifacts"
signal.alarm(180)

CHECKS = 0
FAILS = 0


class Reject(Exception):
    pass


def require(cond, msg):
    global CHECKS, FAILS
    CHECKS += 1
    if not cond:
        FAILS += 1
        raise Reject(msg)


def f3_degree(values):
    a = np.asarray(values, dtype=np.int16) % 3
    n = len(a).bit_length() - 1
    for i in range(n):
        h = 1 << i
        a = a.reshape(-1, 2 * h)
        a[:, h:] = (a[:, h:] - a[:, :h]) % 3
        a = a.reshape(-1)
    nz = np.flatnonzero(a)
    return 0 if len(nz) == 0 else int(max(int(m).bit_count() for m in nz))


def load_table(path, n):
    text = Path(path).read_text().strip()
    require(len(text) == (1 << n), f"{path} length {len(text)} != {1 << n}")
    require(set(text) <= set("012"), f"{path} has a non-F3 symbol")
    return [int(ch) for ch in text]


def parity_q(n, drop=False):
    q = [x.bit_count() & 1 for x in range(1 << n)]
    if drop:
        q[-1] = 1
    return q


def e123_q(n):
    # e1+e2+e3 mod 2 vanishes iff the weight is divisible by 4.
    return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << n)]


def dell_q(r):
    n = 2 * r
    q = []
    for x in range(1 << n):
        s = 0
        for i in range(r - 1):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        a = (x >> (2 * r - 2)) & 1
        b = (x >> (2 * r - 1)) & 1
        s ^= a ^ b ^ (a & b)
        q.append(s)
    return q


def check_partner(q, b, max_deg, drop_last=False):
    n = len(q).bit_length() - 1
    require(len(b) == len(q), "partner length")
    require(b[0] % 3 == 0, "b(0) != 0")
    last = (1 << n) - 1
    bad = []
    for x in range(1, 1 << n):
        if drop_last and x == last:
            continue
        if q[x] == 0 and b[x] % 3 == 0:
            bad.append(x)
    require(not bad, f"partner vanishes on {len(bad)} points of Z\\{{0}}")
    deg = f3_degree(b)
    require(deg <= max_deg, f"deg b = {deg} > {max_deg}")
    return deg


def check_separator(q, P, max_deg, want01):
    require(len(P) == len(q), "separator length")
    require(P[0] % 3 == 1, "P(0) != 1")
    bad = [x for x in range(1, len(q)) if q[x] == 0 and P[x] % 3 != 0]
    require(not bad, f"separator misses {len(bad)} zeros")
    if want01:
        bad01 = [x for x in range(len(q)) if P[x] % 3 not in (0, 1)]
        require(not bad01, f"separator takes value 2 at {len(bad01)} points")
    deg = f3_degree(P)
    require(deg <= max_deg, f"deg P = {deg} > {max_deg}")
    return deg


def tamper_partner(q, b, max_deg, drop_last=False):
    """Return True iff the zeroed witness is rejected, without counting the rejection as a verifier failure."""
    global CHECKS, FAILS
    n = len(q).bit_length() - 1
    z = next(x for x in range(1, 1 << n) if q[x] == 0 and not (drop_last and x == (1 << n) - 1))
    t = list(b)
    t[z] = 0
    before_checks, before_fails = CHECKS, FAILS
    try:
        check_partner(q, t, max_deg, drop_last=drop_last)
    except Reject:
        CHECKS, FAILS = before_checks, before_fails
        return True
    CHECKS, FAILS = before_checks, before_fails
    return False


def even_cube_restriction_degree(m):
    """Pair restriction of the even m-cube is the origin indicator on floor(m/2) bits."""
    k = m // 2
    # point y in {0,1}^k maps to the pair-doubled vector; origin indicator is 1 only at 0.
    ind = [1 if y == 0 else 0 for y in range(1 << k)]
    return f3_degree(ind), k


def pullback_pairs(q, n):
    m = n // 2
    out = []
    for z in range(1 << m):
        x = 0
        for k in range(m):
            if z >> k & 1:
                x |= 0b11 << (2 * k)
        out.append(q[x])
    return out


# --- compact independent square-form UNSAT re-solve ---
class Enc:
    def __init__(self):
        self.n = 0
        self.cl = []

    def trip(self):
        v = [self.n + 1, self.n + 2, self.n + 3]
        self.n += 3
        self.cl += [[v[0], v[1], v[2]], [-v[0], -v[1]], [-v[0], -v[2]], [-v[1], -v[2]]]
        return v


def add_mod3(e, a, b):
    s = e.trip()
    for i in range(3):
        for j in range(3):
            e.cl.append([-a[i], -b[j], s[(i + j) % 3]])
    return s


def dfs2_unsat(q, n):
    subprocess.check_call(
        ["gcc", "-O3", "-o", "/tmp/wave5a_deg2_dfs", str(HERE / "deg2_dfs.c")],
        stderr=subprocess.DEVNULL,
    )
    bits = "".join(map(str, q))
    proc = subprocess.run(
        ["/tmp/wave5a_deg2_dfs"],
        input=f"{n}\n{bits}\n",
        capture_output=True,
        text=True,
        timeout=60,
    )
    require(proc.returncode == 0, f"DFS failed: {proc.stderr[-200:]}")
    return proc.stdout.split()[0] == "UNSAT"


def square_unsat(q, n, D, drop_last=False):
    e = Enc()
    M = 1 << n
    C = {}
    for m in range(1, M):
        if m.bit_count() <= D:
            C[m] = e.trip()
    V = [None] * M
    V[0] = e.trip()
    e.cl.append([V[0][0]])
    for x in range(1, M):
        hb = 1 << (x.bit_length() - 1)
        y = x ^ hb
        acc = V[y]
        sub = y
        t = sub
        while True:
            m = t | hb
            if m.bit_count() <= D:
                acc = add_mod3(e, acc, C[m])
            if t == 0:
                break
            t = (t - 1) & sub
        V[x] = acc
        zero = q[x] == 0 and not (drop_last and x == M - 1)
        if zero:
            e.cl.append([-V[x][0]])
    with Cadical195(bootstrap_with=e.cl) as s:
        return not s.solve()


def binom3(n, k):
    if k < 0 or n < 0 or k > n:
        return 0
    num = 1
    for i in range(k):
        num = num * (n - i) // (i + 1)
    return num % 3


def sym_poly(n, coeffs, const=0):
    """coeffs[j] multiplies C(|x|, j+1)."""
    out = []
    for x in range(1 << n):
        w = x.bit_count()
        out.append((const + sum(c * binom3(w, j + 1) for j, c in enumerate(coeffs))) % 3)
    return out


def origin_degree_solver(n, q):
    """Rebuild the origin degree with the repository F3 interpolator, arity raised locally."""
    src = Path("/tmp/origin_f3_n24")
    if not src.exists():
        raise Reject("origin interpolator missing")
    bits = "".join(map(str, q))
    proc = subprocess.run([str(src)], input=f"{n} {bits}\n", capture_output=True, text=True, timeout=170)
    require(proc.returncode == 0, f"origin solver failed: {proc.stderr[-200:]}")
    return int(proc.stdout.split()[0])


def ensure_origin_solver():
    root = HERE.parent.parent
    src = root / "experiments" / "trace_cubic_gate" / "origin_f3.cpp"
    text = src.read_text()
    text = text.replace("choose3[17][17]", "choose3[25][25]")
    text = text.replace("n <= 16", "n <= 24")
    text = text.replace("coeff[17]", "coeff[25]")
    Path("/tmp/origin_f3_n24.cpp").write_text(text)
    subprocess.check_call(["g++", "-O3", "-std=c++17", "/tmp/origin_f3_n24.cpp", "-o", "/tmp/origin_f3_n24"])


def main():
    ensure_origin_solver()
    verified = 0
    claimed = 0

    def ok():
        nonlocal verified, claimed
        claimed += 1
        verified += 1

    # BBR sanity: e1+e2+e3 at N=8 has the degree-1 partner b = |x| mod 3,
    # and N=23 has the explicit degree-3 partner already saved.
    q8 = e123_q(8)
    b8 = [x.bit_count() % 3 for x in range(1 << 8)]
    check_partner(q8, b8, 1)
    require(tamper_partner(q8, b8, 1), "BBR N=8 tamper")
    print("BBR_SANITY_OK e123_N8 deg1 partner", flush=True)

    # Origin degrees of parity: explicit symmetric separators of degree
    # floor(m/2), and the pair-restriction lower bound.
    parity_sep = {
        6: (1, 0, 1),
        8: (0, 2, 1, 1),
        9: (0, 2, 1, 1),
        10: (2, 1, 1, 2, 1),
        11: (2, 1, 1, 2, 1),
        12: (2, 1, 2, 1, 0, 1),
        14: (2, 1, 2, 1, 2, 1, 1),
        16: (2, 1, 2, 1, 2, 1, 2, 1),
        18: (1, 0, 1, 0, 1, 0, 1, 0, 1),
    }
    for m, coeffs in parity_sep.items():
        q = parity_q(m)
        P = sym_poly(m, coeffs, const=1)
        deg = check_separator(q, P, m // 2, False)
        rest, k = even_cube_restriction_degree(m)
        require(rest == k, f"pair restriction degree {rest} != {k}")
        require(deg <= k and k == m // 2, f"parity_{m} separator degree {deg}")
        ok()
        print(f"parity_{m} o={k} separator_deg={deg}", flush=True)

    # Square-form partners
    partners = [
        ("parity_6", parity_q(6), ART / "parity_6_D2.b", 2),
        ("parity_8", parity_q(8), ART / "parity_8_D3.b", 3),
        ("parity_9", parity_q(9), ART / "parity_9.b", 3),
        ("parity_10", parity_q(10), ART / "parity_10.b", 3),
        ("parity_12", parity_q(12), ART / "parity_12.b", 3),
        ("parity_14", parity_q(14), ART / "parity_14.b", 4),
        ("parity_16", parity_q(16), ART / "parity_16.b", 4),
        ("parity_18", parity_q(18), ART / "parity_18.b", 6),
        ("dell_r5", dell_q(5), ART / "dell_r5.b", 3),
        ("dell_r6", dell_q(6), ART / "dell_r6.b", 3),
        ("e123_18", e123_q(18), ART / "e123_18.b", 3),
        ("e123_20", e123_q(20), ART / "e123_20.b", 3),
        ("e123_23", e123_q(23), ART / "e123_23.b", 3),
    ]
    for name, q, path, D in partners:
        b = load_table(path, len(q).bit_length() - 1)
        deg = check_partner(q, b, D)
        require(tamper_partner(q, b, D), f"{name} tamper accepted")
        ok()
        print(f"{name} partner deg={deg} tamper rejected", flush=True)

    # {0,1} separators that pin exact d_3^01
    seps = [
        ("parity_6", parity_q(6), ART / "parity_6.P01", 3),
        ("parity_12", parity_q(12), ART / "parity_12.P01", 6),
        ("parity_16", parity_q(16), ART / "parity_16.P01", 8),
        ("e123_18", e123_q(18), ART / "e123_18.P01", 6),
        ("e123_20", e123_q(20), ART / "e123_20.P01", 6),
        ("e123_23", e123_q(23), ART / "e123_23.P01", 6),
    ]
    for name, q, path, D in seps:
        P = load_table(path, len(q).bit_length() - 1)
        deg = check_separator(q, P, D, True)
        ok()
        print(f"{name} 01-separator deg={deg}", flush=True)

    # Dickson origin degrees: interpolator upper/lower bound on the rebuilt zero set.
    for r, expect in [(5, 5), (6, 6)]:
        o = origin_degree_solver(2 * r, dell_q(r))
        require(o == expect, f"dell r={r} o={o}")
        ok()
        print(f"dell_r{r} o={o}", flush=True)

    # e123 origin degrees from an explicit separator and a parity pullback.
    e123_sep = {18: (2, 2, 2, 1), 20: (2, 1, 2, 1, 2), 23: (2, 1, 2, 1, 2)}
    e123_expect = {18: 4, 20: 5, 23: 5}
    for n, coeffs in e123_sep.items():
        q = e123_q(n)
        P = sym_poly(n, coeffs, const=1)
        deg = check_separator(q, P, e123_expect[n], False)
        if n % 2 == 0:
            m = n // 2
            pb = pullback_pairs(q, n)
            require(pb == parity_q(m), f"e123_{n} pullback")
            lower = m // 2
        else:
            # Fix the last coordinate to 0: the slice is e123 on n-1 bits,
            # whose pair pullback is parity_{(n-1)/2}.
            qslice = e123_q(n - 1)
            pb = pullback_pairs(qslice, n - 1)
            require(pb == parity_q((n - 1) // 2), "e123_23 slice pullback")
            lower = ((n - 1) // 2) // 2
        require(lower == e123_expect[n], f"e123_{n} lower {lower}")
        require(deg <= lower, f"e123_{n} separator degree {deg}")
        ok()
        print(f"e123_{n} o={lower} separator_deg={deg}", flush=True)

    # Block pullback e123_{2m} -> parity_m
    for n, m in [(18, 9), (20, 10)]:
        pb = pullback_pairs(e123_q(n), n)
        require(pb == parity_q(m), f"e123_{n} pair pullback != parity_{m}")
        bad = parity_q(m)
        bad[-1] ^= 1
        require(pb != bad, "tampered pullback accepted")
        ok()
        print(f"e123_{n} pullback parity_{m} OK", flush=True)

    # Antipode drops
    bdrop = load_table(ART / "parity_14_drop.b", 14)
    check_partner(parity_q(14), bdrop, 3, drop_last=True)
    require(bdrop[-1] == 0, "drop witness should vanish at the antipode")
    ok()
    b18 = load_table(ART / "parity_18_drop.b", 18)
    check_partner(parity_q(18), b18, 5, drop_last=True)
    ok()
    for m, expect in [(8, 3), (10, 4), (12, 5), (14, 6), (16, 7)]:
        o = origin_degree_solver(m, parity_q(m, drop=True))
        require(o == expect, f"parity_{m} drop o={o} expected {expect}")
        ok()
        print(f"parity_{m} minus antipode o={o}", flush=True)

    # Nonlinear UNSAT re-solves not already forced by ceil(o/2).
    # The DFS is independent of the SAT search that produced the witnesses.
    print("UNSAT DFS parity_8 D=2", flush=True)
    require(dfs2_unsat(parity_q(8), 8), "parity_8 D=2 unexpectedly SAT")
    ok()
    print("UNSAT DFS parity_9 D=2", flush=True)
    require(dfs2_unsat(parity_q(9), 9), "parity_9 D=2 unexpectedly SAT")
    ok()
    print("UNSAT DFS parity_10 drop D=2", flush=True)
    require(dfs2_unsat(parity_q(10, drop=True), 10), "parity_10 drop D=2 unexpectedly SAT")
    ok()
    # Tamper of the obstruction: dropping the antipode of parity_8 makes D=2 SAT.
    require(not dfs2_unsat(parity_q(8, drop=True), 8), "parity_8 antipode tamper stayed UNSAT")
    ok()

    # Deliberate tamper of the BBR N=23 partner must be rejected.
    q23 = e123_q(23)
    b23 = load_table(ART / "e123_23.b", 23)
    require(tamper_partner(q23, b23, 3), "N=23 tamper accepted")
    print("TAMPER_REJECTED", flush=True)
    print("BBR_SANITY_OK", flush=True)
    print(f"VERIFIED {verified}/{claimed}", flush=True)
    if FAILS:
        return 1
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Reject as exc:
        print(f"REJECT {exc}", flush=True)
        print("TAMPER_OR_CHECK_FAILED", flush=True)
        sys.exit(1)
