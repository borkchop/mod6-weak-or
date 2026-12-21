"""Checks for the Tardos-Barrington dual-measure experiments.

1. Explicit block-cube dual measures (lower bounds on K*): mu = tensor of
   (delta_0 - delta_{1_B}) over blocks B, delta_0 elsewhere.  Checked directly:
   support inside Z(q), mu(0) = 1, and every moment sum_z mu(z) z^S with
   |S| <= m-1 is 0 mod 3.  Hence K*(Z(q)) >= m.
2. Exact K* values (both directions) recomputed with origin_dual (brute force)
   and orbit_origin (2-group orbit reduction), compared with recorded values.
3. Tamper checks: corrupted certificates and wrong recorded values must fail.
"""
import subprocess, sys, os
from itertools import combinations, product
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

def q_eval(mons):
    return lambda z: sum(1 for T in mons if T & z == T) % 2

def check_block_dual(N, mons, blocks, deg):
    """True iff the block-cube measure is supported in Z(q) and all moments of
    degree <= deg vanish mod 3 (deg = len(blocks)-1 is the claim)."""
    q = q_eval(mons)
    pts = {}
    for ys in product([0, 1], repeat=len(blocks)):
        z = 0
        for y, B in zip(ys, blocks):
            if y: z |= B
        pts[z] = (-1) ** sum(ys)
    if any(q(z) for z in pts):
        return False
    for k in range(deg + 1):
        for S in combinations(range(N), k):
            s = sum(1 << i for i in S)
            if sum(v for z, v in pts.items() if z & s == s) % 3:
                return False
    return True

sym = lambda N, cs: [sum(1 << i for i in c) for k, cc in enumerate(cs, 1) if cc for c in combinations(range(N), k)]
pal = lambda N: [1 << i for i in range(N)] + [(1 << i) | (1 << (N - 1 - i)) for i in range(N // 2)]
blk = lambda *idx: sum(1 << i for i in idx)
bbr = lambda N: [blk(*range(4 * j, 4 * j + 4)) for j in range(N // 4)]

CERTS = [  # name, N, q, blocks  -> claims K* >= len(blocks)
    ("parity N=5", 5, [1, 2, 4, 8, 16], [blk(0, 1), blk(2, 3)]),
    ("palindrome N=10", 10, pal(10), [blk(1, 2), blk(3, 4), blk(5, 6), blk(7, 8)]),
    ("e1+e2+e3 N=12", 12, sym(12, [1, 1, 1]), bbr(12)),
    ("e1+e2+e3 N=27", 27, sym(27, [1, 1, 1]), bbr(27)),
    ("e1+e2+e3 N=28", 28, sym(28, [1, 1, 1]), bbr(28)),
]
ok = fail = 0
for name, N, mons, blocks in CERTS:
    m = len(blocks)
    good = check_block_dual(N, mons, blocks, m - 1)
    print(("VERIFIED" if good else "FAIL"), f"dual {name}: K* >= {m}")
    ok += good; fail += not good

# exact values: (name, N, q, expected K*)
OD = os.path.join(HERE, "origin_dual")
if not os.path.exists(OD):
    subprocess.run(["g++", "-O3", "-o", OD, os.path.join(HERE, "origin_dual.cpp")], check=True)
def od(N, mons):
    out = subprocess.run([OD, str(N), str(N)], input=" ".join(map(str, mons)) + "\n",
                         capture_output=True, text=True).stdout
    return int(out.split()[2].split("=")[1])
EXACT_BF = [("parity N=5", 5, [1, 2, 4, 8, 16], 2), ("palindrome N=10", 10, pal(10), 4),
            ("e1+e2+e3 N=12", 12, sym(12, [1, 1, 1]), 3), ("x0 N=6", 6, [1], 5)]
for name, N, mons, K in EXACT_BF:
    got = od(N, mons)
    print(("VERIFIED" if got == K else "FAIL"), f"exact K*({name}) = {got} (recorded {K})")
    ok += got == K; fail += got != K
from orbit_origin import Kstar, sym_q
EXACT_ORB = [(n, n // 4) for n in (13, 16, 20, 24, 26, 27, 28)]
for N, K in EXACT_ORB:
    got = Kstar(N, sym_q([0, 1, 1, 1]))[0]
    print(("VERIFIED" if got == K else "FAIL"), f"exact K*(Z(e1+e2+e3), N={N}) = {got} (recorded floor(N/4) = {K})")
    ok += got == K; fail += got != K

# tamper checks
rej = tot = 0
T = [
    ("claim one degree too many", lambda: check_block_dual(27, sym(27, [1, 1, 1]), bbr(27), 6)),
    ("block of weight 3 leaves Z", lambda: check_block_dual(27, sym(27, [1, 1, 1]), bbr(24) + [blk(24, 25, 26)], 6)),
    ("palindrome block breaks pair parity", lambda: check_block_dual(10, pal(10), [blk(1, 2), blk(3, 4), blk(5, 6), blk(7, 9)], 3)),
    ("parity cert on wrong q", lambda: check_block_dual(5, [1, 2, 4, 8, 16, 3], [blk(0, 1), blk(2, 3)], 1)),
    ("wrong exact value N=10", lambda: od(10, pal(10)) == 3),
    ("wrong exact value N=28", lambda: Kstar(28, sym_q([0, 1, 1, 1]))[0] == 6),
]
for name, f in T:
    tot += 1; r = not f(); rej += r
    print(("TAMPER_REJECTED" if r else "TAMPER_ACCEPTED"), name)
print(f"SUMMARY VERIFIED {ok}/{ok + fail}")
print(f"SUMMARY TAMPER_REJECTED {rej}/{tot}")
sys.exit(0 if fail == 0 and rej == tot else 1)
