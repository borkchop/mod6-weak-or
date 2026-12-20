#!/usr/bin/env python3
"""Block-monotonicity transfer of the parity_8 obstruction, with certificates.

Theorem (block monotonicity).  Let B_1..B_m be disjoint nonempty blocks of [N]
and phi(z) = union_{k : z_k = 1} B_k.  Then d_3^sq(q) >= d_3^sq(q o phi) and
o(Z(q)) >= o(Z(q o phi)).
Proof: phi is coordinatewise x_i = z_k (i in B_k) or 0, so b o phi has degree
<= deg b; b o phi (0) = b(0) = 0; for z != 0 with q(phi z) = 0, phi z lies in
Z(q)\\{0}, so b(phi z) != 0.  Same for P.  QED

This script checks, for each (q, blocks): that q o phi equals the claimed
target function on {0,1}^m (truth table comparison), and it certifies
d_3^sq(parity_N) at D = 2 by two independent engines (exhaustive ANF DFS and a
glucose SAT run on the value-table encoding), with a tamper test (dropping one
point of Z must make D = 2 satisfiable, i.e. the checker is not vacuous).
"""
import signal
import subprocess
import sys
from math import comb

from sq_sat import solve
from verify_sq import check_with_tamper

DFS = "/tmp/deg2_dfs"


def dfs(n, q):
    out = subprocess.run([DFS], input=f"{n}\n{''.join(map(str, q))}\n", capture_output=True,
                         text=True, timeout=120).stdout.split()
    return out[0]


def sym(n, f):
    return [f(bin(x).count("1")) for x in range(1 << n)]


def parity(n):
    return sym(n, lambda w: w % 2)


def pullback(q, n, blocks):
    m = len(blocks)
    out = []
    for z in range(1 << m):
        x = 0
        for k, B in enumerate(blocks):
            if z >> k & 1:
                for i in B:
                    x |= 1 << i
        out.append(q[x])
    return out


def main():
    signal.alarm(175)
    subprocess.check_call(["gcc", "-O2", "-o", DFS, "deg2_dfs.c"], stderr=subprocess.DEVNULL)
    print("## d_3^sq(parity_N) at D = 1, 2 (o(parity_N) = N/2)")
    for n in range(2, 9):
        q = parity(n)
        r1 = solve(q, n, 1, timeout=30)[0]
        r2d = dfs(n, q)
        r2s, b2 = solve(q, n, 2, timeout=60)
        if r2s:
            check_with_tamper(q, n, 2, b2)
        tamper = "-"
        if r2d == "UNSAT":
            qt = list(q)
            z = (1 << n) - 1
            qt[z] = 1  # drop the all-ones point from Z
            tamper = f"drop 1^N -> {dfs(n, qt)}"
        print(f"parity_{n}: D=1 {'SAT' if r1 else 'UNSAT'}; D=2 DFS {r2d}, SAT {r2s}; tamper {tamper}",
              flush=True)
    print("## block pullbacks (q o phi == target, checked on the full truth table)")
    checks = [
        ("parity_8", parity(8), [[2 * k, 2 * k + 1] for k in range(4)], "OR_4", [0] * 16),
        ("e123_16", sym(16, lambda w: int(w % 4 != 0)), [[2 * k, 2 * k + 1] for k in range(8)],
         "parity_8", parity(8)),
        ("e1+e2_16", sym(16, lambda w: (w + comb(w, 2)) % 2), [[2 * k, 2 * k + 1] for k in range(8)],
         "parity_8", parity(8)),
        ("e123_12", sym(12, lambda w: int(w % 4 != 0)), [[2 * k, 2 * k + 1] for k in range(6)],
         "parity_6", parity(6)),
        ("bbr_mod8_20", sym(20, lambda w: int(w % 8 != 0)), [[4 * k + j for j in range(4)] for k in range(5)],
         "parity_5", parity(5)),
        ("bbr_mod8_24", sym(24, lambda w: int(w % 8 != 0)), [[4 * k + j for j in range(4)] for k in range(6)],
         "parity_6", parity(6)),
    ]
    for name, q, blocks, tname, target in checks:
        n = len(q).bit_length() - 1
        pb = pullback(q, n, blocks)
        ok = pb == target
        bad = list(target)
        bad[-1] ^= 1
        print(f"{name} o phi == {tname}: {ok}; tampered target accepted: {pb == bad}", flush=True)
        assert ok and pb != bad
    print("## upper bound for e123_16: b = C(|x|,3) mod 3 (symmetric, degree 3)")
    n = 16
    q = sym(n, lambda w: int(w % 4 != 0))
    b = sym(n, lambda w: comb(w, 3) % 3)
    print(f"deg b = {check_with_tamper(q, n, 3, b)}, nonzero on Z\\0, tamper rejected", flush=True)


if __name__ == "__main__":
    sys.exit(main())
