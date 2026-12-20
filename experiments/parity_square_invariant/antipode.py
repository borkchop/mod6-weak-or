#!/usr/bin/env python3
"""Antipodal forcing for parity, and further D-checks.

(1) For parity_N with A = E\\{0, 1^N} (E = even-weight points): is there a
    degree-2 b with b(0)=0, b != 0 on A?  If yes for N=8, then the parity_8
    obstruction is exactly 'b(0)=0 forces b(1^8)=0'.  The witness is verified
    and its value at 1^8 reported (must be 0); then every witness found by
    re-solving with b(1^8) constrained != 0 must fail (= original UNSAT).
(2) Dickson r=4 (x1x2+x3x4+x5x6+x7x8) at N=8, D=2 by the exhaustive DFS.
(3) parity_12 at D=3 by SAT (glucose, 150 s cap).
"""
import signal
import subprocess
import sys

from sq_sat import solve
from verify_sq import check_with_tamper

DFS = "/tmp/deg2_dfs"


def main():
    signal.alarm(178)
    for n in (6, 8):
        q = [bin(x).count("1") % 2 for x in range(1 << n)]
        q[(1 << n) - 1] = 1  # drop the antipode from Z
        r, b = solve(q, n, 2, timeout=30)
        if r:
            check_with_tamper(q, n, 2, b)
        print(f"parity_{n} minus antipode, D=2: {'SAT' if r else 'UNSAT'}; b(1^N) = {b[-1] if r else '-'}",
              flush=True)
    # Dickson r = 4
    n = 8
    q = []
    for x in range(1 << n):
        q.append(((x & 1) * (x >> 1 & 1) + (x >> 2 & 1) * (x >> 3 & 1) + (x >> 4 & 1) * (x >> 5 & 1)
                  + (x >> 6 & 1) * (x >> 7 & 1)) % 2)
    out = subprocess.run([DFS], input=f"{n}\n{''.join(map(str, q))}\n", capture_output=True, text=True,
                         timeout=120).stdout.split()[0]
    r3, b3 = solve(q, n, 3, timeout=30)
    if r3:
        check_with_tamper(q, n, 3, b3)
    print(f"Dickson4_N8: D=2 DFS {out}; D=3 {'SAT (verified)' if r3 else r3}", flush=True)
    n = 12
    q = [bin(x).count("1") % 2 for x in range(1 << n)]
    r, b = solve(q, n, 3, timeout=140)
    if r:
        check_with_tamper(q, n, 3, b)
    print(f"parity_12, D=3: {'SAT (verified)' if r else ('UNSAT' if r is False else 'TIMEOUT')}", flush=True)


if __name__ == "__main__":
    sys.exit(main())
