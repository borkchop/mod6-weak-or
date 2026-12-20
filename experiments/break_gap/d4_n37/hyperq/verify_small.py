"""Independent exhaustive check of a dumped (q, b) pair for N <= 26 (numpy, separate code path).

Builds the ANF coefficient arrays of q (mod 2) and b (mod 3) over all 2^N points and applies the
subset-sum (zeta) transform with numpy integer arithmetic, then counts nonzero x with
q(x) = 0 mod 2 and b(x) = 0 mod 3.  Also re-checks deg <= D and the absence of constant terms.
usage: python3 verify_small.py pair.txt
"""
import sys
import numpy as np

lines = open(sys.argv[1]).read().split('\n')
N, D = int(lines[0].split()[1]), int(lines[0].split()[3])
assert N <= 28
q = np.zeros(1 << N, dtype=np.uint8)
b = np.zeros(1 << N, dtype=np.int8)
sect = None
for l in lines[1:]:
    if not l.strip():
        continue
    if l.startswith('q '):
        sect = 'q'; continue
    if l.startswith('b '):
        sect = 'b'; continue
    if sect == 'q':
        vs = [int(t) for t in l.split()]
        assert 1 <= len(vs) <= D
        q[sum(1 << v for v in vs)] ^= 1
    else:
        c, rest = l.split(':')
        vs = [int(t) for t in rest.split()]
        assert 1 <= len(vs) <= D
        b[sum(1 << v for v in vs)] += int(c)
for i in range(N):
    s = 1 << i
    qv = q.reshape(-1, 2 * s); qv[:, s:] ^= qv[:, :s]
    bv = b.reshape(-1, 2 * s); bv[:, s:] += bv[:, :s]
    bv %= 3
viol = np.flatnonzero((q == 0) & (b % 3 == 0))
viol = viol[viol != 0]
print(f"verify_small N={N} D={D}: {len(viol)} violations over {2**N - 1} nonzero points ->",
      "VERIFIED" if len(viol) == 0 else f"FAILED (first {[hex(int(v)) for v in viol[:5]]})")
