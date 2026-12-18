"""Construct explicit Layer.Certificate data using faces of several sizes."""
import csv
import subprocess
import sys
from direct_origin import anf, exact, families, wt


def mixed(proc, q):
    n = len(q).bit_length()-1
    # Invert the colors on the grid, except the origin. The separator h for
    # this auxiliary instance vanishes on hot grid points of the original.
    aux = [int(x != 0 and (wt(x) % 3 != 0 or not q[x])) for x in range(len(q))]
    degree, h, _ = exact(proc, aux)
    # Expand h(T) in containment indicators [T subset U].
    c = anf(h[::-1], 3)[::-1]
    w = n-degree
    assert min(wt(u) for u, v in enumerate(c) if v) == w
    assert sum(c) % 3 == 1
    sums = c.copy()
    for j in range(n):
        for x in range(len(q)):
            if not x >> j & 1:
                sums[x] = (sums[x] + sums[x | 1 << j]) % 3
    assert sums == h
    mu = [s * (-1)**wt(t) % 3 if not wt(t) % 3 else 0 for t, s in enumerate(sums)]
    assert mu[0] == 1 and all(not v or not q[t] for t, v in enumerate(mu))
    support = len(mu)-mu.count(0)
    for j in range(n):
        for x in range(len(q)):
            if not x >> j & 1:
                mu[x] = (mu[x] + mu[x | 1 << j]) % 3
    assert all(not v or wt(x) > w-3 for x, v in enumerate(mu))
    return w, len(c)-c.count(0), support, w-2


if __name__ == "__main__":
    with subprocess.Popen([".lake/work/origin_interpolate"], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        out.writerow("N family d minimum_face faces_used dual_support lower_bound".split())
        for n in range(8, 16):
            for typ, d, _, q in families(n):
                out.writerow([n, typ, d, *mixed(proc, q)])
                sys.stdout.flush()
        proc.stdin.close()
        assert proc.wait() == 0
