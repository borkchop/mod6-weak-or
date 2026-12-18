"""Exact two-sided certificates and shift probes. Run from repository root."""
import csv
import itertools
import random
import subprocess
import sys

wt = int.bit_count


def anf(f, prime):
    a = list(f)
    b = 1
    while b < len(f):
        for start in range(b, len(f), 2*b):
            for x in range(start, start+b):
                a[x] = (a[x] - a[x-b]) % prime
        b *= 2
    return a


def degree(f, prime=3):
    return max((wt(i) for i, c in enumerate(anf(f, prime)) if c), default=-1)


def contract(q, n):
    """Rank of v -> degree-(d-1) part of the binary difference in direction v."""
    c = anf(q, 2)
    d = max((wt(i) for i, a in enumerate(c) if a), default=-1)
    basis = {}
    for u in range(1 << n):
        if wt(u) != d-1:
            continue
        x = sum(1 << j for j in range(n) if not u >> j & 1 and c[u | 1 << j])
        while x:
            b = x & -x
            if b not in basis:
                basis[b] = x
                break
            x ^= basis[b]
    return d, len(basis)


def field(n):
    # Choose the first modulus for which x traverses every nonzero residue.
    size = 1 << n
    for poly in range(size+1, 2*size, 2):
        logs, exp = [-1]*size, []
        a = 1
        while a and logs[a] == -1:
            logs[a] = len(exp)
            exp.append(a)
            a <<= 1
            if a >= size:
                a ^= poly
        if len(exp) == size-1 and a == 1:
            return poly, logs, exp
    raise ValueError(n)


def families(n):
    poly, logs, exp = field(n)
    for d in range(3, 6):
        q = [0]
        for i in logs[1:]:
            a, tr = i*((1 << d)-1), 0
            for _ in range(n):
                tr ^= exp[a % len(exp)]
                a *= 2
            assert tr in (0, 1)
            q.append(tr)
        yield "trace", d, hex(poly), q
    for d in range(2, 7):
        seed = 20261218 + 100*n + d
        rng = random.Random(seed)
        for trial in itertools.count(1):
            a = [rng.getrandbits(1) if 0 < wt(x) <= d else 0 for x in range(1 << n)]
            q = anf(a, 2)
            if contract(q, n) == (d, n - int(d == 2 and n % 2)):
                yield "random", d, f"{seed}/{trial}", q
                break


def exact(proc, q):
    n = len(q).bit_length()-1
    proc.stdin.write(f"{n} {''.join(map(str, q))}\n")
    proc.stdin.flush()
    k, p, g = proc.stdout.readline().split()
    k, p, g = int(k), list(map(int, p)), list(map(int, g))
    assert len(q) == len(p) == len(g) and p[0] == g[0] == 1 and q[0] == 0
    assert degree(p) == k and degree(g) == n-k
    assert all(p[i] == 0 if q[i] == 0 else g[i] == 0 for i in range(1, len(q)))
    # Explicit dual mu(x)=(-1)^wt(x) g(x). Verify all moments by superset sums.
    mu = [c * (-1)**wt(i) % 3 for i, c in enumerate(g)]
    moments = mu.copy()
    for j in range(n):
        for x in range(len(q)):
            if not (x >> j & 1):
                moments[x] = (moments[x] + moments[x | 1 << j]) % 3
    assert all(not v for i, v in enumerate(moments) if wt(i) < k)
    return k, p, mu


def shifts(proc, q, p):
    # Greedy, minimum-weight active pivot, first bit erased at each step.
    # Keep the actual product for choosing the next shift, not the refit.
    for _ in range(2):
        a = min((x for x in range(1, len(q)) if p[x]), key=lambda x: (wt(x), x), default=0)
        if not a:
            yield from ["-"]*5
            continue
        bit = a & -a
        domain = [x for x in range(len(q)) if not x & bit]
        diff = [(p[x ^ a] - p[x]) % 3 for x in domain]
        p = [p[x] * p[x ^ a] % 3 for x in domain]
        q = [1 ^ q[x] ^ q[x ^ a] for x in domain]
        assert q[0] == 0 and p[0] and all(not p[x] or q[x] for x in range(1, len(q)))
        refit, _, _ = exact(proc, q)
        yield from [a, wt(a), degree(diff), degree(p), refit]


def run():
    with subprocess.Popen([".lake/work/origin_interpolate"], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        out.writerow("N family d modulus_or_seed/trial actual_d rank zeros o dual_support unit_active "
                     "a wt_a diff1 product1 refit1 b wt_b diff2 product2 refit2".split())
        for n in range(8, 16):
            for typ, d, label, q in families(n):
                k, p, mu = exact(proc, q)
                out.writerow([n, typ, d, label, *contract(q, n), q.count(0), k,
                              len(q)-mu.count(0), sum(bool(p[1 << j]) for j in range(n)),
                              *shifts(proc, q, p)])
                sys.stdout.flush()
        proc.stdin.close()
        assert proc.wait() == 0


if __name__ == "__main__":
    run()
