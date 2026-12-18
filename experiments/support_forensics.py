"""Run from the repository root after compiling both C++ helpers."""
from collections import Counter
import csv
from itertools import combinations
from math import comb, log2
import subprocess
import sys

from direct_origin import anf, contract, degree, exact, families, wt


def rank2(rows):
    basis = {}
    for v in rows:
        while v:
            pivot = v.bit_length()
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
    return len(basis)


def binary_restriction(n, d, S):
    # Each bit is one point of S in ascending order, starting at zero.
    assert S[0] == 0
    coords = [sum(1 << j for j, x in enumerate(S) if x >> i & 1) for i in range(n)]
    columns, nullity = [], []
    least = None
    for k in range(d+1):
        for t in combinations(range(n), k):
            v = (1 << len(S))-1
            for i in t:
                v &= coords[i]
            columns.append(v)
        r = rank2(columns)
        nullity.append(len(columns)-r)
        # Delta_0 belongs to the column space iff a binary degree-k
        # function isolates the origin on S. For k=d we have 1+q.
        if least is None and rank2(columns+[1]) == r:
            least = k
    assert least is not None
    return least, nullity[-1], nullity[-1]-nullity[-2]


def binary_circulant_rank(f):
    # The span of translates equals the span of all mixed differences.
    # For an ANF monomial v, difference by the bits in u removes u if u <= v.
    rows = {}
    for v, c in enumerate(anf(f, 2)):
        if c:
            u = v
            while True:
                rows[u] = rows.get(u, 0) ^ (1 << (v ^ u))
                if not u:
                    break
                u = (u-1) & v
    return rank2(rows.values())


def walsh(f):
    # Exact integer butterfly to obtain modular residues and 2-adic orders.
    a = list(f)
    b = 1
    while b < len(a):
        for start in range(0, len(a), 2*b):
            for x in range(start, start+b):
                a[x], a[x+b] = a[x]+a[x+b], a[x]-a[x+b]
        b *= 2
    return a


def tensor_rank_probe(n, d, q):
    # Polarize the degree-d ANF. Contract the first d-2 slots, then count
    # the radical of the two remaining slots by exact binary elimination.
    size = 1 << n
    top = [t for t, c in enumerate(anf(q, 2)) if c and wt(t) == d]
    if d == 4:
        bits = ['0']*size
        for t in top:
            bits[t] = '1'
        num = int(subprocess.check_output(
            [".lake/work/quartic_radicals"], input=f"{n} {''.join(bits)}\n", text=True))
        if n > 9:
            return "exact", num, size**3
        # Cross-check the packed plane enumerator with plain elimination.
    pair = [[0]*n for _ in range(n)]
    for t in top:
        for i in range(n):
            if not t >> i & 1:
                continue
            for j in range(i+1, n):
                if not t >> j & 1:
                    continue
                v = t ^ (1 << i) ^ (1 << j)
                for z in range(n):
                    if v >> z & 1:
                        pair[i][j] ^= 1 << (n*z + (v ^ (1 << z)).bit_length()-1) if d == 4 else 1 << z
    expanded = []
    for i in range(n):
        for j in range(i+1, n):
            expanded.append((i, j, pair[i][j]))

    def count(a, b):
        rows = [0]*n
        if d == 4:
            # outer product of the two directions, packed row by row
            a = sum(b << (n*i) for i in range(n) if a >> i & 1)
        for i, j, mask in expanded:
            if wt(mask & a) & 1:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
        return 1 << (n-rank2(rows))

    if d == 3:
        return "exact", sum(count(a, 0) for a in range(size)), size**2
    dep = size**2 - (size-1)*(size-2)
    check = dep*size + 6*sum(count(a, b) for a in range(1, size)
                              for b in range(a+1, size) if b < (a ^ b))
    assert num == check
    return "exact", num, size**3


def hist(n, indices):
    h = Counter(map(wt, indices))
    return ",".join(str(h[i]) for i in range(n+1))


def inspect(proc, n, typ, d, seed, q):
    k, p, _ = exact(proc, q)
    I = [v*v % 3 for v in p]
    S = [x for x, v in enumerate(I) if v]
    hot = [x for x, v in enumerate(q) if v]
    b = [1-x for x in q]
    assert all(I[x]*b[x] == int(x == 0) for x in range(len(q)))
    binary = [x for x, v in enumerate(anf(I, 2)) if v]
    f = walsh(I)
    spec = [t for t, c in enumerate(f) if c % 3]
    v2 = Counter((x & -x).bit_length()-1 for x in f if x)
    rk = binary_circulant_rank(b)
    if n <= 9:
        assert rk == rank2(sum(b[x ^ y] << y for y in range(len(q))) for x in range(len(q)))
    assert set(c % 2 for c in f) == {len(S) % 2}
    assert degree(I, 3) == max(map(wt, spec)) <= 2*k
    assert max(map(wt, binary))+d >= n and len(S) >= 1 << (n-k)
    # rank >= 2^deg2, and even support forces rank <= 2^(n-1).
    # These two facts determine the rank in every sample in the table.
    r = max(map(wt, binary))
    rkI = 1 << r if r >= n-1 else binary_circulant_rank(I)
    if n <= 9:
        assert rkI == rank2(sum(I[x ^ y] << y for y in range(len(I))) for x in range(len(I)))
    kind, num, den = tensor_rank_probe(n, d, q)
    return [n, typ, d, seed, contract(q, n)[1], kind, num, den, f"{log2(den/num):.6f}",
            k, len(S), len(hot), max(map(wt, binary)), degree(I, 3), len(S)%2,
            len(spec), sum(comb(n, j) for j in range(min(2*k, n)+1)), rk,
            len(spec)*rk, 1 << n, rank2(S), n-rank2(spec), len(binary),
            hist(n, S), hist(n, hot), hist(n, binary), hist(n, spec),
            ",".join(str(v2[j]) for j in range(n+1)), f.count(0), rkI,
            *binary_restriction(n, d, S), "".join(map(str, p))]


if __name__ == "__main__":
    with subprocess.Popen([".lake/work/origin_interpolate"], text=True,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
        out.writerow("N family d source contraction_rank analytic_method contraction_num contraction_den "
                     "analytic_rank K support hot deg2_I deg3_I mod2_walsh_constant rank3_A bound3_A "
                     "rank2_B rank_product size support_span period_dimension anf2_terms "
                     "support_by_weight hot_by_weight anf2_by_weight spectrum3_by_weight "
                     "v2_histogram zero_walsh rank2_A binary_origin_degree nullity_d free_top P_mask_order".split())
        for n in range(7, 16):
            for typ, d, seed, q in families(n):
                if d == 3 or (typ == "random" and d == 4):
                    out.writerow(inspect(proc, n, typ, d, seed, q))
                    sys.stdout.flush()
                if typ == "random" and d == 4:
                    break
        proc.stdin.close()
        assert proc.wait() == 0
