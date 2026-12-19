"""An independent obstruction for *every* F invariant under GF(3)^3 translations.

The binary partner q may be arbitrary. Average its translates in F2. At
nonzero zeros of F all 27 summands are one, so the average still works.
Below q denotes this invariant partner, x denotes the 27 affine sites and
s is the last bit. Identify the first sites with their ternary digit triples.

Each of the 13 directions partitions the sites into nine lines. For a union
of t lines, F(x,s) = t*c + s*f in F3, where c is the common coefficient of
the nine line monomials in that direction and f is the singleton coefficient.
Translation along the line cancels every non-fixed monomial in threes.
Thus for s=0, t=3,6,9 we must have q=1. The rank calculation below forces
q(x,0) = e1+e2+e3, which vanishes precisely at weights divisible by four.
Taking t=4 forces c nonzero in every direction.

Write q(x,s)=q(x,0)+s*H(x), with H invariant and quadratic. At s=1, for
t congruent to r=-f/c mod 3, H on the line bits must be [4 divides t].
The degree-two interpolation below excludes r=0 and uniquely determines
the restrictions for r=1,2. Both have constant and linear coefficients 1.
If a is the linear coefficient of H on points and b_D its quadratic
coefficient on pairs parallel to D, restricting H to the lines in D
gives linear coefficient 3a+3b_D = a+b_D mod 2. Hence b_D is constant
in D. There are just two extensions H, namely 1+e1 and 1+e2.

The resulting q(x,1) vanishes on an entire weight progression, respectively
2 or 1 mod 4. Then P=1-F(x,1)^2 has degree at most six and vanishes on that
progression. The interpolation check proves P is identically zero. But
F(x,1) vanishes on a union of r lines, a contradiction.
"""

from itertools import combinations
from math import comb
from odd28 import add


def rank2(rows):
    basis = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j in basis:
                v ^= basis[j]
            else:
                basis[j] = v
                break
    return len(basis)


def powers(points, k):
    for j in range(1, k+1):
        yield from combinations(points, j)


def line_system():
    labels = {}
    n = 0
    for t in powers(range(27), 3):
        if t not in labels:
            for a in range(27):
                labels[tuple(sorted(add(a, x) for x in t))] = n
            n += 1
    partitions = set()
    for u in range(1, 27):
        lines = {tuple(sorted((x, add(x, u), add(x, add(u, u))))) for x in range(27)}
        assert len(lines) == 9 and len({labels[v] for v in lines}) == 1
        partitions.add(tuple(sorted(lines)))
    assert len(partitions) == 13
    rows, counts = [], []
    for d in (3, 6, 9):
        for lines in sorted(partitions):
            for t in combinations(lines, d):
                v = 0
                for mon in powers(sorted(sum(t, ())), 3):
                    v ^= 1 << labels[mon]
                assert v.bit_count() % 2 == 1  # e1+e2+e3
                rows.append(v)
        counts.append(rank2(rows))
    assert n == counts[-1] == 131
    print("parallel-line binary system", len(rows), "rows, ranks after t=3,6,9", counts)


def extensions():
    mon = [t for t in range(512) if t.bit_count() <= 2]
    for r in range(3):
        rows, aug = [], []
        for t in range(512):
            if t.bit_count() % 3 != r:
                continue
            v = sum(1 << j for j, m in enumerate(mon) if t & m == m)
            b = int(t.bit_count() % 4 == 0)
            rows.append(v)
            aug.append(2*v+b)
            if r:
                assert sum(1 for m in mon if m.bit_count() <= r and t & m == m) % 2 == b
        a, b = rank2(rows), rank2(aug)
        assert (a, b) == (46, 46+int(r == 0))
        print("extension residue", r, "rank", a, "augmented", b)
    for pair in (0, 1):
        for w in range(28):
            q0 = sum(comb(w, i) for i in (1, 2, 3))
            h = 1 + (1-pair)*w + pair*comb(w, 2)
            # a+b_D=1. For b_D=1 we have a=0.
            assert ((q0+h) % 2 == 0) == (w % 4 == 2-pair)


def interpolation():
    # If a multilinear polynomial vanishes on the specified layers, the
    # difference of its (1,0) and (0,1) restrictions to any pair of sites
    # has degree one smaller and vanishes on the layers shifted down by 1.
    # Inductively all differences vanish. The polynomial is then symmetric.
    # Its coefficients in the elementary symmetric basis are forced to zero
    # by the following full-column-rank evaluation matrices at every depth.
    def injective(sites, degree, layers):
        ranks = []
        for j in range(degree, -1, -1):
            n, k = sites-2*j, degree-j
            b = {}
            for w in range(n+1):
                if w+j not in layers:
                    continue
                v = [comb(w, i) % 3 for i in range(k+1)]
                for i in range(k+1):
                    if not v[i]:
                        continue
                    if i not in b:
                        b[i] = [x*v[i] % 3 for x in v]
                        break
                    v = [(x-v[i]*y) % 3 for x, y in zip(v, b[i])]
            assert len(b) == k+1
            ranks.append(len(b))
        print("interpolation", sites, degree, list(layers), "ranks", ranks)

    for residue in (2, 1, 0):
        injective(27, 6, range(residue, 28, 4))

    # Additional SAT consequence on s=0 whenever the binary rows force
    # q0=e1+e2+e3. Put g=e3-e2. On the 0 mod 4 layers F0^2=g^2
    # (both zero at the origin and one elsewhere), hence everywhere
    # by the residue-zero check. So F0 vanishes on weights 1,5,9.
    def g(w):
        return (comb(w, 3)-comb(w, 2)) % 3
    assert all(g(w) for w in range(4, 28, 4))
    assert all(not g(w) for w in (0, 1, 5, 9))
    # Every swap difference of F0 has degree <=2 on 25 sites.
    # Consequently F0 is symmetric. Weights 1 and 5 give c1=0,
    # c2=-c3. The constant is zero by normalization.
    injective(25, 2, (0, 4, 8))
    assert [comb(5, i) % 3 for i in (2, 3)] == [1, 1]


if __name__ == "__main__":
    assert __debug__
    line_system()
    extensions()
    interpolation()
