"""Finite F3 checks in linear_comb_gram.md. All matrices have size <= 35."""
from math import comb
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O")


def solve(matrix):
    """Return C^{-1} times the all-ones vector, or None for singular C."""
    n = len(matrix)
    a = [[x % 3 for x in row]+[1] for row in matrix]
    for i in range(n):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return None
        a[i], a[j] = a[j], a[i]
        a[i] = [x*a[i][i] % 3 for x in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                a[j] = [(x-a[j][i]*y) % 3 for x, y in zip(a[j], a[i])]
    return [v[-1] for v in a]


def small():
    # Values at weight <=2 uniquely specify the multilinear quadratic.
    # Normalize W(0)=1. Invert the subset zeta transform on those values.
    low = [m for m in range(32) if m.bit_count() <= 2]
    signs = invertible = 0
    for t in range(1 << 15):
        w = [0]*32
        for i, m in enumerate(low):
            w[m] = 1+((t*2 >> i) & 1)
        for i in [1, 2, 4, 8, 16]:
            for m in low:
                if m & i:
                    w[m] = (w[m]-w[m ^ i]) % 3
        for i in [1, 2, 4, 8, 16]:
            for m in range(32):
                if m & i:
                    w[m] = (w[m]+w[m ^ i]) % 3
        if 0 in w:
            continue
        signs += 1
        b = [sum(w[x]*(-1)**((x & m).bit_count()) for x in range(32))*2 % 3
             for m in range(32)]  # divide by 32
        assert all(b[i] == 0 for i in range(32) if i.bit_count() > 2)
        leverage = 0
        for r in range(5):
            cols = [i for i in range(32) if i.bit_count() <= r]
            v = solve([[b[i ^ j] for i in cols] for j in cols])
            if v is None:
                # Only r=4 has multiplicity one. Its omitted principal
                # minor is nonsingular if r=0 passed, since W^2=1.
                assert r < 4
                break
            leverage += comb(22, 4-r)*sum(v)
        else:
            invertible += 1
            assert leverage % 3 == 1
    assert (signs, invertible) == (524, 81)
    print("five-site sign tables", signs, "all blocks invertible", invertible,
          "surviving puncture 0")


def clique(a, b, s, c):
    # Profiles count frequencies on a positive, b negative, s unused
    # sites. Multiplication by L=sum(positive)-sum(negative) toggles
    # one coordinate. Apply twice BEFORE truncating to degree four.
    profiles = [(i, j, t) for i, j, t in product(range(5), repeat=3)
                if i <= a and j <= b and t <= s and i+j+t <= 4]

    def moves(i, j):
        return [(i-1, j, i), (i+1, j, a-i), (i, j-1, -j), (i, j+1, j-b)]

    def row(i, j, t):
        w = {(i, j, t): 1+c*c}
        for h, k, p in moves(i, j):
            if not p:
                continue
            w[h, k, t] = w.get((h, k, t), 0)+2*c*p
            for u, v, q in moves(h, k):
                w[u, v, t] = w.get((u, v, t), 0)+p*q
        w0 = 1+(a-b+c)**2
        return [w.get((u, v, r), 0)-w0*comb(a, u)*comb(b, v)*comb(s, r)
                for u, v, r in profiles]

    assert solve([row(*profile) for profile in profiles]) is None


if __name__ == "__main__":
    small()
    for s, c in product(range(2), repeat=2):
        for a in range(28-s):
            clique(a, 27-s-a, s, c)
    print("110 signed clique profiles, all singular")
