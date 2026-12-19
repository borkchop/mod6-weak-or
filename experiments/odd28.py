"""Group actions, prefilters and proof replay for orbit28.cpp.

Run from the repository root, after compiling orbit28.cpp into .lake/work/odd28/run.

    python3 -B experiments/odd28.py .lake/work/odd28 generate
    python3 -B experiments/odd28.py .lake/work/odd28 solve
    python3 -B experiments/odd28.py .lake/work/odd28 check

"check" regenerates each DIMACS input in a separate directory, compares it
byte for byte, checks the reflection argument and replays every LRAT addition.
"""

from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import filecmp
import subprocess
import sys

from check_orbit28 import replay

SY3 = list(permutations(range(3)))
RUNS = ("fano", "agl", "cube", "d27", "d7s4", "d7c4", "d7odd")


def digits(v):
    return v % 3, v//3 % 3, v//9


def num(v):
    return sum(x*3**i for i, x in enumerate(v))


def add(a, b):
    return num((x+y) % 3 for x, y in zip(digits(a), digits(b)))


def mul(a, b):
    # GF(27) in the basis 1,X,X^2 with X^3 = X+1.
    t = [0]*5
    for i, x in enumerate(digits(a)):
        for j, y in enumerate(digits(b)):
            t[i+j] += x*y
    for i in (4, 3):
        t[i-2] += t[i]
        t[i-3] += t[i]
    return num(x % 3 for x in t[:3])


def actions():
    # GL(3,2) on the nonzero vectors and their unordered pairs.
    pts = [(x,) for x in range(1, 8)] + list(combinations(range(1, 8), 2))

    def perm(g):
        return tuple(pts.index(tuple(sorted(g[x-1] for x in t))) for t in pts)

    yield "fano", [perm(g) for g in permutations(range(1, 8))
                   if all(g[(x^y)-1] == g[x-1]^g[y-1]
                          for x, y in combinations(range(1, 8), 2))]
    yield "agl", [tuple(add(mul(a, x), b) for x in range(27))+(27,)
                  for a in range(1, 27) for b in range(27)]
    yield "cube", [tuple(num(p[i][digits(x)[r[i]]] for i in range(3))
                         for x in range(27))+(27,) for p in product(SY3, repeat=3) for r in SY3]
    yield "d27", [tuple((s*x+a) % 27 for x in range(27))+(27,)
                  for s in (1, -1) for a in range(27)]
    c4 = [tuple((a+x) % 4 for x in range(4)) for a in range(4)]
    s3 = [p+(3,) for p in SY3]
    for label, blocks in [("d7", [(0, 1, 2, 3)]), ("d7s4", list(permutations(range(4)))),
                          ("d7c4", c4), ("d7s3", s3), ("d7odd", s3)]:
        # d7odd additionally allows the same multiplier on all four cycles.
        # This retains point orbits 21+7, unlike the transitive S4 and C4 actions.
        slopes = range(1, 7) if label == "d7odd" else (1, -1)
        yield label, [tuple(7*r[x//7]+(s*(x % 7)+a) % 7 for x in range(28))
                      for r in blocks for s in slopes for a in range(7)]


def orbits(group):
    assert len(group) == len(set(group))
    assert all(sorted(g) == list(range(28)) for g in group)
    counts, odd, labels = [], [], {}
    for k in (1, 2, 3):
        sizes = []
        for t in combinations(range(28), k):
            if t in labels:
                continue
            orbit = {tuple(sorted(g[i] for i in t)) for g in group}
            assert not labels.keys() & orbit
            sizes.append(len(orbit))
            labels.update(dict.fromkeys(orbit, (k, len(sizes))))
        assert sum(sizes) == comb(28, k)
        counts.append(len(sizes))
        odd.append(sum(x % 2 for x in sizes))
    return counts, odd, labels


def check_involution(group, labels, t):
    """Verify the hypotheses of the two character cuts, independently of SAT.

    Write z for the exchanged pairs and y for the fixed bits. Terms swapped
    by the involution cancel in q on this restriction. A fixed cubic term
    involving a pair contains both endpoints and at most one fixed bit.
    Thus q=b(y)+L(y).z with L affine. Write A(T,y) for the character sum
    of 1-F^2 in z. Multiplying by 1+(-1)^q gives the exact equation

        A(T,y)+(-1)^b(y) A(T xor L(y),y) = 2 [y=0]  in F3.

    Each monomial of 1-F^2 involves at most six variables. Its character
    sum vanishes unless the monomial covers T. At weight six this forces
    independence of y, and above six the sum vanishes identically.
    """
    for g in group:
        if not all(g[g[i]] == i for i in range(28)):
            continue
        pairs = [(i, j) for i, j in enumerate(g) if i < j]
        if len(pairs) != t:
            continue
        if t == 14 and len({labels[p] for p in pairs}) != 1:
            continue
        break
    else:
        raise AssertionError("no suitable involution")
    assert all(labels[u] == labels[tuple(sorted(g[i] for i in u))] for u in labels)
    assert sum(g[i] == i for i in range(28)) == 28-2*t
    if t == 14:
        # One pair orbit. Every binary polynomial vanishes on even z.
        # Opposite character indices of weight seven both vanish.
        T = (1 << 7)-1
        assert all((T ^ l).bit_count() > 6 for l in (0, (1 << 14)-1))
        return
    assert t == 13
    for l in range(1 << 13):
        # Choose the indicated number of coordinates outside l first.
        order = sorted(range(13), key=lambda j: (l >> j) & 1)
        if l != (1 << 13)-1:
            T = sum(1 << j for j in order[:7])
            assert T.bit_count() > 6 and (T ^ l).bit_count() > 6
        if l:
            T = sum(1 << j for j in order[:6])
            assert T.bit_count() == 6 and (T ^ l).bit_count() > 6
    # Therefore L(0) is all ones. Every A(T,0) of weight six is 2.
    # At nonzero y a nonzero L(y) would force one such A(T,y)=0.
    # No affine component of L has the required four values.
    assert all([a ^ (b & (y & 1)) ^ (c & (y >> 1)) for y in range(4)] != [1, 0, 0, 0]
               for a, b, c in product(range(2), repeat=3))


def generate(root):
    root.mkdir(parents=True, exist_ok=True)
    # If every orbit count on a subset is even, the weight and its
    # binomial coefficient of order two are even, so four divides the weight.
    # An odd orbit of any degree excludes 28. On all remaining weights
    # a single symmetric ternary cubic is nonzero.
    assert all((comb(w, 3)-comb(w, 2)) % 3 for w in range(4, 28, 4))
    for label, group in actions():
        counts, odd, labels = orbits(group)
        print(label, "order", len(group), "orbits", counts, "total", sum(counts),
              "odd", odd, flush=True)
        if label in ("d27", "d7odd", "agl", "cube"):
            check_involution(group, labels, 13)
        if label in ("d7c4", "d7s4"):
            check_involution(group, labels, 14)
        with (root / (label+".perm")).open("w") as f:
            for g in group:
                print(*g, file=f)


def main(root, task):
    if task == "generate":
        generate(root)
        return
    if task == "solve":
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        for label in RUNS:
            with (root / (label+".solve")).open("w") as log:
                subprocess.run([root/"run", Path(prefix)/"bin/cadical", root, label],
                               check=True, stdout=log)
            result = (root / (label+".solve")).read_text()
            print(result, flush=True)
            if " PASS " in result:
                break
        return
    assert task == "check"
    target = root/"regenerated"
    generate(target)
    for label in RUNS:
        with (target / (label+".log")).open("w") as log:
            subprocess.run([root/"run", "-", target, label], check=True, stdout=log)
        name = label+".1.cnf"
        assert filecmp.cmp(root/name, target/name, shallow=False)
        replay(str(root/(label+".1")))


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2])
