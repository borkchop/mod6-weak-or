"""Extract subset constraints reachable from the final LRAT conflict.
For the three smallest direct proofs, shrink and check by exhaustive bitsets.
"""

from itertools import combinations
from math import comb
from pathlib import Path
from collections import Counter
import mmap
import sys


def ancestry(prefix):
    rows = {int(k): int(m) for k, m in
            map(str.split, Path(prefix+".rows").read_text().splitlines())}
    needed = set()
    first = True
    with open(prefix+".lrat", "rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as a:
        end = len(a)-1
        while end >= 0:
            start = a.rfind(b'\n', 0, end)+1
            mid = a.find(b' ', start, end)
            assert mid > start
            if a[mid+1] != ord('d'):
                k = int(a[start:mid])
                if first or k in needed:
                    line = a[start:end].split()
                    assert (not first or line[1] == b'0') and line[-1] == b'0'
                    first = False
                    needed.discard(k)
                    needed.update(map(int, line[line.index(b'0')+1:-1]))
            end = start-1
    assert not first
    return sorted((rows[k] for k in needed if k in rows), key=lambda x: (x.bit_count(), x))


def truth(row, p):
    # Bit i of output[j] indicates row . digits_p(i) = j. Include
    # the entire coefficient space, with no normalization of F.
    out, w = [1]+[0]*(p-1), 1
    for x in row:
        out = [sum(out[(j-a*x) % p] << (w*a) for a in range(p)) for j in range(p)]
        w *= p
    return out


def columns(rows, p):
    # Select original columns spanning the same evaluation image. This
    # leaves exactly the same possibilities on every subset of these rows.
    basis, indices = {}, []
    for j, column in enumerate(zip(*rows)):
        v = [x % p for x in column]
        for i, c in enumerate(v):
            if not c:
                continue
            if i not in basis:
                basis[i] = [c*x % p for x in v]  # c is self-inverse
                indices.append(j)
                break
            for t, x in enumerate(basis[i]):
                v[t] = (v[t]-c*x) % p
    return indices


def shrink(group, core):
    mono, seen = [], set()
    for k in (1, 2, 3):
        for t in combinations(range(28), k):
            if sum(1 << i for i in t) in seen:
                continue
            orb = {sum(1 << g[i] for i in t) for g in group}
            seen.update(orb)
            mono.append(orb)
    assert all(0 < m < 1 << 28 for m in core)
    rows = {m: [sum(u & m == u for u in orb) for orb in mono] for m in core}
    qi, fi = (columns(rows.values(), p) for p in (2, 3))
    print("evaluation ranks", len(qi), len(fi), flush=True)
    assert len(qi) <= 16 and len(fi) <= 14
    q = {m: truth([v[j] for j in qi], 2)[1] for m, v in rows.items()}
    f = {}
    for m, v in rows.items():
        _, b, c = truth([v[j] for j in fi], 3)
        f[m] = b | c

    def witness(masks):
        # Force q=1 when the F row is zero, and F!=0 when the q row is zero.
        qq = (1 << (1 << len(qi)))-1
        ff = (1 << (3**len(fi)))-1
        rest = []
        for m in masks:
            if not f[m]:
                qq &= q[m]
            elif not q[m]:
                ff &= f[m]
            else:
                rest.append(m)
        if not ff:
            return None
        while qq:
            x = (qq & -qq).bit_length()-1
            qq &= qq-1
            live = ff
            for m in rest:
                if not (q[m] >> x & 1):
                    live &= f[m]
                    if not live:
                        break
            if live:
                return x, (live & -live).bit_length()-1
        return None

    assert witness(core) is None
    small = list(core)
    for m in reversed(core):
        trial = [v for v in small if v != m]
        if witness(trial) is None:
            small = trial
    assert witness(small) is None
    for m in small:
        x, y = witness([v for v in small if v != m])
        for t in small:
            z2 = sum((x >> i & 1)*rows[t][j] for i, j in enumerate(qi)) % 2
            z3 = sum((y//(3**i) % 3)*rows[t][j] for i, j in enumerate(fi)) % 3
            assert bool(z2 or z3) == (m != t)
    return small


def inspect(root, name):
    prefix = str(root / (name+".1"))
    c = ancestry(prefix)
    print(name, "subset rows in proof", len(c), flush=True)
    if name in ("o351", "o1053", "o1323grid"):
        G = [tuple(map(int, line.split())) for line in (root/(name+".perm")).read_text().splitlines()]
        c = shrink(G, c)
        print(name, "deletion-minimal", len(c), "weights", dict(Counter(x.bit_count() for x in c)),
              flush=True)
        sites = {g[m.bit_length()-1] for m in c if m.bit_count() == 1 for g in G}
        assert len(sites) < 28
        # Ignoring any missed singleton leaves weights 1..27 even on
        # the full group expansion. The 27-site symmetric pair works.
        for w in range(1, 28):
            assert (sum(comb(w, j) for j in (1, 2, 3)) % 2 or
                    (comb(w, 3)-comb(w, 2)) % 3)
        print("missing singleton sites after orbit expansion", 28-len(sites))
        if name != "o1323grid":
            special = sorted(m.bit_count()-1 for m in c if m >> 27)
            print("weights off the fixed point when it is present", special)
    (root/(name+".masks")).write_text("".join(f"{m}\n" for m in c))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    for name in sys.argv[2:]:
        inspect(Path(sys.argv[1]), name)
