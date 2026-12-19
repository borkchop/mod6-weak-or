"""Odd order actions for the degree-three orbit28 sweep."""
from itertools import combinations, product
from pathlib import Path
import filecmp
import subprocess
import sys

from check_orbit28 import replay
from cyclic28 import project
from odd_order_cores import inspect
from parallel_lines28 import line_system, extensions, interpolation

from odd28 import add, digits, mul, num, orbits

RUNS = ("o351", "o81fast", "o1053", "o243", "o81cyc", "o729", "o243a", "o243b",
        "o243c", "o81shear", "o1323grid", "o1265")
SMALL = ("o1053", "o1323grid", "o351")


def actions():
    squares = sorted({mul(x, x) for x in range(1, 27)})
    assert len(squares) == 13
    cube = [mul(x, mul(x, x)) for x in range(27)]
    frob = [list(range(27)), cube, [cube[cube[x]] for x in range(27)]]

    def affine(scalars, powers):
        return [tuple(add(mul(a, v), b) for v in perm)+(27,)
                for a in scalars for perm in powers for b in range(27)]

    yield "o351", affine(squares, frob[:1])
    yield "o81", affine([1], frob)
    pts = [(i,) for i in range(7)] + list(combinations(range(7), 2))
    yield "o21", [tuple(pts.index(tuple(sorted((a*x+b) % 7 for x in t))) for t in pts)
                  for a in (1, 2, 4) for b in range(7)]
    yield "o27", [tuple((x+b) % 27 for x in range(27))+(27,) for b in range(27)]
    yield "o3cubed", affine([1], frob[:1])
    yield "o1053", affine(squares, frob)
    yield "o243", [tuple((a*x+b) % 27 for x in range(27))+(27,)
                   for a in range(1, 27, 3) for b in range(27)]
    yield "o81cyc", [tuple((a*x+b) % 27 for x in range(27))+(27,)
                     for a in (1, 10, 19) for b in range(27)]

    def shear(x, i, j, k):
        a, b, c = digits(x)
        return num(((a+i*b+j*c) % 3, (b+k*c) % 3, c))

    for tag, shifts in [('o729', list(product(range(3), repeat=3))),
                        ('o243a', [(a,b,0) for a,b in product(range(3), repeat=2)]),
                        ('o243b', [(0,b,c) for b,c in product(range(3), repeat=2)]),
                        ('o243c', [(a,b,a) for a,b in product(range(3), repeat=2)]),
                        ('o81shear', [(a,0,0) for a in range(3)])]:
        yield tag, [tuple(add(shear(x, *p), b) for x in range(27))+(27,)
                    for p in shifts for b in range(27)]

    # Two further actions with no fixed point. The first contains the
    # requested order-21 action on points and pairs. On pairs, use their
    # midpoint and their half-difference up to sign as coordinates.
    def point_pair(t, a, b, c, d, e):
        if len(t) == 1:
            return ((a*t[0]+b) % 7,)
        x, y = t
        m, r = 4*(x+y), 4*(x-y)
        return tuple(sorted(((c*m+d+e*r) % 7, (c*m+d-e*r) % 7)))

    yield "o1323", [tuple(pts.index(point_pair(t, a, b, c, d, e)) for t in pts)
                    for a, c, e in product((1, 2, 4), repeat=3)
                    for b, d in product(range(7), repeat=2)]
    yield "o1265", [tuple((a*x+b) % 23 for x in range(23)) +
                    tuple(23+(x+c) % 5 for x in range(5))
                    for a in sorted({(x*x) % 23 for x in range(1, 23)})
                    for b in range(23) for c in range(5)]


def generate(root):
    root.mkdir(parents=True, exist_ok=True)
    for label, group in actions():
        counts, odd, _ = orbits(group)
        assert counts == odd and len(group)%2 == 1
        assert all(any(g[g[i]] != i for i in range(28)) for g in group if g != tuple(range(28)))
        print(label, len(group), counts, sum(counts), flush=True)
        with (root / (label+".perm")).open("w") as f:
            for g in group:
                print(*g, file=f)

    for source, tag in (("o81", "o81fast"), ("o1323", "o1323grid")):
        (root/(tag+".perm")).write_bytes((root/(source+".perm")).read_bytes())
    project(root)
    line_system()
    extensions()
    interpolation()


def main(root, task):
    if task == "generate":
        generate(root)
        return
    if task == "solve":
        prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
        for name in RUNS:
            log = root/(name+".solve")
            with log.open("w") as f:
                subprocess.run([root/"run", Path(prefix)/"bin/cadical", root, name],
                               stdout=f, check=True, timeout=300)
            print(log.read_text(), flush=True)
            if " PASS " in log.read_text():
                return
        return
    assert task == "check"
    target = root/"regenerated"
    generate(target)
    for name in RUNS:
        with (target/(name+".log")).open("w") as log:
            subprocess.run([root/"run", "-", target, name], check=True, stdout=log)
        for suffix in (".perm", ".1.cnf", ".1.rows"):
            f = name+suffix
            assert filecmp.cmp(root/f, target/f, shallow=False), f
        replay(str(root/(name+".1")))
    for name in SMALL:
        inspect(root, name)


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2] if len(sys.argv) > 2 else "generate")
