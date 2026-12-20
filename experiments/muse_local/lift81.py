"""Run the 71+10 and finite geometry experiments. No witness is accepted
from the repair loop without an independent dual, SAT and degree audit.
"""

import itertools
import os
import random
import signal
import subprocess
import tempfile
from collections import Counter
from math import comb
from pathlib import Path

from lift_audit import (
    bits,
    check,
    degree_plane,
    global_weights,
    local_weight,
    parity_count,
    plane_dual,
    plane_sat,
    profile,
)
from verify import require

SEED = (3, 1, 1, 1, 1)


class Repairs:
    """Bit-parallel CEGAR on binary switches. Bit j represents assignment j."""

    def __init__(self, k):
        self.k = k
        self.live = (1 << (1 << k)) - 1
        self.on = [self.live // ((1 << (1 << i)) + 1) << (1 << i) for i in range(k)]
        self.cuts = 0

    def pick(self):
        return (self.live & -self.live).bit_length() - 1

    def refine(self, base, deltas, required=True):
        require(len(deltas) == self.k, "switch count")
        values = {base % 24: self.live}
        for col, d in zip(self.on, deltas):
            if not d % 24:
                continue
            nxt = Counter()
            for w, mask in values.items():
                on = mask & col
                if on:
                    nxt[(w + d) % 24] |= on
                if mask ^ on:
                    nxt[w] |= mask ^ on
            values = nxt
        forbidden = values.get(0, 0)
        if not forbidden and not required:
            return
        require(forbidden, "no live counterexample")
        self.cuts += 1
        self.live ^= forbidden


def row_value(i, j, a, b):
    A = parity_count(71, a, i)
    B = parity_count(10, b, j)
    return A * (comb(10, j) - B) + B * (comb(71, i) - A)


def lift():
    # Compensate each mixed orbit on the old block when the new inputs
    # vanish. The degree-five part of g remains the seed's, and all changes
    # in g have degree <=3, so cross terms in g^2 have degree <=8.
    base = Counter({(i, 0): v for i, v in enumerate(SEED, 1)})
    base[0, 1] = 1
    moves = []
    for i, j in [
        (0, 1),
        (0, 2),
        (1, 1),
        (1, 2),
        (2, 1),
        (3, 1),
        (1, 4),
        (2, 3),
        (3, 2),
        (4, 1),
    ]:
        for c in [3, 8] if i + j <= 3 else [3]:
            move = Counter({(i, j): c})
            if i:
                move[i, 0] = (-c * comb(10, j)) % 24
            moves.append(move)
    repairs = Repairs(len(moves))

    def value(rows, x):
        return sum(c * row_value(i, j, *x) for (i, j), c in rows.items())

    rounds = 0
    while repairs.live:
        code = repairs.pick()
        rows = base.copy()
        for k in bits(code):
            rows.update(moves[k])
        degrees, s, bad, hit, grid = profile(rows)
        require(
            all(grid[a, 0] == value(base, (a, 0)) % 24 for a in range(72)), "lost seed"
        )
        require(degrees == (7, 8), "unexpected lift degree")
        require(hit is not None and grid[hit] == 0, "review unexpected survivor")
        rounds += 1
        if rounds == 1:
            print(f"71+10 seed+I10 length={s} degrees={degrees} bad={bad} SAT={hit}")
        repairs.refine(value(base, hit), [value(m, hit) for m in moves])
    print(
        f"71+10 switches={len(moves)} exhausted={1 << len(moves)} rounds={rounds} cuts={repairs.cuts}"
    )
    # Force the width-five coefficient to vanish mod 3 but keep it mod 8.
    split = base.copy()
    split[5, 0] = 9
    degrees, s, bad, hit, grid = profile(split)
    old = [a for a in range(1, 72) if not grid[a, 0]]
    require(old and hit is not None, "split seed should fail on old subcube")
    print(
        f"71+10 split seed length={s} degrees={degrees} bad={bad} SAT={hit} old failures={old}"
    )


def geometry(split, covered):
    # AG(4,3) = nine parallel affine planes AG(2,3). Label each plane
    # by its first two coordinates and each site by its last two.
    # The four directions of lines are x, y, x+y, x-y constant.
    def lines():
        for a, b in [(1, 0), (0, 1), (1, 1), (1, 2)]:
            for c in (1, 2):
                yield sum(
                    1 << (3 * x + y)
                    for x in range(3)
                    for y in range(3)
                    if (a * x + b * y) % 3 == c
                )

    L = list(lines())
    fixed = []
    changes = []
    for i in range(9):
        x, y = divmod(i, 3)
        j = (x + 2 * y) % 4
        a = L[2 * j + (x + y) % 2]
        b = L[2 * ((j + 1) % 4) + x % 2]
        c = L[2 * ((j + 2) % 4) + y % 2]
        require((a | b).bit_count() == (a | c).bit_count() == 5, "line intersection")
        if covered:
            # A parallel class and two crossing lines. Toggle a triple
            # and a five-site union. No site is exempt from local rows.
            u = L[2 * j + 1 - (x + y) % 2]
            v = 511 ^ a ^ u
            block = Counter({a: 6, u: 6, v: 6, b: 6, a | b: 6, c: 2})
            require(len(block) == 6 and (a | u | v) == 511, "full parallel class")
            fixed.append(block)
            changes.extend([(i, Counter({c: 4})), (i, Counter({a | b: 6}))])
            continue
        # A marked point outside both selected lines.
        mark = next(bits(510 ^ (a | b)))
        fixed.append(Counter({a: 1 + (x + y) % 2, a | b: 3, 1 << mark: 1}))
        changes.extend(
            [
                (i, Counter({b: 1, a | c: 3})),
                (i, Counter({c: 2, (a | b) ^ (a & b): 1 if split else 3})),
            ]
        )
    mult = (1, 1, 1, 1, 3) if split else (1, 1, 1, 3, 1)
    return mult, fixed, changes


def plane_value(local, x):
    return sum(
        local_weight(block, (x >> (9 * i)) & 511) for i, block in enumerate(local)
    )


def geometry_run(split, covered):
    mult, fixed, moves = geometry(split, covered)
    G = global_weights(81, mult)
    repairs = Repairs(len(moves))
    label = "split" if split else "quintic"
    label += " covered" if covered else " marked"
    if covered:
        for i, block in enumerate(fixed):
            for choice in range(4):
                example = block.copy()
                for j in bits(choice):
                    example.update(moves[2 * i + j][1])
                require(
                    all(
                        (G[z.bit_count()] + local_weight(example, z)) % 24
                        for z in range(1, 512)
                    ),
                    "single-plane collision",
                )
    rounds = 0
    best = None
    while repairs.live:
        code = repairs.pick()
        local = [b.copy() for b in fixed]
        for j in bits(code):
            i, m = moves[j]
            local[i].update(m)
        deg = degree_plane(81, mult, local)
        s, A = plane_dual(mult, local)
        hit = plane_sat(mult, local)
        bad = check(A, 81, s, hit)
        require(hit is not None, "review unexpected survivor")
        best = min(best or bad, bad)
        rounds += 1
        if rounds == 1:
            print(f"AG(4,3) {label} length={s} degrees={deg} bad={bad} SAT={hit:#x}")

        # A cut removes every assignment with this same bad message.
        def cut(x, required=False, code=code):
            base = G[x.bit_count()] + plane_value(fixed, x)
            deltas = [local_weight(m, (x >> (9 * i)) & 511) for i, m in moves]
            require((base + sum(deltas[k] for k in bits(code))) % 24 == 0, "wrong cut")
            repairs.refine(base, deltas, required)

        cut(hit, True)
        # Add counterexamples from the current matrix supported on at most
        # two planes. Prefer sparse messages for stronger repair constraints.
        choices = []
        for b in local:
            choices.append(
                {(z.bit_count(), local_weight(b, z) % 24): z for z in range(512)}
            )
        for i, j in itertools.combinations(range(9), 2):
            if not repairs.live:
                break
            fail = next(
                (
                    (a << (9 * i)) | (b << (9 * j))
                    for (r, u), a in sorted(choices[i].items())
                    for (t, v), b in sorted(choices[j].items())
                    if r + t and (G[r + t] + u + v) % 24 == 0
                ),
                None,
            )
            if fail:
                cut(fail)

        require(not ((repairs.live >> code) & 1), "CEGAR made no progress")
    print(
        f"AG(4,3) {label} exhausted={1 << len(moves)} rounds={rounds} cuts={repairs.cuts} best audited bad={best}"
    )


def controls():
    # Independently check both kinds of audit on small positive and
    # negative codes. Include nonlinear overlaps and repeated rows.
    rng = random.Random(813)
    for nblocks, width in [(2, 4), (3, 4)]:
        for mult in [(1,), (2, 1, 1)]:
            local = [
                Counter(rng.choices(range(1, 1 << width), k=4)) for _ in range(nblocks)
            ]
            s, A = plane_dual(mult, local, width)
            n = nblocks * width
            rows = [
                sum(1 << j for j in J)
                for k, c in enumerate(mult, 1)
                for J in itertools.combinations(range(n), k)
                for _ in range(c)
            ]
            rows.extend(
                r << (width * i) for i, b in enumerate(local) for r in b.elements()
            )
            brute = Counter(
                sum((x & r).bit_count() % 2 for r in rows) for x in range(1 << n)
            )
            require(len(rows) == s and A == brute, "plane brute")
            check(A, n, s, plane_sat(mult, local, width))
    print("four small full histograms and SAT controls passed")
    # Verify the seed itself as a 61+10 profile before changing the input dimension.
    rows = {(i, k - i): c for k, c in enumerate(SEED, 1) for i in range(k + 1)}
    deg, s, bad, hit, _ = profile(rows, 61, 10)
    require((deg, s, bad, hit) == ((7, 8), 14051397, 0, None), "71-site control")
    print(f"71-site control length={s} rank=71 degrees={deg} bad={bad} SAT=UNSAT")
    # Check the integer identity removing any group of three quintuple rows.
    for x in range(32):
        error = sum(
            (-1) ** (5 - r.bit_count()) * ((x & r).bit_count() % 2)
            for r in range(1, 32)
        )
        require(error == 16 * int(x == 31) and 3 * error % 24 == 0, "CRT elimination")
    # Verify the small inequalities behind the two symmetry exclusions.
    for t in range(41):
        require(
            (2 * comb(2 * t, 2) - 2 * t) % 8 == 0 and comb(2 * t, 3) % 2 == 0,
            "paired digits",
        )
    for m in (21, 22, 23):
        limit = 24 - m
        require(limit + (m - 2 * limit) // 3 >= 8, "short groups")
        for r in range(limit):
            remaining = m - 2 * r
            need = 3 * (7 - r)
            extra = r + int(remaining < need + 2)
            require(remaining >= need and 8 + 4 * extra < 81 - 3 * m, "fixed sites")
    for values in itertools.product(range(3), repeat=5):
        require(
            any(sum(triple) % 3 == 0 for triple in itertools.combinations(values, 3)),
            "triple lemma",
        )
    print("CRT identity, paired digits and order-three bounds passed")
    # Check the parallel masks against scalar evaluation.
    repairs = Repairs(9)
    for _ in range(20):
        base = rng.randrange(24)
        changes = [rng.randrange(24) for _ in range(9)]
        old = repairs.live
        repairs.refine(base, changes, False)
        expected = sum(
            1 << u
            for u in range(512)
            if (old >> u) & 1 and (base + sum(changes[k] for k in bits(u))) % 24
        )
        require(repairs.live == expected, "repair masks")


def anchored_check():
    source = Path(__file__).with_name("anchored.cpp")
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "anchored"
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", source, "-o", binary],
            timeout=30,
            check=True,
        )
        print(subprocess.check_output([binary], text=True, timeout=30).strip())


if __name__ == "__main__":
    signal.alarm(30)
    controls()
    lift()
    for covered in [True, False]:
        for split in [True, False]:
            signal.alarm(60)
            geometry_run(split, covered)
    signal.alarm(0)
    anchored_check()
