"""Run from any directory with python -B reproduce.py. Requires python-sat."""

import concurrent.futures
import itertools
import os
import random
import signal
import subprocess
import tempfile
from math import comb
from pathlib import Path

from explore import brute, gray, probe
from sat_orbits import solve_grid, split_check
from verify import (
    clique_calibration,
    expand_dual,
    macwilliams,
    orbit_dual,
    require,
    symmetric,
)

HERE = Path(__file__).resolve().parent


def execute(*args, timeout=12):
    return subprocess.check_output(
        list(map(str, args)), text=True, timeout=timeout
    ).strip()


def controls(d):
    rng = random.Random(20261220)
    for n in range(4, 15):
        for r in (0, 5, 13):
            rows = [1 << i for i in range(n)]
            for _ in range(r):
                rows.append(
                    sum(1 << j for j in rng.sample(range(n), rng.randrange(1, 5)))
                )
            rng.shuffle(rows)
            require(
                gray(d / "dual", n, rows, 4) == brute(d / "brute", n, rows),
                "dual control",
            )
    for n, mult in [(5, (1, 1, 1, 1)), (6, (0, 1, 1)), (7, (2, 1))]:
        rows = [
            sum(1 << j for j in indices)
            for k, c in enumerate(mult, 1)
            for indices in itertools.combinations(range(n), k)
            for _ in range(c)
        ]
        s, terms = orbit_dual(n, mult)
        A = macwilliams(expand_dual(terms, n), s, s - n)
        require(A == brute(d / "brute", n, rows), "expanded polynomial")
        require(A == split_check(n, 24, mult)[0], "split counts")
    for data in ["2 2 1\n1 0\n1 0\n", "2 2 1\n1 0\n2 0 1\n"]:
        result = subprocess.run(
            [d / "dual"],
            check=False,
            input=data,
            text=True,
            capture_output=True,
            timeout=3,
        )
        require(result.returncode != 0, "invalid matrix accepted")
    require(split_check(25, 24, (1,))[1] is not None, "missing SAT counterexample")
    print(
        "controls: 33 full histograms, 3 symbolic expansions, 3 negative checks passed"
    )


def calibrate(d, m, sizes):
    n = sum(sizes)
    rec = execute(d / "search", m, n, 0).split()
    require(list(map(int, rec[5:])) == [sizes[0], 1, 1, 1, 1, 0], "clique search")
    rows, A = clique_calibration(m, sizes)
    require(
        int(rec[4]) == len(rows) and brute(d / "brute", n, rows) == A, "calibration"
    )
    a, b = sizes
    residues = {
        (i, j): (i * (a + 1 - i) + j * (b + 1 - j)) % m
        for i in range(a + 1)
        for j in range(b + 1)
    }
    require(solve_grid(a, b, m, residues) is None, "clique SAT")
    print("brute matched", 1 << n, "messages, SAT=UNSAT")


def orbit(d, m, n, w):
    rec = execute(d / "search", m, n, w).split()
    if rec[-1] == "none":
        require(int(rec[3]) == m**w, "incomplete negative search")
        print(f"M={m} N={n} w={w} no symmetric solution in {rec[3]} tuples")
        return False
    mult = tuple(map(int, rec[6 : 6 + w]))
    s, A = symmetric(n, m, w, mult)
    split, hit = split_check(n, m, mult)
    require(A == split and hit is None and int(rec[4]) == s, "split SAT check")
    if m == 24 and w == 5:
        # Check the actual degrees of q and b via Boolean Möbius inversion.
        spectrum = []
        for t in range(n + 1):
            weight = sum(
                c * sum(comb(t, i) * comb(n - t, j - i) for i in range(1, j + 1, 2))
                for j, c in enumerate(mult, 1)
            )
            spectrum.append((int(weight % 8 != 0), weight**2 % 3))
        for idx, prime in enumerate([2, 3]):
            coeffs = [
                sum(
                    (-1) ** (k - t) * comb(k, t) * spectrum[t][idx]
                    for t in range(k + 1)
                )
                % prime
                for k in range(n + 1)
            ]
            require(
                max(k for k, c in enumerate(coeffs) if c) == [7, 8][idx],
                "relaxed degree",
            )
        print(f"M=24 N={n} width-five actual degrees 7 and 8")
    print(f"M={m} N={n} w={w} mult={mult} s={s} r={s - n} rank={n} bad=0 SAT=UNSAT")
    return True


def triple_scan(d):
    # Positive controls, including absent / truncated degree terms.
    for sizes in ((21, 21, 21), (1, 1, 61), (1, 25, 37)):
        require(
            execute(d / "three", *sizes).endswith("survives"), "three-block control"
        )
    cases = [
        (a, b, 64 - a - b) for a in range(1, 22) for b in range(a, (64 - a) // 2 + 1)
    ]

    def test(sizes):
        rec = execute(d / "three", *sizes, timeout=30).split()
        require(tuple(map(int, rec[:3])) == sizes and rec[-1] == "excluded", str(rec))
        return tuple(map(int, rec[3:5]))

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        counts = list(pool.map(test, cases))
    print(
        "N=64 three-block excluded",
        len(cases),
        "splits, joined and zero-cell passes:",
        *map(sum, zip(*counts)),
    )


def bounds():
    def V(length):
        return 1 + length + comb(length, 2)

    counts = {a: V(a) * V(51 - a) for a in range(6, 52, 12)}
    require(max(counts.values()) < 1 << 17, "short code bound")
    print("paired cap at length 51:", counts, "<", 1 << 17)
    for t in range(23):
        require(
            32 * sum(comb(t, j) for j in range(t + 1) if 2 * j > t + 9) < 1 << t,
            "tail bound",
        )
    print("five-equation discrepancy tails passed")
    # Check the ballot-basis interpolation matrices used in the proof.
    for p, deg in [(2, 7), (3, 8)]:
        stride = 9 if p == 2 else 8
        for j in range(1 if p == 2 else 2, deg + 1):
            layers = [t for t in range(stride, 65, stride) if j <= t <= 64 - j]
            size = deg - j + 1
            require(len(layers) >= size, "missing layers")
            a = [[comb(t - j, k) % p for k in range(size)] for t in layers[:size]]
            for k in range(size):
                pivot = next(i for i in range(k, size) if a[i][k])
                a[k], a[pivot] = a[pivot], a[k]
                for i in range(k + 1, size):
                    a[i] = [(x * a[k][k] - y * a[i][k]) % p for x, y in zip(a[i], a[k])]
    print("binary and ternary slice interpolation passed")
    for n, mult, weight in [(64, (3, 1, 0, 1), 192), (65, (5, 1, 2, 1), 125376)]:
        s, D = orbit_dual(n, mult)
        A, hit = split_check(n, 24, mult)
        require(
            {q: c for (p, q), c in D.items()} == A and hit and sum(hit) == 64,
            "missed layer",
        )
        require(
            {k: v for k, v in A.items() if k and k % 24 == 0} == {weight: comb(n, 64)},
            "wrong defect",
        )
        print(f"N={n} s={s} closest symmetric defect A{weight}={A[weight]}")
        # Any correction depending on at most k bits is constant when
        # those bits are fixed. Test all possible outside weights.
        k, first = (29, 8) if n == 64 else (15, 0)
        residues = [
            sum(
                c * sum(comb(t, i) * comb(n - t, j - i) for i in range(1, j + 1, 2))
                for j, c in enumerate(mult, 1)
            )
            % 24
            for t in range(n + 1)
        ]
        for i in range(max(first, 1), first + 5):
            missed = set(range(24)) - set(residues[i : i + n - k + 1])
            require(all(r % 3 == 0 for r in missed), "repair test")
        print(
            f"N={n} forced ternary agreement for repairs on {k} bits, layers {first}..{first + 4}"
        )


def cyclic_controls(d):
    # The shift by 13 acts in order-five cycles on the 65 coordinates.
    n = 65
    unit = [1 << j for j in range(n)]
    extra = [sum(unit[(i + j) % n] for j in (0, 1, 3, 6)) for i in range(n)]
    qc = unit + [extra[13 * i + j] for i in range(5) for j in range(5)]
    A = gray(d / "dual", n, qc, 4)
    require(A[24] > 0, "QC control")
    print(f"N=65 r=25 order-five quasi-cyclic A24={A[24]}")
    rows = unit + extra
    for j in range(1, n + 1):
        x = (1 << j) - 1
        weight = sum((x & row).bit_count() % 2 for row in rows)
        if weight % 24 == 0:
            print(f"N=65 r=65 full double circulant prefix={j} weight={weight}")
            return
    raise ValueError("expected a cyclic counterexample")


def main():
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        for name in ["search", "brute", "dual", "blocks", "three"]:
            subprocess.run(
                [
                    os.environ.get("CXX", "c++"),
                    "-O3",
                    "-std=c++17",
                    "-pthread",
                    HERE / (name + ".cpp"),
                    "-o",
                    d / name,
                ],
                check=True,
                timeout=60,
            )
        signal.alarm(25)
        controls(d)
        for m, sizes in [(12, (5, 8)), (24, (5, 20))]:
            signal.alarm(25)
            calibrate(d, m, sizes)
        for m, n, w, r in [
            (12, 13, 3, 12),
            (24, 25, 4, 16),
            (24, 37, 4, 20),
            (24, 49, 4, 22),
            (24, 65, 4, 28),
        ]:
            signal.alarm(30)
            if n >= 37:
                require(orbit(d, m, n, w) == (n < 64), "ladder")
            probe(d / "dual", n, m, w, r)
        for m, w, top in [
            (12, 3, 27),
            (24, 3, 55),
            (24, 4, 63),
            (24, 5, 71),
            (48, 4, 127),
        ]:
            for n in (top, top + 1):
                signal.alarm(20)
                require(orbit(d, m, n, w) == (n == top), "boundary")
        for m, w in [(24, 5), (48, 4)]:
            signal.alarm(20)
            require(orbit(d, m, 65, w), "relaxed target")
        signal.alarm(30)
        require(execute(d / "blocks", 63).startswith("found"), "two-block control")
        for n in (64, 65):
            lines = execute(d / "blocks", n).splitlines()
            require(
                len(lines) == 32 and all(line.startswith("excluded") for line in lines),
                "two-block survivor",
            )
            print(f"N={n} two-block excluded all 32 splits")
        bounds()
        cyclic_controls(d)
        signal.alarm(180)
        triple_scan(d)
        signal.alarm(0)


if __name__ == "__main__":
    main()
