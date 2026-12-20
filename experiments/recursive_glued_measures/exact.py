"""Exact F3 origin degree, dual extraction, and an independent moment checker."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import subprocess

from core import popcount

ROOT = Path(__file__).resolve().parents[2]
INTERP = ROOT / ".lake" / "work" / "origin_interpolate"


def ensure_interpolator():
    if INTERP.exists():
        return
    INTERP.parent.mkdir(parents=True, exist_ok=True)
    src = ROOT / "experiments" / "origin_interpolate.cpp"
    subprocess.check_call(["g++", "-O3", "-std=c++17", str(src), "-o", str(INTERP)])


class Interpolator:
    def __init__(self):
        ensure_interpolator()
        self.proc = subprocess.Popen(
            [str(INTERP)],
            text=True,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
        )

    def solve(self, q):
        n = len(q).bit_length() - 1
        if n < 1 or n > 15 or q[0] != 0:
            raise ValueError("interpolator needs 1 <= N <= 15 and q(0)=0")
        self.proc.stdin.write(f"{n} {''.join(map(str, q))}\n")
        self.proc.stdin.flush()
        parts = self.proc.stdout.readline().split()
        degree = int(parts[0])
        separator = list(map(int, parts[1]))
        gate = list(map(int, parts[2]))
        return degree, separator, gate

    def close(self):
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait()


def dual_from_gate(gate):
    """mu(x) = (-1)^{wt(x)} g(x) over F3, the complementary dual."""
    mu = {}
    for x, value in enumerate(gate):
        if value % 3:
            sign = 1 if popcount(x) % 2 == 0 else 2
            mu[x] = (sign * value) % 3
    return mu


def zeta_moments(mu, n):
    """Moment of monomial T is the sum of mu on the supersets of T."""
    size = 1 << n
    moments = [0] * size
    for x, weight in mu.items():
        moments[x] = weight % 3
    for bit_index in range(n):
        bit = 1 << bit_index
        for x in range(size):
            if x & bit == 0:
                moments[x] = (moments[x] + moments[x | bit]) % 3
    return moments


def check_certificate(q, n, cutoff, mu):
    """Independent checker: origin, support in Z(q), all moments through cutoff."""
    if not mu or mu.get(0, 0) % 3 == 0:
        return False, "origin mass is zero"
    for x, weight in mu.items():
        if weight % 3 == 0:
            continue
        if x < 0 or x >= (1 << n):
            return False, f"point {x} outside the cube"
        if q[x] != 0:
            return False, f"support point {x} is not a zero of q"
        if weight % 3 not in (1, 2):
            return False, f"weight {weight} not in F3^*"
    moments = zeta_moments(mu, n)
    tested = 0
    for mask in range(1 << n):
        if popcount(mask) <= cutoff:
            tested += 1
            if moments[mask] % 3:
                return False, f"moment of monomial {mask} equals {moments[mask]}"
    expected = sum(1 for mask in range(1 << n) if popcount(mask) <= cutoff)
    if tested != expected:
        return False, "moment census incomplete"
    return True, f"checked {tested} moments"


def tamper_and_reject(q, n, cutoff, mu):
    """Three tampered witnesses must all be rejected."""
    reports = []
    origin = dict(mu)
    origin[0] = (origin.get(0, 0) + 1) % 3
    ok, msg = check_certificate(q, n, cutoff, origin)
    reports.append(("origin", (not ok), msg))

    moved = dict(mu)
    victim = next((x for x in range(1, 1 << n) if q[x] == 1), None)
    if victim is None:
        reports.append(("support", True, "no nonzero one of q"))
    else:
        moved[victim] = 1
        ok, msg = check_certificate(q, n, cutoff, moved)
        reports.append(("support", (not ok), msg))

    bumped = dict(mu)
    point = next(iter(mu))
    bumped[point] = (bumped[point] + 1) % 3
    ok, msg = check_certificate(q, n, cutoff, bumped)
    reports.append(("weight", (not ok), msg))
    return reports


def max_certified_cutoff(q, n, mu):
    best = -1
    for cutoff in range(n + 1):
        ok, _ = check_certificate(q, n, cutoff, mu)
        if ok:
            best = cutoff
        else:
            break
    return best


def combine_measures(atoms, coeffs):
    """F3 linear combination. Overlaps add in F3 and may cancel."""
    acc = defaultdict(int)
    for atom, coeff in zip(atoms, coeffs):
        coeff %= 3
        if coeff == 0:
            continue
        for x, weight in atom.items():
            acc[x] = (acc[x] + coeff * weight) % 3
    return {x: w for x, w in acc.items() if w % 3}


def _rref_kernel_vectors(matrix, ncols):
    rows = len(matrix)
    mat = [row[:] for row in matrix]
    pivots = [-1] * ncols
    rank = 0
    for col in range(ncols):
        pivot = None
        for i in range(rank, rows):
            if mat[i][col] % 3:
                pivot = i
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = 1 if mat[rank][col] == 1 else 2
        mat[rank] = [(inv * v) % 3 for v in mat[rank]]
        for i in range(rows):
            if i != rank and mat[i][col] % 3:
                factor = mat[i][col]
                mat[i] = [(mat[i][j] - factor * mat[rank][j]) % 3 for j in range(ncols)]
        pivots[col] = rank
        rank += 1
        if rank == rows:
            break
    free = [c for c in range(ncols) if pivots[c] < 0]
    return mat, pivots, free


def _realize(mat, pivots, free, values, ncols):
    lam = [0] * ncols
    for col, value in zip(free, values):
        lam[col] = value % 3
    for col in range(ncols - 1, -1, -1):
        if pivots[col] >= 0:
            row = pivots[col]
            total = 0
            for j in range(col + 1, ncols):
                total = (total + mat[row][j] * lam[j]) % 3
            lam[col] = (-total) % 3
    return lam


def best_combination(q, n, atoms, cutoff_max, free_enum_limit=8):
    """Largest cutoff whose F3 span of atoms contains a certificate.

    Moments are combined with exact F3 coefficients. Support overlap is
    handled by the same combination, never by a raw union.
    """
    if not atoms:
        return -1, None, None
    moment_rows = [zeta_moments(atom, n) for atom in atoms]
    best_cutoff = -1
    best_mu = None
    best_lam = None
    ncols = len(atoms)
    origin = [atom.get(0, 0) % 3 for atom in atoms]
    for cutoff in range(cutoff_max + 1):
        masks = [mask for mask in range(1 << n) if popcount(mask) <= cutoff]
        matrix = [[moment_rows[j][mask] for j in range(ncols)] for mask in masks]
        mat, pivots, free = _rref_kernel_vectors(matrix, ncols)
        found = None
        candidates = []
        if not free:
            candidates.append(_realize(mat, pivots, free, [], ncols))
        elif len(free) <= free_enum_limit:
            for values in product(range(3), repeat=len(free)):
                if all(v == 0 for v in values):
                    continue
                candidates.append(_realize(mat, pivots, free, values, ncols))
        else:
            for i in range(len(free)):
                values = [0] * len(free)
                values[i] = 1
                candidates.append(_realize(mat, pivots, free, values, ncols))
            for scale in range(1, 12):
                values = [(scale * (i + 3)) % 3 for i in range(len(free))]
                if any(values):
                    candidates.append(_realize(mat, pivots, free, values, ncols))
        for lam in candidates:
            mass = sum(origin[j] * lam[j] for j in range(ncols)) % 3
            if mass == 0:
                continue
            mu = combine_measures(atoms, lam)
            ok, _ = check_certificate(q, n, cutoff, mu)
            if ok:
                found = (lam, mu)
                break
        if found is None:
            break
        best_lam, best_mu = found
        best_cutoff = cutoff
    return best_cutoff, best_mu, best_lam


def f2_parity_measure(points):
    """Weight 1 on an F2 set. This is not an F3 dual unless moments say so."""
    return {x: 1 for x in points}
