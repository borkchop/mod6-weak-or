"""Fano and (d+1)-shift polarization, and the F3 gate degree of a derivative.

gamma(Q) is the least t such that some degree-t polynomial F2^M -> F3 is
nonzero at 0 and vanishes on {Q = 1}. The cubic step in CubicShift.lean
needs one shift in every additive triple to satisfy gamma(D_a g) <= G(M),
where G(M) = M - 2*floor(M/4). A uniform bound gamma <= ceil(M/2) is false.

Run from the repository root:
  python3 -B experiments/shift_polarization.py
"""
import sys
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parent))

from cubic_design import masks, transform
from word_search import kernel


def mobius_coeffs(truth, p=2):
    return transform(list(truth), p)


def eval_anf(coeff, x):
    s = 0
    m = 1
    while m <= x or m == 1:
        if m & x == m and m < len(coeff) and coeff[m]:
            s ^= coeff[m]
        m <<= 1
        if m == 0 or m >= len(coeff):
            break
    # fallback linear scan, coeff indexed by mask
    return s


def eval_mask(coeff, x):
    s = 0
    for m, c in enumerate(coeff):
        if c and m & x == m:
            s ^= 1
    return s


def gamma_at_most(bad, M, t):
    """True iff some degree-t F3 polynomial is 1 at 0 and 0 on bad."""
    if any(x == 0 for x in bad):
        return False
    if not bad:
        return True
    cols = masks(M, t)[1:]
    rows = [[1 if m & x == m else 0 for m in cols] for x in bad]
    return solvable(rows, [2] * len(bad))


def gamma(bad, M):
    """Least t with a degree-t F3 polynomial, value 1 at 0, value 0 on bad."""
    if any(x == 0 for x in bad):
        return None
    if not bad:
        return 0
    lo, hi = 0, M
    while lo < hi:
        mid = (lo + hi) // 2
        if gamma_at_most(bad, M, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def solvable(rows, rhs):
    """Gaussian elimination over F3. rows are lists of 0/1, rhs entries in F3."""
    if not rows:
        return True
    a = [r[:] + [y % 3] for r, y in zip(rows, rhs)]
    n = len(a)
    m = len(a[0]) - 1
    rank = 0
    for col in range(m):
        piv = None
        for i in range(rank, n):
            if a[i][col]:
                piv = i
                break
        if piv is None:
            continue
        a[rank], a[piv] = a[piv], a[rank]
        inv = a[rank][col]  # 1 or 2; inverse is itself in F3
        if inv == 2:
            a[rank] = [(2 * v) % 3 for v in a[rank]]
        for i in range(n):
            if i != rank and a[i][col]:
                factor = a[i][col]
                a[i] = [(a[i][j] - factor * a[rank][j]) % 3 for j in range(m + 1)]
        rank += 1
        if rank == n:
            break
    for i in range(rank, n):
        if a[i][m]:
            return False
    return True


def derivative_truth(g, a, M):
    """D_a g (x) = g(x+a) + g(x) + g(a), truth table as a list of 0/1."""
    n = 1 << M
    ga = g[a]
    return [g[x ^ a] ^ g[x] ^ ga for x in range(n)]


def e123_truth(M):
    return [0 if x.bit_count() % 4 == 0 else 1 for x in range(1 << M)]


def random_poly(M, d, rng):
    coeff = [0] * (1 << M)
    for m in masks(M, d)[1:]:
        coeff[m] = rng.randrange(2)
    truth = transform(coeff, 2, True)
    return coeff, truth


def minimal_cubics(M, rng, trials):
    out = []
    for _ in range(trials):
        coeff, truth = random_poly(M, 3, rng)
        if truth[0] != 0:
            # force zero constant by adding the constant — ANF constant is coeff[0]
            continue
        dim = kernel(truth, M, 3)[1]
        if dim == 1:
            out.append(truth)
    return out


def weight_var(truth):
    coeff = transform(truth, 2)
    supp = 0
    for m, c in enumerate(coeff):
        if c:
            supp |= m
    return supp.bit_count()


def weight_quad_monomials(truth):
    coeff = transform(truth, 2)
    return sum(1 for m, c in enumerate(coeff) if c and m.bit_count() == 2)


def weight_lin(truth):
    coeff = transform(truth, 2)
    supp = 0
    for m, c in enumerate(coeff):
        if c and m.bit_count() == 1:
            supp |= m
    return supp.bit_count()


def random_flat(M, r, rng):
    """Injective linear images of F2^r, returned as the 2^r vectors."""
    cols = []
    used = {0}
    while len(cols) < r:
        v = rng.randrange(1 << M)
        span = {0}
        # accept if independent: not in current span
        cur = [0]
        for c in cols:
            cur += [x ^ c for x in cur]
        if v not in cur and v != 0:
            cols.append(v)
    pts = [0]
    for c in cols:
        pts += [x ^ c for x in pts]
    return pts


def summarize(name, values):
    if not values:
        return f"{name}: none"
    return (f"{name}: n={len(values)} min={min(values)} "
            f"max={max(values)} avg={sum(values)/len(values):.2f}")


def gate_budget(M):
    return M - 2 * (M // 4)


def exceeds(truth, a, M, bound):
    D = derivative_truth(truth, a, M)
    bad = [x for x, y in enumerate(D) if y]
    return not gamma_at_most(bad, M, bound)


def x0_e2(M):
    """x0 * e2(x1..x_{M-1}). Cubic, with D_{e0} = e2 on the last M-1 bits."""
    coeff = [0] * (1 << M)
    for m in masks(M - 1, 2):
        if m.bit_count() == 2:
            coeff[(m << 1) | 1] = 1
    return transform(coeff, 2, True)


def expensive_set(truth, M, bound, dirs):
    return {a for a in dirs if exceeds(truth, a, M, bound)}


def triple_failures(exp):
    bad = 0
    checked = 0
    for a in exp:
        for b in exp:
            if a < b and (a ^ b) in exp:
                bad += 1
            if a < b:
                checked += 1
    return bad, checked


def main():
    rng = Random(20261218)
    lines = ["section\tM\tfamily\tstat\tvalue"]

    def log(s):
        print(s, flush=True)
        lines.append(s)

    for M in (6, 7, 8):
        G = gate_budget(M)
        families = {
            "e1+e2+e3": [e123_truth(M)],
            "x0*e2": [x0_e2(M)],
        }
        rand = []
        for _ in range(4):
            _, truth = random_poly(M, 3, rng)
            if truth[0] == 0:
                rand.append(truth)
        families["random-cubic"] = rand
        if M <= 7:
            families["minimal-cubic"] = minimal_cubics(M, rng, 8)
        dirs = list(range(1, 1 << M))
        for fam, truths in families.items():
            if not truths:
                log(f"gate\t{M}\t{fam}\tsample\tnone")
                continue
            over = 0
            total = 0
            triple_bad = 0
            for truth in truths:
                exp = expensive_set(truth, M, G, dirs)
                over += len(exp)
                total += len(dirs)
                triple_bad += triple_failures(exp)[0]
            log(f"gate\t{M}\t{fam}\tover_budget/dirs/bad_triples\t{over}/{total}/{triple_bad}")
            log(f"gate\t{M}\t{fam}\tbudget\t{G}")

    Path(__file__).with_suffix(".tsv").write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
