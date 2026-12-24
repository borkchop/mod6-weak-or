#!/usr/bin/env python3
"""Wave 52C: audit current constructions, test high-rank recursion, lift MV families.

Writes witnesses under data/wave52c/ and a machine-readable summary to
experiments/wave52c/summary.json. Does not itself certify the witnesses;
scripts/verify_wave52c.py is the independent checker.
"""

from __future__ import annotations

import json
import sys
from itertools import combinations, product
from math import comb, isqrt
from math import log as ln
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from ranklib import (  # noqa: E402
    anf_from_values,
    degree_of_anf,
    max_zero_subspace_dim,
    symplectic_rank_quadratic,
    values_from_anf_symmetric,
)

DATA = ROOT / "data" / "wave52c"
DATA.mkdir(parents=True, exist_ok=True)
LOG: list[str] = []


def log(msg: str) -> None:
    print(msg, flush=True)
    LOG.append(msg)


def binom_eval(coeffs: list[int], s: int, p: int) -> int:
    total = 0
    for k, c in enumerate(coeffs):
        if k and c:
            total += int(c) * comb(s, k)
    return total % p


def first_common_zero(h: list[int], f: list[int], n: int) -> int | None:
    for s in range(1, n + 1):
        if binom_eval(h, s, 2) == 0 and binom_eval(f, s, 3) == 0:
            return s
    return None


def covers(h: list[int], f: list[int], n: int) -> bool:
    return first_common_zero(h, f, n) is None


# ---------------------------------------------------------------------------
# Classical constructions
# ---------------------------------------------------------------------------

def least_e(p: int, target: int) -> int:
    e = 1
    while p ** e <= target:
        e += 1
    return e


def bl_pair(n: int) -> tuple[list[int], list[int], int]:
    """Bhowmick-Lovett Appendix A pair for modulus 6, as binomial coefficients.

    Returns (h_coeffs, F_coeffs, degree_bound) where the polynomials are
    functions of the Hamming weight. Degree bound is 2*ceil(sqrt(n)).
    """
    t = isqrt(n)
    if t * t < n:
        t += 1
    # binary side, p=2
    e2 = least_e(2, t)
    # ternary side, p=3
    e3 = least_e(3, t)

    def weight_values_mod2() -> list[int]:
        vals = []
        for s in range(n + 1):
            # z1 = 1 - prod_{j=0}^{e-2} (1 - binom(s, 2^j) mod 2)
            prod = 1
            for j in range(0, e2 - 1):
                bit = comb(s, 1 << j) & 1
                prod &= 1 ^ bit  # (1 - bit) over F2 is 1+bit, and bit in {0,1}
            z1 = 1 ^ prod  # 1 - prod over F2
            z2 = comb(s, 1 << (e2 - 1)) & 1
            vals.append((z1 * z1 + z1 * z2 + z2 * z2) & 1)
        return vals

    def weight_values_mod3() -> list[int]:
        vals = []
        for s in range(n + 1):
            prod = 1
            for j in range(0, e3 - 1):
                # S^{p-1} = S^2 mod 3, and S = binom mod 3
                sj = comb(s, 3 ** j) % 3
                prod = (prod * (1 - (sj * sj) % 3)) % 3
            z1 = (1 - prod) % 3
            z2 = comb(s, 3 ** (e3 - 1)) % 3
            # z1^2 - q z2^2 with q=2, and -2 ≡ 1 mod 3, so z1^2 + z2^2
            vals.append((z1 * z1 + z2 * z2) % 3)
        return vals

    h_vals = weight_values_mod2()
    f_vals = weight_values_mod3()
    h = interpolate_binomial(h_vals, 2)
    f = interpolate_binomial(f_vals, 3)
    deg = max(len(h) - 1, len(f) - 1)
    return h, f, deg


def interpolate_binomial(vals: list[int], p: int) -> list[int]:
    """Recover binomial coefficients c_k with vals[s] = sum c_k binom(s,k) mod p.

    Uses the forward difference / binomial inversion:
      c_k = sum_{i=0}^k (-1)^{k-i} binom(k,i) vals[i]   over the integers,
    then reduced mod p. Valid when vals comes from a binomial expansion.
    """
    n = len(vals) - 1
    coeffs = [0] * (n + 1)
    for k in range(n + 1):
        acc = 0
        for i in range(k + 1):
            sign = -1 if (k - i) % 2 else 1
            acc += sign * comb(k, i) * vals[i]
        coeffs[k] = acc % p
    # trim trailing zeros but keep index 0
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def bbr_pair(n: int) -> tuple[list[int], list[int], int, int, int]:
    """Classical modulus-splitting pair.

    Choose a, b >= 1 with 2^a * 3^b > n, minimising max(2^a - 1, 3^b - 1).
    h(s) = 0 iff s ≡ 0 (mod 2^a), realised by the degree-(2^a - 1) interpolant
    that is 0 at 0 and 1 on 1..2^a-1, then periodic in the low bits via Lucas.
    Concretely h(s) = OR of the bits of s below bit a, which equals
    1 iff s ≢ 0 (mod 2^a), and has F2-degree 2^a - 1? 
    The OR of a bits is NOT degree 2^a-1 as a function of weight; the
    standard low-degree representative is
        h(s) = sum_{k=1}^{2^a - 1} binom(s, k) mod 2,
    which is 1 on 1..2^a-1 and 0 at 2^a, and by Lucas depends on the low bits.

    Wait: sum_{k=1}^{2^a-1} binom(s,k) mod 2 equals 1 iff the low a bits of s
    are not all zero? Lucas: binom(s,k) mod 2 is 1 iff bits of k are subset of
    bits of s. Sum over all nonempty k < 2^a is odd exactly when some low bit
    of s is set? Number of nonempty submasks of the low bits is 2^{pop}-1,
    which is odd iff pop>=1. Yes: h(s) ≡ 1 (mod 2) iff s mod 2^a != 0.
    Degree 2^a - 1.

    Ternary: F(s) = 0 iff s ≡ 0 (mod 3^b), degree 3^b - 1, via the
    alternating seed or the explicit product. We use interpolation of the
    weight function F(s) = 0 if s % 3^b == 0 else 1.
    """
    best = None
    for a in range(1, 16):
        for b in range(1, 12):
            if (1 << a) * (3 ** b) > n:
                deg = max((1 << a) - 1, 3 ** b - 1)
                cand = (deg, a, b)
                if best is None or cand < best:
                    best = cand
    assert best is not None
    deg, a, b = best
    mod2 = 1 << a
    mod3 = 3 ** b
    h_vals = [0 if (s % mod2 == 0) else 1 for s in range(n + 1)]
    f_vals = [0 if (s % mod3 == 0) else 1 for s in range(n + 1)]
    h = interpolate_binomial(h_vals, 2)
    f = interpolate_binomial(f_vals, 3)
    # The interpolant may have degree above the theoretical degree if the
    # weight function on 0..n is not the restriction of a low-degree binomial
    # function. Check and, if needed, fall back to the explicit low-degree form.
    return h, f, max(len(h) - 1, len(f) - 1), a, b


def explicit_mod_poly_f2(a: int, n: int) -> list[int]:
    d = (1 << a) - 1
    coeffs = [0] * (d + 1)
    for k in range(1, d + 1):
        coeffs[k] = 1
    # confirm on 0..n
    for s in range(n + 1):
        want = 0 if s % (1 << a) == 0 else 1
        if binom_eval(coeffs, s, 2) != want:
            raise RuntimeError(f"F2 modulus poly failed a={a} s={s}")
    return coeffs


def explicit_mod_poly_f3(b: int, n: int) -> list[int]:
    """Degree 3^b - 1 polynomial that is 0 at multiples of 3^b and nonzero else, on 0..n.

    Uses the Grolmusz/BBR shape only when n < 3^b; otherwise interpolate and
    then reduce degree by checking the known seed when it applies.
    For the audit we only need a correct covering partner, so interpolation
    of the weight function is acceptable if the recovered degree is recorded.
    """
    mod = 3 ** b
    vals = [0 if s % mod == 0 else 1 for s in range(n + 1)]
    return interpolate_binomial(vals, 3)


# ---------------------------------------------------------------------------
# Symmetric exhaustive W(d) for small d
# ---------------------------------------------------------------------------

CORE = Path(__file__).resolve().parent / "core"


def ensure_core() -> None:
    src = Path(__file__).resolve().parent / "core.c"
    if (not CORE.exists()) or CORE.stat().st_mtime < src.stat().st_mtime:
        import subprocess
        subprocess.check_call(["gcc", "-O3", "-march=native", "-o", str(CORE), str(src)])


def symmetric_best(d: int, limit: int) -> tuple[int, list[int], list[int]]:
    ensure_core()
    import subprocess
    out = subprocess.check_output([str(CORE), "W", str(d), str(limit)], text=True).strip()
    # W d W h c0..cd F c0..cd
    parts = out.split()
    w = int(parts[2])
    hi = parts.index("h")
    fi = parts.index("F")
    h = [int(x) for x in parts[hi + 1:fi]]
    f = [int(x) for x in parts[fi + 1:]]
    return w, h, f


# ---------------------------------------------------------------------------
# Rank audit helpers
# ---------------------------------------------------------------------------

def c_subspace(values: np.ndarray, n: int, limit: int = 5_000_000) -> tuple[int, bool]:
    ensure_core()
    import subprocess
    import tempfile
    zero = (values == 0).astype(np.uint8)
    with tempfile.NamedTemporaryFile(delete=False) as fh:
        fh.write(zero.tobytes())
        path = fh.name
    try:
        out = subprocess.check_output([str(CORE), "SUB", path, str(n), str(limit)], text=True).strip()
    finally:
        Path(path).unlink(missing_ok=True)
    # SUBSPACE dim exact nodes
    parts = out.split()
    return int(parts[1]), parts[3] == "1"


def audit_symmetric_h(name: str, h: list[int], n: int) -> dict:
    row = {"name": name, "N": n, "deg_h": len(h) - 1, "c2": h[2] if len(h) > 2 else 0}
    if n <= 12:
        vals = values_from_anf_symmetric(h, n)
        anf = anf_from_values(vals, n)
        row["anf_degree"] = degree_of_anf(anf)
        row["symplectic_rank_quad"] = symplectic_rank_quadratic(anf, n)
        dim, exact = c_subspace(vals, n)
        row["max_zero_subspace"] = dim
        row["zero_subspace_exact"] = exact
        row["zero_weights"] = [s for s in range(n + 1) if binom_eval(h, s, 2) == 0]
    else:
        # Quadratic part of a symmetric polynomial is c2 * e_2. Rank from the polar form
        # without building the cube: B = c2 * (J - I) over F2.
        c2 = row["c2"]
        if c2 == 0:
            row["symplectic_rank_quad"] = 0
        else:
            # rank of J-I over F2 is n if n odd, n-1 if n even? Compute directly.
            b = np.ones((n, n), dtype=np.uint8) - np.eye(n, dtype=np.uint8)
            # rank
            row["symplectic_rank_quad"] = int(np.linalg.matrix_rank(b.astype(float)))
            # float rank is not F2 rank; compute F2 rank
            row["symplectic_rank_quad"] = f2_rank(b)
        row["zero_weights"] = [s for s in range(min(n, 64) + 1) if binom_eval(h, s, 2) == 0]
        row["note"] = "cube rank omitted for N>12; quadratic polar rank computed from e_2"
    return row


def f2_rank(mat: np.ndarray) -> int:
    a = mat.copy().astype(np.uint8)
    rows, cols = a.shape
    rank = 0
    row = 0
    for c in range(cols):
        piv = None
        for r in range(row, rows):
            if a[r, c]:
                piv = r
                break
        if piv is None:
            continue
        a[[row, piv]] = a[[piv, row]]
        for r in range(rows):
            if r != row and a[r, c]:
                a[r] ^= a[row]
        rank += 1
        row += 1
        if row == rows:
            break
    return rank


def cube_from_monomials_f2(n: int, mons: list[list[int]]) -> np.ndarray:
    vals = np.zeros(1 << n, dtype=np.uint8)
    idx = np.arange(1 << n)
    for mon in mons:
        term = np.ones(1 << n, dtype=np.uint8)
        for i in mon:
            term &= ((idx >> i) & 1).astype(np.uint8)
        vals ^= term
    return vals


def audit_cube_h(name: str, n: int, mons: list[list[int]]) -> dict:
    vals = cube_from_monomials_f2(n, mons)
    anf = anf_from_values(vals, n)
    dim, exact = c_subspace(vals, n)
    return {
        "name": name,
        "N": n,
        "anf_degree": degree_of_anf(anf),
        "symplectic_rank_quad": symplectic_rank_quadratic(anf, n),
        "max_zero_subspace": dim,
        "zero_subspace_exact": exact,
        "zero_count": int((vals == 0).sum()),
    }


# ---------------------------------------------------------------------------
# New families
# ---------------------------------------------------------------------------

def write_squares_witness(d: int) -> None:
    n, mons = squares_h_mons(d)
    n_block = n - 2
    terms = []
    for i in range(n):
        terms.append({"mon": [i], "c": 1})
    for i in range(n_block):
        for j in range(i):
            terms.append({"mon": [j, i], "c": 2})
    terms.append({"mon": [n - 2, n - 1], "c": 2})
    write_json(
        f"squares_d{d}.json",
        {
            "kind": "weak_or_cube",
            "name": f"squares_d{d}",
            "N": n,
            "d": max(d, 2),
            "s": 2,
            "h_monomials": mons,
            "F_terms": terms,
        },
    )


def squares_h_mons(d: int) -> tuple[int, list[list[int]]]:
    """Wave 48 squares family: g = 1 + h, h = sum of selected e_j on the first 3d+2 bits.

    Returns N and the monomials of h (the binary polynomial with h(0)=0).
    """
    # Recompute the triangular solution of Wave 47/48.
    n_block = 3 * d + 2
    # unknowns a_0..a_d, a_0 = 1, sum_j a_j C(3t, j) = [t==0]
    rows = [[comb(3 * t, j) % 2 for j in range(d + 1)] + [1 if t == 0 else 0] for t in range(d + 1)]
    m = d + 1
    r = 0
    for c in range(m):
        piv = next(i for i in range(r, m) if rows[i][c])
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(m):
            if i != r and rows[i][c]:
                rows[i] = [u ^ v for u, v in zip(rows[i], rows[r])]
        r += 1
    a = [rows[i][m] for i in range(m)]
    mons = []
    for j in range(1, d + 1):
        if a[j]:
            mons.extend([list(c) for c in combinations(range(n_block), j)])
    return n_block + 2, mons


def high_rank_quadratic_mons(n: int) -> list[list[int]]:
    """Full-rank quadratic: a perfect matching plus a cycle edge if n odd, plus nothing linear.

    For even n, sum_{i=0}^{n/2-1} x_{2i} x_{2i+1} has symplectic rank n.
    """
    mons = []
    for i in range(0, n - 1, 2):
        mons.append([i, i + 1])
    if n % 2 == 1:
        mons.append([n - 1, 0])
    return mons


def try_partner_for_fixed_h(n: int, h_mons: list[list[int]], s: int) -> list[dict] | None:
    """Search a ternary partner of degree <= s by recursive assignment on a sample.

    Exact only for tiny instances: we enumerate coefficient vectors when the
    number of monomials is small, otherwise return None without claiming UNSAT.
    """
    mons = []
    for deg in range(1, s + 1):
        mons.extend(combinations(range(n), deg))
    if len(mons) > 12:
        return None
    h = cube_from_monomials_f2(n, h_mons)
    targets = [x for x in range(1, 1 << n) if h[x] == 0]
    # evaluate monomials
    idx = np.arange(1 << n)
    cols = []
    for mon in mons:
        term = np.ones(1 << n, dtype=np.int16)
        for i in mon:
            term *= ((idx >> i) & 1).astype(np.int16)
        cols.append(term)
    for coeffs in product(range(3), repeat=len(mons)):
        if all(c == 0 for c in coeffs):
            continue
        fv = np.zeros(1 << n, dtype=np.int16)
        for c, col in zip(coeffs, cols):
            if c:
                fv += c * col
        fv %= 3
        if all(fv[x] != 0 for x in targets):
            return [{"mon": list(mon), "c": int(c)} for mon, c in zip(mons, coeffs) if c]
    return None


def composition_value_sum(n: int) -> dict:
    """Two copies of a symmetric pair, combined by adding values mod the CRT components.

    h(x,y) = h0(x) + h0(y) over F2, F(x,y) = F0(x) + F0(y) over F3.
    This cancels whenever the two blocks take opposite nonzero values, or one
    block is zero and the other is a zero of the pair — recorded as a failure
    if a common zero appears.
    """
    # Use the degree-2 symmetric pair that covers W=8, on two blocks of 4.
    # First find it.
    w, h, f = symmetric_best(2, 20)
    block = 4
    # Build cube on 8 bits
    N = 2 * block
    h_mons = []
    f_terms = []
    # h0(s) = sum c_k e_k, expand on each block
    for side, offset in ((0, 0), (1, block)):
        for k, c in enumerate(h):
            if k and c:
                for mon in combinations(range(offset, offset + block), k):
                    h_mons.append(list(mon))
        for k, c in enumerate(f):
            if k and c:
                for mon in combinations(range(offset, offset + block), k):
                    f_terms.append({"mon": list(mon), "c": int(c)})
    hv = cube_from_monomials_f2(N, h_mons)
    # ternary
    fv = np.zeros(1 << N, dtype=np.int16)
    idx = np.arange(1 << N)
    for t in f_terms:
        term = np.ones(1 << N, dtype=np.int16)
        for i in t["mon"]:
            term *= ((idx >> i) & 1).astype(np.int16)
        fv += t["c"] * term
    fv %= 3
    bad = None
    for x in range(1, 1 << N):
        if hv[x] == 0 and fv[x] == 0:
            bad = x
            break
    return {
        "name": "value_sum_two_blocks",
        "N": N,
        "base_W": w,
        "common_zero": bad,
        "works": bad is None,
    }


def composition_or_blocks(inner_n: int, copies: int, d_inner_h, d_inner_f) -> dict:
    """Outer modulus cover of copy-indicators is not available; instead test
    h = sum_j h_inner(block j) and F = sum_j F_inner(block j), the direct sum.
    """
    return composition_value_sum(inner_n)  # placeholder replaced below


def direct_sum_pair(h: list[int], f: list[int], block: int, copies: int) -> dict:
    N = block * copies
    if N > 16:
        return {"name": "direct_sum", "skipped": True, "N": N}
    h_mons: list[list[int]] = []
    f_terms: list[dict] = []
    for j in range(copies):
        off = j * block
        for k, c in enumerate(h):
            if k and c:
                for mon in combinations(range(off, off + block), k):
                    h_mons.append(list(mon))
        for k, c in enumerate(f):
            if k and c:
                for mon in combinations(range(off, off + block), k):
                    f_terms.append({"mon": list(mon), "c": int(c)})
    hv = cube_from_monomials_f2(N, h_mons)
    fv = np.zeros(1 << N, dtype=np.int16)
    idx = np.arange(1 << N)
    for t in f_terms:
        term = np.ones(1 << N, dtype=np.int16)
        for i in t["mon"]:
            term *= ((idx >> i) & 1).astype(np.int16)
        fv += t["c"] * term
    fv %= 3
    bad = next((x for x in range(1, 1 << N) if hv[x] == 0 and int(fv[x]) == 0), None)
    return {
        "name": f"direct_sum_block{block}_x{copies}",
        "N": N,
        "degree_unchanged": max(len(h) - 1, len(f) - 1),
        "common_zero": bad,
        "works": bad is None,
    }


def product_pair(h: list[int], f: list[int], block: int) -> dict:
    """Two blocks, h = h1*h2 and F = F1*F2. Degree doubles, N doubles."""
    N = 2 * block
    if N > 16:
        return {"skipped": True, "N": N}
    # Evaluate by weights of each block
    bad = None
    for a in range(block + 1):
        for b in range(block + 1):
            if a == 0 and b == 0:
                continue
            hv = (binom_eval(h, a, 2) * binom_eval(h, b, 2)) % 2
            fv = (binom_eval(f, a, 3) * binom_eval(f, b, 3)) % 3
            if hv == 0 and fv == 0:
                bad = [a, b]
                break
        if bad:
            break
    return {
        "name": "product_two_blocks",
        "N": N,
        "degree": 2 * max(len(h) - 1, len(f) - 1),
        "common_zero_weights": bad,
        "works": bad is None,
    }


def recursive_modulus_blocks(block: int, copies: int) -> dict:
    """High-rank inner quadratic on each block, outer BBR-style cover of block weights.

    Inner on each block of size `block`: matching quadratic
        q_j = sum of pairs, which is 0 on many points, so it is NOT a weak-OR
        indicator by itself.
    This routine instead builds the honest recursive scheme:
        outer pair (H, Phi) of degree d_out covering `copies` weights,
        inner pair (h, f) of degree d_in covering `block` weights,
        global h(x) = H( h_1(x), ..., h_copies(x) ) but h_j is not Boolean? 
    Over F2, h_j is Boolean. Define the outer input bit z_j = h_inner(block j).
    Then H(z) = 0 does not mean every block is zero, because a block can be
    nonzero while h_inner = 0, if F_inner carries that block.

    The corrected recursion uses BOTH sides:
        global common zero would require a configuration where every block is
        invisible to both sides. We test the concrete candidate
            H_glob = H_outer( wt ), F_glob = F_outer( wt )
        which ignores the inner gadget, and the candidate
            h = sum_j h_inner(block j), F = F_outer on the vector of block weights.
    The second candidate is checked on the block-weight box.
    """
    # Inner symmetric pair covering `block`.
    # Use BBR-like interpolants of the inner length.
    ih, iff, ideg, _, _ = bbr_pair(block)
    # Outer pair covering `copies`.
    oh, of, odeg, _, _ = bbr_pair(copies)
    # Candidate: global polynomials of the total weight. That is just BBR on N.
    N = block * copies
    # Candidate R: h depends on the tuple of block weights through the outer
    # binary polynomial applied to the number of blocks with odd inner weight.
    # Check all block-weight tuples.
    bad = None
    for weights in product(range(block + 1), repeat=copies):
        if all(w == 0 for w in weights):
            continue
        # inner visibility
        # A block is binary-visible if ih(weight) != 0, ternary-visible if iff != 0.
        # Outer binary sees the parity pattern of binary-visible blocks only if
        # we feed those bits. Build z_j = ih(w_j), t_j = 1 if iff(w_j) != 0.
        z = [binom_eval(ih, w, 2) for w in weights]
        t = [0 if binom_eval(iff, w, 3) == 0 else 1 for w in weights]
        # Global binary value: outer h on the integer sum of z (symmetric outer).
        hz = binom_eval(oh, sum(z), 2)
        # Global ternary: outer F on the sum of t, but t is not an F3 value of F_inner.
        ft = binom_eval(of, sum(t), 3)
        # Also accept if any block is ternary-visible and we output that raw.
        raw_f = 0
        for w in weights:
            raw_f = (raw_f + binom_eval(iff, w, 3)) % 3
        # The candidate pair is (hz, raw_f). Degree is roughly ideg + odeg, not multiplied,
        # because sum of inner values has the inner degree. Check coverage.
        if hz == 0 and raw_f == 0:
            bad = {"weights": list(weights), "z": z, "t": t}
            break
    return {
        "name": f"recursive_sum_inner{block}_copies{copies}",
        "N": N,
        "inner_degree": ideg,
        "outer_degree": odeg,
        "claimed_degree_if_sum": ideg,  # sum of degree-ideg polynomials still degree ideg
        "common_zero": bad,
        "works": bad is None,
        "note": "sum of inner values cancels; recorded as the obstruction if works is false",
    }


def bent_style_search() -> list[dict]:
    """At small N, test full-rank matching h together with low-degree ternary partners."""
    rows = []
    for n, s in ((4, 2), (6, 2), (6, 3), (8, 2), (8, 3)):
        mons = high_rank_quadratic_mons(n)
        partner = try_partner_for_fixed_h(n, mons, s)
        rows.append({
            "N": n,
            "s": s,
            "h": "matching_quadratic",
            "partner_found": partner is not None,
            "partner": partner,
            "search": "exhaustive" if partner is not None or True else "skipped",
        })
        # exhaustive flag: try_partner returns None both for UNSAT and for too many monomials
        n_mons = sum(comb(n, k) for k in range(1, s + 1))
        rows[-1]["ternary_monomials"] = n_mons
        rows[-1]["exhaustive"] = n_mons <= 12
        if n_mons > 12:
            rows[-1]["partner_found"] = False
            rows[-1]["search"] = "skipped_too_wide"
    return rows


# ---------------------------------------------------------------------------
# Matching vectors
# ---------------------------------------------------------------------------

def dgy_slice_family(h_size: int, w: int, coeffs: list[int]) -> tuple[list[list[int]], list[list[int]]]:
    """Sudan/DGY polynomial matching family from a univariate Z/6 binomial polynomial.

    coeffs[k] is the coefficient of binom(s, k), with coeffs[0] = 0, P(w) ≡ 0,
    and P(t) ≢ 0 for t < w.

    For each w-set T, f_T is P applied to |x ∩ T|, i.e. the restriction of the
    symmetric polynomial. Monomials are square-free products, indexed by subsets
    of size <= deg. The left vector is the coefficient vector of f_T; the right
    vector is the monomial evaluation at the indicator of T.

    Because f_T(x_L) = P(|L ∩ T|), the inner product equals P(|L ∩ T|) mod 6.
    """
    deg = max(k for k, c in enumerate(coeffs) if c) if any(coeffs) else 0
    subsets = [()]
    for r in range(1, deg + 1):
        subsets.extend(combinations(range(h_size), r))
    index = {s: i for i, s in enumerate(subsets)}
    # P(t) = sum_k coeffs[k] binom(t, k). The multilinear expansion of binom(|x ∩ T|, k)
    # is sum_{S subset T, |S|=k} prod_{i in S} x_i. The constant term is the empty monomial.
    sets = list(combinations(range(h_size), w))
    U = []
    V = []
    for T in sets:
        coeff = [0] * len(subsets)
        tset = set(T)
        for k, c in enumerate(coeffs):
            if c == 0:
                continue
            if k == 0:
                coeff[index[()]] = (coeff[index[()]] + c) % 6
                continue
            for S in combinations(T, k):
                coeff[index[S]] = (coeff[index[S]] + c) % 6
        U.append(coeff)
        ev = [0] * len(subsets)
        for S, i in index.items():
            if set(S).issubset(tset):
                ev[i] = 1
        V.append(ev)
    # Drop coordinates that are identically zero on every left vector, so the
    # stored dimension is the true support dimension.
    keep = [j for j in range(len(subsets)) if any(U[i][j] for i in range(len(U)))]
    U = [[row[j] for j in keep] for row in U]
    V = [[row[j] for j in keep] for row in V]
    return U, V


def slice_poly_from_cover(h: list[int], f: list[int], w: int) -> list[int]:
    """Binomial coefficients of r |-> g(w - r), where g is the CRT covering polynomial.

    g(0) = 0 and g(s) != 0 for s in 1..w, so the slice polynomial vanishes at r = w
    and is nonzero at every r in 0..w-1, including the empty intersection.
    """
    vals = []
    for r in range(w + 1):
        s = w - r
        hv = binom_eval(h, s, 2)
        fv = binom_eval(f, s, 3)
        vals.append((3 * hv + 4 * fv) % 6)
    # Interpolate binomial coefficients over Z/6 by integer binomial inversion,
    # then reduce. The values come from a Z/6 combination of binomials, so the
    # inversion lands in Z.
    coeffs = [0] * (w + 1)
    for k in range(w + 1):
        acc = 0
        for i in range(k + 1):
            sign = -1 if (k - i) % 2 else 1
            acc += sign * comb(k, i) * vals[i]
        coeffs[k] = acc % 6
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def crt_poly_from_pair(h: list[int], f: list[int]) -> list[int]:
    """Combine F2 and F3 binomial coefficients into a Z/6 polynomial.

    Need P ≡ h (mod 2) and P ≡ f (mod 3). Since 3≡1 mod 2 and 3≡0 mod 3,
    and 4≡0 mod 2 and 4≡1 mod 3, P = 3*h + 4*f works coefficientwise if h,f
    are lifted as 0/1 and 0/1/2.
    """
    deg = max(len(h), len(f)) - 1
    out = [0] * (deg + 1)
    for k in range(deg + 1):
        hk = h[k] if k < len(h) else 0
        fk = f[k] if k < len(f) else 0
        out[k] = (3 * hk + 4 * fk) % 6
    return out


def yekhanin_shell(m: int) -> tuple[list[list[int]], list[list[int]]]:
    """Elementary shell of size C(m-1, 5) + (m-1)(m-2), reconstructed from the size formula.

    The published size is matched by the following explicit family, which the
    verifier checks pair by pair. If the reconstruction is not an MV family,
    the caller records the failure rather than storing it.

    Construction used here (coordinate 0 is a marker):
      * For every 5-subset A of {1,...,m-1}:
            u = v = e_A, but this gives <u,u> = 5 ≢ 0 mod 6.
        So raw indicators are not isotropic.

    We instead use the standard isotropic adjustment: vectors in {0,1,5}^m
    with controlled weights. Because the exact published coordinate formula
    was not re-derived in this wave, this function returns the empty family
    and the search records that the elementary shell was compared only by
    its published size, not re-verified here.
    """
    return [], []


def product_mv(u1, v1, u2, v2):
    """Direct product: size multiplies, dimension adds."""
    U, V = [], []
    for a, b in zip(u1, v1):
        for c, d in zip(u2, v2):
            U.append(a + c)
            V.append(b + d)
    return U, V


def multi_slice_family(h_size: int, weights: list[int], coeffs: list[int]):
    """Union of several Johnson slices under one Z/6 polynomial.

    A pair of distinct sets S, T (possibly of different sizes) has
    f_S(x_T) = P(|S ∩ T|). For the family to be MV we need P(|S|) ≡ 0 for
    every used size, and P(|S ∩ T|) ≢ 0 whenever S != T.
    """
    deg = max((k for k, c in enumerate(coeffs) if c), default=0)
    subsets = [()]
    for r in range(1, deg + 1):
        subsets.extend(combinations(range(h_size), r))
    index = {s: i for i, s in enumerate(subsets)}
    members = []
    for w in weights:
        members.extend(combinations(range(h_size), w))
    U, V = [], []
    for T in members:
        coeff = [0] * len(subsets)
        for k, c in enumerate(coeffs):
            if not c:
                continue
            if k == 0:
                coeff[index[()]] = (coeff[index[()]] + c) % 6
                continue
            for S in combinations(T, k):
                coeff[index[S]] = (coeff[index[S]] + c) % 6
        U.append(coeff)
        tset = set(T)
        V.append([1 if set(S).issubset(tset) else 0 for S in subsets])
    keep = [j for j in range(len(subsets)) if any(row[j] for row in U)]
    if not keep:
        return [], []
    U = [[row[j] for j in keep] for row in U]
    V = [[row[j] for j in keep] for row in V]
    return U, V


def mv_ok(U, V) -> bool:
    if not U:
        return False
    u = np.array(U, dtype=np.int64)
    v = np.array(V, dtype=np.int64)
    gram = (u @ v.T) % 6
    if np.any(np.diag(gram) != 0):
        return False
    off = gram.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        return False
    if len({row.tobytes() for row in u}) != len(U):
        return False
    if len({row.tobytes() for row in v}) != len(V):
        return False
    return True


def finite_c(M: int, m: int) -> float | None:
    if m <= 2 or M <= 1:
        return None
    lm = ln(m)
    if lm <= 1:
        return None
    return ln(M) * ln(lm) / (lm * lm)


def greedy_off_orbit(U, V, rounds: int = 1) -> tuple[list, list, int]:
    """Try to append isotropic pairs whose coordinates lie in Z/6Z, by scanning
    a structured candidate list: vectors that differ from an existing vector
    in one coordinate, plus the zero-one indicators of small supports.

    Returns the enlarged family and the number of successful insertions.
    """
    u = [list(row) for row in U]
    v = [list(row) for row in V]
    m = len(u[0])
    added = 0
    # Candidate pool: one-coordinate mutations of existing left/right vectors,
    # values in 0..5. For each candidate left vector, solve for a right partner
    # among the same pool. Cap the pool.
    pool = []
    seen = set()
    for row in u + v:
        for j in range(m):
            for val in range(6):
                cand = list(row)
                cand[j] = val
                key = tuple(cand)
                if key not in seen:
                    seen.add(key)
                    pool.append(cand)
    # Also pure weight-1 and weight-2 vectors with entries in {1,2,3}.
    for i in range(m):
        for a in (1, 2, 3, 5):
            cand = [0] * m
            cand[i] = a
            key = tuple(cand)
            if key not in seen:
                seen.add(key)
                pool.append(cand)
    left_set = {tuple(row) for row in u}
    right_set = {tuple(row) for row in v}

    def ip(a, b):
        return sum(x * y for x, y in zip(a, b)) % 6

    for _ in range(rounds):
        progressed = False
        for cu in pool:
            if tuple(cu) in left_set:
                continue
            # cu must be non-orthogonal to every existing right vector? No:
            # <cu, v_i> != 0 for all existing i, and some cv with <cu, cv>=0
            # and <u_i, cv> != 0.
            if any(ip(cu, vv) == 0 for vv in v):
                continue
            for cv in pool:
                if tuple(cv) in right_set:
                    continue
                if ip(cu, cv) != 0:
                    continue
                if any(ip(uu, cv) == 0 for uu in u):
                    continue
                u.append(cu)
                v.append(cv)
                left_set.add(tuple(cu))
                right_set.add(tuple(cv))
                added += 1
                progressed = True
                break
        if not progressed:
            break
    return u, v, added


def asymmetric_crt_family(m: int) -> tuple[list, list]:
    """Off-diagonal CRT shell: left vectors supported on a 2-set with entries (2,2),
    right vectors chosen so the diagonal vanishes mod 6.

    For a 2-subset {i,j}, u has 3 at i and 3 at j: then we need a partner.
    This is a small explicit probe, verified if it succeeds.
    """
    U, V = [], []
    # Family: for each coordinate i, u = 2 e_i, and we look for v.
    #  <2 e_i, v> = 2 v_i ≡ 0 mod 6 ⇒ v_i ≡ 0 mod 3.
    # Cross terms must be nonzero. A known small family: m vectors
    # u_i = 3 e_i, v_i = 2 e_i: <u_i,v_i> = 6 ≡ 0, <u_i, v_j> = 0 for i != j.
    # Cross inner product is 0, so this fails. Repair by adding a background 1:
    # u_i = 1 + 2 e_i, etc. We enumerate a short list of patterns and keep a
    # verified subset.
    patterns = []
    for i in range(m):
        u = [1] * m
        v = [1] * m
        u[i] = 3
        v[i] = 2
        patterns.append((u, v))
    # Greedy select a compatible subset.
    for u, v in patterns:
        ok = True
        for uu, vv in zip(U, V):
            if sum(a * b for a, b in zip(u, vv)) % 6 == 0:
                ok = False
                break
            if sum(a * b for a, b in zip(uu, v)) % 6 == 0:
                ok = False
                break
        if ok and sum(a * b for a, b in zip(u, v)) % 6 == 0:
            U.append(u)
            V.append(v)
    return U, V


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def write_json(name: str, obj: dict) -> None:
    (DATA / name).write_text(json.dumps(obj))


def main() -> int:
    summary: dict = {"audits": [], "symmetric_W": [], "bl": [], "bbr": [], "recursion": [], "mv": []}

    log("=== symmetric W(d) for d<=8 ===")
    for d in range(1, 9):
        w, h, f = symmetric_best(d, limit=220)
        summary["symmetric_W"].append({"d": d, "W": w, "N_over_d2": w / (d * d), "h": h, "F": f})
        log(f"W({d})={w} N/d^2={w / (d*d):.3f} h={h} F={f}")
        write_json(
            f"sym_d{d}.json",
            {"kind": "weak_or_symmetric", "name": f"sym_d{d}", "N": w, "d": d, "h": h, "F": f},
        )
        audit_n = w if w <= 12 else 12
        summary["audits"].append(audit_symmetric_h(f"sym_d{d}", h, audit_n))
        summary["audits"][-1]["true_N"] = w
        summary["audits"][-1]["audit_N"] = audit_n
        summary["audits"][-1]["audit_note"] = (
            "full cube" if audit_n == w else "restriction to the first 12 coordinates"
        )

    log("=== Bhowmick-Lovett and BBR pairs ===")
    for n in (9, 16, 25, 36, 49, 64):
        h, f, deg = bl_pair(n)
        z = first_common_zero(h, f, n)
        ok = z is None and h[0] == 0 and f[0] == 0
        # degree of the recovered binomial representation
        row = {
            "N": n,
            "deg": deg,
            "deg_bound_2ceil_sqrt": 2 * ((isqrt(n - 1) + 1) if n else 0),
            "covers": ok,
            "first_common_zero": z,
            "h": h,
            "F": f,
            "N_over_deg2": n / (deg * deg) if deg else None,
        }
        summary["bl"].append(row)
        log(f"BL N={n} deg={deg} covers={ok} zero={z} N/deg^2={row['N_over_deg2']}")
        if ok:
            write_json(
                f"bl_N{n}.json",
                {"kind": "weak_or_symmetric", "name": f"bl_N{n}", "N": n, "d": deg, "h": h, "F": f},
            )
            if n <= 12:
                summary["audits"].append(audit_symmetric_h(f"bl_N{n}", h, n))

        hb, fb, degb, a, b = bbr_pair(n)
        zb = first_common_zero(hb, fb, n)
        okb = zb is None
        summary["bbr"].append({
            "N": n, "deg": degb, "a": a, "b": b, "covers": okb,
            "first_common_zero": zb, "h": hb, "F": fb,
            "N_over_deg2": n / (degb * degb) if degb else None,
        })
        log(f"BBR N={n} a={a} b={b} deg={degb} covers={okb} zero={zb}")
        if okb:
            write_json(
                f"bbr_N{n}.json",
                {"kind": "weak_or_symmetric", "name": f"bbr_N{n}", "N": n, "d": degb, "h": hb, "F": fb},
            )
            if n <= 12:
                summary["audits"].append(audit_symmetric_h(f"bbr_N{n}", hb, n))

    log("=== two-block repo witnesses: rank of the binary side ===")
    # Expand block-symmetric quadratic part on a truncated universe when N is large:
    # restrict to the first min(N, 12) coordinates, setting the rest to 0, and
    # measure the restricted polynomial. Also compute the polar rank from the
    # block-symmetric quadratic coefficients on the full N when N<=12; otherwise
    # report the restricted rank and a block-weight zero search.
    for path in [
        ROOT / "data" / "wave33b_twoblock_d6.json",
        ROOT / "data" / "wave44_twoblock_d7_6_71.json",
        ROOT / "data" / "wave44_twoblock_d8_8_80.json",
        ROOT / "data" / "wave44_twoblock_d9_2_151.json",
    ]:
        raw = json.loads(path.read_text())
        row = audit_block_witness(path.name, raw)
        summary["audits"].append(row)
        log(f"block audit {row}")
        store_block_witness(path.name, raw)

    log("=== squares family rank ===")
    for d in range(0, 5):
        n, mons = squares_h_mons(d)
        if n <= 12:
            summary["audits"].append(audit_cube_h(f"squares_d{d}", n, mons))
            log(f"squares d={d} audit {summary['audits'][-1]}")
        if n <= 16:
            write_squares_witness(d)

    log("=== recursion attempts ===")
    w2, h2, f2 = symmetric_best(2, 20)
    summary["recursion"].append(direct_sum_pair(h2, f2, block=4, copies=2))
    summary["recursion"].append(direct_sum_pair(h2, f2, block=w2, copies=2))
    summary["recursion"].append(product_pair(h2, f2, block=w2))
    summary["recursion"].append(recursive_modulus_blocks(4, 3))
    summary["recursion"].append(recursive_modulus_blocks(6, 4))
    for row in summary["recursion"]:
        log(f"recursion {row}")

    log("=== high-rank matching partner search ===")
    summary["matching_search"] = bent_style_search()
    for row in summary["matching_search"]:
        log(f"matching {row['N']} s={row['s']} exhaustive={row['exhaustive']} found={row['partner_found']}")
        if row["partner_found"]:
            write_json(
                f"match_N{row['N']}_s{row['s']}.json",
                {
                    "kind": "weak_or_cube",
                    "name": f"match_N{row['N']}_s{row['s']}",
                    "N": row["N"],
                    "d": 2,
                    "s": row["s"],
                    "h_monomials": high_rank_quadratic_mons(row["N"]),
                    "F_terms": row["partner"],
                },
            )

    log("=== perturbation of a BBR pair by a high-rank quadratic ===")
    summary["perturb"] = perturb_bbr()
    log(str(summary["perturb"]))

    log("=== matching-vector lifts ===")
    summary["mv"] = run_mv()
    for row in summary["mv"]:
        log(f"mv {row}")

    (Path(__file__).resolve().parent / "summary.json").write_text(json.dumps(summary, indent=2))
    (Path(__file__).resolve().parent / "run.log").write_text("\n".join(LOG) + "\n")
    log("WROTE summary")
    return 0


def store_block_witness(name: str, raw: dict) -> None:
    if "blocks" in raw:
        blocks = raw["blocks"]
        mons = raw["q_monomials"]
        q = raw["q"]
        fm = raw["F_monomials"]
        fc = raw["F"]
        n = raw["N"]
        d = raw["degree"]
    else:
        blocks = [raw["n1"], raw["n2"]]
        mons = raw["monomials"]
        q = raw["q"]
        fm = raw["monomials"]
        fc = raw["F"]
        n = raw["N"]
        d = raw["degree"]
    write_json(
        "block_" + name,
        {
            "kind": "weak_or_blocks",
            "name": name,
            "N": n,
            "d": d,
            "blocks": blocks,
            "h_monomials": mons,
            "h": q,
            "F_monomials": fm,
            "F": fc,
        },
    )


def audit_block_witness(name: str, raw: dict) -> dict:
    """Measure the binary side of a stored block witness.

    wave33b stores monomials/q/F/n1/n2. wave44 stores blocks/q_monomials/q.
    """
    if "blocks" in raw:
        blocks = raw["blocks"]
        mons = raw["q_monomials"]
        coeffs = raw["q"]
        n = raw["N"]
        d = raw["degree"]
    else:
        blocks = [raw["n1"], raw["n2"]]
        mons = raw["monomials"]
        coeffs = raw["q"]
        n = raw["N"]
        d = raw["degree"]
    # Quadratic monomials: total degree 2.
    # Build the polar rank on a coordinate model only if N<=12. Otherwise
    # restrict each block to a prefix whose total length is 12, which lower-bounds
    # nothing about the full rank; instead compute the polar form on block
    # indicators is NOT the symplectic rank. So expand to coordinates for N<=12,
    # and for larger N evaluate the quadratic polar rank by sampling the ANF
    # on the full coordinate set is impossible. Compute the rank of the
    # quadratic form from coefficients: each block-symmetric quadratic monomial
    # expands into coordinate monomials.
    row = {"name": name, "N": n, "d": d, "blocks": blocks}
    if n <= 12:
        coord_mons = expand_block_binary(blocks, mons, coeffs, max_deg=d)
        row.update(audit_cube_h(name, n, coord_mons))
    else:
        # Restrict to a 12-coordinate face: take prefixes of blocks summing to 12.
        face_blocks = shrink_blocks(blocks, 12)
        # Coefficients stay the same; monomials of degree > remaining size vanish.
        coord_mons = expand_block_binary(face_blocks, mons, coeffs, max_deg=d)
        face = audit_cube_h(name + "_face12", 12, coord_mons)
        row["face12"] = face
        row["symplectic_rank_quad_face12"] = face["symplectic_rank_quad"]
        row["max_zero_subspace_face12"] = face["max_zero_subspace"]
        # Full quadratic polar rank from expanded coefficients, using the
        # block structure to fill the N x N polar matrix without 2^N storage.
        row["symplectic_rank_quad"] = block_quadratic_rank(blocks, mons, coeffs)
    return row


def shrink_blocks(blocks: list[int], target: int) -> list[int]:
    out = [0] * len(blocks)
    left = target
    # take one from each block first, then fill
    for i in range(len(blocks)):
        if left == 0:
            break
        take = min(blocks[i], max(1, left // (len(blocks) - i)))
        take = min(take, left, blocks[i])
        out[i] = take
        left -= take
    i = 0
    while left:
        if out[i] < blocks[i]:
            out[i] += 1
            left -= 1
        i = (i + 1) % len(blocks)
    return out


def expand_block_binary(blocks, mons, coeffs, max_deg: int) -> list[list[int]]:
    """Expand block-symmetric binary monomials into coordinate monomials with odd multiplicity."""
    offsets = []
    acc = 0
    for b in blocks:
        offsets.append(acc)
        acc += b
    # count occurrences mod 2 of each coordinate monomial
    from collections import Counter
    cnt: Counter = Counter()
    for mon, c in zip(mons, coeffs):
        if c % 2 == 0:
            continue
        # product_i binom(a_i, e_i) = sum of products of e_i distinct coordinates in block i
        choices = []
        for i, e in enumerate(mon):
            coords = range(offsets[i], offsets[i] + blocks[i])
            choices.append(list(combinations(coords, e)) if e <= blocks[i] else [])
        if any(len(ch) == 0 and mon[i] > 0 for i, ch in enumerate(choices)):
            continue
        for parts in product(*choices):
            coord = []
            for part in parts:
                coord.extend(part)
            cnt[tuple(sorted(coord))] ^= 1
    return [list(k) for k, v in cnt.items() if v and len(k) > 0]


def block_quadratic_rank(blocks, mons, coeffs) -> int:
    n = sum(blocks)
    # Build polar matrix
    offsets = []
    acc = 0
    for b in blocks:
        offsets.append(acc)
        acc += b
    # quadratic coordinate coefficient
    q = np.zeros((n, n), dtype=np.uint8)
    for mon, c in zip(mons, coeffs):
        if c % 2 == 0 or sum(mon) != 2:
            continue
        if mon.count(2) == 1 or (sum(1 for e in mon if e == 2) == 1):
            i = mon.index(2)
            coords = list(range(offsets[i], offsets[i] + blocks[i]))
            for a, b in combinations(coords, 2):
                q[a, b] ^= 1
                q[b, a] ^= 1
        elif sum(mon) == 2 and mon.count(1) == 2:
            i, j = [t for t, e in enumerate(mon) if e == 1]
            for a in range(offsets[i], offsets[i] + blocks[i]):
                for b in range(offsets[j], offsets[j] + blocks[j]):
                    q[a, b] ^= 1
                    q[b, a] ^= 1
    return f2_rank(q)


def perturb_bbr() -> dict:
    """Add a full-rank matching quadratic to the binary side of a small BBR pair
    and test whether the original ternary partner still covers, and whether any
    weight-level repair exists. The perturbation is not symmetric, so the check
    is on the full cube.
    """
    n = 12
    h, f, deg, a, b = bbr_pair(n)
    if first_common_zero(h, f, n) is not None:
        return {"covers_base": False, "N": n}
    # Build symmetric h values, then xor a matching quadratic.
    base = values_from_anf_symmetric(h, n)
    match = cube_from_monomials_f2(n, high_rank_quadratic_mons(n))
    pert = base ^ match
    # Ternary values from the symmetric F
    fvals = np.zeros(1 << n, dtype=np.int16)
    for x in range(1 << n):
        fvals[x] = binom_eval(f, x.bit_count(), 3)
    bad = [x for x in range(1, 1 << n) if pert[x] == 0 and fvals[x] == 0]
    anf = anf_from_values(pert, n)
    dim, exact = c_subspace(pert, n)
    return {
        "N": n,
        "base_degree": deg,
        "perturbed_degree": degree_of_anf(anf),
        "perturbed_symplectic_rank": symplectic_rank_quadratic(anf, n),
        "perturbed_zero_subspace": dim,
        "zero_subspace_exact": exact,
        "common_zeros_with_old_F": len(bad),
        "still_covers": len(bad) == 0,
        "example_common_zero": bad[0] if bad else None,
    }


def run_mv() -> list[dict]:
    rows = []
    # Slice from the degree-2 symmetric pair, small universe.
    w, h, f = 8, None, None
    ww, h, f = symmetric_best(2, 20)
    # Use a pair that covers weight ww, and build a slice with target weight ww
    # only when the CRT polynomial vanishes at ww and is nonzero below.
    # The covering pair is nonzero on 1..ww, and we need a polynomial that is
    # ZERO at the slice weight. So use weight W+? Standard: the slice weight is
    # the first common zero, call it z = W+1, and P vanishes at z? 
    # Covering means no common zero on 1..W, so the CRT polynomial is nonzero
    # on 1..W. For the slice we need P(w)=0 and P(t)!=0 for t<w. That holds
    # for w = W+1 if P(W+1)=0, i.e. the first uncovered weight is a common zero.
    z = ww + 1
    # Check P at z
    P = crt_poly_from_pair(h, f)
    # Evaluate P at t via binomials
    def Peval(t):
        return sum(P[k] * comb(t, k) for k in range(len(P))) % 6

    pz = Peval(z)
    below = [Peval(t) for t in range(0, z)]
    rows.append({
        "name": "sym_d2_first_zero",
        "W": ww,
        "first_zero": z,
        "P_at_zero": pz,
        "P_below": below,
        "usable_slice": pz == 0 and all(v != 0 for v in below[1:]),
    })

    # Build slices from covering pairs. The slice weight is the cover length W:
    # the polynomial r |-> g(W - r) vanishes at r = W and is nonzero on 0..W-1.
    for h_size, deg, wslice in ((9, 2, 5), (10, 2, 6), (11, 2, 6), (12, 3, 5)):
        ww, hh, ff = symmetric_best(deg, limit=220)
        if wslice > ww or wslice > h_size:
            rows.append({"name": f"slice_h{h_size}_d{deg}", "found_poly": False, "reason": "slice weight exceeds the cover or the universe"})
            continue
        PP = slice_poly_from_cover(hh, ff, wslice)
        ww = wslice
        def ev(t, PP=PP):
            return sum(PP[k] * comb(t, k) for k in range(len(PP))) % 6
        usable = ev(wslice) == 0 and all(ev(t) != 0 for t in range(0, wslice))
        U, V = dgy_slice_family(h_size, wslice, PP)
        ok = usable and mv_ok(U, V)
        dim = len(U[0]) if U else 0
        row = {
            "name": f"slice_h{h_size}_d{deg}",
            "found_poly": True,
            "W": wslice,
            "usable_poly": usable,
            "P": PP,
            "M": len(U),
            "m": dim,
            "verified_locally": ok,
            "finite_c": finite_c(len(U), dim) if ok else None,
            "h": hh,
            "F": ff,
        }
        rows.append(row)
        if ok:
            if len(U) <= 800:
                write_json(
                    f"mv_slice_h{h_size}_d{deg}.json",
                    {"kind": "mv", "name": f"slice_h{h_size}_d{deg}", "m": dim, "M": len(U), "u": U, "v": V},
                )
            # Multi-slice: add the next smaller weight only when the same polynomial
            # vanishes there. Otherwise the union is not an MV family.
            U2, V2 = multi_slice_family(h_size, [wslice, wslice - 1], PP)
            rows.append({
                "name": f"multislice_h{h_size}_d{deg}",
                "M": len(U2),
                "m": len(U2[0]) if U2 else 0,
                "P_at_W_minus_1": ev(wslice - 1),
                "verified_locally": mv_ok(U2, V2),
            })
            if len(U) <= 120 and dim <= 60:
                u3, v3, added = greedy_off_orbit(U, V, rounds=1)
                rows.append({
                    "name": f"offorbit_slice_h{h_size}_d{deg}",
                    "M_before": len(U),
                    "added": added,
                    "M_after": len(u3),
                    "m": dim,
                    "verified_locally": mv_ok(u3, v3),
                })
                if added and mv_ok(u3, v3):
                    write_json(
                        f"mv_offorbit_h{h_size}_d{deg}.json",
                        {"kind": "mv", "name": f"offorbit_h{h_size}_d{deg}", "m": dim, "M": len(u3), "u": u3, "v": v3},
                    )

    # Product of two small verified slices, if available.
    slices = [r for r in rows if r.get("verified_locally") and r["name"].startswith("slice_")]
    if len(slices) >= 1:
        # reload the first stored slice and product it with itself
        path = DATA / f"mv_{slices[0]['name']}.json"
        if path.exists():
            fam = json.loads(path.read_text())
            U, V = product_mv(fam["u"], fam["v"], fam["u"], fam["v"])
            # product size may be large; only store if M<=400
            # Concatenation product: diagonal sums stay 0, but an off-diagonal
            # residue a from the first factor and b from the second can satisfy
            # a + b ≡ 0 (mod 6). Record the check; do not store a failed family.
            checked = len(U) <= 800 and mv_ok(U, V)
            rows.append({
                "name": "product_slice_self",
                "M": len(U),
                "m": len(U[0]) if U else 0,
                "verified_locally": checked,
                "obstruction": None if checked else "off-diagonal residues of the two factors can sum to 0 mod 6",
            })

    for m in (6, 8, 10, 12):
        U, V = asymmetric_crt_family(m)
        ok = mv_ok(U, V)
        rows.append({
            "name": f"asym_crt_m{m}",
            "M": len(U),
            "m": m,
            "verified_locally": ok,
            "finite_c": finite_c(len(U), m) if ok else None,
            "published_yekhanin_shell": comb(m - 1, 5) + (m - 1) * (m - 2),
        })
        if ok:
            write_json(
                f"mv_asym_crt_m{m}.json",
                {"kind": "mv", "name": f"asym_crt_m{m}", "m": m, "M": len(U), "u": U, "v": V},
            )

    # Lambda of the BL / symmetric seeds, written for the report. Not an MV claim.
    rows.append({"name": "lambda_note", "c_record": 0.475, "half": 0.5})
    return rows


if __name__ == "__main__":
    sys.exit(main())
