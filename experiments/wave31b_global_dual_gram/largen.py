#!/usr/bin/env python3
"""Symmetric and Reed-Muller origin-degree diagnostics for N = 10..30.

Unrestricted F3 origin degree is computed exactly only when the engine
row cap allows it. For larger N the script records:
  * the symmetric F3 separator degree, an upper bound on unrestricted od
    when Z(q) is a union of full weight layers (true for fully symmetric q);
  * a coordinate-cube lower bound when every weight 0..m is a zero weight;
  * the even-cube lower bound floor(m/2) from the repo's even-cube lemma,
    applied only when the even subcube is checked to lie in Z(q).
These are diagnostics, not a universal bound over all degree-d polynomials.
"""
from __future__ import annotations

import itertools
import subprocess
from pathlib import Path

ENGINE = Path("/tmp/wave31b_engine")


def binom_mod3(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    # Lucas mod 3
    res = 1
    while n or k:
        ni, ki = n % 3, k % 3
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % 3
        n //= 3
        k //= 3
    return res


def elem_sym_mod2(weights_needed: int, n: int, d: int, mode: str) -> list[int]:
    """Return q on each weight 0..n, for fully symmetric ANF families."""
    vals = []
    for w in range(n + 1):
        if mode == "sym_ed":
            ks = [d]
        elif mode == "sym_sum_e":
            ks = list(range(1, d + 1))
        elif mode == "sym_e1_ed":
            ks = [1, d]
        else:
            raise ValueError(mode)
        v = 0
        for k in ks:
            if k <= w and (binom_mod2(w, k) & 1):
                v ^= 1
        vals.append(v)
    return vals


def binom_mod2(n: int, k: int) -> int:
    # Lucas mod 2: C(n,k) odd iff k is subset of n in bits
    return 1 if (k & ~n) == 0 else 0


def symmetric_sep_degree(zero_weights: list[int], n: int, maxk: int) -> int:
    """Least K such that sum_{j<=K} c_j C(w,j) interpolates delta on the
    zero weights, over F3. Upper-bounds unrestricted od for symmetric q."""
    present = [w for w in zero_weights if w != 0]
    for K in range(0, maxk + 1):
        dim = K + 1
        rows = []
        # weight 0 -> 1
        rows.append([binom_mod3(0, j) for j in range(dim)] + [1])
        for w in present:
            rows.append([binom_mod3(w, j) for j in range(dim)] + [0])
        # Gaussian elimination mod 3
        mat = [r[:] for r in rows]
        rank = 0
        cols = dim
        for col in range(cols):
            piv = None
            for i in range(rank, len(mat)):
                if mat[i][col] % 3:
                    piv = i
                    break
            if piv is None:
                continue
            mat[rank], mat[piv] = mat[piv], mat[rank]
            inv = 1 if mat[rank][col] % 3 == 1 else 2
            mat[rank] = [(inv * v) % 3 for v in mat[rank]]
            for i in range(len(mat)):
                if i == rank:
                    continue
                f = mat[i][col] % 3
                if f:
                    mat[i] = [(mat[i][t] - f * mat[rank][t]) % 3 for t in range(cols + 1)]
            rank += 1
        consistent = all(mat[i][cols] % 3 == 0 for i in range(rank, len(mat)))
        if consistent:
            return K
    return maxk + 1


def cube_lower(zero_vals: list[int]) -> int:
    """If weights 0..m are all zeros, every coordinate m-cube through 0
    lies in Z, so unrestricted od >= m."""
    m = 0
    while m + 1 < len(zero_vals) and zero_vals[m + 1] == 0:
        m += 1
    return m


def even_cube_lower(zero_vals: list[int]) -> int:
    """Largest m such that every even weight <= m is a zero weight.
    The even subcube of a coordinate m-set then lies in Z, and the
    even-cube lemma gives od >= floor(m/2)."""
    best = 0
    for m in range(2, len(zero_vals)):
        ok = all(zero_vals[w] == 0 for w in range(0, m + 1, 2))
        if ok:
            best = m
        else:
            break
    return best


def try_exact(n: int, d: int, family: str) -> str:
    if n > 16:
        return "EXACT_SKIP"
    proc = subprocess.run(
        [str(ENGINE), "family", str(n), str(d), family, "14000"],
        capture_output=True, text=True, timeout=150,
    )
    if proc.returncode != 0:
        return "EXACT_FAIL"
    line = proc.stdout.strip().splitlines()[0]
    od = None
    zc = None
    for tok in line.split("\t"):
        if tok.startswith("od="):
            od = tok.split("=")[1]
        if tok.startswith("zc="):
            zc = tok.split("=")[1]
    if od is None or int(od) < 0:
        return f"EXACT_REFUSED zc={zc}"
    return f"exact_od={od} zc={zc}"


def main() -> None:
    print("LARGEN\td\tfamily\tN\tzero_weights\tsym_sep\tcube_lb\teven_m\teven_lb\t2d\tsym_sep_le_2d\texact")
    families = {
        2: ["sym_sum_e", "sym_ed"],
        3: ["sym_sum_e", "sym_e1_ed", "sym_ed"],
        4: ["sym_sum_e", "sym_e1_ed", "sym_ed"],
    }
    for d, fams in families.items():
        for fam in fams:
            for n in range(10, 31):
                vals = elem_sym_mod2(0, n, d, fam)
                zw = [w for w, v in enumerate(vals) if v == 0]
                sym = symmetric_sep_degree(zw, n, n)
                cube = cube_lower(vals)
                even_m = even_cube_lower(vals)
                even_lb = even_m // 2
                exact = "EXACT_SKIP"
                print(
                    f"LARGEN\t{d}\t{fam}\t{n}\t{','.join(map(str, zw))}\t{sym}\t{cube}\t"
                    f"{even_m}\t{even_lb}\t{2*d}\t{int(sym <= 2*d)}\t{exact}"
                )


if __name__ == "__main__":
    main()
