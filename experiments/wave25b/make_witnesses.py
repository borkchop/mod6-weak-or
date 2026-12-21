#!/usr/bin/env python3
"""Emit coefficient files for baseline weak-OR witnesses."""
from math import comb
from pathlib import Path

OUT = Path(__file__).resolve().parent / "witnesses"
OUT.mkdir(exist_ok=True)


def binom_mod(n, k, p):
    if k < 0 or k > n:
        return 0
    return comb(n, k) % p


def write_sym(path, n, coeffs, mod):
    """Symmetric polynomial: coeff of every k-set is coeffs[k] (k>=1)."""
    lines = []
    d = len(coeffs) - 1
    for mask in range(1, 1 << n):
        k = mask.bit_count()
        if 1 <= k <= d and coeffs[k] % mod:
            lines.append(f"{mask} {coeffs[k] % mod}")
    path.write_text("\n".join(lines) + ("\n" if lines else ""))


def write_matching(n_pairs, path_q, path_f):
    """Wave-3 matching pair on 2*n_pairs bits: pairs (0,1), (2,3), ..."""
    n = 2 * n_pairs
    q_lines, f_lines = [], []
    for i in range(n):
        q_lines.append(f"{1 << i} 1")
        f_lines.append(f"{1 << i} 1")
    for p in range(n_pairs):
        mask = (1 << (2 * p)) | (1 << (2 * p + 1))
        q_lines.append(f"{mask} 1")
        f_lines.append(f"{mask} 2")
    path_q.write_text("\n".join(q_lines) + "\n")
    path_f.write_text("\n".join(f_lines) + "\n")


def main():
    # matching d=2, N=10
    write_matching(5, OUT / "match10.q", OUT / "match10.f")
    # symmetric d=3, N=27: q = e1+e2+e3, F = e2+2 e3
    write_sym(OUT / "sym27.q", 27, [0, 1, 1, 1], 2)
    write_sym(OUT / "sym27.f", 27, [0, 0, 1, 2], 3)
    # symmetric d=4, N=36 is degree 4; scanner cap is degree 4, N<=28.
    # Emit N=16 restriction checks separately if needed.
    print(f"wrote witnesses under {OUT}")


if __name__ == "__main__":
    main()
