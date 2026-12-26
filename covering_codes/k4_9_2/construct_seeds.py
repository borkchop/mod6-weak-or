#!/usr/bin/env python3
"""Construct and verify exact M=1024 seeds for K_4(9,2).

Seeds:
  (a) extended octacode: 4 copies of the Z_4 octacode across coordinate 9
  (b) an F_4-linear [9,5]_4 code of covering radius 2, if found
  (c) slice-permuted octacode extensions that break direct-sum alignment
"""

from __future__ import annotations

import argparse
import itertools
import os
import random
import sys
from typing import Dict, Iterable, List, Sequence, Tuple

from verify_covering import (
    decode,
    encode,
    load_code,
    unique_codewords,
    verify_code,
)

HERE = os.path.dirname(os.path.abspath(__file__))
SEED_DIR = os.path.join(HERE, "seeds")

# Maharaj, arXiv:2610.03760, Section 6: G = [I_4 | A]
OCTA_A = (
    (1, 3, 1, 2),
    (1, 2, 3, 1),
    (1, 1, 2, 3),
    (2, 3, 3, 3),
)

# Standard octacode generator from Hammons-Kumar-Calderbank-Sloane-Sole.
# The first row is (3,1,2,1); the Gray image is the Nordstrom-Robinson code.
OCTA_B_SHIFTS = (
    (3, 1, 2, 1),
    (1, 2, 3, 1),
    (2, 3, 1, 1),
    (1, 1, 1, 2),
)


def z4_add(a: int, b: int) -> int:
    return (a + b) & 3


def z4_mul(a: int, b: int) -> int:
    return (a * b) & 3


def generate_z4_linear(generator_rows: Sequence[Sequence[int]]) -> List[Tuple[int, ...]]:
    k = len(generator_rows)
    n = len(generator_rows[0])
    words = []
    for coeffs in itertools.product(range(4), repeat=k):
        w = [0] * n
        for c, row in zip(coeffs, generator_rows):
            if c == 0:
                continue
            for j in range(n):
                w[j] = z4_add(w[j], z4_mul(c, row[j]))
        words.append(tuple(w))
    return unique_codewords(words)


def octacode_from_A(A: Sequence[Sequence[int]]) -> List[Tuple[int, ...]]:
    rows = []
    for i in range(4):
        row = [0] * 8
        row[i] = 1
        for j in range(4):
            row[4 + j] = A[i][j]
        rows.append(row)
    return generate_z4_linear(rows)


def gray_symbol(x: int) -> Tuple[int, int]:
    # 0 -> 00, 1 -> 01, 2 -> 11, 3 -> 10
    return ((0, 0), (0, 1), (1, 1), (1, 0))[x]


def gray_image(code: Sequence[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    out = []
    for w in code:
        bits: List[int] = []
        for x in w:
            bits.extend(gray_symbol(x))
        out.append(tuple(bits))
    return out


def min_distance(code: Sequence[Tuple[int, ...]]) -> int:
    best = 10**9
    for i, a in enumerate(code):
        for b in code[i + 1 :]:
            d = sum(x != y for x, y in zip(a, b))
            if d < best:
                best = d
                if best == 0:
                    return 0
    return best


def write_code(path: str, code: Sequence[Tuple[int, ...]]) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(f"# M={len(code)} n={len(code[0])} alphabet=Z_4\n")
        for w in sorted(code):
            fh.write("".join(str(x) for x in w) + "\n")


def extend_across_last(code8: Sequence[Tuple[int, ...]]) -> List[Tuple[int, ...]]:
    out = []
    for w in code8:
        for a in range(4):
            out.append(tuple(list(w) + [a]))
    return out


def apply_symbol_perm(word: Sequence[int], perms: Sequence[Sequence[int]]) -> Tuple[int, ...]:
    return tuple(perms[i][word[i]] for i in range(len(word)))


def permute_coordinate(word: Sequence[int], perm: Sequence[int]) -> Tuple[int, ...]:
    return tuple(word[perm[i]] for i in range(len(word)))


# --- F_4 arithmetic: 0,1,w,w+1 encoded as 0,1,2,3; addition is XOR ---

def f4_add(a: int, b: int) -> int:
    return a ^ b


F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)


def f4_mul(a: int, b: int) -> int:
    return F4_MUL[a][b]


def f4_inv(a: int) -> int:
    if a == 0:
        raise ZeroDivisionError
    for b in range(1, 4):
        if f4_mul(a, b) == 1:
            return b
    raise RuntimeError("no inverse")


def f4_vec_add(u: Sequence[int], v: Sequence[int]) -> Tuple[int, ...]:
    return tuple(f4_add(x, y) for x, y in zip(u, v))


def f4_vec_scale(a: int, v: Sequence[int]) -> Tuple[int, ...]:
    return tuple(f4_mul(a, x) for x in v)


def covering_radius_linear_f4(columns: Sequence[Sequence[int]], R: int = 2) -> int:
    """Covering radius of the F_4-linear code with parity-check columns.

    Every syndrome in F_4^r must be a combination of at most R columns.
    """
    r = len(columns[0])
    n = len(columns)
    # Map syndrome tuple to int in base 4.
    def enc(s: Sequence[int]) -> int:
        idx = 0
        mul = 1
        for x in s:
            idx += x * mul
            mul *= 4
        return idx

    Qr = 4 ** r
    reached = [-1] * Qr
    zero = tuple(0 for _ in range(r))
    reached[enc(zero)] = 0
    # weight 1
    syndromes_w = []
    for j in range(n):
        for a in range(1, 4):
            s = f4_vec_scale(a, columns[j])
            syndromes_w.append(s)
            reached[enc(s)] = min(reached[enc(s)], 1) if reached[enc(s)] != -1 else 1
    if R >= 2:
        for j1 in range(n):
            for j2 in range(j1 + 1, n):
                for a in range(1, 4):
                    for b in range(1, 4):
                        s = f4_vec_add(
                            f4_vec_scale(a, columns[j1]),
                            f4_vec_scale(b, columns[j2]),
                        )
                        e = enc(s)
                        if reached[e] == -1:
                            reached[e] = 2
    missing = sum(1 for d in reached if d == -1 or d > R)
    if missing:
        return R + 1 + missing  # > R, exact value unused
    return max(reached)


def search_f4_saturating_columns(rng: random.Random, attempts: int = 4000) -> List[Tuple[int, ...]] | None:
    """Find 9 columns in F_4^4 whose linear code has covering radius 2.

    Equivalent to a 1-saturating set of size 9 in PG(3,4), since ell_4(4,2)=9.
    """
    # All nonzero vectors, then projective representatives with first nonzero = 1.
    points = []
    for vec in itertools.product(range(4), repeat=4):
        if vec == (0, 0, 0, 0):
            continue
        # normalize
        for x in vec:
            if x != 0:
                inv = f4_inv(x)
                points.append(f4_vec_scale(inv, vec))
                break
    points = sorted(set(points))
    assert len(points) == 85

    def is_saturating(cols: Sequence[Tuple[int, ...]]) -> bool:
        return covering_radius_linear_f4(cols, R=2) <= 2

    # Deterministic start: try the 9-point set built from a coordinate frame plus extras.
    frame = [
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
        (1, 1, 0, 0),
        (1, 0, 1, 0),
        (1, 0, 0, 1),
        (0, 1, 1, 1),
        (1, 1, 1, 1),
    ]
    if is_saturating(frame):
        return frame

    for t in range(attempts):
        cols = rng.sample(points, 9)
        if is_saturating(cols):
            return cols
        # local swap hill climb on uncovered syndrome count
        def uncovered_count(cs: Sequence[Tuple[int, ...]]) -> int:
            r = 4
            Qr = 256
            reached = [False] * Qr

            def enc(s: Sequence[int]) -> int:
                idx = 0
                mul = 1
                for x in s:
                    idx += x * mul
                    mul *= 4
                return idx

            reached[0] = True
            n = len(cs)
            for j in range(n):
                for a in range(1, 4):
                    reached[enc(f4_vec_scale(a, cs[j]))] = True
            for j1 in range(n):
                for j2 in range(j1 + 1, n):
                    for a in range(1, 4):
                        for b in range(1, 4):
                            s = f4_vec_add(
                                f4_vec_scale(a, cs[j1]),
                                f4_vec_scale(b, cs[j2]),
                            )
                            reached[enc(s)] = True
            return sum(1 for x in reached if not x)

        best = cols
        best_u = uncovered_count(best)
        for _ in range(40):
            i = rng.randrange(9)
            cand_pt = rng.choice(points)
            if cand_pt in best:
                continue
            trial = list(best)
            trial[i] = cand_pt
            u = uncovered_count(trial)
            if u <= best_u:
                best, best_u = trial, u
                if best_u == 0:
                    return [tuple(c) for c in best]
    return None


def f4_nullspace_generator(columns: Sequence[Sequence[int]]) -> List[Tuple[int, ...]]:
    """Generator matrix rows for ker(H) over F_4, H columns given."""
    n = len(columns)
    r = len(columns[0])
    # H is r x n with H[i][j] = columns[j][i]
    H = [[columns[j][i] for j in range(n)] for i in range(r)]
    # Row reduce H over F_4.
    H = [row[:] for row in H]
    row = 0
    pivots = []
    for col in range(n):
        pivot = None
        for i in range(row, r):
            if H[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        H[row], H[pivot] = H[pivot], H[row]
        inv = f4_inv(H[row][col])
        H[row] = [f4_mul(inv, x) for x in H[row]]
        for i in range(r):
            if i == row or H[i][col] == 0:
                continue
            factor = H[i][col]
            H[i] = [f4_add(H[i][j], f4_mul(factor, H[row][j])) for j in range(n)]
        pivots.append(col)
        row += 1
        if row == r:
            break
    free = [j for j in range(n) if j not in pivots]
    basis = []
    for f in free:
        vec = [0] * n
        vec[f] = 1
        for pi, pcol in enumerate(pivots):
            # H[pi][pcol] == 1, so x_pcol = - sum_free H[pi][f] x_f; char 2, minus = plus
            vec[pcol] = H[pi][f]
        basis.append(tuple(vec))
    # Enumerate the linear code.
    words = []
    k = len(basis)
    for coeffs in itertools.product(range(4), repeat=k):
        w = [0] * n
        for c, rowv in zip(coeffs, basis):
            if c == 0:
                continue
            for j in range(n):
                w[j] = f4_add(w[j], f4_mul(c, rowv[j]))
        words.append(tuple(w))
    return unique_codewords(words)


def random_symbol_perms(rng: random.Random, n: int) -> List[List[int]]:
    perms = []
    for _ in range(n):
        p = list(range(4))
        rng.shuffle(p)
        perms.append(p)
    return perms


def slice_permuted_extension(
    octa: Sequence[Tuple[int, ...]], rng: random.Random
) -> List[Tuple[int, ...]]:
    """Four octacode slices with distinct coordinate and symbol permutations."""
    out = []
    for a in range(4):
        coord_perm = list(range(8))
        rng.shuffle(coord_perm)
        sym = random_symbol_perms(rng, 8)
        for w in octa:
            w1 = permute_coordinate(w, coord_perm)
            w2 = apply_symbol_perm(w1, sym)
            out.append(tuple(list(w2) + [a]))
    return unique_codewords(out)


def report_verify(label: str, code: Sequence[Tuple[int, ...]], n: int, R: int, expect_M: int) -> dict:
    print(f"\n== {label} ==")
    result = verify_code(code, n=n, R=R, expect_M=expect_M, run_deletion_control=True)
    for key in (
        "M",
        "ball_uncovered",
        "dist_uncovered",
        "covering_radius",
        "methods_agree",
        "deletion_control",
        "ok",
    ):
        print(f"  {key}: {result.get(key)}")
    if not result.get("ok"):
        print(f"  ERROR: {result.get('error')}")
    return result


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--seed", type=int, default=1)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    os.makedirs(SEED_DIR, exist_ok=True)

    print("Constructing octacode from Maharaj generator [I_4 | A] ...")
    octa = octacode_from_A(OCTA_A)
    print(f"  |octacode| = {len(octa)}")
    d_oct = min_distance(octa)
    print(f"  Hamming min distance = {d_oct}")
    gray = gray_image(octa)
    d_gray = min_distance(gray)
    print(f"  Gray image size {len(gray)}, binary min distance {d_gray}")

    octa_shift = octacode_from_A(OCTA_B_SHIFTS)
    print(f"  HKCS presentation size = {len(octa_shift)}")

    r8 = report_verify("octacode in Z_4^8, R=2", octa, n=8, R=2, expect_M=256)
    write_code(os.path.join(SEED_DIR, "octacode_n8_M256.txt"), octa)

    ext = extend_across_last(octa)
    r9 = report_verify("extended octacode in Z_4^9, R=2", ext, n=9, R=2, expect_M=1024)
    write_code(os.path.join(SEED_DIR, "seed_octacode_ext_M1024.txt"), ext)

    r8s = report_verify("HKCS octacode n=8", octa_shift, n=8, R=2, expect_M=256)
    write_code(os.path.join(SEED_DIR, "octacode_hkcs_n8_M256.txt"), octa_shift)
    ext_s = extend_across_last(octa_shift)
    write_code(os.path.join(SEED_DIR, "seed_octacode_hkcs_ext_M1024.txt"), ext_s)
    r9s = report_verify("HKCS extension n=9", ext_s, n=9, R=2, expect_M=1024)

    print("\nSearching for an F_4-linear [9,5] code of covering radius 2 ...")
    cols = search_f4_saturating_columns(rng)
    f4_ok = False
    if cols is None:
        print("  no F_4-linear seed found")
    else:
        print(f"  saturating columns: {cols}")
        lin = f4_nullspace_generator(cols)
        print(f"  linear code size {len(lin)}")
        rf4 = report_verify("F_4-linear [9,5] seed", lin, n=9, R=2, expect_M=1024)
        write_code(os.path.join(SEED_DIR, "seed_f4_linear_M1024.txt"), lin)
        with open(os.path.join(SEED_DIR, "f4_parity_columns.txt"), "w", encoding="utf-8") as fh:
            fh.write("# columns of a 4 x 9 parity-check matrix over F_4\n")
            for c in cols:
                fh.write("".join(str(x) for x in c) + "\n")
        f4_ok = bool(rf4.get("ok"))

    print("\nConstructing slice-permuted octacode extensions ...")
    perm_ok = 0
    for i in range(3):
        perm_code = slice_permuted_extension(octa, rng)
        path = os.path.join(SEED_DIR, f"seed_slice_perm_{i}_M{len(perm_code)}.txt")
        write_code(path, perm_code)
        rp = report_verify(f"slice-permuted seed {i}", perm_code, n=9, R=2, expect_M=len(perm_code))
        if rp.get("ok") and len(perm_code) == 1024:
            perm_ok += 1

    ok = bool(r8.get("ok") and r9.get("ok") and d_gray == 6 and d_oct == 4)
    print("\nSEED SUMMARY")
    print(f"  octacode n=8 verified: {r8.get('ok')}  CR={r8.get('covering_radius')}")
    print(f"  extension n=9 verified: {r9.get('ok')}  CR={r9.get('covering_radius')}")
    print(f"  Gray min distance 6: {d_gray == 6}")
    print(f"  F_4-linear seed verified: {f4_ok}")
    print(f"  slice-permuted M=1024 covers: {perm_ok}/3")
    print(f"  HKCS presentation n=8/n=9: {r8s.get('ok')}/{r9s.get('ok')}")
    ok = ok and bool(r8s.get("ok") and r9s.get("ok") and f4_ok)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
