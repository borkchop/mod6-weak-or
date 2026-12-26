#!/usr/bin/env python3
"""Independent verifier for Knuth SB(m, n) bump sets.

Zero third-party dependencies.  A bump set is a predicate on suffixes
alpha in {0,...,m-1}^{n-1}.  The successor of x1 x2 ... xn is

    x2 ... xn  (x1 + [alpha in B])  mod m

where alpha = x2 ... xn.  The verifier checks that this map is a single
cycle of length m^n.

usage:
  verify_sb_mn.py --rule n3 --m-max 100
  verify_sb_mn.py --rule binary --n 9 --m 2
  verify_sb_mn.py --counts
"""

from __future__ import annotations

import argparse
import sys


def published_bump_n3(m: int, y: int, z: int) -> bool:
    """Bump predicate for the SB(m, 3) rule studied in PROOF.md.

    Save (do not bump) when
      y >= k and z < k, or
      y == 0 and z != 0, or
      z == 1 and y >= 2,
    except that for odd m >= 7 the pairs with z == 1 and y >= k+1 bump.
    Here k = floor(m/2) + 1.
    """
    k = m // 2 + 1
    save = (y >= k and z < k) or (y == 0 and z != 0) or (z == 1 and y >= 2)
    if m % 2 == 1 and m >= 7 and z == 1 and y >= k + 1:
        save = False
    return not save


def is_necklace(s: tuple[int, ...]) -> bool:
    n = len(s)
    for r in range(1, n):
        rot = s[r:] + s[:r]
        if rot < s:
            return False
    return True


def binary_bump(alpha: tuple[int, ...]) -> bool:
    """PCR3 / Granny rule: bump iff alpha followed by 1 is a necklace.

    For m = 2 this is an SB rule, because the only alternatives to save
    are bump = flip.
    """
    return is_necklace(alpha + (1,))


def decode(v: int, m: int, n: int) -> tuple[int, ...]:
    digits = [0] * n
    for i in range(n - 1, -1, -1):
        digits[i] = v % m
        v //= m
    return tuple(digits)


def encode(digits: tuple[int, ...], m: int) -> int:
    v = 0
    for d in digits:
        v = v * m + d
    return v


def successor(v: int, m: int, n: int, bump_alpha) -> int:
    digits = decode(v, m, n)
    alpha = digits[1:]
    bump = 1 if bump_alpha(alpha) else 0
    last = (digits[0] + bump) % m
    return encode(alpha + (last,), m)


def cycle_count(m: int, n: int, bump_alpha) -> int:
    total = m ** n
    seen = bytearray(total)
    cycles = 0
    for start in range(total):
        if seen[start]:
            continue
        cycles += 1
        v = start
        while not seen[v]:
            seen[v] = 1
            v = successor(v, m, n, bump_alpha)
    return cycles


def is_single_cycle(m: int, n: int, bump_alpha) -> bool:
    """Walk from 0 and require a first return at step m^n, visiting m^n vertices."""
    total = m ** n
    seen = bytearray(total)
    v = 0
    for _ in range(total):
        if seen[v]:
            return False
        seen[v] = 1
        v = successor(v, m, n, bump_alpha)
    return v == 0 and all(seen)


def check_n3(m_max: int) -> None:
    for m in range(2, m_max + 1):
        ok = is_single_cycle(m, 3, lambda alpha, m=m: published_bump_n3(m, alpha[0], alpha[1]))
        if not ok:
            raise SystemExit(f"FAIL n=3 m={m}")
        print(f"n=3 m={m} OK")


def check_binary(n: int) -> None:
    ok = is_single_cycle(2, n, binary_bump)
    if not ok:
        raise SystemExit(f"FAIL binary n={n}")
    print(f"binary n={n} OK")


def count_hamiltonian_n3(m: int) -> int:
    """Enumerate bump sets for SB(m, 3).  Feasible for m <= 5."""
    length = m * m
    if length > 25:
        raise SystemExit("enumeration only for m <= 5")
    hits = 0
    for mask in range(1 << length):
        def bump_alpha(alpha, mask=mask, m=m):
            idx = alpha[0] * m + alpha[1]
            return ((mask >> idx) & 1) == 1
        if is_single_cycle(m, 3, bump_alpha):
            hits += 1
    return hits


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rule", choices=["n3", "binary"])
    parser.add_argument("--m", type=int, default=2)
    parser.add_argument("--n", type=int, default=3)
    parser.add_argument("--m-max", type=int, default=100)
    parser.add_argument("--counts", action="store_true")
    args = parser.parse_args()

    if args.counts:
        expected = {2: 2, 3: 12, 4: 88, 5: 7510}
        for m, want in expected.items():
            got = count_hamiltonian_n3(m)
            print(f"SB({m},3) Hamiltonian bump sets: {got}")
            if got != want:
                raise SystemExit(f"count mismatch for m={m}: got {got}, Knuth {want}")
        print("counts match Knuth (2, 12, 88, 7510)")
        return

    if args.rule == "n3":
        check_n3(args.m_max)
        return
    if args.rule == "binary":
        check_binary(args.n)
        return
    parser.print_help()
    sys.exit(2)


if __name__ == "__main__":
    main()
