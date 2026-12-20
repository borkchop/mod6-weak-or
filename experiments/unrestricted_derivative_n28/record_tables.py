#!/usr/bin/env python3
"""Record unrestricted origin degrees of D_a(e1+e2+e3).

N<=18 values are exact unrestricted degrees from full F3 interpolation.
Weight ≡ 2 (mod 4) values at even N are exact: the even-even zero set has
origin degree floor(|A|/2)+floor(|B|/2). Other large-N entries are labelled
LOWER/UPPER/UNKNOWN and are never reported as unrestricted degrees.
"""
from __future__ import annotations

# Exact unrestricted degrees, keyed by (N, wa). Only q(a)=1 rows are stored.
EXACT = {
    12: {1: 6, 2: 6, 3: 6, 5: 6, 6: 6, 7: 6, 9: 6, 10: 6, 11: 6},
    14: {1: 6, 2: 7, 3: 8, 5: 7, 6: 7, 7: 7, 9: 7, 10: 7, 11: 6, 13: 8, 14: 7},
    16: {1: 7, 2: 8, 3: 10, 5: 8, 6: 8, 7: 8, 9: 8, 10: 8, 11: 8, 13: 10, 14: 8, 15: 7},
    18: {1: 7, 2: 9, 3: 11, 5: 8, 6: 9, 7: 10, 9: 9, 10: 9, 11: 8, 13: 11, 14: 9, 15: 7, 17: 11, 18: 9},
}


def even_even_degree(N: int, wa: int) -> int:
    return wa // 2 + (N - wa) // 2


def main():
    print("N wa q o_unrestricted status")
    for N, row in EXACT.items():
        for wa, o in sorted(row.items()):
            print(f"{N} {wa} 1 {o} EXACT")
            if wa % 4 == 2:
                pred = even_even_degree(N, wa)
                if pred != o:
                    raise SystemExit(f"even-even law mismatch N={N} wa={wa}: {o} vs {pred}")
    for N in (20, 24, 28):
        for wa in range(1, N + 1):
            if wa % 4 == 0:
                continue
            if wa % 4 == 2:
                o = even_even_degree(N, wa)
                print(f"{N} {wa} 1 {o} EXACT")
            else:
                print(f"{N} {wa} 1 ? UNKNOWN")
    print("TABLES ok")


if __name__ == "__main__":
    main()
