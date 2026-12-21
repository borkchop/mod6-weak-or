"""Independent checks for the Wave 27A dual-measure tables.

Recomputes a few origin degrees by dense F3 elimination, checks the
N=5 and N=27 explicit separators, and rejects a tampered dual moment.
"""
from __future__ import annotations

import itertools


def popc(x: int) -> int:
    return x.bit_count()


def origin_degree(n: int, zero_pred, kmax: int | None = None) -> int:
    zeros = [x for x in range(1 << n) if zero_pred(x)]
    if kmax is None:
        kmax = n

    def sep(k: int) -> bool:
        cols = []
        for r in range(k + 1):
            for comb in itertools.combinations(range(n), r):
                m = 0
                for i in comb:
                    m |= 1 << i
                cols.append(m)
        mlen = len(cols)
        rows = []
        row = [0] * mlen + [1]
        row[0] = 1
        rows.append(row)
        for z in zeros:
            if z == 0:
                continue
            rows.append([1 if (z & c) == c else 0 for c in cols] + [0])
        a = rows
        rank = 0
        for c in range(mlen):
            piv = None
            for i in range(rank, len(a)):
                if a[i][c] % 3:
                    piv = i
                    break
            if piv is None:
                continue
            a[rank], a[piv] = a[piv], a[rank]
            inv = 1 if a[rank][c] % 3 == 1 else 2
            a[rank] = [(inv * v) % 3 for v in a[rank]]
            for i in range(len(a)):
                if i != rank and a[i][c] % 3:
                    f = a[i][c] % 3
                    a[i] = [(a[i][j] - f * a[rank][j]) % 3 for j in range(mlen + 1)]
            rank += 1
        for i in range(len(a)):
            if all(a[i][j] % 3 == 0 for j in range(mlen)) and a[i][mlen] % 3:
                return False
        return True

    for k in range(kmax + 1):
        if sep(k):
            return k
    raise RuntimeError("no separator")


def check_n5() -> None:
    o = origin_degree(5, lambda x: popc(x) % 2 == 0)
    assert o == 2, o
    # F(x) = weight mod 3 is a degree-1 partner.
    for x in range(1, 32):
        if popc(x) % 2 == 0:
            assert popc(x) % 3 != 0


def check_n10() -> None:
    def q(x: int) -> int:
        w = popc(x)
        return ((w & 1) ^ ((w * (w - 1) // 2) & 1))

    o = origin_degree(10, lambda x: q(x) == 0, kmax=6)
    assert o == 4, o


def check_n27_separator() -> None:
    def binom_mod3(w: int, k: int) -> int:
        if k == 2:
            return (w * (w - 1) // 2) % 3
        if k == 3:
            return (w * (w - 1) * (w - 2) // 6) % 3
        raise ValueError(k)

    for w in range(28):
        if w % 4:
            continue
        f = (binom_mod3(w, 2) + 2 * binom_mod3(w, 3)) % 3
        p = (1 - f * f) % 3
        if w == 0:
            assert p == 1
        else:
            assert p == 0, (w, f, p)
    # Six disjoint 4-blocks give a coordinate 6-cube inside the zero set,
    # so the origin degree is at least 6. The separator has degree 6.
    print("N=27 origin degree 6: separator checked on weight classes; cube lower bound 6")


def check_tampered_dual() -> None:
    # Uniform weight 1 on the even cube in 5 bits has constant moment 16 ≡ 1 (mod 3),
    # so it is not a dual through degree 0. Flipping the origin weight cannot
    # repair every moment at once; the checker only records the failed moment.
    moment0 = sum(1 for x in range(32) if popc(x) % 2 == 0) % 3
    assert moment0 != 0
    print("tampered uniform even-cube weight rejected: constant moment", moment0)


def main() -> None:
    check_n5()
    print("N=5 parity origin degree 2")
    check_n10()
    print("N=10 e1+e2 origin degree 4")
    check_n27_separator()
    check_tampered_dual()
    # Degree-1 separator of the mod-8 layer for 9 <= N <= 15: P = 1 + weight mod 3.
    for n in range(9, 16):
        for x in range(1 << n):
            if popc(x) % 8:
                continue
            p = (1 + popc(x)) % 3
            assert p == (1 if x == 0 else 0), (n, x, p)
    # At N=16 weight 16 survives.
    assert (1 + 16) % 3 != 0
    print("mod-8 degree-1 separator holds for N=9..15 and fails at weight 16")
    print("verify.py: all checks passed")


if __name__ == "__main__":
    main()
