"""Classify degree-six pointed duals on eight bits beyond single zero flats.

Run with python3 experiments/glued_eight.py. See GluedOrigin.md for the
reduction to 45 types of affine functions. All computations are exact.
"""
from collections import Counter
from math import comb

POINTS = range(256)
MONOMIALS = [u for u in POINTS if 1 <= u.bit_count() <= 3]
ROWS = [sum(1 << j for j, u in enumerate(MONOMIALS) if u & x == u) for x in POINTS]
PLANES = {a: sum(1 << x for x in POINTS if (x & a).bit_count() % 2 == 0)
          for a in range(1, 256)}
SINGLE = [mask for a, mask in PLANES.items() if a.bit_count() <= 2]


def cubic_words(allowed):
    """All binary cubic truth tables supported on the allowed points."""
    pivots = {}
    for x, row in enumerate(ROWS):
        if x in allowed:
            continue
        while row:
            col = row.bit_length() - 1
            if col not in pivots:
                pivots[col] = row
                break
            row ^= pivots[col]
    words = [0]
    for j in range(len(MONOMIALS)):
        if j in pivots:
            continue
        coeff = 1 << j
        for col, row in sorted(pivots.items()):
            if (coeff & row).bit_count() % 2:
                coeff |= 1 << col
        word = sum(1 << x for x, row in enumerate(ROWS) if (coeff & row).bit_count() % 2)
        if not word or any(word >> x & 1 for x in POINTS if x not in allowed):
            raise AssertionError("invalid kernel vector")
        words += [word ^ w for w in words]
    return words


def full_rank_on_ones(word):
    """F3 rank eight means the normalized affine certificate is unique."""
    pivots = {}
    while word:
        bit = word & -word
        word -= bit
        x = bit.bit_length() - 1
        row = [x >> j & 1 for j in range(8)]
        for j in range(8):
            c = row[j]
            if not c:
                continue
            if j in pivots:
                row = [(a - c*b) % 3 for a, b in zip(row, pivots[j])]
            else:
                pivots[j] = [(a*c) % 3 for a in row]
                if len(pivots) == 8:
                    return True
                break
    return False


def main():
    totals = Counter()
    for plus in range(9):
        for minus in range(9 - plus):
            # In these two types the certificate itself is on a single flat.
            if plus == 0 and minus in (1, 2):
                continue
            pos = (1 << plus) - 1
            neg = ((1 << minus) - 1) << plus
            allowed = {x for x in POINTS if
                       (1 + (x & pos).bit_count() - (x & neg).bit_count()) % 3 == 0}
            multiplicity = comb(8, plus) * comb(8 - plus, minus)
            for word in cubic_words(allowed):
                if any(word & mask == 0 for mask in SINGLE):
                    continue
                if not full_rank_on_ones(word):
                    raise AssertionError("duplicate normalized certificate possible")
                totals["beyond single-flat certificates"] += multiplicity
                if all(word & mask for mask in PLANES.values()):
                    totals["no linear zero hyperplane"] += multiplicity
    for label, n in totals.items():
        print(label, n)
    if tuple(totals.values()) != (4957344, 995022):
        raise AssertionError("unexpected census")


if __name__ == "__main__":
    main()
