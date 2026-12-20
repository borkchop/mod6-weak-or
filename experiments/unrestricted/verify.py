"""Independent standard-library checker for explicit Boolean polynomials."""

import argparse
import json
from pathlib import Path


def read_terms(rows, p, n, d):
    terms = {}
    for coeff, indices in rows:
        if type(coeff) is not int or not 0 < coeff < p:
            raise ValueError("noncanonical coefficient")
        if not 1 <= len(indices) <= d:
            raise ValueError("constant or excessive degree")
        if any(type(i) is not int or not 0 <= i < n for i in indices):
            raise ValueError("invalid variable")
        if sorted(set(indices)) != indices:
            raise ValueError("expected increasing, squarefree indices")
        mask = sum(1 << i for i in indices)
        if mask in terms:
            raise ValueError("repeated monomial")
        terms[mask] = coeff
    return terms


def verify(data, n, d):
    if data["n"] != n or data["d"] != d or not 1 <= n <= 24:
        raise ValueError("wrong parameters or outside exhaustive range")
    q = read_terms(data["q"], 2, n, d)
    b = read_terms(data["b"], 3, n, d)

    def value(poly, p, x):
        return sum(c for mask, c in poly.items() if x & mask == mask) % p

    if value(q, 2, 0) or value(b, 3, 0):
        raise ValueError("nonzero at origin")
    bad = sum(value(q, 2, x) == value(b, 3, x) == 0 for x in range(1, 1 << n))
    deg = [max(map(int.bit_count, poly), default=0) for poly in (q, b)]
    print(f"N={n} degrees={deg} origin=(0,0) violations={bad}/{(1 << n)-1}")
    if bad:
        raise ValueError("common nonzero roots")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    parser.add_argument("n", type=int)
    parser.add_argument("d", type=int)
    args = parser.parse_args()
    verify(json.loads(args.file.read_text()), args.n, args.d)
