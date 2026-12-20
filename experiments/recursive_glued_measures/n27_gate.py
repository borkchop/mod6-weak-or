"""Structured certificates for e1+e2+e3 at N=27 and N=28.

The full cubes are too large to enumerate. The checks below are exact:
polar ranks, the symmetric separator P = 1 - b^2, explicit derivative
separators, and matching lower-bound embeddings.
"""
from math import comb

# 8-dimensional subspace of F2^26 whose every vector has weight 0 or 3 mod 4.
W26_BASIS = [
    51256048,
    31691842,
    59949492,
    40764474,
    7243145,
    34393289,
    27811559,
    50609834,
]


def q_weight(w):
    return (comb(w, 1) + comb(w, 2) + comb(w, 3)) % 2


def b_weight(w):
    """Partner b = e2 + 2 e3 over F3."""
    return (comb(w, 2) + 2 * comb(w, 3)) % 3


def separator_weight(w):
    bv = b_weight(w)
    return (1 - bv * bv) % 3


def in_W(w):
    return (w % 4) in (0, 3)


def polar_rank_weight(n, weight):
    a = (1 << weight) - 1

    def ev(x):
        return q_weight(x.bit_count())

    def deriv(x):
        return ev(x ^ a) ^ ev(x) ^ ev(a)

    pivots = {}
    for i in range(n):
        row = 0
        for j in range(n):
            bit = deriv((1 << i) ^ (1 << j)) ^ deriv(1 << i) ^ deriv(1 << j)
            row |= bit << j
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def _solve_symmetric(weights, degree):
    nunk = degree + 1
    rows = [[comb(w, k) % 3 for k in range(nunk)] for w in weights]
    rhs = [1 if w == 0 else 0 for w in weights]
    matrix = [rows[i][:] + [rhs[i]] for i in range(len(rows))]
    pivots = [-1] * nunk
    rank = 0
    for col in range(nunk):
        pivot = None
        for i in range(rank, len(rows)):
            if matrix[i][col] % 3:
                pivot = i
                break
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        inv = 1 if matrix[rank][col] == 1 else 2
        matrix[rank] = [(inv * v) % 3 for v in matrix[rank]]
        for i in range(len(rows)):
            if i != rank and matrix[i][col] % 3:
                factor = matrix[i][col]
                matrix[i] = [
                    (matrix[i][j] - factor * matrix[rank][j]) % 3 for j in range(nunk + 1)
                ]
        pivots[col] = rank
        rank += 1
    for i in range(len(rows)):
        if all(matrix[i][j] % 3 == 0 for j in range(nunk)) and matrix[i][-1] % 3:
            return None
    coeff = [0] * nunk
    for col in range(nunk):
        if pivots[col] >= 0:
            coeff[col] = matrix[pivots[col]][-1] % 3
    for w in weights:
        value = sum(coeff[k] * comb(w, k) for k in range(nunk)) % 3
        if value != (1 if w == 0 else 0):
            return None
    return coeff


def minimal_symmetric(weights, m):
    for degree in range(m + 1):
        coeff = _solve_symmetric(weights, degree)
        if coeff is not None:
            return degree, coeff
    return None, None


def eval_symmetric(coeff, weight):
    return sum(coeff[k] * comb(weight, k) for k in range(len(coeff))) % 3


def check_subspace(basis, n):
    points = set()
    for mask in range(1 << len(basis)):
        vector = 0
        for i, base in enumerate(basis):
            if mask >> i & 1:
                vector ^= base
        if vector >= (1 << n) or not in_W(vector.bit_count()):
            return False, 0
        points.add(vector)
    return len(points) == (1 << len(basis)), len(points)


def paired_subcube_wt2(n):
    """Coordinate lower-bound cube inside the weight-2 derivative zero set."""
    outside = n - 2
    pairs = outside // 2
    dim = 1 + pairs

    def point(mask):
        x0 = mask & 1
        value = x0 | (x0 << 1)
        for pair in range(pairs):
            if (mask >> (1 + pair)) & 1:
                value |= 1 << (2 + 2 * pair)
                value |= 1 << (3 + 2 * pair)
        return value

    a = 3
    bad = 0
    seen = set()
    for mask in range(1 << dim):
        x = point(mask)
        seen.add(x)
        deriv = q_weight((x ^ a).bit_count()) ^ q_weight(x.bit_count()) ^ q_weight(a.bit_count())
        if deriv != 0:
            bad += 1
    return {"dim": dim, "points": len(seen), "bad": bad}


def check_wt2_construction(n):
    outside = n - 2
    degree, coeff = minimal_symmetric(list(range(0, outside + 1, 2)), outside)
    bad = 0
    for x0 in (0, 1):
        for x1 in (0, 1):
            for outside_weight in range(outside + 1):
                if x0 == x1 and outside_weight % 2 == 0:
                    value = ((1 - x0) % 3) * eval_symmetric(coeff, outside_weight) % 3
                    origin = x0 == 0 and x1 == 0 and outside_weight == 0
                    if origin and value != 1:
                        bad += 1
                    if (not origin) and value != 0:
                        bad += 1
    return {"even_degree": degree, "separator_degree": None if degree is None else degree + 1, "bad": bad}


def check_wt1_construction(n):
    outside = n - 1
    weights = [w for w in range(outside + 1) if in_W(w)]
    degree, coeff = minimal_symmetric(weights, outside)
    if coeff is None:
        return {"W_degree": None, "separator_degree": None, "bad": None}
    bad = 0
    for x0 in (0, 1):
        for outside_weight in range(outside + 1):
            if in_W(outside_weight):
                value = ((1 - x0) % 3) * eval_symmetric(coeff, outside_weight) % 3
                origin = x0 == 0 and outside_weight == 0
                if origin and value != 1:
                    bad += 1
                if (not origin) and value != 0:
                    bad += 1
    return {"W_degree": degree, "separator_degree": degree + 1, "bad": bad}


def separator_failures(n):
    bad = []
    for w in range(n + 1):
        if q_weight(w) == 0:
            expect = 1 if w == 0 else 0
            if separator_weight(w) != expect:
                bad.append(w)
    return bad


def report(n):
    row = {
        "N": n,
        "rank_wt1": polar_rank_weight(n, 1),
        "rank_wt2": polar_rank_weight(n, 2),
        "rank_wt3": polar_rank_weight(n, 3),
        "P_wt1": separator_weight(1),
        "P_wt2": separator_weight(2),
        "P_wt3": separator_weight(3),
        "P_failures": separator_failures(n),
        "wt2_cube": paired_subcube_wt2(n),
        "wt2_construction": check_wt2_construction(n),
        "wt1_construction": check_wt1_construction(n),
    }
    if n - 1 == 26:
        ok, size = check_subspace(W26_BASIS, 26)
        row["W26_subspace"] = {"ok": ok, "size": size, "dim": 8}
    return row


def main():
    for n in (27, 28):
        row = report(n)
        print(row)
        if row["wt2_cube"]["bad"] or row["wt2_construction"]["bad"]:
            raise AssertionError(f"weight-2 certificate failed at N={n}")
        if row["wt1_construction"]["bad"] not in (0, None):
            raise AssertionError(f"weight-1 certificate failed at N={n}")
        if n == 27:
            if row["P_failures"]:
                raise AssertionError("P is not an origin separator at N=27")
            if not row["W26_subspace"]["ok"]:
                raise AssertionError("W26 subspace check failed")
            if row["wt1_construction"]["separator_degree"] != 9:
                raise AssertionError("expected weight-1 derivative degree bound 9")
            if row["wt2_construction"]["separator_degree"] != 13:
                raise AssertionError("expected weight-2 derivative degree bound 13")
            if row["wt2_cube"]["dim"] != 13:
                raise AssertionError("expected weight-2 paired cube dimension 13")


if __name__ == "__main__":
    main()
