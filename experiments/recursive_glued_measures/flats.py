"""Linear zero flats and alternating F3 measures on those flats."""
from core import zeros


def max_linear_zero_dim(q, n, node_limit=1_500_000):
    """Exact maximum dimension of a linear zero subspace, or a lower bound.

    Returns (dimension, nodes, complete).
    """
    zero_set = set(zeros(q))
    best = 0
    nodes = 0
    complete = True

    def extend(dim, span, candidates):
        nonlocal best, nodes, complete
        nodes += 1
        if nodes > node_limit:
            complete = False
            return
        if dim > best:
            best = dim
        if dim + min(len(candidates), n - dim) <= best:
            return
        span_set = set(span)
        for index, vector in enumerate(candidates):
            if not complete:
                return
            new_points = [x ^ vector for x in span]
            if all(point in zero_set for point in new_points):
                new_span = span + new_points
                pivot = 1 << (vector.bit_length() - 1)
                new_set = span_set | set(new_points)
                new_candidates = [
                    u
                    for u in candidates[index + 1 :]
                    if (u & pivot) == 0 and u not in new_set
                ]
                extend(dim + 1, new_span, new_candidates)

    extend(0, [0], sorted(x for x in zero_set if x))
    return best, nodes, complete


def enumerate_linear_zero_flats(q, n, cap=1200):
    zero_set = set(zeros(q))
    flats = []

    def extend(span, candidates):
        if len(flats) >= cap:
            return
        flats.append(tuple(span))
        span_set = set(span)
        for index, vector in enumerate(candidates):
            if len(flats) >= cap:
                return
            new_points = [x ^ vector for x in span]
            if all(point in zero_set for point in new_points):
                new_span = span + new_points
                pivot = 1 << (vector.bit_length() - 1)
                new_set = span_set | set(new_points)
                new_candidates = [
                    u
                    for u in candidates[index + 1 :]
                    if (u & pivot) == 0 and u not in new_set
                ]
                extend(new_span, new_candidates)

    extend([0], sorted(x for x in zero_set if x))
    return flats


def independent_coordinates(span):
    pivots = {}
    for vector in span:
        value = vector
        for pivot, row in list(pivots.items()):
            if (value >> pivot) & 1:
                value ^= row
        if value:
            pivot = value.bit_length() - 1
            for old in list(pivots):
                if (pivots[old] >> pivot) & 1:
                    pivots[old] ^= value
            pivots[pivot] = value
    return sorted(pivots)


def alternating_measure(span):
    """F3 alternating measure on a linear flat, using independent coordinates.

    Weight is (-1) to the coordinate parity, encoded as 1 or 2. The origin
    is normalized to 1.
    """
    coords = independent_coordinates(span)
    mu = {}
    for x in span:
        parity = sum((x >> c) & 1 for c in coords) % 2
        mu[x] = 1 if parity == 0 else 2
    if mu.get(0, 0) == 2:
        mu = {x: (2 * w) % 3 for x, w in mu.items()}
    return mu


def flat_dimension(span):
    size = len(span)
    dim = size.bit_length() - 1
    if 1 << dim != size:
        raise ValueError("span is not a power of two")
    return dim
