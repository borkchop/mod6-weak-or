"""Graph and projective-incidence supports for Wave 54B."""

from __future__ import annotations


def cycle(b: int):
    return [tuple(sorted((i, (i + 1) % b))) for i in range(b)]


def path(b: int):
    return [(i, i + 1) for i in range(b - 1)]


def complete_graph(b: int):
    return [(i, j) for i in range(b) for j in range(i + 1, b)]


def star(b: int):
    return [(0, i) for i in range(1, b)]


def matching_plus(b: int):
    edges = [(i, i + 1) for i in range(0, b - 1, 2)]
    if b >= 4:
        edges.append((0, b - 1))
    return [tuple(sorted(e)) for e in edges]


def fano_lines():
    return [
        (0, 1, 2),
        (0, 3, 4),
        (0, 5, 6),
        (1, 3, 5),
        (1, 4, 6),
        (2, 3, 6),
        (2, 4, 5),
    ]


def sts9_lines():
    # AG(2,3): points (x,y) in {0,1,2}^2, index 3x+y.
    pts = [(x, y) for x in range(3) for y in range(3)]
    idx = {p: i for i, p in enumerate(pts)}
    lines = []
    # slope 0, inf, 1, 2
    for y in range(3):
        lines.append(tuple(idx[(x, y)] for x in range(3)))
    for x in range(3):
        lines.append(tuple(idx[(x, y)] for y in range(3)))
    for b in range(3):
        lines.append(tuple(idx[(x, (x + b) % 3)] for x in range(3)))
        lines.append(tuple(idx[(x, (2 * x + b) % 3)] for x in range(3)))
    return [tuple(sorted(L)) for L in lines]


def _norm(v):
    v = list(v)
    for x in v:
        if x % 3:
            inv = 1 if x % 3 == 1 else 2
            return tuple((inv * y) % 3 for y in v)
    raise ValueError("zero vector")


def pg23_points():
    pts = []
    seen = set()
    for x in range(3):
        for y in range(3):
            for z in range(3):
                if x == y == z == 0:
                    continue
                n = _norm((x, y, z))
                if n not in seen:
                    seen.add(n)
                    pts.append(n)
    return pts


def pg23_lines():
    pts = pg23_points()
    idx = {p: i for i, p in enumerate(pts)}
    lines = []
    seen = set()
    # lines are 2-flats: solutions of a.x = 0, a nonzero, up to scale
    for a in pts:
        line = []
        for p in pts:
            if sum(a[i] * p[i] for i in range(3)) % 3 == 0:
                line.append(idx[p])
        key = tuple(sorted(line))
        if key not in seen:
            seen.add(key)
            lines.append(key)
    return lines


def supports_text(supports) -> str:
    return ";".join(",".join(str(x) for x in S) for S in supports)


def family_supports(name: str, b: int):
    table = {
        "cycle": cycle,
        "path": path,
        "k": complete_graph,
        "star": star,
        "matching": matching_plus,
    }
    if name == "fano":
        return fano_lines()
    if name == "sts9":
        return sts9_lines()
    if name == "pg23":
        return pg23_lines()
    if name == "uni":
        return [(i,) for i in range(b)]
    if name in table:
        return table[name](b)
    raise KeyError(name)


if __name__ == "__main__":
    print("fano", fano_lines(), "nlines", len(fano_lines()))
    print("sts9", sts9_lines(), "nlines", len(sts9_lines()))
    L = pg23_lines()
    print("pg23 npts", len(pg23_points()), "nlines", len(L), "sizes", sorted({len(x) for x in L}))
    # every pair in exactly one line
    from collections import Counter
    c = Counter()
    for line in L:
        for i in range(len(line)):
            for j in range(i + 1, len(line)):
                c[(line[i], line[j])] += 1
    print("pg23 pair multiplicity", set(c.values()), "npairs", len(c))
