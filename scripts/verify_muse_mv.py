#!/usr/bin/env python3
"""Independent, exhaustive mod-6 certificate checks. Requires only NumPy."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, perm, prod
from pathlib import Path
import argparse
import json
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1] / "experiments/muse_mv"
START = time.monotonic()
FULL = {1, 2, 3, 4, 5}
CANON = {1, 3, 4}
CLOSED = {1, 3, 4, 5}


def require(test, msg="certificate mismatch"):
    if not test:
        raise ValueError(msg)


def rejected(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise RuntimeError("tamper accepted")


def budget():
    if time.monotonic() - START > 165:
        raise TimeoutError("verification time budget")


def rows(path):
    return [json.loads(line) for line in (ROOT / path).read_text().splitlines()]


def dense(u, v, allowed=FULL):
    """Full Gram pass in integer arithmetic for bases."""
    require(u.ndim == 2 and u.shape == v.shape and u.size > 0)
    for a in (u, v):
        require(a.dtype.kind in "iu" and a.min() >= 0 and a.max() < 6)
    g = u.astype(np.int32) @ v.astype(np.int32).T % 6
    require(not g.diagonal().any(), "diagonal")
    counts = np.bincount(g.ravel(), minlength=6)
    require(counts[0] == len(u), "off-diagonal")
    require(all(not counts[i] or i in allowed for i in FULL), "residue")
    return g


def check_vectors(u, v, allowed=FULL):
    g = dense(u, v, allowed)
    bad = u.copy()
    bad[0] = u[1]
    rejected(dense, bad, v, allowed)
    return g


def pr69(m):
    """Recreate PR #69 in its original order and dimension."""
    w = []
    for i in range(m - 1):
        for a, b in combinations([j for j in range(m - 1) if i != j], 2):
            x = [0] * (m - 1)
            x[i], x[a], x[b] = 5, 1, 1
            w.append(x)
    for support in combinations(range(m - 1), 4):
        w.append([int(i in support) for i in range(m - 1)])
    w = np.array(w)
    return np.c_[np.ones(len(w), dtype=int), -w] % 6, np.c_[(w * w).sum(1), w] % 6


def factor(a, p):
    """A = U V^T. Each elimination saves one nonzero column and its pivot row."""
    a = np.asarray(a % p, dtype=np.int16)
    cols, rows_ = [], []
    for j in range(a.shape[1]):
        hits = np.flatnonzero(a[:, j])
        if not len(hits):
            continue
        i = hits[0]
        col, row = a[:, j].copy(), a[i] * a[i, j] % p  # inversion in F2/F3
        cols.append(col)
        rows_.append(row)
        a[hits, j:] = (a[hits, j:] - col[hits, None] * row[j:]) % p
    if not cols:
        return tuple(np.empty((n, 0), dtype=np.int16) for n in a.shape)
    return np.stack(cols, 1), np.stack(rows_, 1)


def rank(a, p):
    return factor(a, p)[0].shape[1]


def combine(f2, f3):
    width = max(f2[0].shape[1], f3[0].shape[1])
    result = []
    for a, b in zip(f2, f3):
        out = np.zeros((len(a), width), dtype=np.int16)
        out[:, : a.shape[1]] += 3 * a
        out[:, : b.shape[1]] += 4 * b
        result.append(out % 6)
    return tuple(result)


def bases(pr_path=None):
    result = {}
    for sym, sizes in [("sym", [50, 80, 196, 192]), ("nonsym", [59, 87, 196, 192])]:
        for m, size in enumerate(sizes, 5):
            name = f"{sym}_m{m}"
            obj = json.loads((ROOT / "bases" / (name + ".json")).read_text())
            u, v = np.array(obj["u"]), np.array(obj.get("v", obj["u"]))
            require((obj["M"], obj["m"]) == u.shape == (size, m))
            require(obj["symmetric"] == (sym == "sym"))
            if sym == "sym":
                require(np.array_equal(u, v))
            result[name] = check_vectors(u, v)
    for m in (7, 8):
        require(np.array_equal(result[f"nonsym_m{m}"], result[f"sym_m{m}"]))
    reference = {}
    if pr_path:
        reference = {
            x["m"]: x
            for x in json.loads(pr_path.read_text())["witnesses"]
            if x["construction"] != "grolmusz-classic"
        }
    for m, size in enumerate([238, 378, 570, 825, 1155, 1573], 9):
        u, v = pr69(m)
        if pr_path:
            require(
                np.array_equal(u, reference[m]["U"])
                and np.array_equal(v, reference[m]["V"])
            )
        g = check_vectors(u, v)
        f = [factor(g, p) for p in (2, 3)]
        require(all(t[0].shape == (size, m - 1) for t in f))
        compressed = check_vectors(*combine(*f))
        require(np.array_equal(g, compressed))
        result[f"pr{m}"] = compressed
    return result


def orbit_size(m, pattern):
    marks = Counter(map(tuple, pattern[2:]))
    return perm(m, len(pattern) - 2) // prod(factorial(v) for v in marks.values())


def orbit_vectors(m, patterns):
    """For small certificates, materialize every vector explicitly."""
    u, v = [], []
    for a, b, *marks in patterns:
        for order in sorted(set(permutations(map(tuple, marks)))):
            for positions in combinations(range(m), len(marks)):
                x, y = [a] * m, [b] * m
                for i, (s, t) in zip(positions, order):
                    x[i], y[i] = (a + s) % 6, (b + t) % 6
                u.append(x)
                v.append(y)
    return np.array(u), np.array(v)


def orbit_check(cert, allowed=FULL):
    """Count *all* ordered pairs by fixing one left placement.

    Enumerate right slots on the left support or outside it, with the latter
    assigned by falling factorial. The diagonal must be the only zero class.
    """
    m, size, patterns = cert
    for a, b, *marks in patterns:
        require(0 <= a < 6 and 0 <= b < 6 and len(marks) <= min(m // 2, 5))
        require(all(0 < x < 6 and 0 < y < 6 for x, y in marks))
    sizes = [orbit_size(m, p) for p in patterns]
    require(sum(sizes) == size)
    hist = [0] * 6
    for i, (a, _, *left) in enumerate(patterns):
        u = [a] * m
        for pos, (x, _) in enumerate(left):
            u[pos] = (a + x) % 6
        for j, (_, b, *right) in enumerate(patterns):
            divisor = prod(factorial(v) for v in Counter(map(tuple, right)).values())
            local = [0] * 6
            for r in range(min(len(left), len(right)) + 1):
                ways = perm(m - len(left), len(right) - r)
                for slots in combinations(range(len(right)), r):
                    for targets in permutations(range(len(left)), r):
                        # Actual dot product with a representative right vector.
                        v = [b] * m
                        overlap = dict(zip(slots, targets))
                        outside = iter(range(len(left), m))
                        for k, (_, y) in enumerate(right):
                            pos = overlap[k] if k in overlap else next(outside)
                            v[pos] = (b + y) % 6
                        dot = sum(x * y for x, y in zip(u, v)) % 6
                        diag = (
                            i == j
                            and r == len(left)
                            and all(left[t] == right[s] for s, t in overlap.items())
                        )
                        require(
                            (dot == 0) == diag and (diag or dot in allowed), "orbit dot"
                        )
                        local[dot] += ways
            require(sum(local) == sizes[j] * divisor)
            for z, n in enumerate(local):
                require(n % divisor == 0)
                hist[z] += sizes[i] * (n // divisor)
    require(hist[0] == size and sum(hist) == size**2)
    return hist


def verify_orbit(cert, allowed=FULL):
    hist = orbit_check(cert, allowed)
    bad = json.loads(json.dumps(cert))
    # Change a coordinate pattern, then test an off-diagonal duplicate.
    bad[2][0][1] = (bad[2][0][1] + 1) % 6
    if sum(x for x, _ in bad[2][0][2:]) % 6 == (-cert[0] * bad[2][0][0]) % 6:
        # Change one marked component where the opposite entry is nonzero.
        a, b, *marks = cert[2][0]
        for k, (x, y) in enumerate(marks):
            if (a + x) % 6:
                bad[2][0][k + 2][1] = y % 5 + 1
                break
    rejected(orbit_check, bad, allowed)
    m, n, p = cert
    rejected(orbit_check, (m, n + orbit_size(m, p[0]), p + [p[0]]), allowed)
    return hist


def classic(limit=128):
    """PR #69 convention, including the cost of the constant coefficient."""
    best = [0] * (limit + 1)
    for w in range(1, limit):
        powers = []
        for p in (2, 3):
            q, opts = p, []
            while True:
                if q * q > w:
                    # Binomial inversion by forward differences.
                    values = [int((w - i) % q != 0) for i in range(w + 1)]
                    support = set()
                    for d in range(w + 1):
                        if values[0]:
                            support.add(d)
                        values = [(y - x) % p for x, y in zip(values, values[1:])]
                    opts.append(support)
                if q > w:
                    break
                q *= p
            powers.append(opts)
        for x, y in product(*powers):
            for h in range(w + 1, limit + 1):
                dim = sum(comb(h, d) for d in x | y)
                if dim > limit:
                    break
                best[dim] = max(best[dim], comb(h, w))
    for m in range(1, limit + 1):
        best[m] = max(best[m], best[m - 1])
    return best


def finite():
    baseline = classic()
    require(baseline[48] == 84 and baseline[64] == 120)
    certs = rows("captures.jsonl")
    require([c[0] for c in certs] == list(range(16, 129)))
    for cert in certs:
        budget()
        m, n, _ = cert
        verify_orbit(cert)
        shell = comb(m - 1, 5) + (m - 1) * (m - 2)
        require(n > max(shell, baseline[m], comb(m, 5)))
        if m in (16, 17, 20, 24, 32, 48, 56, 64, 96, 128):
            print("orbit", m, n, "classic", baseline[m], "shell", shell)
    print("ORBITS VERIFIED 113/113 TAMPER_REJECTED 226/226")


def restricted():
    d = json.loads((ROOT / "pr75.json").read_text())
    g = check_vectors(np.array(d["U"]), np.array(d["V"]), CANON)
    require(g.shape == (35, 35))
    result = {"pr75": g}
    for s, allowed in [("134", CANON), ("1345", CLOSED)]:
        certs = rows(f"s{s}.jsonl")
        require([c[0] for c in certs] == list(range(6, 13)))
        for cert in certs:
            hist = verify_orbit(cert, allowed)
            m, n, patterns = cert
            g = check_vectors(*orbit_vectors(m, patterns), allowed)
            require(
                len(g) == n and np.bincount(g.ravel(), minlength=6).tolist() == hist
            )
            result[f"s{s}_{m}"] = g
    return result


def border(matrix, col, row, p, other=None):
    """Rank data for a one-row/one-column extension.

    The same pivots can optionally project another form onto the left/right
    null spaces, for lower bounds on higher-degree residue filters.
    """
    a, c, b = (np.asarray(z % p, dtype=np.int16) for z in (matrix, col, row))
    h = None if other is None else (other % p).astype(np.int16)
    r = gamma = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[:, j])
        if not len(nz):
            continue
        i = nz[0]
        r += 1
        left = a[:, j] * a[i, j] % p
        right = a[i] * a[i, j] % p
        gamma = (gamma + int(b[j]) * int(c[i]) * int(a[i, j])) % p
        c = (c - left * c[i]) % p
        b = (b - right * b[j]) % p
        a[nz, j:] = (a[nz, j:] - left[nz, None] * a[i, j:]) % p
        if h is not None:
            h[nz] = (h[nz] - left[nz, None] * h[i]) % p
            ids = np.flatnonzero(right)
            h[:, ids] = (h[:, ids] - h[:, [j]] * right[ids]) % p
    data = (r, not c.any(), not b.any(), gamma)
    return data if h is None else (data, rank(h, p))


def or_data(g, p):
    ones = np.ones(len(g), dtype=int)
    return border(1 - g, ones, ones, p)


def or_rank(parts, p):
    # J - tensor(K_i), K_i=J-G_i. Membership of the all-ones vector in
    # either space of the product is equivalent to membership in every factor.
    r, cols, rows_, gamma = zip(*parts)
    R = prod(r)
    if all(cols) and all(rows_):
        return R - int(prod(gamma) % p == 1)
    return R + int(not all(cols) and not all(rows_))


def center(a):
    return a - a[:, [0]] - a[[0], :]  # zero diagonal


def sum_data(g):
    return border(center(g), g[:, 0], g[0], 3)


def sum_rank(parts):
    # With all but one index fixed to zero, the rows and columns span the
    # sum kernel. Subtracting their common anchor gives a block arrow matrix.
    r, cols, rows_, gamma = zip(*parts)
    if all(cols) and all(rows_):
        return sum(r) + int(sum(gamma) % 3 != 0)
    return sum(r) + int(not all(cols)) + int(not all(rows_))


def filter_hist(gs, mode):
    """Push the exact ordered-pair multiplicities through a CRT filter."""
    hist = Counter({0: 1})
    for g in gs:
        counts = np.bincount(g.ravel(), minlength=6)
        new = Counter()
        for x, nx in hist.items():
            for y, ny in enumerate(counts):
                if not ny:
                    continue
                binary = (x + y - x * y) % 2
                if mode == "or":
                    ternary = x + y - x * y
                elif mode == "square":
                    ternary = x + y * y
                elif mode == "sum":
                    ternary = x + y
                else:
                    raise ValueError(mode)
                z = (3 * binary + 4 * ternary) % 6
                require((z == 0) == (x == y == 0), "collision")
                new[z] += nx * int(ny)
        hist = new
    size = prod(map(len, gs))
    require(hist[0] == size and sum(hist.values()) == size * size)
    return hist


def raw_rank_info(g):
    h = g * g % 3
    projected, extra = border(center(g), g[:, 0], g[0], 3, center(h))
    return or_data(g, 2), sum_data(h), projected[0], extra


def optimize_full(gs):
    """Return exact optimal two-factor ranks for the uploaded and PR #69 bases."""
    # All reduced degree <=2 ternary solutions, coefficient order x,y,x²,xy,y².
    forms = []
    for c in product(range(3), repeat=5):
        if all(
            sum(v * w for v, w in zip(c, (i, j, i * i, i * j, j * j))) % 3
            for i, j in product(range(3), repeat=2)
            if i + j
        ):
            forms.append(c)
    require(len(forms) == 6 and all(a == b == 0 and c and e for a, b, c, d, e in forms))
    require(all(c == e for a, b, c, d, e in forms if not d))
    data = {}
    for name, g in gs.items():
        budget()
        require(set(np.unique(g)) == FULL | {0})
        data[name] = raw_rank_info(g)
        require(data[name][0][0] >= 5)
    pairs = []
    for x, y in combinations_with_replacement(gs, 2):
        (a, b, r, s), (u, v, t, w) = data[x], data[y]
        r2 = or_rank([a, u], 2)
        r3 = sum_rank([b, v])
        # For maximal mixed exponents (2,2), (2,1), (1,2), first kill
        # constants on both factors and kill the linear form on squared ones.
        # With just xy the disjoint restrictions of the pure squares add.
        require(min(s * w, s * t, r * w, r * t + s + w) >= r3, f"bound {x} {y}")
        filter_hist([gs[x], gs[y]], "square")
        pairs.append([x, y, r2, r3, len(gs[x]) * len(gs[y])])
    # At k >= 4 binary OR alone exceeds the budget. For k=3 check the
    # small remaining cases by the centered rank bounds proved in the note.
    for xyz in combinations_with_replacement(gs, 3):
        abc = [data[x] for x in xyz]
        if or_rank([d[0] for d in abc], 2) <= 128:
            require(all(d[2] >= 5 and d[3] >= 13 for d in abc))
    return pairs


def restricted_lifts(gs):
    for allowed in (CANON, CLOSED):
        for x, y in product(allowed | {0}, repeat=2):
            z = (x + y + 5 * x * y) % 6
            require(z in (allowed if x + y else {0}))
    records = []
    for name, g in gs.items():
        d2, d3 = or_data(g, 2), or_data(g, 3)
        for k in (1, 2, 3, 4, 8, 16):
            r2, r3 = or_rank([d2] * k, 2), or_rank([d3] * k, 3)
            if k == 1:
                require((r2, r3) == (rank(g, 2), rank(g, 3)))
            hist = filter_hist([g] * k, "or")
            require(set(hist) - {0} <= (CLOSED if name.startswith("s1345") else CANON))
            records.append([name, k, r2, r3, len(g) ** k])
    return records


def trim(g):
    """Most populous equal rows of the squared Gram, largest classes first."""
    h = g * g % 3
    _, labels, sizes = np.unique(h, axis=0, return_inverse=True, return_counts=True)
    labels = labels.reshape(-1)
    order = sorted(range(len(sizes)), key=lambda i: (-sizes[i], i))
    for n in range(22, 29):
        idx = np.flatnonzero(np.isin(labels, order[:n]))
        yield f"trim{n}", g[np.ix_(idx, idx)]


def derived(gs):
    result = dict(trim(gs["sym_m8"]))
    # Use the 49-point S134 seed as labels. Take the last ternary-zero fiber.
    seed = gs["s134_6"]
    ids = np.flatnonzero(seed[-1] % 3 == 0)
    binary = seed[np.ix_(ids, ids)] % 2
    require(len(ids) == 7 and np.array_equal(binary, 1 - np.eye(7, dtype=int)))
    for n in range(22, 29):
        # Independently grow the ternary label set. Input ranks may be
        # unbalanced; only the final CRT maximum determines the budget.
        ternary = 1 - np.eye(n, dtype=int)
        g = (
            3 * np.kron(binary, np.ones((n, n), int)) + 4 * np.tile(ternary, (7, 7))
        ) % 6
        result[f"grid{n}"] = g
    for name, g in result.items():
        require(
            np.array_equal(
                g,
                check_vectors(
                    *combine(factor(g, 2), factor(g, 3)),
                    CANON if name.startswith("grid") else FULL,
                ),
            )
        )
    return result


def mixed(gs, extra):
    result = []
    names = ["sym_m7", "nonsym_m6", "pr9"] + list(extra)
    data = {x: (or_data(gs[x], 2), sum_data(gs[x] ** 2)) for x in names}
    for x, y in combinations_with_replacement(names, 2):
        a, b = data[x]
        u, v = data[y]
        r2, r3 = or_rank([a, u], 2), sum_rank([b, v])
        if max(r2, r3) <= 48:
            filter_hist([gs[x], gs[y]], "square")
            result.append([x, y, r2, r3, len(gs[x]) * len(gs[y])])
    return result


def pair_vectors(g, h, mode):
    """Explicit rank-minimal CRT vectors without constructing a giant Gram."""
    outputs = []
    for p in (2, 3):
        use_or = p == 2 or mode == "or"
        first = factor(g if use_or else g * g, p)
        second = factor(h if use_or else h * h, p)
        both = []
        for side, (x, y) in enumerate(zip(first, second)):
            features = [np.repeat(x, len(h), axis=0), np.tile(y, (len(g), 1))]
            if use_or:
                features.append((-1) ** side * np.kron(x, y))
            both.append(np.column_stack(features) % p)
        # Compress UV^t = A (B^t D) C^t after factoring U=AB^t, V=CD^t.
        (a, b), (c, d) = [factor(z, p) for z in both]
        left, right = factor(b.T @ d, p)
        outputs.append((a @ left % p, c @ right % p))
    return combine(*outputs), [xy[0].shape[1] for xy in outputs]


def direct(u, v, allowed=FULL):
    """Evaluate every single pair, including both orientations, in blocks."""
    require(u.shape == v.shape and u.ndim == 2 and 0 < len(u))
    for x in (u, v):
        require(x.dtype.kind in "iu" and x.min() >= 0 and x.max() < 6)
    # Entries and every possible partial sum are exact binary32 integers.
    require(u.shape[1] * 25 < 2**24)
    u, v = u.astype("float32"), v.astype("float32")
    table = np.array([i % 6 in allowed for i in range(25 * u.shape[1] + 1)])
    for i in range(0, len(u), 1024):
        budget()
        for j in range(0, len(v), 4096):
            block = (u[i : i + 1024] @ v[j : j + 4096].T).astype(np.int32)
            ii = np.arange(max(i, j), min(i + len(block), j + block.shape[1]))
            diag = (ii - i, ii - j)
            require(not (block[diag] % 6).any(), "diagonal")
            block[diag] = min(allowed)
            require(table[block].all(), "off-diagonal")


def split(gs, materialize=False):
    # Binary labels from two copies of the unit clique via PR #75. The other
    # factor uses all 2-subsets, with inner product 2 minus the intersection.
    ids = [73, 93, 96, 125, 174, 187, 195]
    g = gs["sym_m7"][np.ix_(ids, ids)]
    a = g[:, :, None, None]
    b = g[None, None, :, :]
    x = ((a + b - a * b).transpose(0, 2, 1, 3).reshape(49, 49)) % 6
    require(np.array_equal(x, 1 - np.eye(49, dtype=int)))
    incidence = np.zeros((comb(48, 2), 48), dtype=int)
    for i, pair in enumerate(combinations(range(48), 2)):
        incidence[i, list(pair)] = 1
    y = check_vectors(incidence, 1 - incidence, {1, 2})
    f2, f3 = factor(x, 2), factor(y, 3)
    require(f2[0].shape == (49, 48) and f3[0].shape == (1128, 48))
    # 3x+4y zero iff both factors match, including either axis.
    for i, j in product(np.unique(x), np.unique(y)):
        require(((3 * i + 4 * j) % 6 == 0) == (i == j == 0))
    if materialize:
        return combine(
            tuple(np.repeat(z, len(y), axis=0) for z in f2),
            tuple(np.tile(z, (len(x), 1)) for z in f3),
        )
    return [["unit49", "pairs48", 48, 48, len(x) * len(y)]]


def explicit(case):
    if case == "split":
        u, v = split(bases(), True)
        allowed = FULL
    elif case.isdigit():
        cert = next(c for c in rows("captures.jsonl") if c[0] == int(case))
        m, n, patterns = cert
        require(n <= 50000, "use the orbit pass for larger families")
        u, v = orbit_vectors(m, patterns)
        require(u.shape == (n, m))
        allowed = FULL
    else:
        gs = bases() | restricted()
        gs.update(derived(gs))
        x, y, mode = case.split(",")
        g, h = gs[x], gs[y]
        require(mode in ("or", "square") and len(g) * len(h) <= 50000)
        hist = filter_hist([g, h], mode)
        (u, v), ranks = pair_vectors(g, h, mode)
        require(ranks[0] == or_rank([or_data(a, 2) for a in (g, h)], 2))
        r3 = (
            or_rank([or_data(a, 3) for a in (g, h)], 3)
            if mode == "or"
            else sum_rank([sum_data(a * a) for a in (g, h)])
        )
        require(ranks[1] == r3 and u.shape == (hist[0], max(ranks)))
        allowed = set(hist) - {0}
        print("ranks", ranks, flush=True)
    direct(u, v, allowed)
    u[0] = u[1]
    rejected(direct, u, v, allowed)
    print(
        case,
        "m",
        u.shape[1],
        "M",
        len(u),
        "pairs",
        len(u) ** 2,
        "VERIFIED 1/1 TAMPER_REJECTED 1/1",
    )


def iterate_mixed(gs):
    # At every internal node H'=(H_left+H_right)^2 is Boolean OR.
    # At the root we need rank of the sum itself, not its square.
    records = []
    for name in ("sym_m7", "sym_m8", "nonsym_m6", "trim22", "grid25", "s134_6", "pr9"):
        g = gs[name]
        a = or_data(g, 2)
        r, c, b, t = or_data(g * g, 3)
        for k in (2, 4, 8, 16):
            half = k // 2
            if c and b and t == 1:
                arrow = (r**half - 1, True, True, 0)
            else:
                require(not c and not b)
                arrow = (r**half, True, True, 2)
            r2 = or_rank([a] * k, 2)
            r3 = sum_rank([arrow, arrow])
            if k == 2:
                require(r3 == sum_rank([sum_data(g * g)] * 2))
            # Validate every residue transition and its multiplicity.
            counts = Counter(
                dict(enumerate(map(int, np.bincount(g.ravel(), minlength=6))))
            )
            for depth in range(k.bit_length() - 1):
                nxt = Counter()
                for x, y in product(counts, repeat=2):
                    z = (3 * (x + y - x * y) + 4 * (x * x + y * y)) % 6
                    require((z == 0) == (x == y == 0))
                    nxt[z] += counts[x] * counts[y]
                counts = nxt
            require(
                counts[0] == len(g) ** k and sum(counts.values()) == len(g) ** (2 * k)
            )
            records.append([name, k, r2, r3, len(g) ** k])
    return records


def binomial_coefficients(values, p):
    a = np.array(values, dtype=np.int32)
    result = []
    while len(a):
        result.append(int(a[0]))
        a = np.diff(a) % p
    return result


def bbr_values(A, B, long):
    # B is the place value of the top ternary digit, not the full period.
    k = A * (3 * B if long else 2 * B + 1) - 1
    inv = pow(A, -1, 3 * B)
    out = []
    for w in range(k + 1):
        t = (w * inv) % (3 * B)
        high, low = divmod(t, B)
        f = (1 if low else high) if long else (int(bool(low)) + high) % 3
        out.append((int(w % A != 0), f))
    return out


def check_bbr(values, A, B, long):
    require(values[0] == (0, 0) and all(any(v) for v in values[1:]))
    degrees = []
    for p, bound, seq in zip((2, 3), (A - 1, 2 * B - 1 if long else B), zip(*values)):
        coeff = binomial_coefficients(seq, p)
        degree = max(i for i, x in enumerate(coeff) if x)
        require(degree == bound)
        require(
            all(
                sum(comb(w, j) * coeff[j] for j in range(min(degree, w) + 1)) % p == x
                for w, x in enumerate(seq)
            )
        )
        degrees.append(degree)
    return degrees


def bbr(gs):
    # An actual subfamily of the supplied 196-point witness.
    ids = [73, 93, 96, 125, 174, 187, 195]
    small = gs["sym_m7"][np.ix_(ids, ids)]
    require(np.array_equal(small, 1 - np.eye(7, dtype=int)))
    require(rank(small, 2) == rank(small, 3) == 6)
    # The two-symbol OR on the unit subalphabet stays in {0,1}.
    require(set(filter_hist([small] * 2, "or")) == {0, 1})
    base = gs["sym_m7"]
    require(
        (rank(base, 2), rank(1 - base, 2), rank(base**2, 3), rank(1 - base**2, 3))
        == (6, 7, 27, 28)
    )
    records = []
    for A, B in [(2, 1), (4, 3), (8, 9), (16, 9), (32, 27)]:
        for long in (False, True):
            values = bbr_values(A, B, long)
            degrees = check_bbr(values, A, B, long)
            bad = values.copy()
            bad[A] = (0, 0)
            rejected(check_bbr, bad, A, B, long)
            k = len(values) - 1
            # Append the entire supplied base with a CRT gate. All possible
            # off-diagonal and diagonal residues, with exact multiplicities.

            hist = list(map(int, np.bincount(base.ravel(), minlength=6)))
            q = 49 if B >= 9 and k < 2000 else 7
            # Nonconstant Hamming components on the q-ary alphabet.
            ranks = []
            for p, seq in zip((2, 3), zip(*values)):
                coefs = binomial_coefficients(seq, p)
                ranks.append(
                    sum(comb(k, j) * (q - 1) ** j for j, c in enumerate(coefs) if c)
                )
            r2, r3 = 6 + 7 * ranks[0], 27 + 28 * ranks[1]
            n = len(base) * q**k
            total = zeros = 0
            for w, (f2, f3) in enumerate(values):
                pairs = q**k * comb(k, w) * (q - 1) ** w
                for x, number in enumerate(hist):
                    z = (3 * (x + f2 - x * f2) + 4 * (x * x + (1 - x * x) * f3)) % 6
                    require((z == 0) == (w == 0 and x == 0))
                    if not z:
                        zeros += pairs * number
                    total += pairs * number
            require(zeros == n and total == n * n)
            records.append([A, B, int(long), k, q, *degrees, r2, r3, n])
    trials = len(records)
    print(f"BBR VERIFIED {trials}/{trials} TAMPER_REJECTED {trials}/{trials}")

    return records


def lift_table(pr_path=None):
    gs = bases(pr_path)
    rejected(filter_hist, [gs["sym_m7"]] * 2, "or")
    rejected(filter_hist, [gs["sym_m7"]] * 2, "sum")
    print("UNSAFE FILTERS TAMPER_REJECTED 2/2")
    records = {"full": optimize_full(gs)}
    seeds = restricted()
    records["or"] = restricted_lifts(seeds)
    gs.update(seeds)
    extra = derived(gs)
    gs.update(extra)
    records["mixed"] = mixed(gs, extra)
    records["balanced"] = iterate_mixed(gs)
    records["split"] = split(gs)
    records["bbr"] = bbr(gs)
    print("BASES VERIFIED 20/20 TAMPER_REJECTED 20/20")
    print("RESTRICTED VERIFIED 15/15 TAMPER_REJECTED 15/15")
    print("DERIVED VERIFIED 14/14 TAMPER_REJECTED 14/14")
    return records


def validate_record(claim, recomputed):
    require(
        len(claim) == len(recomputed) and claim[:-3] == recomputed[:-3], "construction"
    )
    for i, field in enumerate(("binary rank", "ternary rank", "size"), -3):
        require(type(claim[i]) is int and claim[i] == recomputed[i], field)


def verify_table(expected):
    lines = rows("lifts.jsonl")
    require(list(expected) == [t[0] for t in lines if t[1] == 0])
    i = 0
    for section, data in expected.items():
        for j, record in enumerate(data):
            good = [section, j, *record]
            validate_record(lines[i], good)
            for pos in (-1, -2, -3):
                bad = lines[i].copy()
                bad[pos] += 1
                rejected(validate_record, bad, good)
            i += 1
    require(i == len(lines))
    print(f"LIFTS VERIFIED {i}/{i} TAMPER_REJECTED {3 * i}/{3 * i}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--emit", type=Path, help="write recomputed lift records to a separate file"
    )
    parser.add_argument(
        "--pr69", type=Path, help="optionally compare against the original PR JSON"
    )
    parser.add_argument(
        "--direct", nargs="+", metavar="CASE", help="dimension or left,right,or|square"
    )
    args = parser.parse_args()
    if args.emit:
        with args.emit.open("x") as out:
            for section, records in lift_table(args.pr69).items():
                for i, record in enumerate(records):
                    print(
                        json.dumps([section, i] + record, separators=(",", ":")),
                        file=out,
                    )
    elif args.direct:
        for key in args.direct:
            explicit(key)
    else:
        finite()
        verify_table(lift_table(args.pr69))
