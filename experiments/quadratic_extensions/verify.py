"""Independent verifier. Read JSON lines from stdin. No imports from the search."""
import json
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb

SIZES = (12, 16, 20, 24, 28)


class Invalid(ValueError):
    pass


def require(condition, detail):
    if not condition:
        raise Invalid(detail)


def expected(n):
    # Enumerate the two masks' weights and their intersection separately.
    yield "upper", ()
    yield "counts", ()
    for w in range(n):
        if w % 4 == 2:
            yield "slice", (w,)
    for w, size in product(range(n), repeat=2):
        if w % 4 != 2 or size % 2:
            continue
        for overlap in range(min(w, size) + 1):
            if not overlap % 2 and size - overlap <= n - 1 - w:
                for bit in (0, 1):
                    yield "derivative", (w, overlap, size - overlap, bit)
    for i, j, k in combinations_with_replacement(range(n), 3):
        if (i + k - j) % 2 == 0:
            yield "enlarged", (i, j - i, k - j, n - 1 - k)


def hard_shift_counts(n, values):
    # Add one tail bit at a time, tracking weight mod 4 and mask parity.
    require(len(values) == n // 2, "count vector")
    for j, answer in enumerate(values):
        table = Counter({(0, 0): 1})
        for i in range(n - 1):
            old = table.copy()
            for (weight, parity), count in old.items():
                table[(weight + 1) % 4, parity ^ (i < 2 * j)] += count
        require(table[2, 0] == answer, "shift count")


def upper(n, coeff):
    require(len(coeff) == n // 4 and all(c in (0, 1, 2) for c in coeff), "coefficients")
    # Pascal recurrence for every tail weight. The other face is unrestricted.
    row = [1]
    for w in range(n):
        p = sum(a * b for a, b in zip(row, coeff)) % 3
        for t in (0, 1):
            value = (1 - t) * p
            if t or w % 4 == 0:
                require(value == int(not (t or w)), f"upper at {(t, w)}")
        row = [1] + [(a + b) % 3 for a, b in zip(row, row[1:])] + [1]


def slice_upper(n, w, data):
    left, right = data
    require(len(left) - 1 + len(right) - 1 + 1 <= n // 2, "derivative degree")
    require(all(c in (0, 1, 2) for c in left + right), "derivative coefficients")
    # The factor 1-t handles all other inputs. Check the t=0 face on
    # every possible pair of overlap and outside weights.
    for u, v in product(range(w + 1), range(n - w)):
        dx = ((u + v) % 4 != 0) ^ ((w - u + v) % 4 != 0) ^ (w % 4 != 0)
        if not dx:
            a = sum(comb(u, j) * c for j, c in enumerate(left))
            b = sum(comb(v, j) * c for j, c in enumerate(right))
            require(a * b % 3 == int(u + v == 0), "derivative upper value")


@lru_cache(None)
def moments(factors):
    # Every ambient monomial supported on the directions pulls back to
    # the set of directions it touches. Any monomial using a missing bit
    # is identically zero. Every proper set of directions occurs in degree
    # <= d-1 by selecting one bit per direction.
    weights = [1]
    for factor in factors:
        weights += [(w * factor) % 3 for w in weights]
    require(weights[0] != 0, "origin")
    # Superset zeta transform gives every moment, including the constant.
    for i in range(len(factors)):
        half = 1 << i
        for base in range(0, len(weights), 2 * half):
            for j in range(base, base + half):
                weights[j] = (weights[j] + weights[j + half]) % 3
    return not any(weights[:-1])


def cube(n, d, data):
    dirs, coeff = data
    require(len(dirs) == len(coeff) == d, "dimension")
    require(all(c in (1, 2) for c in coeff), "nonzero factors")
    used = 0
    for v in dirs:
        require(0 < v < 1 << n and not v & used, "direction overlap or range")
        used |= v
    require(moments(tuple(coeff)), "nonzero moment")
    points = [0]
    for v in dirs:
        points += [x | v for x in points]
    return points


def mask(start, width):
    return ((1 << width) - 1) << start


def derivative(n, key, data):
    w, inside, outside, value = key
    a = mask(1, w)
    polar = mask(1, inside) | mask(w + 1, outside)
    for x in cube(n, n // 2, data):
        # Evaluate both weights directly. The linear perturbation cancels
        # because a is even and F(a)=0. T(x+a)+T(x)=T(a)+B_T(a,x).
        dx = (x.bit_count() % 4 != 0) ^ ((x ^ a).bit_count() % 4 != 0) ^ (w % 4 != 0)
        dx ^= (x & 1) * (value ^ ((x & polar).bit_count() % 2))
        require(dx == 0, f"derivative support {key}, x={x}")


def enlarged(n, key, data, certified):
    both, f_only, h_only, _ = key
    f = mask(1, both + f_only)
    h = mask(1, both) | mask(1 + both + f_only, h_only)
    for a in cube(n, n // 4, data):
        w = a.bit_count()
        require(not (a & 1 or w % 2 or (a & f).bit_count() % 2 or (a & h).bit_count() % 2),
                f"outside shift kernel {key}, a={a}")
        if w % 4:
            # B_T(a,a)=0 and B_T(a,1)=h(a)=0. These imply both
            # intersection sizes are even, whatever the remaining coefficients.
            require(w in certified, f"incomplete derivative coverage for weight {w}")


def verify(n, records):
    wanted = set(expected(n))
    require(set(records) == wanted, f"missing or extra classes at N={n}")
    counts = Counter()
    certified = set()
    # Validate every derivative shape before relying on coverage in enlarged().
    for kind, key in sorted(wanted, key=lambda tag: (tag[0] == "enlarged", tag)):
        data = records[kind, key]

        def check(obj):
            if kind == "counts":
                hard_shift_counts(n, obj)
            elif kind == "upper":
                upper(n, obj)
            elif kind == "slice":
                slice_upper(n, key[0], obj)
            elif kind == "derivative":
                derivative(n, key, obj)
            else:
                enlarged(n, key, obj, certified)

        check(data)
        if kind == "counts":
            bad = data.copy()
            bad[-1] += 1
        elif kind == "upper":
            bad = data.copy()
            bad[1] = (bad[1] + 1) % 3  # changes the value at weight four
        elif kind == "slice":
            bad = [data[0].copy(), data[1]]
            bad[0][1] = (bad[0][1] + 1) % 3  # changes the value at (2,0)
        else:
            bad = [data[0], data[1].copy()]
            bad[1][0] = 3 - bad[1][0]
        try:
            check(bad)
        except Invalid:
            counts["rejected"] += 1
        else:
            raise Invalid(f"tamper accepted at {n}, {kind}, {key}")
        counts[kind] += 1
        if kind == "derivative":
            certified.add(key[0])
    k = n // 4 - 1
    print(n, k, sum(comb(n, i) for i in range(k + 1)), counts["derivative"],
          counts["slice"], counts["enlarged"], counts["upper"], min(records["counts", ()]),
          counts["rejected"], 0)


def main():
    records = {n: {} for n in SIZES}
    for line in sys.stdin:
        kind, n, key, data = json.loads(line)
        tag = kind, tuple(key)
        require(n in records and tag not in records[n], "unexpected N or duplicate")
        records[n][tag] = data
    print("N K monomials derivatives slices enlarged upper min_shifts tamper_rejected violations")
    for n in SIZES:
        verify(n, records[n])


if __name__ == "__main__":
    main()
