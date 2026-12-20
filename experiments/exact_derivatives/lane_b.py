"""Check the degree gate after authenticating all Lane A pairs. No search imports."""
from copy import deepcopy
import csv
from itertools import product
import json
from math import comb, prod

from verify import ROOT, audit, reject, require, welch


# Head masks use bit 0 for the coefficient of 1, just as in the field ANF.
GRID = list(product(range(16), range(25)))


def coefficients(values):
    """Direct Mobius inversion, one coefficient per monomial profile."""
    result = {}
    for s, k in GRID:
        result[s, k] = sum((-1)**((s ^ x).bit_count()+k-t) * comb(k, t) * v
                           for (x, t), v in values.items() if x & s == x and t <= k) % 3
    return {key: v for key, v in result.items() if v}


def degree(values):
    return max(s.bit_count()+k for s, k in coefficients(values))


def verify_combiner(cert, k):
    n = 28
    require((cert['family'], cert['n'], cert['K'], cert['target']) ==
            ('welch', n, k, 4), 'wrong problem')
    entries = cert['P_values']
    p = {(x, t): c for x, t, c in entries}
    require(len(p) == len(entries) and p.get((0, 0)) == 1, 'bad P table')
    require(all(key in GRID and c in (1, 2) for key, c in p.items()), 'bad P entry')
    require(degree(p) == k, 'P degree')

    def q(x, t):
        return welch(x + 16*(t % 2))

    a = cert['target']
    terms = cert['terms']
    shifts = {s for _, factors in terms for s in factors}
    require(shifts == {1, 4, 13, 14}, 'input masks')
    require(all(q(s, 0) and p.get((s, 0)) for s in shifts), 'inactive input')
    require(all(c in (1, 2) and 1 <= len(f) <= 2 for c, f in terms), 'bad terms')
    inputs = {s: [] for s in shifts}
    out = {}
    covered = 0
    zeros = 0
    for x, t in GRID:
        px = p.get((x, t), 0)
        if (x or t) and not q(x, t):
            require(not px, 'P misses zero')
        for s in shifts:
            i = (s & -s).bit_length() - 1
            inputs[s].append(px * p.get((x ^ s, t), 0) * (1-((x >> i) & 1)) % 3)
        g = sum(c * prod(inputs[s][-1] for s in f) for c, f in terms) % 3
        out[x, t] = g
        covered += comb(24, t)
        if q(x ^ a, t) ^ q(x, t) ^ q(a, 0) == 0:
            zeros += comb(24, t)
            require(g == int((x, t) == (0, 0)), 'derivative separation')
    require(covered == 2**n, 'cube coverage')
    d = degree(out)
    require(d <= k+1 and d < 2*k+1, 'combiner degree')
    # A nonzero quadratic coefficient could be redundant on the actual input image.
    # Rule out every affine expression in these four particular inputs.
    for coeff in product(range(3), repeat=5):
        require(any((coeff[0] + sum(c*v for c, v in zip(coeff[1:], values))) % 3 != y
                    for values, y in zip(zip(*inputs.values()), out.values())), 'affine output')
    return d, covered, zeros


if __name__ == '__main__':
    table, _ = audit(ROOT/'certificates.jsonl', True)
    rows = list(csv.DictReader(table.splitlines(), delimiter='\t'))
    for row in rows:
        if row['shift'] != 'base':
            continue
        n, family, k = int(row['N']), row['family'], int(row['degree'])
        if family == 'welch':
            if n == 28:
                welch_k = k
            continue
        tested = [r for r in rows if r['N'] == row['N'] and r['family'] == family
                  and r['shift'] != 'base']
        least = min(int(r['degree']) for r in tested)
        require(least > k+1, 'unresolved gate')
        print(f'{family} N={n} K={k}: KILL through {k+1}, min o={least}, {len(tested)} classes')
    obj = json.loads((ROOT/'combiner.json').read_text())
    d, covered, zeros = verify_combiner(obj, welch_k)
    for name, j in [('P_values', 1), ('terms', -1)]:
        bad = deepcopy(obj)
        pos = 2 if name == 'P_values' else 0
        bad[name][j][pos] = 3 - bad[name][j][pos]
        reject(verify_combiner, bad, welch_k)
    print(f'welch N=28 K={welch_k}: WIN degree {d}, {covered} points, {zeros} derivative zeros, '
          '0 violations, both corruptions rejected')
