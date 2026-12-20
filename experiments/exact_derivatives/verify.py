"""Independent, exhaustive F3 checks. Uses no solver code or external packages."""
import argparse
from ast import literal_eval
from collections import Counter
from itertools import product
import json
from math import comb, prod
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
NS = (12, 16, 20, 24, 28)


def require(test, message):
    if not test:
        raise ValueError(message)


def e123(w):
    return (w + comb(w, 2) + comb(w, 3)) % 2


def pert(t, b):
    # From the ANF, a special bit cancels its own singleton and its pairs.
    return (e123(t) + b*comb(t, 2)) % 2


def sparse(i, j, t):
    return int(i + j + (t % 2) == 1)


def welch(x):
    # ANF, with bit 0 the coefficient of 1 in the polynomial basis.
    masks = (1, 3, 4, 6, 7, 10, 11, 13, 19, 22, 24, 28)
    return sum(x & m == m for m in masks) % 2


def check_field():
    # Carryless polynomial convolution followed by long division.
    for x in range(1, 32):
        y = 1
        for power in range(1, 32):
            z = 0
            for i in range(5):
                if x & (1 << i):
                    z ^= y << i
            while z >= 32:
                z ^= 0b100101 << (z.bit_length() - 6)
            y = z
            if power == 7:
                require(y % 2 == welch(x), 'incorrect Welch ANF')
        require(y == 1, 'nonunit in field')


def instances(n, family):
    """Map shift keys to (coarse block sizes, zero test, multiplicity).

    A missing zero test denotes only the PR #34 even-even law.
    """
    if family == 'welch':
        def word(x):
            return sum((v % 2) * 2**i for i, v in enumerate(x))
        sizes = (1, 1, 1, 1, n-4)
        for a in range(32):
            if welch(a):
                key = tuple(a >> j & 1 for j in range(5))
                yield key, sizes, (lambda *x, a=a: welch(word(x)) != welch(word(x) ^ a)), 2**(n-5)
        yield (), sizes, lambda *x: welch(word(x)) == 0, 1
        return
    if family == 'sparse':
        for a, b, c in product(range(2), repeat=3):
            if sparse(a, b, c):
                yield (a, b, c), (1, 1, n-2), (
                    lambda i, j, t, a=a, b=b, c=c:
                    sparse(i, j, t) + sparse(abs(i-a), abs(j-b), t+c) == 1
                ), 2**(n-3)
        yield (), (1, 1, n-2), lambda i, j, t: sparse(i, j, t) == 0, 1
        return
    tail = n if family == 'sym' else n-1
    for y in range(n-tail+1):
        for w in range(tail+1):
            if not pert(w, y):
                continue
            key = (w,) if family == 'sym' else (w, y)
            sizes = (w, tail-w) + (() if family == 'sym' else (1,))
            test = None
            if y or w % 2:
                def test(u, v, b=0, w=w, y=y):
                    return (pert(u+v, b) + pert(w-u+v, abs(b-y)) + pert(w, y)) % 2 == 0
            else:
                require(w % 4 == 2, 'unexpected inherited shift')
            yield key, sizes, test, comb(tail, w)
    if family == 'sym':
        yield (), (n,), lambda t: e123(t) == 0, 1
    else:
        yield (), (n-1, 1), lambda t, b: pert(t, b) == 0, 1


def pascal(values, sizes):
    """Tensor product of lower Pascal matrices by repeated adjacent additions."""
    out = list(values)
    step = 1
    for n in reversed(sizes):
        width = (n+1) * step
        for start in range(0, len(out), width):
            for k in range(1, n+1):
                for j in range(start+width-1, start+k*step-1, -1):
                    out[j] = (out[j] + out[j-step]) % 3
        step = width
    return out


def check_moments(mu, sizes, weights, zero, degree):
    require(mu[0] == 1, 'dual normalization')
    require(all(z or not a for z, a in zip(zero, mu)), 'dual outside zero set')
    # For a fixed monomial with profile t, orbit r supplies
    # prod_i C(n_i - t_i, r_i - t_i) supersets. Reverse every axis.
    moments = pascal(mu[::-1], sizes)[::-1]
    require(all(not m or w >= degree for w, m in zip(weights, moments)), 'nonzero moment')


def reject(check, *args):
    try:
        check(*args)
    except ValueError:
        return
    raise ArithmeticError('tampered witness accepted')


def verify_poly(witness, blocks, test, d, dual, tamper):
    layout, digits = witness
    require(tuple(map(sum, layout)) == blocks, 'wrong block partition')
    sizes = [k for part in layout for k in part]
    require(all(type(k) is int and k > 0 for k in sizes), 'bad split')
    require(isinstance(digits, str) and set(digits) <= set('012') and
            len(digits) == prod(k+1 for k in sizes), 'malformed coefficients')
    n = sum(sizes)
    grid = list(product(*(range(k+1) for k in sizes)))
    weights = list(map(sum, grid))
    ends = [sum(map(len, layout[:i])) for i in range(len(layout)+1)]
    zero = [test(*(sum(x[l:r]) for l, r in zip(ends, ends[1:]))) for x in grid]
    require(zero[0], 'missing origin')
    counts = [prod(comb(k, v) for k, v in zip(sizes, x)) for x in grid]
    require(sum(counts) == 2**n, 'partial cube')
    limit = n-d if dual else d

    def check(coeff):
        require(all(w <= limit or not c for w, c in zip(weights, coeff)), 'degree overflow')
        values = pascal(coeff, sizes)
        require(values[0] == 1, 'normalization')
        if dual:
            mu = [(v if w % 2 == 0 else -v) % 3 for v, w in zip(values, weights)]
            check_moments(mu, sizes, weights, zero, d)
            return mu
        require(all(not z or not v for z, v in zip(zero[1:], values[1:])), 'missed zero')
        return values

    coeff = list(map(int, digits))
    vals = check(coeff)
    if tamper:
        # Alter an in-budget coefficient with a nonzero effect on a constrained point.
        j = next((i for i in range(len(sizes)) if limit and
                  any(z != dual and x[i] % 3 for z, x in zip(zero, grid))), None)
        idx = 0 if j is None else prod(k+1 for k in sizes[j+1:])
        coeff[idx] = (coeff[idx]+1) % 3
        reject(check, coeff)
        if dual:
            broken = vals.copy()
            r = zero.index(True, 1)
            broken[r] = (broken[r]+1) % 3
            reject(check_moments, broken, sizes, weights, zero, d)
    return sum(c for c, v in zip(counts, vals) if v)


def check_lean_tables():
    """Cross-check the small proof witnesses, which can differ from the solver's."""
    src = (ROOT.parents[1]/'Mod6WeakOR/DerivativeCrossing.lean').read_text()

    def coeff(name, m, n):
        body = re.search(r'private def ' + name + r' : Terms :=\s*(\[[^\]]*\])', src)
        triples = literal_eval(body.group(1))
        c = {(i, j): v for i, j, v in triples}
        require(len(c) == len(triples) and all(0 <= i <= m and 0 <= j <= n for i, j in c),
                'invalid term')
        return [c.get((i, j), 0) for i in range(m+1) for j in range(n+1)]

    base = ([[28]], ''.join(map(str, coeff('base', 0, 28))))
    verify_poly(base, (28,), lambda w: e123(w) == 0, 7, False, True)
    for w, left, right in [(7, (2, 5), (4, 17)), (11, (3, 8), (0, 17))]:
        a = coeff(f'left{w}', *left)
        b = coeff(f'right{28-w}', *right)
        digits = ''.join(str(i*j % 3) for i in a for j in b)
        layout = [left, tuple(filter(bool, right))]
        verify_poly((layout, digits), (w, 28-w),
                    lambda i, j: e123(i+j) != e123(w-i+j), 16, True, True)
    print('Lean base and two factored duals: 0 violations, 5 corruptions rejected')


def audit(path, tamper):
    check_field()
    data = {}
    for line in path.read_text().splitlines():
        row = json.loads(line)
        require(set(row) == {'n', 'family', 'shift', 'degree', 'P', 'H'}, 'bad fields')
        shift = row['shift']
        require(shift is None or (isinstance(shift, list) and shift), 'bad shift')
        key = (row['n'], row['family'], tuple(shift or ()))
        require(key not in data, 'duplicate case')
        data[key] = row
    total = len(data)
    table = ['N\tfamily\tshift\tmultiplicity\tdegree\tdual_support\tsource']
    summary = ['N\tfamily\tK\tmax_o\tpositive\to_ge_half\to_gt_half\to_ge_16\to_gt_2Kplus1']
    for n, family in product(NS, ('sym', 'pert', 'sparse', 'welch')):
        degrees = Counter()
        for shift, blocks, test, count in instances(n, family):
            if test is None:
                d, support, source = n//2, '-', 'PR34'
            else:
                row = data.pop((n, family, shift))
                d = row['degree']
                require(type(d) is int and 1 <= d <= n, 'invalid degree')
                verify_poly(row['P'], blocks, test, d, False, tamper)
                support = verify_poly(row['H'], blocks, test, d, True, tamper)
                source = 'verified'
            if shift:
                degrees[d] += count
            else:
                k = d
            label = ','.join(map(str, shift)) or 'base'
            table.append(f'{n}\t{family}\t{label}\t{count}\t{d}\t{support}\t{source}')
        totals = [sum(c for d, c in degrees.items() if d >= cutoff)
                  for cutoff in (0, n//2, n//2+1, 16, 2*k+2)]
        summary.append('\t'.join(map(str, (n, family, k, max(degrees), *totals))))
    require(not data, 'unexpected certificate')
    print(f'{total} primal/dual pairs, 0 violations')
    if tamper:
        print(f'{3*total} tampered witnesses rejected (P, H and point mass per pair)')
    return '\n'.join(table)+'\n', '\n'.join(summary)+'\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('path', nargs='?', type=Path, default=ROOT/'certificates.jsonl')
    parser.add_argument('--write', action='store_true', help='regenerate checked tables')
    args = parser.parse_args()
    results = audit(args.path, True)
    check_lean_tables()
    for name, content in zip(('degrees.tsv', 'scaling.tsv'), results):
        if args.write:
            (ROOT/name).write_text(content)
        else:
            require((ROOT/name).read_text() == content, f'stale {name}')
    print(results[1], end='')
