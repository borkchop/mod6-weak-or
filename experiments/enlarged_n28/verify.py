"""Check the two PR #36 base polynomials on the enlarged sets, independently."""
import csv
import json
from math import comb
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'exact_derivatives'
N = 28


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_base():
    """Each entry is the coefficient per monomial, never an orbit sum."""
    polynomials = {}
    with (DATA / 'certificates.jsonl').open() as f:
        for row in map(json.loads, f):
            name = row['family']
            if row['n'] != N or name not in ('sym', 'pert') or row['shift'] is not None:
                continue
            layout, digits = row['P']
            require(name not in polynomials and row['degree'] == 7, 'bad base row')
            require(layout == ([[28]] if name == 'sym' else [[27], [1]]), 'wrong layout')
            require(set(digits) <= set('012'), 'invalid F3 coefficient')
            polynomials[name] = tuple(map(int, digits))
    return polynomials['sym'], polynomials['pert']


def q_sym(w):
    return sum(comb(w, k) for k in (1, 2, 3)) % 2


def q_pert(t, b):
    return (q_sym(t+b) + b*(t+b)) % 2


def read_crossings():
    """Cross-check the complete list of positive classes and the S16 masks."""
    expected = {
        'sym': {(w,): comb(28, w) for w in range(29) if q_sym(w)},
        'pert': {(t, b): comb(27, t) for t in range(28) for b in (0, 1) if q_pert(t, b)},
    }
    masks = {'sym': set(), 'pert': set()}
    with (DATA / 'degrees.tsv').open() as f:
        for row in csv.DictReader(f, delimiter='\t'):
            name = row['family']
            if int(row['N']) != N or name not in masks or row['shift'] == 'base':
                continue
            key = tuple(map(int, row['shift'].split(',')))
            require(expected[name].pop(key, None) == int(row['multiplicity']), 'invalid orbit')
            if int(row['degree']) >= 16:
                masks[name].add(key)
    require(not any(expected.values()), 'missing positive class')
    require(masks['sym'] == {(7,), (11,), (17,), (21,)}, 'wrong symmetric S16')
    require(masks['pert'] == {(7, 0), (17, 0), (21, 0)} |
            {(t, 1) for t in range(1, 28, 4)}, 'wrong perturbed S16')
    return masks


def evaluate(coeff, t, width, b):
    # For each k there are C(t,k) supported tail monomials. Terms containing
    # the distinguished coordinate contribute only on the b=1 face.
    return sum(comb(t, k) * coeff[width*k+j] for k in range(t+1)
               for j in range(b+1)) % 3


class SeparationError(ValueError):
    """A well-formed polynomial fails on a required point."""


def check(coeff, masks, shared):
    width = 2 if shared else 1
    tail = N-1 if shared else N
    require(len(coeff) == (tail+1)*width, 'wrong coefficient count')
    require(coeff[0] == 1, 'normalization')
    require(max(i//width + i % width for i, c in enumerate(coeff) if c) == 7, 'degree')
    families = ('sym', 'pert') if shared else ('sym',)
    zeros = dict.fromkeys(families, 0)
    shifts = dict.fromkeys(families, 0)
    points = union = violations = 0
    for t in range(tail+1):
        size = comb(tail, t)
        for b in range(width):
            points += size
            w = t + b
            value = evaluate(coeff, t, width, b)
            required = False
            for name in families:
                sym = name == 'sym'
                z = (q_sym(w) if sym else q_pert(t, b)) == 0
                s = ((w,) if sym else (t, b)) in masks[name]
                require(not (z and s), 'crossing at a zero')
                zeros[name] += size * z
                shifts[name] += size * s
                required |= z or s
            if required:
                union += size
                if value != int(w == 0):
                    violations += size
    require(points == 2**N, 'incomplete coverage')
    require(shifts['sym'] == 45316440, 'symmetric crossing count')
    if shared:
        require(shifts['pert'] == 43178853, 'perturbed crossing count')
    if violations:
        raise SeparationError(f'{violations} separation violations')
    return zeros, shifts, union


def main():
    masks = read_crossings()
    sym, common = read_base()
    for label, coeff, shared in [('symmetric', sym, False), ('common', common, True)]:
        zeros, shifts, union = check(coeff, masks, shared)
        print(f'{label}: {len(coeff)} orbits, {union} required points, 0 violations')
        for name in zeros:
            print(f'  {name}: |Z|={zeros[name]}, |S16|={shifts[name]}, '
                  f'|Z union S16|={zeros[name]+shifts[name]}')
        # Change e7 without altering the constant or degree. Weight seven
        # belongs to both crossing lists, even with distinguished bit zero.
        bad = list(coeff)
        width = 2 if shared else 1
        bad[7*width] = 1
        require(evaluate(bad, 7, width, 0) != 0, 'expected a corrupted crossing value')
        try:
            check(bad, masks, shared)
        except SeparationError as err:
            print(f'  tampered e7 rejected: {err}')
        else:
            raise ArithmeticError('accepted a corrupted polynomial')

    # Connect the stored multilinear coefficients to the Lean multiplier.
    for t in range(28):
        for b in (0, 1):
            w = t + b
            f = 2*comb(w, 2) + comb(w, 3)
            require(evaluate(common, t, 2, b) == (1-b)*(1-f*f) % 3, 'factor mismatch')
    print('common polynomial agrees with the factored witness on all 2^28 inputs')


if __name__ == '__main__':
    main()
