"""Independent verifier for block-orbit pairs (no imports from the search code).

Format (JSON): {"N": N, "d": d, "blocks": [n_1..n_m],
                "q": [[[k_1..k_m], c], ...], "b": [[[k_1..k_m], c], ...]}
A term ([k], c) puts coefficient c on EVERY squarefree monomial with exactly k_i sites in block i,
so on an input with block weights w the term contributes c * prod_i C(w_i, k_i).
Checks: 1 <= sum k <= d (zero constant, degree <= d), 0 <= k_i <= n_i, 0 < c < p, no duplicate
orbits; then evaluates q mod 2 and b mod 3 on EVERY nonzero weight vector and counts common zeros.
Every input x lies in exactly one weight vector class, so this covers all 2^N inputs.
Usage: python3 verify_orbit.py FILE [...]   (exit status 1 if any file fails)
"""
import itertools, json, math, sys


def verify(obj):
    N, d, ns = obj['N'], obj['d'], obj['blocks']
    errs = []
    if sum(ns) != N:
        errs.append('block sizes do not sum to N')
    for key, p in (('q', 2), ('b', 3)):
        seen = set()
        for k, c in obj[key]:
            k = tuple(k)
            if len(k) != len(ns) or any(not (0 <= ki <= ni) for ki, ni in zip(k, ns)):
                errs.append(f'{key}: bad orbit {k}')
            if not (1 <= sum(k) <= d):
                errs.append(f'{key}: orbit {k} has degree {sum(k)} (constant or > d)')
            if not (0 < c < p):
                errs.append(f'{key}: coefficient {c} out of range')
            if k in seen:
                errs.append(f'{key}: duplicate orbit {k}')
            seen.add(k)
    bad = 0
    first = None
    count = 0
    for w in itertools.product(*[range(n + 1) for n in ns]):
        if not any(w):
            continue
        count += 1
        qv = sum(c * math.prod(math.comb(wi, ki) for wi, ki in zip(w, k)) for k, c in obj['q']) % 2
        if qv:
            continue
        bv = sum(c * math.prod(math.comb(wi, ki) for wi, ki in zip(w, k)) for k, c in obj['b']) % 3
        if bv == 0:
            bad += 1
            first = first or w
    return errs, bad, first, count


def from_pair(path):
    """Convert the nonlinear72 '.pair' format (two blocks, dense orbit lines only)."""
    lines = open(path).read().split('\n')
    N, d, split = map(int, lines[0].split())
    out = {'N': N, 'd': d, 'blocks': [split, N - split], 'q': [], 'b': []}
    for ln in lines[1:]:
        if not ln.strip():
            continue
        op, i, j, c = ln.split()
        assert op in ('q', 'b'), 'only dense orbit lines supported'
        out[op].append([[int(i), int(j)], int(c)])
    return out


if __name__ == '__main__':
    ok = True
    for path in sys.argv[1:]:
        obj = from_pair(path) if path.endswith('.pair') else json.load(open(path))
        errs, bad, first, count = verify(obj)
        status = 'PASS' if not errs and bad == 0 else 'FAIL'
        ok &= status == 'PASS'
        print(f"{path}: N={obj['N']} d={obj['d']} blocks={obj['blocks']} weight classes={count} "
              f"format errors={len(errs)} violations={bad} first={first} -> {status}")
        for e in errs[:5]:
            print('   ', e)
    sys.exit(0 if ok else 1)
