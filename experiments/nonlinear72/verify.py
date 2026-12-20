"""Independent coefficient audit and SAT query on transposition classes."""
import itertools
import math
import os
from pathlib import Path
import subprocess
import sys


def check(condition, message):
    if not condition:
        raise ValueError(message)


def audit(path):
    lines = path.read_text().splitlines()
    n, d, split = map(int, lines[0].split())
    check((n, d) in [(66, 6), (71, 7), (72, 7), (77, 7)] and 0 <= split < n, "header")
    dense, edits = {}, {}
    for line in lines[1:]:
        op, *args = line.split()
        check(op in ('q', 'b', '+q', '+b'), "operation")
        p = 2 if op[-1] == 'q' else 3
        if op.startswith('+'):
            c, *sites = map(int, args)
            s = frozenset(sites)
            check(0 < len(s) == len(sites) <= d and min(s) > 0 and max(s) <= n, "mask")
            check((p, s) not in edits, "duplicate edit")
            edits[p, s] = c
        else:
            i, j, c = map(int, args)
            check(0 <= i <= split and 0 <= j <= n-split and 0 < i+j <= d, "degree")
            check((p, i, j) not in dense, "duplicate orbit")
            dense[p, i, j] = c
        check(0 < c < p, "coefficient")

    def exchange(a, b):
        if (a <= split) != (b <= split):
            return False
        for (p, s), v in edits.items():
            if (a in s) != (b in s) and edits.get((p, s ^ {a, b})) != v:
                return False
        return True

    groups = []
    for i in range(1, n+1):
        for g in groups:
            if exchange(i, g[0]):
                g.append(i)
                break
        else:
            groups.append([i])

    # Exact input quotient. One literal per possible weight of each class.
    clauses, variables, rows = [], 0, 0
    choices = []
    for g in groups:
        ids = list(range(variables+1, variables+len(g)+2))
        variables = ids[-1]
        clauses.append(ids)
        clauses.extend([-a, -b] for a, b in itertools.combinations(ids, 2))
        choices.append(ids)
    clauses.append([-ids[0] for ids in choices])
    for counts in itertools.product(*(range(len(col)) for col in choices)):
        x = set().union(*(g[:w] for g, w in zip(groups, counts)))
        a = sum(i <= split for i in x)
        b = len(x)-a
        values = {2: 0, 3: 0}
        for (p, i, j), c in dense.items():
            values[p] += c*math.comb(a, i)*math.comb(b, j)
        for (p, s), c in edits.items():
            values[p] += c*(s <= x)
        if any(v % p for p, v in values.items()):
            check(x, "nonzero constant")
            clauses.append([-col[w] for col, w in zip(choices, counts)])
        else:
            check(not x, f"common zero {x}")
        rows += 1

    prefix = Path('out') / (path.stem + '-independent')
    cnf, proof = prefix.with_suffix('.cnf'), prefix.with_suffix('.drat')
    with cnf.open('w') as f:
        print('p cnf', variables, len(clauses), file=f)
        for c in clauses:
            print(*c, 0, file=f)
    result = subprocess.run(['kissat', '-q', '-n', str(cnf), str(proof)], capture_output=True)
    check(result.returncode == 20, "Kissat did not prove UNSAT")
    result = subprocess.run([os.getenv('DRAT_TRIM', 'drat-trim'), str(cnf), str(proof)],
                            capture_output=True, check=True)
    check(b's VERIFIED' in result.stdout, "invalid proof")
    print(path, 'classes', list(map(len, groups)), 'rows', rows, 'edits', len(edits), 'VERIFIED')


if __name__ == '__main__':
    for name in sys.argv[1:]:
        audit(Path(name))
