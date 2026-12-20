"""Generate and check dual witnesses, then prove the reduced CNF with Kissat."""

import argparse
from pathlib import Path
from search import encode, solve, trim
from separator import zeros

SIZE = 1 << 11
HERE = Path(__file__).resolve().parent


def dual(code, linear):
    # Reduce monomial evaluations over F3, carrying the combinations of points
    # in the low SIZE bits. Process the origin last.
    z = zeros(11, code, linear)
    basis = {}
    mask = (1 << SIZE) - 1
    for x in [*range(1, SIZE), 0]:
        if not z >> x & 1:
            continue
        a = 1 << x
        b = 0
        sub = x
        while True:
            if sub.bit_count() <= 4:
                a |= 1 << (SIZE + sub)
            if not sub:
                break
            sub = (sub - 1) & x
        while (a | b) >> SIZE:
            i = (a | b).bit_length() - 1
            if b >> i:
                a, b = b, a
            if i not in basis:
                basis[i] = a, b
                break
            c, d = basis[i]
            a, b = (
                (a & ~(c | d)) | (d & ~(a | b)) | (b & c),
                (b & ~(c | d)) | (c & ~(a | b)) | (a & d),
            )
        else:
            if x == 0:
                return (a & mask, b & mask) if a & 1 else (b & mask, a & mask)
    raise ValueError("separator exists")


def check(code, linear, a, b):
    # Direct support evaluation and integer sums over every degree <= 4 column.
    if a & b or a < 0 or b < 0 or not a & 1 or (a | b) >> SIZE:
        raise ValueError("invalid dual vector")
    points = {}
    for x in range(SIZE):
        if (a | b) >> x & 1:
            v = (linear & x).bit_count()
            for j in range(11):
                if x >> j & 1:
                    v += ((code >> (j * (j - 1) // 2)) & x & ((1 << j) - 1)).bit_count()
            if v % 2:
                raise ValueError("dual weight outside Z(q)")
            points[x] = 1 if a >> x & 1 else -1
    for m in range(SIZE):
        if m.bit_count() <= 4:
            if sum(t for x, t in points.items() if x & m == m) % 3:
                raise ValueError("moment does not vanish")
    return points


def constrain(formula, coeff, values, rows):
    # Each selector fixes q only. There are no restrictions on b.
    selectors = []
    for code, linear, a, b in rows:
        points = check(code, linear, a, b)
        sel = formula.bit(False)
        selectors.append(sel)
        for m, bits in coeff[2].items():
            if len(m) == 1:
                v = linear >> m[0]
            else:
                i, j = m
                v = code >> (j * (j - 1) // 2 + i)
            formula.clauses.append((-sel, bits[v & 1]))
        # Every degree-2 b satisfies sum g(x)[b(x)=0] = 0 mod 3
        # since [b=0] = 1-b^2 has degree at most four. Start with g(0)=1.
        state = formula.field(3, 1)
        formula.clauses.append((state[1],))
        for x, weight in points.items():
            if not x:
                continue
            flag = values[x][0]
            nxt = formula.field(3, 1)
            for j in range(3):
                formula.clauses.append((-state[j], flag, nxt[j]))
                formula.clauses.append((-state[j], -flag, nxt[(j + weight) % 3]))
            state = nxt
        formula.clauses.append((state[0],))
    formula.clauses.append(tuple(selectors))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument(
        "--generate",
        action="store_true",
        help="regenerate duals in the output directory",
    )
    parser.add_argument(
        "--solve",
        action="store_true",
        help="generate a fresh proof instead of replaying",
    )
    parser.add_argument("--trim", default="drat-trim")
    parser.set_defaults(n=11, seconds=120, seed=0)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    cases = [
        tuple(map(int, line.split()))
        for line in (HERE / "q11.txt").read_text().splitlines()
    ]
    path = HERE / "duals.txt"
    if args.generate:
        path = args.out / "duals.txt"
        with path.open("w") as f:
            for c, l in cases:
                a, b = dual(c, l)
                f.write(f"{c} {l} {a:x} {b:x}\n")
    rows = [
        (int(c), int(l), int(a, 16), int(b, 16))
        for c, l, a, b in (line.split() for line in path.read_text().splitlines())
    ]
    if len(cases) != 39 or cases != [(c, l) for c, l, a, b in rows]:
        raise ValueError("missing or mismatched cases")
    formula, coeff, values = encode(11, lex=False)
    constrain(formula, coeff, values, rows)
    print(f"Checked {len(rows)} duals, 562 moments each.", flush=True)
    if args.solve:
        if solve(args, formula, coeff, ["--plain", "--no-preprocess"]) != 20:
            raise RuntimeError("expected UNSAT")
    else:
        cnf = args.out / "problem.cnf"
        formula.write(cnf)
        trim(args.trim, cnf, HERE / "reduced.drat", args.out / "trim.log")
