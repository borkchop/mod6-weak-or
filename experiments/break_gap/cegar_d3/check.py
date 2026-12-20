"""Interface to the two independent C++ exhaustive evaluations."""
import json
from pathlib import Path
from subprocess import run
from time import monotonic

from master import coefficients, supports

HERE = Path(__file__).resolve().parent


def data(n, d, pair):
    return (f"{n} {d} {len(pair)}\n" +
            "".join(f"{m} {q} {b}\n" for m, (q, b) in pair.items()))


def evaluate(pair, x):
    q = b = 0
    for m, (a, c) in pair.items():
        if x & m == m:
            q ^= a
            b += c
    return q, b % 3


def inspect(n, d, pair):
    if set(pair) != set(supports(n, d)):
        raise ValueError("incomplete polynomial")
    varied = False
    for r in range(1, d+1):
        varied |= len({pair[m] for m in pair if m.bit_count() == r}) > 1
    if not varied:
        raise ValueError("symmetric pair")
    return sum((q != a) + (b != c) for m, (q, b) in pair.items()
               for a, c in [coefficients(d, m)])


def sweep(n, d, pair):
    start = monotonic()
    out = run([HERE / "sweep"], input=data(n, d, pair), text=True,
              capture_output=True, check=True)
    bad, *points = map(int, out.stdout.split())
    elapsed = monotonic() - start
    if bool(bad) != bool(points):
        raise RuntimeError("empty or unexpected violation sample")
    return bad, points, elapsed


def verify(n, d, pair):
    out = run([HERE / "verify"], input=data(n, d, pair), text=True, capture_output=True)
    expected = f"checked={(1 << n)-1} violations=0 first=0"
    if out.returncode or out.stdout.strip() != expected:
        raise RuntimeError(f"independent verification failed: {out.stdout} {out.stderr}")
    return expected


def save(n, d, pair, k, name=None):
    # Called only after verification. Explicit coefficients in increasing
    # degree, then lexicographic order of the variable tuples.
    record = {"N": n, "d": d, "k": k, "flips": inspect(n, d, pair),
              "order": "nonempty supports by size then lexicographic tuples (0-based)",
              "q": "".join(str(pair[m][0]) for m in supports(n, d)),
              "b": "".join(str(pair[m][1]) for m in supports(n, d))}
    (HERE / (name or f"WITNESS_N{n}.json")).write_text(json.dumps(record, indent=2) + "\n")


def read(path):
    record = json.loads(Path(path).read_text())
    n, d = record["N"], record["d"]
    pair = dict(zip(supports(n, d), zip(map(int, record["q"]), map(int, record["b"]),
                                       strict=True), strict=True))
    if inspect(n, d, pair) != record["flips"] or record["flips"] > record["k"]:
        raise ValueError("bad distance")
    return n, d, pair


def batch(points, master, limit):
    # Greedy low-weight GF(2) basis first, then cycle through weight
    # buckets. Never add a repeated cell profile.
    used = set(master.pool)
    basis, chosen, rest = {}, [], {}
    for x in sorted(points, key=int.bit_count):
        profile = master.profile(x)
        if profile in used:
            continue
        used.add(profile)
        y = x
        while y and y.bit_length() in basis:
            y ^= basis[y.bit_length()]
        if y:
            basis[y.bit_length()] = y
            chosen.append(x)
        else:
            rest.setdefault(x.bit_count(), []).append(x)
        if len(chosen) == limit:
            return chosen
    while rest:
        for w in list(rest):
            chosen.append(rest[w].pop())
            if len(chosen) == limit:
                return chosen
            if not rest[w]:
                del rest[w]
    return chosen


if __name__ == "__main__":
    import sys
    for path in sys.argv[1:]:
        print(path, verify(*read(path)))
