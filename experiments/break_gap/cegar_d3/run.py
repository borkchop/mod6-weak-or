"""Run the two validation gates before any record-size experiments."""
from random import Random
from time import monotonic

from attack import initial_pool, refine, require_changes
from check import batch, evaluate, inspect, save, sweep, verify
from master import Master, seed


def search(n, d, k, seconds, cells=(), initial=(), batch_size=16):
    start = monotonic()
    deadline = start + seconds
    sat = Master(n, d, k, cells)
    for x in initial:
        sat.point(x)
    if n == 28:
        require_changes(sat)
        if k == 1:
            refine(sat)
    it = 0
    rng = Random(2817 + k)

    def finish(status):
        elapsed = monotonic() - start
        print(f"result d={d} N={n} k={k} {status} iterations={it} points={len(sat.pool)} "
              f"clauses={sat.clauses} wall={elapsed:.4f}", flush=True)
        sat.sat.delete()
        return status

    while True:
        pair = None
        if n == 28 and it == 0 and k >= 2:
            # A cheap first proposal, with free coefficients on six sites.
            proposal = [-v for m, row in sat.variables.items() if m >= 64 for v in row]
            pair = sat.solve(min(deadline, monotonic() + 1), proposal)
        elif n == 28 and k >= 72 and it < 40:
            # Probe sparse sets of coefficients across all sites. These
            # assumptions only suggest candidates and never certify UNSAT.
            for width in (64, 160, 384):
                free = set(rng.sample(list(sat.variables), width))
                proposal = [-v for m, row in sat.variables.items()
                            if m not in free for v in row]
                pair = sat.solve(min(deadline, monotonic() + 0.25), proposal)
                if pair or monotonic() >= deadline:
                    break
        if not pair:
            pair = sat.solve(deadline)
        if pair is None:
            return finish("TIMEOUT")
        it += 1
        if pair is False:
            return finish("UNSAT")
        cost = inspect(n, d, pair)
        if cost > k:
            raise RuntimeError("bad flip count")
        bad, sample, elapsed = sweep(n, d, pair)
        print(f"  #{it} flips={cost} violations={bad} sweep={elapsed:.4f}", flush=True)
        if not bad:
            print(" ", verify(n, d, pair), flush=True)
            save(n, d, pair, k)
            if n != 28 and monotonic() > deadline:
                return finish("TIMEOUT")
            return finish("SAT")
        if n == 28 and k >= 72:
            # Include some high-weight points even when low layers alone
            # already span the cube.
            chosen = batch(sample, sat, batch_size - 4)
            others = [x for x in sample if x not in chosen]
            chosen += rng.sample(others, min(4, len(others)))
        else:
            chosen = batch(sample, sat, batch_size)
        if not chosen:
            raise RuntimeError("no fresh counterexample")
        for x in chosen:
            if evaluate(pair, x) != (0, 0):
                raise RuntimeError("incorrect counterexample")
            sat.point(x)
        if n == 28 and it == 1:
            refine(sat)


def gates():
    for n, d, k, cells in [(10, 2, 33, (2, 1, 1, 6)), (26, 3, 601, (1, 25))]:
        initial = [(1 << w)-1 for w in range(1, n+1) if seed(d, w) == (0, 0)]
        if search(n, d, k, 60, cells, initial, 8) != "SAT":
            raise SystemExit(f"Gate failed at N={n}")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("budgets", nargs="*", type=int, default=[1, 2, 4, 6, 8, 12, 24, 32, 48, 69, 70, 71, 72, 96, 256, 601])
    parser.add_argument("--seconds", type=float, default=30)
    args = parser.parse_args()
    gates()
    for k in args.budgets:
        if search(28, 3, k, args.seconds, initial=initial_pool()) == "SAT":
            break
