"""Joint cubic CEGAR with a fixed or freely chosen interchangeable core."""
from itertools import product
from math import comb
from random import Random
from time import monotonic

from attack import initial_pool, odd_cuts, require_changes
from bounds import lower_bound, odd_bounds
from check import batch, evaluate, inspect, save, sweep, verify
from master import Master, coefficients, seed

D = 3


def feasible_shifts(c, t):
    """List all corrections on a core-symmetric face with t specials on."""
    # At core weight w, the seed has total weight w+t. A changed term
    # contains a special and hence has at most two core variables.
    rows = [(seed(D, w+t), (1, w, comb(w, 2))) for w in range(c+1)]
    for q in product(range(2), repeat=3):
        zeros = [(b, row) for (a, b), row in rows
                 if (a + sum(x*y for x, y in zip(q, row))) % 2 == 0]
        for b in product(range(3), repeat=3):
            if all((b0 + sum(x*y for x, y in zip(b, row))) % 3 for b0, row in zeros):
                yield q, b


class CoreMaster(Master):
    def __init__(self, c, special, budget, invariant):
        n = c + special
        self.c, self.special = c, special
        self.invariant = invariant
        self.faces = set()
        self.tables = {}
        cells = (c,) + (1,) * special if invariant else ()
        max_cost = 2 * sum(comb(n, i)-comb(c, i) for i in (1, 2, 3))
        super().__init__(n, D, max_cost if budget is None else budget, cells)
        self.free = {}
        for m, bits in self.variables.items():
            if m >> c:
                self.free[m] = bits
            else:
                for v in bits:
                    self.add(-v)
        if n == 28:
            require_changes(self)
            odd_cuts(self, odd_bounds())
            floor = lower_bound()
            # Complement the indicators for a native lower cardinality
            # constraint. Each signed ternary change costs exactly one.
            neg = [-v for bits in self.free.values() for v in bits]
            self.sat.add_atmost(neg, len(neg) - floor)
            if invariant:
                for m, bits in self.free.items():
                    if comb(c, (m % (1 << c)).bit_count()) > self.k:
                        for v in bits:
                            self.add(-v)

    def face(self, y):
        """Learn all c+1 weights of a violated special mask at once."""
        if not self.invariant or not 0 < y < 1 << self.special:
            raise ValueError(y)
        if y in self.faces:
            return
        self.faces.add(y)
        t = y.bit_count()
        if t not in self.tables:
            self.tables[t] = list(feasible_shifts(self.c, t))
        # For each core degree, take one representative monomial per
        # special support. Multiplicity is already in C(w,r) in the table.
        coords = []
        for r in range(3):
            terms = [self.variables[(z << self.c) | ((1 << r)-1)]
                     for z in range(1, y+1) if z & y == z and z.bit_count() <= 3-r]
            q = self.reduce([v[0] for v in terms], self.binary)
            p, h = self.reduce([v[1:] for v in terms], self.ternary)
            coords.append((q, p, h))
        selectors = []
        for qa, ba in self.tables[t]:
            sel = self.fresh()
            selectors.append(sel)
            for (q, p, h), a, b in zip(coords, qa, ba):
                self.add(-sel, q if a else -q)
                self.add(-sel, p if b == 1 else -p)
                self.add(-sel, h if b == 2 else -h)
        self.add(*selectors)
        for w in range(self.c+1):
            self.pool.add(self.profile((y << self.c) | ((1 << w) - 1)))


def start_pool(sat):
    if sat.invariant:
        # The all-ones row is included even on the initial iteration.
        sat.face((1 << sat.special)-1)
        for i in range(sat.special):
            sat.face(1 << i)
    else:
        for x in initial_pool():
            sat.point(x)
        for i in range(sat.special):
            sat.point(1 << (sat.c+i))


def learn(sat, pair, points):
    if sat.invariant:
        picks = {}
        for x in sorted(points, key=int.bit_count):
            picks.setdefault(x >> sat.c, x)
        chosen = list(picks.values())[:16]
    else:
        chosen = batch(points, sat, 24)
    before = len(sat.pool)
    for x in chosen:
        if evaluate(pair, x) != (0, 0):
            raise ArithmeticError("spurious counterexample")
        if sat.invariant:
            sat.face(x >> sat.c)
        else:
            sat.point(x)
    if len(sat.pool) == before:
        raise ArithmeticError("repeated counterexample")


def search(c, special, k, seconds, invariant, full=False, ordered=False):
    start = monotonic()
    deadline = start + seconds
    n = c + special
    mode = 'symmetric' if invariant else 'free'
    if full:
        if k is not None or not invariant:
            raise ValueError("full mode requires an uncapped interchangeable core")
        mode = 'ordered' if ordered else 'full'
    print(f"start {mode} {c}+{special} k={k} limit={seconds}", flush=True)
    if full:
        from full_core import FullCore
        sat = FullCore(c, special, ordered)
    else:
        sat = CoreMaster(c, special, k, invariant)
    start_pool(sat)
    it = 0
    rng = Random(sat.k + c*10000)
    def finish(status):
        wall = monotonic() - start
        print(f"result mode={mode} c={c} s={special} k={k} status={status} "
              f"it={it} rows={len(sat.pool)} cnf={sat.clauses} wall={wall:.4f}", flush=True)
        sat.sat.delete()
        return status
    while True:
        pair = None
        if not invariant:
            # Temporary probes concentrate changes on individual special
            # slices, alternating with probes distributed over all sites.
            # Failed probes are never used for an UNSAT decision.
            for width in (128, 288, 600):
                if monotonic() >= deadline:
                    break
                free = set(rng.sample(list(sat.free), width))
                if width == 288:
                    site = 1 << rng.randrange(c, n)
                    free.update(m for m in sat.free if m & site)
                assumptions = [-v for m, bits in sat.free.items() if m not in free for v in bits]
                pair = sat.solve(min(deadline, monotonic() + 0.65), assumptions)
                if pair:
                    break
        if not pair:
            pair = sat.solve(deadline)
        if pair is None:
            return finish('TIMEOUT')
        it += 1
        if pair is False:
            return finish('UNSAT')
        cost = inspect(n, D, pair)
        if not full and any(val != coefficients(D, m) for m, val in pair.items() if not m >> c):
            raise ArithmeticError("core changed")
        if cost > sat.k or (not full and n == 28 and cost < 72):
            raise ArithmeticError("invalid distance")
        bad, sample, elapsed = sweep(n, D, pair)
        print(f"  #{it} cost={cost} violations={bad} sweep={elapsed:.4f}", flush=True)
        if not bad:
            print(" ", verify(n, D, pair), flush=True)
            save(n, D, pair, sat.k, name=None if n == 28 else f"GATE_{c}_{special}.json")
            if n < 28 and monotonic() > deadline:
                return finish('TIMEOUT')
            return finish('SAT')
        learn(sat, pair, sample)


BUDGETS = (72, 84, 96, 120, 150, None)


def series(invariant, seconds=180):
    for c in (21, 20):
        results = []
        for k in BUDGETS:
            status = search(c, 28-c, k, seconds, invariant)
            if status == 'SAT':
                return
            results.append(status)
        if 'UNSAT' not in results[:3]:
            break
