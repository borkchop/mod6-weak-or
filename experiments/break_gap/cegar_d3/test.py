import random
import subprocess
import unittest
from time import monotonic
from itertools import combinations_with_replacement, product
from math import comb

from bounds import TYPES, histogram, permitted, charge, lower_bound
from attack import isolation_cost
from check import HERE, data, evaluate, sweep
from master import Master, coefficients, seed, supports


class Tests(unittest.TestCase):
    def test_sweeps(self):
        rng = random.Random(330)
        for n, d in [(6, 2), (10, 2), (11, 3), (13, 3)]:
            for _ in range(3):
                pair = {m: (rng.randrange(2), rng.randrange(3)) for m in supports(n, d)}
                bad = {x for x in range(1, 1 << n) if evaluate(pair, x) == (0, 0)}
                count, samples, _ = sweep(n, d, pair)
                self.assertEqual(len(bad), count)
                self.assertTrue(set(samples) <= bad)
                r = subprocess.run([HERE / 'verify'], input=data(n, d, pair),
                                   capture_output=True, text=True)
                self.assertEqual(r.returncode, int(bool(bad)))
                self.assertEqual(r.stdout.strip(), f"checked={(1<<n)-1} violations={len(bad)} "
                                 f"first={min(bad, default=0)}")

    def test_rows(self):
        rng = random.Random(130)
        for d, cells in [(2, ()), (3, ()), (3, (1, 5))]:
            for x in range(1, 64):
                sat = Master(6, d, 82, cells)
                sat.point(x)
                for _ in range(6):
                    values = {v: (rng.randrange(2), rng.randrange(3)) for v in sat.rep.values()}
                    ass = []
                    pair = {}
                    for m, v in sat.variables.items():
                        a, b = coefficients(d, m)
                        q, r = values[sat.rep[m]]
                        pair[m] = a ^ q, (b+r) % 3
                        ass.extend(i if t else -i for i, t in zip(v, [q, r == 1, r == 2]))
                    asym = any(len({pair[m] for m in pair if m.bit_count() == j}) > 1
                               for j in range(1, d+1))
                    self.assertEqual(bool(sat.solve(monotonic()+5, ass)),
                                     asym and evaluate(pair, x) != (0, 0))
                sat.sat.delete()

    def test_budget(self):
        sat = Master(6, 3, 1)
        q, p, r = sat.variables[1]
        for ass, expected in [([q, p], False), ([p, r], False), ([r], True)]:
            self.assertEqual(bool(sat.solve(monotonic()+5, ass)), expected)
        sat.sat.delete()

    def test_multithreaded(self):
        rng = random.Random(829)
        pair = {m: (rng.randrange(2), rng.randrange(3)) for m in supports(20, 3)}
        count, sample, _ = sweep(20, 3, pair)
        out = subprocess.run([HERE / "verify"], input=data(20, 3, pair),
                             text=True, capture_output=True)
        self.assertEqual(out.returncode, 1)
        self.assertIn(f"checked=1048575 violations={count} ", out.stdout)
        self.assertTrue(all(evaluate(pair, x) == (0, 0) for x in sample))

    def test_record_seed(self):
        pair = {m: coefficients(3, m) for m in supports(28, 3)}
        count, points, _ = sweep(28, 3, pair)
        self.assertEqual((count, points), (1, [(1 << 28)-1]))

    def test_bounds(self):
        self.assertEqual(min(isolation_cost(s, b) for s in (1, 2, 3) for b in range(3)), 25)
        # Independently enumerate multisets, all subsets of their sites,
        # and exact group costs via DP instead of marginal sorting.
        for s, beta in product((1, 3), range(3)):
            valid = set()
            for size in range(1, 8):
                for ids in combinations_with_replacement(range(6), size):
                    values = [TYPES[i] for i in ids]
                    for mask in range(1 << size):
                        q, b = seed(3, s + mask.bit_count())
                        q ^= 1
                        b += beta
                        for i, (x, y) in enumerate(values):
                            if mask >> i & 1:
                                q ^= x
                                b += y
                        if not q and b % 3 == 0:
                            break
                    else:
                        self.assertLess(size, 7)
                        valid.add(histogram(ids))
                        dp = {0: 1 + (beta != 0)}
                        for x, y in values:
                            cost = int(x != 0) + int(y != 0)
                            new = {}
                            for taken, paid in dp.items():
                                for m in range(1, 29 - s - taken):
                                    v = paid + comb(m, 2) + cost*m
                                    new[taken+m] = min(new.get(taken+m, v), v)
                            dp = new
                        self.assertEqual(dp[28-s], charge(s, beta, histogram(ids)))
            self.assertEqual(set(permitted(s, beta)), valid)
        self.assertEqual(lower_bound(), 72)

    def test_seed(self):
        for d in [2, 3]:
            pair = {m: coefficients(d, m) for m in supports(10, d)}
            for x in range(1 << 10):
                self.assertEqual(evaluate(pair, x), seed(d, x.bit_count()))


if __name__ == "__main__":
    unittest.main()
