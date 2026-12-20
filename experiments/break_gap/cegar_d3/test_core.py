"""Checks for the core solvers. Run after make and the 19+7 gate."""
import subprocess
from math import comb
from time import monotonic
import unittest

from check import HERE, read, sweep
from core import CoreMaster, feasible_shifts
from core_audit import roots, audit, one_special
from full_core import FullCore, profiles
from master import coefficients, seed
from ladder import expand


def fixed_assignment(sat, pair):
    for m, (q, p, r) in sat.variables.items():
        a, b = coefficients(3, m)
        x, y = pair[m]
        yield q if a != x else -q
        yield p if (y-b) % 3 == 1 else -p
        yield r if (y-b) % 3 == 2 else -r


class CoreTests(unittest.TestCase):
    def test_orbits(self):
        for c in range(13, 22):
            s = 28-c
            master = FullCore(c, s, True)
            count = sum(comb(s, t) for r in range(4) for t in range(4-r) if r+t)
            self.assertEqual(len(set(master.rep.values())), count)
            self.assertEqual([a[1:] for a in profiles(c, True)], roots(c))
            master.sat.delete()

    def test_gate(self):
        n, d, pair = read(HERE / 'GATE_19_7.json')
        self.assertEqual((n, d), (26, 3))
        self.assertEqual(sweep(n, d, pair)[0], 0)
        self.assertTrue(all(pair[m] == coefficients(d, m) for m in pair if m < 1<<19))
        data = [[0, 0, 0] for _ in range(128)]
        for m, (q, b) in pair.items():
            r = (m & ((1 << 19) - 1)).bit_count()
            if r <= 2:
                data[m >> 19][r] = (3*q + 4*b) % 6
        self.assertEqual(expand(n, 19, 1, data), pair)
        for master in (CoreMaster(19, 7, 601, False), CoreMaster(19, 7, 601, True),
                       FullCore(19, 7, False)):
            if master.invariant:
                for y in range(1, 128):
                    master.face(y)
            ass = list(fixed_assignment(master, pair))
            self.assertEqual(master.solve(monotonic()+10, ass), pair)
            master.sat.delete()

    def test_tables(self):
        for c in (19, 20, 21):
            for t in range(1, 29-c):
                wanted = set()
                for profile in profiles(c, False):
                    if profile[3] != 1:
                        continue
                    vals = []
                    for w in range(3):
                        v = sum(z*comb(w, i) for i, z in enumerate(profile))
                        q, b = seed(3, w+t)
                        vals.append(((v-q)%2, (v-b)%3))
                    shifts = []
                    for xs, p in zip(zip(*vals), (2, 3)):
                        a, b, h = xs
                        shifts.append((a, (b-a)%p, (h-2*b+a)%p))
                    wanted.add(tuple(shifts))
                self.assertEqual(wanted, set(feasible_shifts(c, t)))

    def test_affine_slice(self):
        self.assertEqual(list(one_special()), [(3, (0, 0, 21, 0, 0, 0))])

    def test_residue(self):
        # Direct binary interpolation, independent of the scanner's
        # smaller symmetric matrices after taking swap differences.
        for d in range(6):
            n = 2*d + 2
            masks = [m for m in range(1 << n) if m.bit_count() <= d]
            for excluded in (1, 2):
                basis = {}
                for x in range(1, 1 << n):
                    if x.bit_count() % 3 == excluded:
                        continue
                    row = sum(1 << i for i,m in enumerate(masks) if x & m == m)
                    while row and row.bit_length() in basis:
                        row ^= basis[row.bit_length()]
                    if row:
                        basis[row.bit_length()] = row
                self.assertEqual(len(basis), len(masks))

    def test_audit(self):
        for c in (19, 20, 21):
            count = sum(audit(c, 28-c, r)[1] for r in roots(c))
            report = subprocess.check_output([HERE / 'profile_scan', str(c)], text=True)
            self.assertIn('UNSAT', report)
            self.assertIn(f'completed_nodes={count} ', report)


if __name__ == '__main__':
    unittest.main()
