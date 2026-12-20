"""Small CEGAR engine for weak-OR constraints that are linear in unknown coefficients.

Unknowns: a in F2^nA (q-side coefficients) and c in F3^nC (b-side coefficients).
A point contributes the constraint  (row2.a + k2 != 0 mod 2)  OR  (row3.c + k3 != 0 mod 3),
or, for b-only problems (q fixed and q(x) = 0 there), just  row3.c + k3 != 0 mod 3.
CaDiCaL via pysat; wall limits are imposed externally.
"""
from pysat.solvers import Solver


class LinCegar:
    def __init__(self, nA, nC, symmetry_break_sign=False):
        self.nv = 0
        self.A = [self._new() for _ in range(nA)]
        self.U = [self._new() for _ in range(nC)]   # c = 1
        self.V = [self._new() for _ in range(nC)]   # c = 2
        self.s = Solver(name='cadical195')
        for u, v in zip(self.U, self.V):
            self.s.add_clause([-u, -v])
        if symmetry_break_sign:   # b -> -b preserves b != 0 (b-only problems): first nonzero c is 1
            for i in range(nC):
                self.s.add_clause([-self.V[i]] + self.U[:i] + self.V[:i])
        self.rows = 0

    def _new(self):
        self.nv += 1
        return self.nv

    def _xor(self, row2, k2):
        """literal true iff row2.a + k2 = 1 (mod 2); None if constant."""
        x = None
        for i in row2:
            if x is None:
                x = self.A[i]; continue
            y = self._new(); a = self.A[i]
            for cl in ([-y, x, a], [-y, -x, -a], [y, -x, a], [y, x, -a]):
                self.s.add_clause(cl)
            x = y
        if x is None:
            return ('const', k2 % 2)
        return ('lit', -x if k2 % 2 else x)

    def _tern(self, row3, k3):
        """state vars (z0,z1,z2) of row3.c + k3 mod 3, forward-implied; or constant int."""
        st = None; const = k3 % 3
        for i, coef in row3.items():
            coef %= 3
            if coef == 0:
                continue
            t1, t2 = (self.U[i], self.V[i]) if coef == 1 else (self.V[i], self.U[i])
            ns = [self._new() for _ in range(3)]
            if st is None:
                c = const
                self.s.add_clause([t1, t2, ns[c]])
                self.s.add_clause([-t1, ns[(c + 1) % 3]])
                self.s.add_clause([-t2, ns[(c + 2) % 3]])
            else:
                for j in range(3):
                    self.s.add_clause([-st[j], t1, t2, ns[j]])
                    self.s.add_clause([-st[j], -t1, ns[(j + 1) % 3]])
                    self.s.add_clause([-st[j], -t2, ns[(j + 2) % 3]])
            st = ns
        return ('const', const) if st is None else ('state', st)

    def add(self, row2=None, k2=0, row3=None, k3=0):
        """row2: list of indices with odd coefficient; row3: dict index -> coefficient mod 3.
        row2=None means the q-side is identically zero at this point (b-only constraint)."""
        self.rows += 1
        cl = []
        if row2 is not None:
            kind, x = self._xor(row2, k2)
            if kind == 'const':
                if x == 1:
                    return  # q = 1 here: constraint satisfied
            else:
                cl.append(x)
        kind, st = self._tern(row3 or {}, k3)
        if kind == 'const':
            if st != 0:
                return
        else:
            cl.append(-st[0])
        self.s.add_clause(cl)  # empty clause -> UNSAT

    def solve(self):
        if not self.s.solve():
            return None
        m = set(l for l in self.s.get_model() if l > 0)
        a = [int(x in m) for x in self.A]
        c = [1 if u in m else 2 if v in m else 0 for u, v in zip(self.U, self.V)]
        return a, c
