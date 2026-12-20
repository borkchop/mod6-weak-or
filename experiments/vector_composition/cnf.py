"""Small CNF builder with F2 XOR and F3 one-hot sum gadgets (used by every search here)."""


class CNF:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def var(self):
        self.nv += 1
        return self.nv

    def add(self, c):
        self.clauses.append(list(c))

    # ---------- F2 ----------
    def xor2(self, a, b):
        """Fresh z with z = a XOR b (a, b literals or the Python constants True/False)."""
        if isinstance(a, bool) or isinstance(b, bool):
            if isinstance(a, bool):
                a, b = b, a
            if isinstance(b, bool) and isinstance(a, bool):
                return a != b
            return -a if b else a
        z = self.var()
        self.add([-z, a, b]); self.add([-z, -a, -b])
        self.add([z, -a, b]); self.add([z, a, -b])
        return z

    def xor_list(self, lits):
        """Literal (or bool) equal to XOR of lits, as a balanced chain."""
        acc = False
        for l in lits:
            acc = self.xor2(acc, l)
        return acc

    def and_list(self, lits):
        lits = [l for l in lits if l is not True]
        if any(l is False for l in lits):
            return False
        if not lits:
            return True
        if len(lits) == 1:
            return lits[0]
        z = self.var()
        for l in lits:
            self.add([-z, l])
        self.add([z] + [-l for l in lits])
        return z

    def or_list(self, lits):
        lits = [l for l in lits if l is not False]
        if any(l is True for l in lits):
            return True
        if not lits:
            return False
        if len(lits) == 1:
            return lits[0]
        z = self.var()
        for l in lits:
            self.add([z, -l])
        self.add([-z] + list(lits))
        return z

    # ---------- F3 ----------
    # An F3 value is a triple (l0, l1, l2) of literals/bools, exactly one true.
    def trit_var(self):
        t = (self.var(), self.var(), self.var())
        self.add(list(t))
        for i in range(3):
            for j in range(i + 1, 3):
                self.add([-t[i], -t[j]])
        return t

    @staticmethod
    def trit_const(c):
        return tuple(i == c % 3 for i in range(3))

    @staticmethod
    def trit_scale(t, k):
        """t * k for constant k in {0,1,2}."""
        k %= 3
        if k == 0:
            return (True, False, False)
        if k == 1:
            return t
        return (t[0], t[2], t[1])

    def trit_add(self, a, b):
        if all(isinstance(x, bool) for x in a):
            ca = a.index(True)
            return (b[(0 - ca) % 3], b[(1 - ca) % 3], b[(2 - ca) % 3])
        if all(isinstance(x, bool) for x in b):
            return self.trit_add(b, a)
        out = (self.var(), self.var(), self.var())
        for i in range(3):
            for j in range(i + 1, 3):
                self.add([-out[i], -out[j]])
        for i in range(3):
            for j in range(3):
                cl = [out[(i + j) % 3]]
                for lit in (a[i], b[j]):
                    if lit is False:
                        cl = None
                        break
                    if lit is not True:
                        cl.append(-lit)
                if cl is not None:
                    self.add(cl)
        return out

    def trit_sum(self, trits):
        acc = (True, False, False)
        for t in trits:
            acc = self.trit_add(acc, t)
        return acc

    def trit_gated(self, t, g):
        """t if literal g else 0."""
        if g is True:
            return t
        if g is False:
            return (True, False, False)
        out = (self.var(), self.var(), self.var())
        self.add([g, out[0]])
        for i in range(3):
            if t[i] is True:
                self.add([-g, out[i]])
            elif t[i] is not False:
                self.add([-g, -t[i], out[i]])
        for i in range(3):
            for j in range(i + 1, 3):
                self.add([-out[i], -out[j]])
        return out
