"""Finite-field arithmetic for Wave 59B. Tables for q <= 27."""

from __future__ import annotations


# Conway-style / standard irreducibles: F_p[x]/(poly), poly low-to-high.
# F4: x^2+x+1; F8: x^3+x+1; F16: x^4+x+1; F9: x^2+1; F27: x^3+2x+1.
FIELD_MODULI = {
    2: (2, (0, 1)),  # dummy, prime field
    3: (3, (0, 1)),
    4: (2, (1, 1, 1)),
    8: (2, (1, 1, 0, 1)),
    9: (3, (1, 0, 1)),
    16: (2, (1, 1, 0, 0, 1)),
    27: (3, (1, 2, 0, 1)),
}


def _poly_eval_mod(coeffs, x, p):
    acc = 0
    pw = 1
    for c in coeffs:
        acc = (acc + c * pw) % p
        pw = (pw * x) % p
    return acc


class GF:
    def __init__(self, q: int):
        if q not in FIELD_MODULI:
            raise ValueError(f"unsupported field size {q}")
        self.q = q
        p, mod = FIELD_MODULI[q]
        self.p = p
        self.mod = mod
        self.deg = 0 if q == p else len(mod) - 1
        self.elems = list(range(q))
        self._build_tables()
        self._check_irreducible()

    def _digits(self, a: int) -> list[int]:
        if self.deg == 0:
            return [a % self.p]
        d = []
        x = a
        for _ in range(self.deg):
            d.append(x % self.p)
            x //= self.p
        return d

    def _from_digits(self, d: list[int]) -> int:
        if self.deg == 0:
            return d[0] % self.p
        acc = 0
        m = 1
        for i in range(self.deg):
            acc += (d[i] % self.p) * m
            m *= self.p
        return acc

    def _build_tables(self) -> None:
        q, p = self.q, self.p
        self.add = [[0] * q for _ in range(q)]
        self.mul = [[0] * q for _ in range(q)]
        self.neg = [0] * q
        self.inv = [None] * q
        self.pow = [[1] * (q + 2) for _ in range(q)]
        for a in range(q):
            da = self._digits(a)
            for b in range(q):
                db = self._digits(b)
                self.add[a][b] = self._from_digits([(x + y) % p for x, y in zip(da, db)])
                if self.deg == 0:
                    self.mul[a][b] = (a * b) % p
                else:
                    prod = [0] * (2 * self.deg - 1)
                    for i, x in enumerate(da):
                        for j, y in enumerate(db):
                            prod[i + j] = (prod[i + j] + x * y) % p
                    # reduce by modulus: mod[-1] is leading 1
                    for k in range(len(prod) - 1, self.deg - 1, -1):
                        c = prod[k]
                        if c:
                            for t, mc in enumerate(self.mod[:-1]):
                                prod[k - self.deg + t] = (prod[k - self.deg + t] - c * mc) % p
                            prod[k] = 0
                    self.mul[a][b] = self._from_digits(prod[: self.deg])
        for a in range(q):
            self.neg[a] = self.add[a].index(0) if self.deg or True else 0
            # compute neg via search
            for b in range(q):
                if self.add[a][b] == 0:
                    self.neg[a] = b
                    break
            acc = 1
            for e in range(q + 2):
                self.pow[a][e] = acc
                acc = self.mul[acc][a]
        for a in range(1, q):
            for b in range(1, q):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break

    def _check_irreducible(self) -> None:
        if self.deg == 0:
            return
        # modulus must have no root in F_p, and for deg 2,3 that is sufficient.
        p = self.p
        for x in range(p):
            if _poly_eval_mod(self.mod, x, p) == 0:
                raise RuntimeError(f"reducible modulus for F_{self.q}")
        if self.deg >= 4:
            # also no quadratic factor: check gcd with all monic quadratics
            # brute: field multiplication must make every nonzero invertible
            if any(self.inv[a] is None for a in range(1, self.q)):
                raise RuntimeError(f"F_{self.q} inversion failed")

    def add_(self, a, b):
        return self.add[a][b]

    def mul_(self, a, b):
        return self.mul[a][b]

    def sub(self, a, b):
        return self.add[a][self.neg[b]]

    def pow_(self, a, e: int):
        if e >= 0:
            # binary pow
            acc, base, ee = 1, a, e
            while ee:
                if ee & 1:
                    acc = self.mul[acc][base]
                base = self.mul[base][base]
                ee >>= 1
            return acc
        return self.pow_(self.inv[a], -e)

    def frobenius(self, a, k: int = 1):
        return self.pow_(a, self.p ** k)

    def trace_to_prime(self, a: int) -> int:
        """Absolute trace F_q -> F_p, returned as 0..p-1."""
        if self.deg == 0:
            return a % self.p
        acc = 0
        x = a
        for _ in range(self.deg):
            acc = self.add[acc][x]
            x = self.frobenius(x, 1)
        # acc lies in the prime field, encoded as 0..p-1
        return acc

    def trace_to_subfield(self, a: int, sub_deg: int) -> int:
        """Trace F_{p^d} -> F_{p^{sub_deg}}, returned as F_q encoding of a subfield element.
        Only used when sub_deg divides deg.
        """
        if self.deg == 0:
            return a
        step = self.deg // sub_deg
        acc = 0
        x = a
        for _ in range(step):
            acc = self.add[acc][x]
            x = self.frobenius(x, sub_deg)
        return acc

    def primitive(self) -> int:
        for g in range(2, self.q):
            seen = set()
            x = 1
            for _ in range(self.q - 1):
                x = self.mul[x][g]
                seen.add(x)
            if len(seen) == self.q - 1:
                return g
        raise RuntimeError("no primitive element")


def all_fields():
    return {q: GF(q) for q in (2, 3, 4, 8, 9, 16, 27)}
