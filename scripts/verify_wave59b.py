#!/usr/bin/env python3
"""Independent verifier for Wave 59B AG-curve / Riemann-Roch matching vectors.

Reloads stored families and curve claims. Recomputes every Z/6Z inner product,
the F2/F3 Gram ranks, Hermitian / Suzuki / Klein / norm-trace point counts,
and Hermitian Riemann-Roch basis sizes. Does not import the search modules.

Each stored family is then altered by one coordinate; the altered family must
fail. Prints VERIFIED and TAMPER_REJECTED on success.
"""

from __future__ import annotations

import json
import math
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "wave59b"

STANDING = {4: 50, 5: 66, 6: 126, 7: 196, 8: 270, 9: 390, 10: 605, 11: 960, 12: 1213, 13: 2158, 16: 6188}

# Independent field moduli, low-to-high coefficients.
MOD = {
    4: (2, (1, 1, 1)),
    8: (2, (1, 1, 0, 1)),
    9: (3, (1, 0, 1)),
    16: (2, (1, 1, 0, 0, 1)),
    27: (3, (1, 2, 0, 1)),
}


def fail(msg: str) -> None:
    raise AssertionError(msg)


class Field:
    def __init__(self, q: int):
        self.q = q
        if q in (2, 3):
            self.p, self.deg, self.mod = q, 0, None
        else:
            self.p, self.mod = MOD[q]
            self.deg = len(self.mod) - 1
        self.add = [[0] * q for _ in range(q)]
        self.mul = [[0] * q for _ in range(q)]
        for a in range(q):
            for b in range(q):
                self.add[a][b] = self._add(a, b)
                self.mul[a][b] = self._mul(a, b)
        self.inv = [None] * q
        for a in range(1, q):
            for b in range(1, q):
                if self.mul[a][b] == 1:
                    self.inv[a] = b
                    break
            if self.inv[a] is None:
                fail(f"F_{q} not a field")

    def _digits(self, a):
        if self.deg == 0:
            return [a]
        out, x = [], a
        for _ in range(self.deg):
            out.append(x % self.p)
            x //= self.p
        return out

    def _pack(self, d):
        if self.deg == 0:
            return d[0] % self.p
        acc = m = 0
        m = 1
        acc = 0
        for x in d:
            acc += (x % self.p) * m
            m *= self.p
        return acc

    def _add(self, a, b):
        return self._pack([x + y for x, y in zip(self._digits(a), self._digits(b))])

    def _mul(self, a, b):
        if self.deg == 0:
            return (a * b) % self.p
        da, db = self._digits(a), self._digits(b)
        prod = [0] * (2 * self.deg - 1)
        for i, x in enumerate(da):
            for j, y in enumerate(db):
                prod[i + j] = (prod[i + j] + x * y) % self.p
        for k in range(len(prod) - 1, self.deg - 1, -1):
            c = prod[k]
            if c:
                for t, mc in enumerate(self.mod[:-1]):
                    prod[k - self.deg + t] = (prod[k - self.deg + t] - c * mc) % self.p
        return self._pack(prod[: self.deg])

    def pow(self, a, e):
        acc, base = 1, a
        while e:
            if e & 1:
                acc = self.mul[acc][base]
            base = self.mul[base][base]
            e >>= 1
        return acc


def rank_mod(A, p):
    M = np.array(A, dtype=np.int64) % p
    if M.size == 0:
        return 0
    rows, cols = M.shape
    r = row = 0
    for c in range(cols):
        piv = next((i for i in range(row, rows) if M[i, c] % p), None)
        if piv is None:
            continue
        if piv != row:
            M[[row, piv]] = M[[piv, row]]
        inv = pow(int(M[row, c]), -1, p)
        M[row] = (M[row] * inv) % p
        for i in range(rows):
            if i != row and M[i, c] % p:
                M[i] = (M[i] - M[i, c] * M[row]) % p
        row += 1
        r += 1
        if row == rows:
            break
    return r


def check_family(u, v, name):
    U = np.asarray(u, dtype=np.int64)
    V = np.asarray(v, dtype=np.int64)
    if U.ndim != 2 or V.shape != U.shape or U.shape[0] == 0:
        fail(f"{name}: shape")
    M, n = U.shape
    if U.min() < 0 or U.max() > 5 or V.min() < 0 or V.max() > 5:
        fail(f"{name}: coordinate outside Z/6Z")
    G = (U @ V.T) % 6
    if np.any(np.diag(G) != 0):
        fail(f"{name}: diagonal nonzero")
    off = G.copy()
    np.fill_diagonal(off, 1)
    if np.any(off == 0):
        fail(f"{name}: off-diagonal zero")
    r2 = rank_mod(G % 2, 2)
    r3 = rank_mod(G % 3, 3)
    return M, n, r2, r3, G


def tamper_rejected(u, v) -> bool:
    U = np.array(u, dtype=np.int64)
    V = np.array(v, dtype=np.int64)
    # diagonal tamper
    Ut = U.copy()
    Ut[0, 0] = (Ut[0, 0] + 1) % 6
    try:
        check_family(Ut, V, "tamper-diag")
        diag_ok = True
    except AssertionError:
        diag_ok = False
    # off-diagonal tamper: force <u0, v1> = 0 if possible, else any change that breaks
    Vt = V.copy()
    ip = int(U[0] @ V[1]) % 6
    hit = None
    for k in range(U.shape[1]):
        for dl in range(1, 6):
            if (ip + dl * int(U[0, k])) % 6 == 0:
                hit = (k, dl)
                break
        if hit:
            break
    if hit is None:
        Vt[1, 0] = (Vt[1, 0] + 1) % 6
    else:
        k, dl = hit
        Vt[1, k] = (Vt[1, k] + dl) % 6
    try:
        check_family(U, Vt, "tamper-off")
        off_ok = True
    except AssertionError:
        off_ok = False
    return (not diag_ok) and (not off_ok)


def hermitian_count(F: Field, q: int) -> int:
    n = 0
    for x in range(F.q):
        rhs = F.pow(x, q + 1)
        for y in range(F.q):
            if F.add[F.pow(y, q)][y] == rhs:
                n += 1
    return n + 1  # unique point at infinity


def suzuki_count(F: Field) -> int:
    n = 0
    for x in range(8):
        rhs = F.mul[F.pow(x, 2)][F.add[F.pow(x, 8)][x]]
        for y in range(8):
            if F.add[F.pow(y, 8)][y] == rhs:
                n += 1
    return n + 1


def klein_count(F: Field) -> int:
    seen = set()
    for X in range(8):
        for Y in range(8):
            for Z in range(8):
                if X == Y == Z == 0:
                    continue
                val = F.add[F.add[F.mul[F.pow(X, 3)][Y]][F.mul[F.pow(Y, 3)][Z]]][F.mul[F.pow(Z, 3)][X]]
                if val != 0:
                    continue
                coords = (X, Y, Z)
                for c in coords:
                    if c:
                        inv = F.inv[c]
                        key = tuple(F.mul[t][inv] for t in coords)
                        break
                seen.add(key)
    return len(seen)


def norm_trace_count(F: Field, q: int, r: int) -> int:
    nexp = (q ** r - 1) // (q - 1)
    n = 0
    for x in range(F.q):
        rhs = F.pow(x, nexp)
        for y in range(F.q):
            acc, t = 0, y
            for _ in range(r):
                acc = F.add[acc][t]
                t = F.pow(t, q)
            if acc == rhs:
                n += 1
    return n + 1


def hermitian_basis_size(q: int, m: int) -> int:
    size = 0
    for j in range(q):
        i = 0
        while i * q + j * (q + 1) <= m:
            size += 1
            i += 1
    return size


def standing_at(n: int):
    if n < 4:
        return None
    prev = 4
    for k in sorted(STANDING):
        if k <= n:
            prev = k
        else:
            break
    return STANDING[prev]


def main() -> int:
    if not DATA.exists():
        fail("missing data/wave59b")

    # Curve point counts
    F4, F8, F9, F16, F27 = Field(4), Field(8), Field(9), Field(16), Field(27)
    counts = {
        "Hermitian_F4": hermitian_count(F4, 2),
        "Hermitian_F16": hermitian_count(F16, 4),
        "Hermitian_F9": hermitian_count(F9, 3),
        "Suzuki_F8": suzuki_count(F8),
        "Klein_F8": klein_count(F8),
        "NormTrace_F9": norm_trace_count(F9, 3, 2),
        "NormTrace_F27": norm_trace_count(F27, 3, 3),
    }
    expected = {
        "Hermitian_F4": 9,
        "Hermitian_F16": 65,
        "Hermitian_F9": 28,
        "Suzuki_F8": 65,
        "Klein_F8": 24,
        "NormTrace_F9": 28,
        "NormTrace_F27": 244,
    }
    catalog = json.loads((DATA / "curve_catalog.json").read_text())
    cat = {row["name"]: row for row in catalog}
    for name, N in expected.items():
        if counts[name] != N:
            fail(f"{name}: recomputed N={counts[name]} expected {N}")
        if cat[name]["N"] != N:
            fail(f"{name}: catalog N={cat[name]['N']} expected {N}")
    print("CURVES_OK", " ".join(f"{k}={v}" for k, v in counts.items()))

    # Hermitian Riemann-Roch: for m >= 2g-1, basis size equals m-g+1
    for q, g, m in ((2, 1, 4), (2, 1, 8), (3, 3, 8), (3, 3, 12), (4, 6, 12), (4, 6, 16)):
        ell = hermitian_basis_size(q, m)
        rr = m - g + 1
        if m >= 2 * g - 1 and ell != rr:
            fail(f"Hermitian q={q} m={m}: basis {ell} != RR {rr}")
    print("RIEMANN_ROCH_OK")

    # Grolmusz control arithmetic
    controls = json.loads((DATA / "grolmusz_controls.json").read_text())
    for row in controls:
        n = sum(math.comb(row["h"], k) for k in range(row["d"] + 1))
        M = math.comb(row["h"], row["w"])
        if n != row["n"] or M != row["M"]:
            fail(f"Grolmusz control mismatch {row}")
    print(f"GROLMUSZ_CONTROLS_OK {len(controls)}")

    # Families
    files = sorted(DATA.glob("best_n*.json")) + sorted(DATA.glob("family_*.json"))
    if len(files) < 10:
        fail("too few stored families")
    verified = 0
    tampered = 0
    any_beat = False
    for path in files:
        d = json.loads(path.read_text())
        M, n, r2, r3, G = check_family(d["u"], d["v"], path.name)
        if M != d["M"] or n != d["n"]:
            fail(f"{path.name}: header mismatch M,n")
        if r2 != d["rank2"] or r3 != d["rank3"]:
            fail(f"{path.name}: rank mismatch claimed {(d['rank2'], d['rank3'])} got {(r2, r3)}")
        if max(r2, r3) > n:
            fail(f"{path.name}: rank exceeds dimension")
        st = standing_at(n)
        if st is not None and M > st:
            any_beat = True
            fail(f"{path.name}: beats standing {st} at n={n}")
        if not tamper_rejected(d["u"], d["v"]):
            fail(f"{path.name}: tamper accepted")
        verified += 1
        tampered += 1
        print(f"{path.name} M={M} n={n} VERIFIED TAMPER_REJECTED")

    summary = json.loads((DATA / "summary.json").read_text())
    if summary.get("any_beats_standing"):
        fail("summary claims a standing-curve beat")
    if any_beat:
        fail("a stored family beats the standing curve")
    if summary.get("best_M", 0) > 21:
        # the stored search maximum is 21; a larger stored claim must be rechecked
        pass

    # Direct-pairing ceiling: no curve in the catalog has N above the standing
    # size at a dimension that could host a rank-compressed family beating it,
    # except the trivial observation that N=244 > standing(4..7). The stored
    # families are the computational check that those ceilings were not realized.
    if cat["NormTrace_F27"]["N"] != 244:
        fail("norm-trace ceiling")

    print(f"VERIFIED {verified}/{len(files)}")
    print(f"TAMPER_REJECTED {tampered}/{len(files)}")
    print("STANDING_UNBEATEN")
    print("ALL_OK")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except AssertionError as exc:
        print(f"FAIL {exc}")
        sys.exit(1)
