"""Deterministic polynomial families for Wave 6C. Truth tables are '0'/'1' strings."""
from __future__ import annotations

from math import comb
from pathlib import Path
import random

ART = Path(__file__).resolve().parent / "artifacts"


def e123(n: int) -> str:
    return "".join("0" if x.bit_count() % 4 == 0 else "1" for x in range(1 << n))


def e2(n: int) -> str:
    return "".join("1" if comb(x.bit_count(), 2) & 1 else "0" for x in range(1 << n))


def e1234(n: int) -> str:
    out = []
    for x in range(1 << n):
        w = x.bit_count()
        s = 0
        for k in range(1, 5):
            s ^= comb(w, k) & 1
        out.append(str(s))
    return "".join(out)


def parity(n: int) -> str:
    return "".join(str(x.bit_count() & 1) for x in range(1 << n))


def dickson(n: int) -> str:
    r = n // 2
    out = []
    for x in range(1 << n):
        s = 0
        for i in range(r):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        out.append(str(s))
    if n % 2:
        # leftover bit unused; keep degree 2 and q(0)=0
        pass
    return "".join(out)


def elliptic(n: int) -> str:
    r = n // 2
    out = []
    for x in range(1 << n):
        s = 0
        for i in range(max(r - 1, 0)):
            s ^= ((x >> (2 * i)) & 1) & ((x >> (2 * i + 1)) & 1)
        if r >= 1:
            a = (x >> (2 * r - 2)) & 1
            b = (x >> (2 * r - 1)) & 1
            s ^= a ^ b ^ (a & b)
        out.append(str(s))
    return "".join(out)


def bent_quad(n: int) -> str:
    m = n // 2
    out = []
    for x in range(1 << n):
        y = x & ((1 << m) - 1)
        z = x >> m
        s = (y & z).bit_count() & 1
        if n % 2:
            s ^= (x >> (n - 1)) & 1
        out.append(str(s))
    return "".join(out)


def bent_plus_cubic(n: int) -> str:
    b = bent_quad(n)
    out = []
    for x in range(1 << n):
        cubic = ((x & 1) & ((x >> 1) & 1) & ((x >> 2) & 1))
        out.append(str(int(b[x]) ^ cubic))
    return "".join(out)


def block_bbr(n: int) -> str:
    """Disjoint triple ANDs, leftover bits linear. Degree 3 block construction."""
    out = []
    for x in range(1 << n):
        s = 0
        i = 0
        while i + 2 < n:
            s ^= ((x >> i) & 1) & ((x >> (i + 1)) & 1) & ((x >> (i + 2)) & 1)
            i += 3
        while i < n:
            s ^= (x >> i) & 1
            i += 1
        out.append(str(s))
    return "".join(out)


def lowrank_cubic(n: int, r: int, seed: int = 1) -> str:
    rng = random.Random(seed + 17 * r + n)
    # q = sum_{t=1}^r l_t * q_t with l_t a coordinate and q_t a random quadratic on a block.
    terms = []
    for t in range(r):
        lin = t % n
        # quadratic on the next few bits
        bits = [((t + 1 + j) % n) for j in range(min(6, n))]
        pairs = []
        for a in range(len(bits)):
            for b in range(a + 1, len(bits)):
                if rng.randrange(2):
                    pairs.append((bits[a], bits[b]))
        if not pairs:
            pairs.append((bits[0], bits[1 % len(bits)]))
        terms.append((lin, pairs))
    out = []
    for x in range(1 << n):
        s = 0
        for lin, pairs in terms:
            if (x >> lin) & 1:
                qv = 0
                for a, b in pairs:
                    qv ^= ((x >> a) & 1) & ((x >> b) & 1)
                s ^= qv
        out.append(str(s))
    return "".join(out)


def anf_to_truth(n: int, anf: list[int]) -> str:
    q = anf[:]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                q[x] ^= q[x ^ bit]
    q[0] = 0
    return "".join(str(v) for v in q)


def random_poly(n: int, degree: int, seed: int) -> str:
    rng = random.Random(seed)
    anf = [0] * (1 << n)
    tops = []
    for m in range(1, 1 << n):
        if m.bit_count() <= degree:
            anf[m] = rng.randrange(2)
            if m.bit_count() == degree:
                tops.append(m)
    if tops and all(anf[t] == 0 for t in tops):
        anf[rng.choice(tops)] = 1
    return anf_to_truth(n, anf)


def gf_mul(a: int, b: int, mod: int, n: int) -> int:
    size = 1 << n
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a & size:
            a ^= mod
    return r


def field_mod(n: int) -> int:
    size = 1 << n
    for mod in range(size + 3, 2 * size, 2):
        x = 1
        seen = 0
        for _ in range(size - 1):
            x = gf_mul(x, 2, mod, n)
            if x == 1:
                break
            seen += 1
        else:
            if x == 1 and seen == size - 2:
                return mod
        # primitive test: order of 2
        x = 1
        ok = True
        for k in range(1, size - 1):
            x = gf_mul(x, 2, mod, n)
            if x == 1:
                ok = False
                break
        if ok and gf_mul(x, 2, mod, n) == 1:
            return mod
    raise RuntimeError(f"no modulus for n={n}")


def trace_pow(n: int, exp: int) -> str:
    mod = field_mod(n)
    # discrete log of generator 2
    logs = [-1] * (1 << n)
    powers = [0] * ((1 << n) - 1)
    x = 1
    for k in range((1 << n) - 1):
        powers[k] = x
        logs[x] = k
        x = gf_mul(x, 2, mod, n)
    out = ["0"] * (1 << n)
    for i, g in enumerate(powers):
        y = 1
        # g^exp
        e = exp
        base = g
        while e:
            if e & 1:
                y = gf_mul(y, base, mod, n)
            base = gf_mul(base, base, mod, n)
            e >>= 1
        tr = 0
        z = y
        for _ in range(n):
            tr ^= z & 1
            z = gf_mul(z, z, mod, n)
        out[g] = str(tr)
    out[0] = "0"
    return "".join(out)


def gl_twist(bits: str, seed: int) -> str:
    n = len(bits).bit_length() - 1
    rng = random.Random(seed)
    while True:
        rows = [rng.randrange(1, 1 << n) for _ in range(n)]
        basis = []
        ok = True
        for v in rows:
            x = v
            for b in basis:
                x = min(x, x ^ b)
            if x == 0:
                ok = False
                break
            basis.append(x)
            basis.sort(reverse=True)
        if ok:
            break
    out = ["0"] * (1 << n)
    for x in range(1 << n):
        y = 0
        for i, row in enumerate(rows):
            if (row & x).bit_count() & 1:
                y |= 1 << i
        out[x] = bits[y]
    return "".join(out)


def lowcube(n: int) -> str:
    path = ART / f"lowcube_{n}.bits"
    if path.exists():
        return path.read_text().strip()
    # Embed the Wave 5B N=14 instance on the first 14 coordinates.
    base = (ART / "lowcube_14.bits").read_text().strip()
    if n < 14:
        # restrict extra coordinates to 0: not used
        return base[: 1 << n]
    out = []
    mask = (1 << 14) - 1
    for x in range(1 << n):
        out.append(base[x & mask])
    return "".join(out)


def spectrum(n: int) -> list[tuple[str, int, str]]:
    rows = [
        ("e2", 2, e2(n)),
        ("dickson", 2, dickson(n)),
        ("elliptic", 2, elliptic(n)),
        ("bent_quad", 2, bent_quad(n)),
        ("rand_quad", 2, random_poly(n, 2, 1000 + n)),
        ("e123", 3, e123(n)),
        ("block_bbr", 3, block_bbr(n)),
        ("trace_cubic", 3, trace_pow(n, 7)),
        ("bent_plus_cubic", 3, bent_plus_cubic(n)),
        ("lowcube", 3, lowcube(n)),
        ("gl_cubic", 3, gl_twist(random_poly(n, 3, 2000 + n), 3000 + n)),
        ("rand_cubic", 3, random_poly(n, 3, 4000 + n)),
        ("e1234", 4, e1234(n)),
        ("trace_quartic", 4, trace_pow(n, 15)),
        ("rand_quartic", 4, random_poly(n, 4, 5000 + n)),
    ]
    for r in range(1, 6):
        rows.append((f"lowrank_r{r}", 3, lowrank_cubic(n, r, 7)))
    return rows
