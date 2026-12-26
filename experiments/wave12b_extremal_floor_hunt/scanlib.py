"""Shared Wave 12B helpers."""
from __future__ import annotations

from itertools import combinations
from math import comb
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifacts"
ENGINE = Path("/tmp/wave12b_engine")


def compile_engine() -> None:
    subprocess.run(
        ["g++", "-O3", "-march=native", "-std=c++17", "-o", str(ENGINE), str(ROOT / "engine.cpp")],
        check=True,
    )


def write_q(path: Path, q: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(q)


def run_engine(args, timeout: float = 60) -> str:
    p = subprocess.run(
        [str(ENGINE), *args],
        text=True,
        capture_output=True,
        timeout=timeout,
    )
    if p.returncode != 0:
        raise RuntimeError(p.stderr or p.stdout or f"engine failed {args}")
    return p.stdout


def origin_degree(n: int, qpath: Path, timeout: float = 60) -> int:
    return int(run_engine(["odeg", str(n), str(qpath)], timeout=timeout).strip())


def origin_le(n: int, qpath: Path, k: int, timeout: float = 60) -> bool:
    return run_engine(["ole", str(n), str(qpath), str(k)], timeout=timeout).strip() == "1"


def binom2(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return 1 if (k & ~n) == 0 else 0


def q_sym_mask(mask: int, n: int) -> str:
    bits = []
    for x in range(1 << n):
        w = x.bit_count()
        s = 0
        i = 1
        m = mask
        while m:
            if m & 1:
                s ^= binom2(w, i)
            m >>= 1
            i += 1
        bits.append(str(s))
    return "".join(bits)


def mask_name(mask: int) -> str:
    terms = [f"e{i}" for i in range(1, 17) if mask & (1 << (i - 1))]
    return "+".join(terms) if terms else "0"


def anf_degree_f2(q: str) -> int:
    n = len(q).bit_length() - 1
    a = [int(c) for c in q]
    for i in range(n):
        bit = 1 << i
        for x in range(1 << n):
            if x & bit:
                a[x] ^= a[x ^ bit]
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def anf_degree_f3(values: str) -> int:
    n = len(values).bit_length() - 1
    a = [int(c) for c in values]
    for i in range(n):
        bit = 1 << i
        for m in range(1 << n):
            if m & bit:
                a[m] = (a[m] - a[m ^ bit]) % 3
    deg = 0
    for m, c in enumerate(a):
        if c:
            deg = max(deg, m.bit_count())
    return deg


def eval_anf(n: int, monomials) -> str:
    bits = []
    mons = list(monomials)
    for x in range(1 << n):
        s = 0
        for m in mons:
            if (x & m) == m:
                s ^= 1
        bits.append(str(s))
    return "".join(bits)


def monomials_upto(n: int, d: int) -> list[int]:
    out = []
    for deg in range(1, d + 1):
        for comb_ in combinations(range(n), deg):
            m = 0
            for i in comb_:
                m |= 1 << i
            out.append(m)
    return out


def e123_anf(n: int) -> list[int]:
    return monomials_upto(n, 3)


def weight_mod_zero(n: int, mod: int) -> str:
    return "".join("0" if (x.bit_count() % mod == 0) else "1" for x in range(1 << n))


def qhash(q: str) -> str:
    # FNV-1a 64
    h = 14695981039346656037
    for ch in q.encode():
        h ^= ch
        h = (h * 1099511628211) & ((1 << 64) - 1)
    return f"{h:016x}"


def parse_anatomy(text: str) -> dict:
    lines = [ln for ln in text.splitlines() if ln.strip()]
    rec = {}
    parts = lines[0].split()
    rec.update({parts[i]: parts[i + 1] for i in range(0, len(parts), 2)})
    for key in ("N", "Z", "o", "deg", "dim_coord", "coord_mask", "dim_disjoint", "disjoint_exact"):
        rec[key] = int(rec[key])
    rec["blocks"] = lines[1].split()[1:]
    sp = lines[2].split()
    rec["sep"] = {sp[i]: sp[i + 1] for i in range(1, len(sp), 2)}
    rec["sepwt"] = lines[3]
    rec["anfterms"] = int(lines[4].split()[1])
    rec["anf"] = lines[5]
    rec["raw"] = text
    return rec
