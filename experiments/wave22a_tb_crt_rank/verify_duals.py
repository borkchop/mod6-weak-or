#!/usr/bin/env python3
"""Independent verifier for Wave 22A dual certificates.

Recomputes every moment of every stored dual, reconstructs alternating-cube
witnesses from the free-bit mask, and rejects a tampered copy of each dual.
Prints VERIFIED and TAMPER_REJECTED on success.
"""
from __future__ import annotations

import argparse
import sys
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CERT = ROOT / "certificates"


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def parse_header_meta(lines):
    meta = {}
    for line in lines:
        if line.startswith("#"):
            for tok in line[1:].split():
                if "=" in tok:
                    k, v = tok.split("=", 1)
                    meta[k] = v
    return meta


def load_dual(path: Path):
    rows = path.read_text().splitlines()
    require(rows and rows[0].startswith("DUAL "), f"{path}: missing DUAL header")
    ns = int(rows[0].split()[1])
    meta = parse_header_meta(rows)
    supp = []
    for line in rows[1:]:
        if not line.strip() or line.startswith("#"):
            continue
        x, w = line.split()
        supp.append((int(x), int(w)))
    require(len(supp) == ns, f"{path}: support length {len(supp)} != {ns}")
    return meta, supp


def binom_mod2(n, k):
    return comb(n, k) & 1


def q_eval(family: str, d: int, n: int, mask: int) -> int:
    w = mask.bit_count()
    if family == "e_d":
        return binom_mod2(w, d)
    if family == "disjoint_d_monomials":
        blocks = n // d
        parity = 0
        for b in range(blocks):
            m = 0
            for t in range(d):
                m |= 1 << (b * d + t)
            if mask & m == m:
                parity ^= 1
        return parity
    if family == "e2_plus_e1":
        return (w + comb(w, 2)) & 1
    if family == "two_block_parity_or":
        h = n // 2
        pa = pb = 0
        for i in range(h):
            pa ^= (mask >> i) & 1
        for i in range(h, n):
            pb ^= (mask >> i) & 1
        return pa | pb
    raise AssertionError(f"unknown family {family}")


def monomials(n, k):
    yield 0
    for deg in range(1, k + 1):
        for combn in combinations(range(n), deg):
            m = 0
            for i in combn:
                m |= 1 << i
            yield m


def check_dual(path: Path, meta, supp):
    n = int(meta["N"])
    k = int(meta["K"])
    d = int(meta["d"])
    family = meta["family"]
    require(k == d, f"{path}: K={k} != d={d}")
    seen = {}
    origin = 0
    for x, w in supp:
        require(0 <= x < (1 << n), f"{path}: mask {x} out of range")
        require(w in (1, 2), f"{path}: weight {w} not in {{1,2}}")
        require(q_eval(family, d, n, x) == 0, f"{path}: support {x} is not a zero of q")
        require(x not in seen, f"{path}: duplicate {x}")
        seen[x] = w
        if x == 0:
            origin = w
    require(origin != 0, f"{path}: origin weight is zero")

    moments = {}
    for x, w in seen.items():
        bits = [i for i in range(n) if (x >> i) & 1]
        moments[0] = (moments.get(0, 0) + w) % 3
        upto = min(k, len(bits))
        for deg in range(1, upto + 1):
            for combn in combinations(bits, deg):
                m = 0
                for i in combn:
                    m |= 1 << i
                moments[m] = (moments.get(m, 0) + w) % 3

    tested = 0
    for m in monomials(n, k):
        require(moments.get(m, 0) % 3 == 0, f"{path}: moment nonzero at monomial {m}")
        tested += 1
    expect = sum(comb(n, j) for j in range(k + 1))
    require(tested == expect, f"{path}: tested {tested} != {expect}")

    if meta.get("kind") == "alternating_cube":
        free = int(meta["free"])
        dim = int(meta["dim"])
        require(free.bit_count() == dim, f"{path}: free mask dimension mismatch")
        require(dim >= d + 1, f"{path}: cube dim {dim} does not beat degree {d}")
        recon = {}
        s = free
        while True:
            recon[s] = 2 if (s.bit_count() & 1) else 1
            if s == 0:
                break
            s = (s - 1) & free
        require(recon == seen, f"{path}: cube support does not match alternating reconstruction")
        # Every monomial of degree <= dim-1 misses a free bit, so the alternating
        # sum on that bit is zero. This is the closed-form moment argument.
        for m in monomials(n, k):
            missing = None
            for i in range(n):
                if (free >> i) & 1 and ((m >> i) & 1) == 0:
                    missing = i
                    break
            require(missing is not None, f"{path}: monomial {m} touches every free bit")
    return tested, origin, len(seen)


def tamper(supp):
    out = list(supp)
    for i, (x, w) in enumerate(out):
        out[i] = (x, 1 if w == 2 else 2)
        return out
    return [(0, 1)]


def verify_all():
    files = sorted(CERT.glob("*.dual"))
    require(files, "no dual certificates found")
    n_ok = 0
    n_tamper = 0
    for path in files:
        meta, supp = load_dual(path)
        tested, origin, ns = check_dual(path, meta, supp)
        bad_meta = dict(meta)
        bad = tamper(supp)
        rejected = False
        try:
            check_dual(path, bad_meta, bad)
        except AssertionError:
            rejected = True
        require(rejected, f"{path}: tampered witness was accepted")
        n_ok += 1
        n_tamper += 1
        print(
            f"DUAL_OK {path.name} N={meta['N']} d={meta['d']} family={meta['family']} "
            f"kind={meta.get('kind','?')} support={ns} origin={origin} moments={tested}"
        )
    print(f"VERIFIED duals={n_ok}")
    print(f"TAMPER_REJECTED duals={n_tamper}")
    return n_ok


def self_test():
    # Alternating 3-cube in 6 variables, K=2.
    n, k, d = 6, 2, 2
    free = 0b000111
    supp = []
    s = free
    while True:
        supp.append((s, 2 if (s.bit_count() & 1) else 1))
        if s == 0:
            break
        s = (s - 1) & free
    meta = {
        "N": str(n),
        "K": str(k),
        "d": str(d),
        "family": "disjoint_d_monomials",
        "kind": "alternating_cube",
        "dim": "3",
        "free": str(free),
    }
    # For d=2, disjoint monomials are pairs. A 3-cube on bits 0,1,2 is NOT
    # inside Z(q) in general. Use family e_d with a cube that is inside Z.
    # Safer self-test: constant-zero q is illegal. Use matching on pairs and
    # free one bit of each of 3 pairs: bits 0,2,4 with N=6, d=2.
    free = (1 << 0) | (1 << 2) | (1 << 4)
    supp = []
    s = free
    while True:
        supp.append((s, 2 if (s.bit_count() & 1) else 1))
        if s == 0:
            break
        s = (s - 1) & free
    meta["free"] = str(free)
    tmp = CERT / "_selftest.dual"
    CERT.mkdir(exist_ok=True)
    with tmp.open("w") as fp:
        fp.write(f"DUAL {len(supp)}\n")
        fp.write(
            f"# N={n} K={k} family=disjoint_d_monomials d={d} kind=alternating_cube "
            f"dim=3 free={free} origin=1\n"
        )
        for x, w in supp:
            fp.write(f"{x} {w}\n")
    meta2, supp2 = load_dual(tmp)
    check_dual(tmp, meta2, supp2)
    rejected = False
    try:
        check_dual(tmp, meta2, tamper(supp2))
    except AssertionError:
        rejected = True
    require(rejected, "self-test tamper accepted")
    tmp.unlink()
    print("SELFTEST ok")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    verify_all()


if __name__ == "__main__":
    try:
        main()
    except AssertionError as e:
        print(f"VERIFY FAIL: {e}", file=sys.stderr)
        sys.exit(1)
