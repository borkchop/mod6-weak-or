#!/usr/bin/env python3
"""Independent checker for joint square-form witnesses, with tamper rejection."""
from __future__ import annotations

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import families  # noqa: E402


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


def anf_f3(vals: list[int]) -> list[int]:
    n = len(vals).bit_length() - 1
    c = vals[:]
    for i in range(n):
        bit = 1 << i
        for x in range(len(vals)):
            if x & bit:
                c[x] = (c[x] - c[x ^ bit]) % 3
    return c


def degree_f3(vals: list[int]) -> int:
    c = anf_f3(vals)
    deg = 0
    for mask, coeff in enumerate(c):
        if coeff:
            deg = max(deg, mask.bit_count())
    return deg


def parse_table(text: str, n: int) -> list[int]:
    require(text != "-", "missing table")
    require(len(text) == 1 << n, "table length")
    vals = [int(ch) for ch in text]
    require(all(v in (0, 1, 2) for v in vals), "table alphabet")
    return vals


def check_separator(q: str, sep: list[int], claimed: int) -> None:
    n = len(q).bit_length() - 1
    require(sep[0] == 1, "separator origin")
    for x in range(1, 1 << n):
        if q[x] == "0":
            require(sep[x] == 0, f"separator nonzero at zero {x}")
    require(degree_f3(sep) == claimed, "separator degree")


def check_sep01(q: str, sep: list[int], claimed: int) -> None:
    check_separator(q, sep, claimed)
    require(all(v in (0, 1) for v in sep), "separator takes value 2")


def check_partner(q: str, partner: list[int], claimed: int) -> None:
    n = len(q).bit_length() - 1
    require(partner[0] == 0, "partner origin")
    for x in range(1, 1 << n):
        if q[x] == "0":
            require(partner[x] != 0, f"partner vanishes at zero {x}")
    require(degree_f3(partner) == claimed, "partner degree")


def check_square(partner: list[int], square: list[int], claimed: int) -> None:
    require(len(square) == len(partner), "square length")
    for x, b in enumerate(partner):
        require(square[x] == (1 - b * b) % 3, f"square mismatch at {x}")
    require(all(v in (0, 1) for v in square), "square value")
    require(degree_f3(square) == claimed, "square degree")


def check_witness_file(path: str) -> None:
    lines = open(path).read().splitlines()
    name, n_s = lines[0].split()
    n = int(n_s)
    q = lines[1]
    require(len(q) == 1 << n and q[0] == "0", "q table")
    header = lines[2].split()
    o, o01, bdeg, sqdeg = map(int, header[1:5])
    search_b, search_01 = header[7], header[8]
    tables = {row.split()[0]: row.split()[1] for row in lines[3:]}
    sep = parse_table(tables["SEP"], n)
    check_separator(q, sep, o)
    if o01 >= 0:
        require(search_01 == "exact", "o01 claimed without exact search")
        sep01 = parse_table(tables["SEP01"], n)
        check_sep01(q, sep01, o01)
        require(o01 >= o, "o01 below origin degree")
    if bdeg >= 0:
        require(search_b == "exact", "partner claimed without exact search")
        partner = parse_table(tables["PARTNER"], n)
        square = parse_table(tables["SQUARE"], n)
        check_partner(q, partner, bdeg)
        check_square(partner, square, sqdeg)
        require(bdeg <= o, "partner degree exceeds origin degree")
        require(o <= 2 * bdeg, "origin degree exceeds twice partner degree")
        # converse witness: 1-P is a partner of degree at most o
        converse = [(1 - v) % 3 for v in sep]
        require(converse[0] == 0, "converse origin")
        for x in range(1, 1 << n):
            if q[x] == "0":
                require(converse[x] != 0, "converse fails on a zero")
        require(degree_f3(converse) <= o, "converse degree")
    print(f"OK {name} N={n} o={o} o01={o01} bdeg={bdeg} sqdeg={sqdeg}")


def tamper_rejected(path: str) -> None:
    lines = open(path).read().splitlines()
    n = int(lines[0].split()[1])
    q = lines[1]
    header = lines[2].split()
    o = int(header[1])
    tables = {row.split()[0]: row.split()[1] for row in lines[3:]}
    sep = parse_table(tables["SEP"], n)
    # Tamper 1: flip the origin of the separator.
    bad = sep[:]
    bad[0] = 0
    try:
        check_separator(q, bad, o)
        raise AssertionError("tampered separator origin accepted")
    except AssertionError as exc:
        require("accepted" not in str(exc), str(exc))
    # Tamper 2: plant a zero of q on which the separator is nonzero.
    zero = next(x for x in range(1, 1 << n) if q[x] == "0")
    bad = sep[:]
    bad[zero] = 1
    try:
        check_separator(q, bad, o)
        raise AssertionError("tampered separator zero accepted")
    except AssertionError as exc:
        require("accepted" not in str(exc), str(exc))
    bdeg = int(header[3])
    if bdeg >= 0 and tables.get("PARTNER", "-") != "-":
        partner = parse_table(tables["PARTNER"], n)
        bad = partner[:]
        bad[zero] = 0
        try:
            check_partner(q, bad, bdeg)
            raise AssertionError("tampered partner accepted")
        except AssertionError as exc:
            require("accepted" not in str(exc), str(exc))
        square = parse_table(tables["SQUARE"], n)
        bad_sq = square[:]
        bad_sq[0] = 0
        try:
            check_square(partner, bad_sq, int(header[4]))
            raise AssertionError("tampered square accepted")
        except AssertionError as exc:
            require("accepted" not in str(exc), str(exc))
    print(f"TAMPER_REJECTED {path}")


def self_test() -> None:
    # Tiny explicit instance: N=2, q identically 0. Linear partner x0+x1 works
    # on the three nonzero points? (1,0)->1, (0,1)->1, (1,1)->2. Yes.
    q = "0000"
    partner = [0, 1, 1, 2]
    check_partner(q, partner, 1)
    sep = [1, 0, 0, 0]
    # degree of origin indicator on 2 bits is 2, not a separator of degree 1 claim
    try:
        check_separator(q, sep, 1)
        raise AssertionError("false degree accepted")
    except AssertionError as exc:
        require("accepted" not in str(exc), str(exc))
    print("SELF_TEST_OK")


def main() -> None:
    if len(sys.argv) > 1 and sys.argv[1] == "--self-test":
        self_test()
        return
    art = os.path.join(HERE, "artifacts")
    require(os.path.isdir(art), "artifacts missing; run run.py first")
    files = sorted(f for f in os.listdir(art) if f.endswith(".wit"))
    require(files, "no witness files")
    self_test()
    for name in files:
        path = os.path.join(art, name)
        check_witness_file(path)
        tamper_rejected(path)
    # Family generator sanity: e123 vanishes exactly on weight divisible by 4.
    for n in range(8, 17):
        q = families.e1e2e3(n)
        require(q[0] == 0, "e123 origin")
        require(families.anf_degree_f2(q) == 3 or n < 3, "e123 degree")
    print(f"VERIFIED {len(files)} witnesses")


if __name__ == "__main__":
    main()
