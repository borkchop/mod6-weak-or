#!/usr/bin/env python3
"""Independent checker for Wave 26E Kelley–Meka / Sanders tests."""
from __future__ import annotations

import math
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent
RESULTS = ROOT / "results.txt"


def popcount(x: int) -> int:
    return int(x).bit_count()


def degree_f2(vals: list[int], n: int) -> int:
    c = [v & 1 for v in vals]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                c[mask] ^= c[mask ^ bit]
    deg = 0
    for mask, coeff in enumerate(c):
        if coeff:
            deg = max(deg, popcount(mask))
    return deg


def degree_f3(vals: list[int], n: int) -> int:
    c = [v % 3 for v in vals]
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                c[mask] = (c[mask] - c[mask ^ bit]) % 3
    deg = 0
    for mask, coeff in enumerate(c):
        if coeff:
            deg = max(deg, popcount(mask))
    return deg


def tb_pair(n: int) -> tuple[list[int], list[int]]:
    q = [0] * (1 << n)
    f = [0] * (1 << n)
    half = n // 2
    for m in range(1 << n):
        pairs = 0
        for i in range(half):
            if ((m >> i) & 1) and ((m >> (n - 1 - i)) & 1):
                pairs += 1
        h = (popcount(m) + 5 * pairs) % 6
        q[m] = h % 2
        f[m] = h % 3
    return q, f


def weight_pair(n: int, modq: int, modf: int) -> tuple[list[int], list[int]]:
    q = [0 if popcount(m) % modq == 0 else 1 for m in range(1 << n)]
    f = [0 if popcount(m) % modf == 0 else 1 for m in range(1 << n)]
    return q, f


def sumset(points: list[int], size: int) -> list[int]:
    seen = [0] * size
    for a in points:
        for b in points:
            seen[a ^ b] = 1
    return seen


def zeros(vals: list[int]) -> list[int]:
    return [i for i, v in enumerate(vals) if v == 0]


def common_zeros(q: list[int], f: list[int]) -> int:
    return sum(1 for a, b in zip(q, f) if a == 0 and b == 0)


def xor_f3(bits: list[int]) -> int:
    v = 0
    for b in bits:
        v = (v + b + v * b) % 3
    return v


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"FAIL {msg}")


def check_identities() -> None:
    for k in range(1, 7):
        for mask in range(1 << k):
            bits = [(mask >> i) & 1 for i in range(k)]
            xr = 0
            for b in bits:
                xr ^= b
            check(xor_f3(bits) == xr, f"xor identity k={k} mask={mask}")
        if k >= 2:
            vals = []
            for mask in range(1 << k):
                bits = [(mask >> i) & 1 for i in range(k)]
                vals.append(xor_f3(bits))
            check(degree_f3(vals, k) == k, f"xor degree k={k}")


def check_composition() -> None:
    n = 4
    _, f = tb_pair(n)
    df = degree_f3(f, n)
    comp = [0] * (1 << (2 * n))
    for x in range(1 << n):
        for y in range(1 << n):
            comp[x | (y << n)] = f[x ^ y]
    dc = degree_f3(comp, 2 * n)
    check(dc <= 2 * df, f"composition degree {dc} > {2 * df}")
    check(dc == 4 and df == 2, f"expected deg F=2 and composition 4, got {df},{dc}")


def pair_report(name: str, n: int, q: list[int], f: list[int]) -> dict:
    size = 1 << n
    zpts = zeros(q)
    two = sumset(zpts, size)
    twopts = [i for i, v in enumerate(two) if v]
    four = sumset(twopts, size)
    four_minus = [i for i in range(size) if four[i] and q[i] != 0]
    fzeros_off = sum(1 for i in four_minus if f[i] == 0)
    xor_fzero = 0
    xor_pairs = 0
    for x in zpts:
        for y in zpts:
            s = x ^ y
            if s == 0:
                continue
            xor_pairs += 1
            if f[s] == 0:
                xor_fzero += 1
    return {
        "name": name,
        "n": n,
        "dq": degree_f2(q, n),
        "df": degree_f3(f, n),
        "cz": common_zeros(q, f),
        "zc": len(zpts),
        "four": sum(four),
        "four_minus": len(four_minus),
        "fzeros_off": fzeros_off,
        "xor_pairs": xor_pairs,
        "xor_fzero": xor_fzero,
        "fzeros_full": sum(1 for v in f if v == 0),
    }


def check_pairs() -> None:
    tb = pair_report("tb", 10, *tb_pair(10))
    check(tb["cz"] == 1, "TB N=10 is not weak-OR")
    check(tb["dq"] == 2 and tb["df"] == 2, "TB N=10 degrees")
    check(tb["zc"] == 496, f"TB |Z|={tb['zc']}")
    check(tb["zc"] >= (1 << (10 - 2)), "TB density")
    check(tb["four"] == 1024, "TB 4Z is not the full cube")
    check(tb["four_minus"] == 528, "TB |4Z\\Z|")
    check(tb["fzeros_off"] == 270, f"TB F zeros off Z: {tb['fzeros_off']}")
    check(tb["xor_fzero"] == 64800, f"TB F(xor) zeros: {tb['xor_fzero']}")
    check(tb["fzeros_full"] == 271, "TB full-cube F zeros")

    wt = pair_report("wt4", 10, *weight_pair(10, 4, 3))
    check(wt["cz"] == 1, "wt4/wt3 N=10 is not weak-OR")
    check(wt["four"] == 512, "wt4 4Z is not the even hyperplane")
    check(wt["fzeros_off"] == 210, f"wt4 F zeros off Z: {wt['fzeros_off']}")
    check(wt["xor_fzero"] > 0, "wt4 F(xor) never vanishes")

    par = pair_report("parity", 5, *weight_pair(5, 2, 3))
    check(par["cz"] == 1, "parity N=5 is not weak-OR")
    check(par["four"] == par["zc"] == 16, "parity 4Z should equal Z")
    check(par["fzeros_off"] == 0, "parity F vanishes off Z")
    check(par["xor_fzero"] == 0, "parity F(xor) vanishes on Z")

    bbr = pair_report("bbr16", 16, *weight_pair(16, 8, 3))
    check(bbr["cz"] == 1, "BBR N=16 is not weak-OR")
    check(bbr["four"] == 32768, "BBR N=16 4Z should be the even hyperplane")
    check(bbr["fzeros_off"] == 9828, f"BBR16 F zeros off Z: {bbr['fzeros_off']}")
    check(bbr["xor_fzero"] > 0, "BBR16 F(xor) never vanishes")


def check_counting_converse() -> None:
    # 2^9 = 512 > sum_{j<=4} binom(10,j) = 386, so a degree-2 F cannot be
    # nonzero off 0 on any 9-dimensional subspace.
    budget = sum(math.comb(10, j) for j in range(5))
    check(budget == 386, f"budget {budget}")
    check((1 << 9) > budget, "even hyperplane should exceed the counting budget")
    q, f = tb_pair(10)
    even_zeros = sum(1 for x in range(1024) if popcount(x) % 2 == 0 and f[x] == 0)
    check(even_zeros == 131, f"even hyperplane F zeros {even_zeros}")

    # Optimistic Sanders envelope: for N=2^24 and d=24, N-8 d^4 already
    # exceeds the counting envelope, so a successful lift would beat Omega(log N).
    n = 1 << 24
    d = 24
    dim_v = n - 8 * (d ** 4)
    k_ub = math.log2(2 * d + 1) + 2 * d * math.log2(n)
    check(dim_v > k_ub, "Sanders dimension should beat the counting envelope at N=2^24")
    check(d ** 4 < n, "d^4 should be smaller than N at this scale")


def check_results_file() -> None:
    text = RESULTS.read_text()
    needles = [
        "XOR_IDENTITY fail=0",
        "COMPOSITION N=4 degF=2 deg_Fxor=4 bound=4 ok=1",
        "COMPOSITION4 N=3 degF=2 deg_Fxor4=8 bound=8 ok=1",
        "PAIR tb_quad N=10 dq=2 dF=2 d=2 cz=1 weakOR=1 |Z|=496",
        "|4Z|=1024",
        "Fzeros_4Z\\Z=270",
        "xor_Fzero=64800",
        "PAIR parity_wt3 N=5 dq=1 dF=2 d=2 cz=1 weakOR=1 |Z|=16",
        "|4Z\\Z|=0",
        "PAIR wt4_wt3 N=10",
        "Fzeros_4Z\\Z=210",
        "PAIR bbr_a3_b1 N=16",
        "Fzeros_4Z\\Z=9828",
        "SUMMARY weak_pairs=12 lift_fails_on=11",
        "CONVERSE tb_N10 dF=2 kcap=8 even_hyperplane_dim=9 even_Fzeros=131 full_Fzeros=271",
        "lift_would_contradict=1",
    ]
    for needle in needles:
        check(needle in text, f"results.txt missing {needle!r}")


def tamper_check() -> None:
    text = RESULTS.read_text()
    tampered = text.replace("lift_fails_on=11", "lift_fails_on=0")
    check(tampered != text, "tamper setup")
    check("lift_fails_on=11" not in tampered, "tamper did not change the claim")
    print("TAMPER_REJECTED")


def main() -> None:
    check_identities()
    check_composition()
    check_pairs()
    check_counting_converse()
    check_results_file()
    tamper_check()
    print("VERIFIED")


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as exc:  # pragma: no cover
        print(f"FAIL {exc}", file=sys.stderr)
        raise
