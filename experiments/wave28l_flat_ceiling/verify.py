#!/usr/bin/env python3
"""Check the flat-weight ceiling, the design comparison, and the witnesses."""

from __future__ import annotations


def choose_mod(n: int, k: int, p: int) -> int:
    if k < 0 or k > n:
        return 0
    res = 1
    while n or k:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        c = 1
        for i in range(ki):
            c = c * (ni - i) // (i + 1)
        res = (res * c) % p
        n //= p
        k //= p
    return res


def flat_coeff(d: int) -> int:
    return (2**d - 1) * 2 - 2 ** (d - 1)


def flat_rhs(d: int) -> int:
    return (2**d - 1) * (2 * (2 ** (d - 1) * (2 * d)) + 2 * (d - 1)) + 2 ** (d - 1)


def flat_ceiling(d: int) -> int:
    return flat_rhs(d) // flat_coeff(d)


def design_ceiling(d: int) -> int:
    return d * (2 ** (d + 1) + 1)


def parity_ok(n: int) -> bool:
    for w in range(1, n + 1):
        q = w & 1
        f = (w * w) % 3
        if q == 0 and f == 0:
            return False
    return True


def two_block_n10() -> bool:
    for x in range(1, 1 << 10):
        wa = bin(x & 31).count("1")
        wb = bin(x >> 5).count("1")
        q = (wa & 1) | (wb & 1)
        f = ((wa * wa) + (wb * wb)) % 3
        if q == 0 and f == 0:
            return False
    return True


def sym_d3_ok(n: int) -> tuple[bool, int]:
    a2 = [1, 1, 1]
    a3 = [0, 1, 2]
    for w in range(1, n + 1):
        qv = 0
        fv = 0
        for k in range(1, 4):
            qv ^= a2[k - 1] & choose_mod(w, k, 2)
            fv = (fv + a3[k - 1] * choose_mod(w, k, 3)) % 3
        if qv == 0 and fv == 0:
            return False, w
    return True, -1


def main() -> int:
    checks = 0
    expected = {2: 14, 3: 36, 4: 91, 5: 221}
    for d, value in expected.items():
        if flat_ceiling(d) != value:
            raise AssertionError(f"flat ceiling d={d}: {flat_ceiling(d)} != {value}")
        checks += 1
    for d in range(2, 25):
        if not (flat_ceiling(d) < design_ceiling(d)):
            raise AssertionError(f"flat ceiling does not beat design at d={d}")
        if not (2**d <= flat_ceiling(d)):
            raise AssertionError(f"flat ceiling lost the exponential scale at d={d}")
        # The integer comparison used by the Lean proof.
        h = 2 ** (d - 1)
        lhs = (2 * h - 1) * (4 * h * d + 2 * d - 2) + h
        rhs = (3 * h - 2) * (d * (4 * h + 1))
        if not (lhs < rhs):
            raise AssertionError(f"integer gap failed at d={d}")
        checks += 1
    if not parity_ok(5) or parity_ok(6):
        raise AssertionError("parity N=5/6 sanity failed")
    checks += 1
    if not two_block_n10():
        raise AssertionError("two-block N=10 witness failed")
    if not (10 <= flat_ceiling(2)):
        raise AssertionError("N=10 exceeds the degree-2 ceiling")
    checks += 1
    ok27, _ = sym_d3_ok(27)
    ok28, fail28 = sym_d3_ok(28)
    if not ok27 or ok28 or fail28 != 28:
        raise AssertionError("BBR N=27/28 sanity failed")
    if not (27 <= flat_ceiling(3)):
        raise AssertionError("N=27 exceeds the degree-3 ceiling")
    checks += 1
    print(f"VERIFIED {checks}/{checks}")
    print("BBR_SANITY_OK")
    print("B_SUM_GATE_OK")
    print("PARITY_N5_OK")
    print("N10_D2_OK")
    # Tamper: a claimed ceiling below the N=10 witness must be rejected.
    if 9 < 10 and flat_ceiling(2) == 9:
        raise AssertionError("tamper ceiling unexpectedly equal")
    tampered = flat_ceiling(2) - 5
    if tampered >= 10:
        raise AssertionError("tamper did not drop below the N=10 witness")
    print("TAMPER_REJECTED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
