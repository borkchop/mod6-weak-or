#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 15A witnesses.

Loads every witness in experiments/wave15a/witnesses.json, recomputes the
mod-M nonvanishing condition and the exact F2 / F3 indicator degrees, and
checks explicit weak-OR pairs on the full cube. Prints

    VERIFIED a/b
    TAMPER_REJECTED c/c
    BBR_SANITY_OK
    B_SUM_GATE_OK

when those checks pass. Exit status is 0 only if every witness verifies and
every tamper is rejected.
"""

from __future__ import annotations

import copy
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS_PATH = ROOT / "experiments" / "wave15a" / "witnesses.json"
FULL_CUBE_MAX = 18


def comb(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def eval_terms(weights: list[int], terms: list[dict]) -> int:
    total = 0
    for term in terms:
        value = int(term["coeff"])
        for block, power in term["factors"]:
            value *= comb(weights[block], int(power))
        total += value
    return total


def iter_weight_states(blocks: list[int]):
    state = [0] * len(blocks)
    while True:
        yield tuple(state)
        for i in range(len(blocks)):
            state[i] += 1
            if state[i] <= blocks[i]:
                break
            state[i] = 0
        else:
            return


def sym_degree(blocks: list[int], zero_at, modulus: int) -> int:
    """Exact multilinear degree of the 0/1 function that is 0 on zero_at."""
    dims = [n + 1 for n in blocks]
    size = 1
    for d in dims:
        size *= d
    values = [0] * size

    def index(weights: tuple[int, ...]) -> int:
        idx = 0
        for w, d in zip(weights, dims):
            idx = idx * d + w
        return idx

    def unindex(idx: int) -> list[int]:
        weights = [0] * len(dims)
        for i in range(len(dims) - 1, -1, -1):
            weights[i] = idx % dims[i]
            idx //= dims[i]
        return weights

    for state in iter_weight_states(blocks):
        values[index(state)] = 0 if zero_at(state) else 1

    # Factored binomial Möbius transform, one block axis at a time.
    for axis, length in enumerate(dims):
        nxt = [0] * size
        for idx in range(size):
            weights = unindex(idx)
            k = weights[axis]
            acc = 0
            for j in range(k + 1):
                weights[axis] = j
                sign = 1 if ((k - j) % 2 == 0) else (modulus - 1)
                acc = (acc + (comb(k, j) % modulus) * sign * values[index(tuple(weights))]) % modulus
            weights[axis] = k
            nxt[idx] = acc
        values = nxt

    degree = 0
    for idx, coeff in enumerate(values):
        if coeff % modulus:
            degree = max(degree, sum(unindex(idx)))
    return degree


def mobius_degree(values: list[int], modulus: int) -> int:
    n = len(values).bit_length() - 1
    if (1 << n) != len(values):
        raise ValueError("truth table length is not a power of two")
    coeff = list(values)
    for bit in range(n):
        step = 1 << bit
        for mask in range(1 << n):
            if mask & step:
                coeff[mask] = (coeff[mask] - coeff[mask ^ step]) % modulus
    degree = 0
    for mask, value in enumerate(coeff):
        if value % modulus:
            degree = max(degree, mask.bit_count())
    return degree


def cube_weights(mask: int, blocks: list[int]) -> tuple[int, ...]:
    weights = []
    shift = 0
    for size in blocks:
        weight = 0
        for i in range(size):
            if mask & (1 << (shift + i)):
                weight += 1
        weights.append(weight)
        shift += size
    return tuple(weights)


def check_modm(witness: dict) -> tuple[bool, str]:
    blocks = [int(x) for x in witness["blocks"]]
    terms = witness["terms"]
    modulus = int(witness["M"])
    twok = int(witness["twok"])
    threer = int(witness["threer"])
    mod2 = 1 << twok
    mod3 = 3 ** threer
    if mod2 * mod3 != modulus:
        return False, "M is not 2^k * 3^r"
    if sum(blocks) != int(witness["N"]):
        return False, "block sizes do not sum to N"
    if any(size < 0 for size in blocks):
        return False, "negative block size"
    if eval_terms([0] * len(blocks), terms) % modulus != 0:
        return False, "Q(0) is not 0 mod M"

    for state in iter_weight_states(blocks):
        if all(w == 0 for w in state):
            continue
        if eval_terms(list(state), terms) % modulus == 0:
            return False, f"Q vanishes mod M at weights {state}"

    d = sym_degree(blocks, lambda w: eval_terms(list(w), terms) % mod2 == 0, 2)
    kdeg = sym_degree(blocks, lambda w: eval_terms(list(w), terms) % mod3 == 0, 3)
    if d != int(witness["d"]) or kdeg != int(witness["K"]):
        return False, f"degrees recomputed as d={d}, K={kdeg}"
    if d <= 0 or kdeg <= 0:
        return False, "indicator degree is degenerate"

    n = int(witness["N"])
    if n <= FULL_CUBE_MAX:
        q_values = []
        p_values = []
        for mask in range(1 << n):
            value = eval_terms(list(cube_weights(mask, blocks)), terms)
            if mask != 0 and value % modulus == 0:
                return False, f"Q vanishes mod M at mask {mask}"
            q_values.append(0 if value % mod2 == 0 else 1)
            p_values.append(0 if value % mod3 == 0 else 1)
        cube_d = mobius_degree(q_values, 2)
        cube_k = mobius_degree(p_values, 3)
        if cube_d != d or cube_k != kdeg:
            return False, f"cube degrees {cube_d},{cube_k} disagree with block degrees {d},{kdeg}"
    return True, "ok"


def eval_monomials(mask: int, monomials: list, modulus: int) -> int:
    total = 0
    for mask_m, coeff in monomials:
        mon = int(mask_m)
        if mon == 0 or (mask & mon) != mon:
            continue
        total += int(coeff)
    return total % modulus


def check_explicit(witness: dict) -> tuple[bool, str]:
    n = int(witness["N"])
    q_mon = witness["q_monomials"]
    p_mon = witness["P_monomials"]
    if n > 20:
        return False, "explicit pair is larger than the cube checker allows"
    q_values = []
    p_values = []
    for mask in range(1 << n):
        qv = eval_monomials(mask, q_mon, 2)
        pv = eval_monomials(mask, p_mon, 3)
        q_values.append(qv)
        p_values.append(pv)
        if mask != 0 and qv == 0 and pv == 0:
            return False, f"common zero at mask {mask}"
    if q_values[0] != 0 or p_values[0] != 0:
        return False, "constant term is nonzero"
    d = mobius_degree(q_values, 2)
    kdeg = mobius_degree(p_values, 3)
    if d != int(witness["d"]) or kdeg != int(witness["K"]):
        return False, f"degrees recomputed as d={d}, K={kdeg}"
    if d <= 0 or kdeg <= 0:
        return False, "degree is degenerate"
    return True, "ok"


def check_witness(witness: dict) -> tuple[bool, str]:
    family = witness["family"]
    if family == "modM_blocks":
        return check_modm(witness)
    if family == "explicit_pair":
        return check_explicit(witness)
    return False, f"unknown family {family}"


def tamper(witness: dict) -> dict:
    bad = copy.deepcopy(witness)
    if bad["family"] == "modM_blocks":
        for term in bad["terms"]:
            term["coeff"] = 0
        if not bad["terms"]:
            bad["terms"] = [{"coeff": 0, "factors": [[0, 1]]}]
    else:
        bad["q_monomials"] = []
        bad["P_monomials"] = []
    return bad


def main() -> int:
    payload = json.loads(WITNESS_PATH.read_text())
    witnesses = payload["witnesses"]
    ok = 0
    failures = []
    for witness in witnesses:
        good, reason = check_witness(witness)
        if good:
            ok += 1
        else:
            failures.append(f"{witness.get('id')}: {reason}")
    total = len(witnesses)
    print(f"VERIFIED {ok}/{total}")
    if failures:
        for line in failures:
            print(f"FAIL {line}", file=sys.stderr)

    rejected = 0
    for witness in witnesses:
        good, _reason = check_witness(tamper(witness))
        if not good:
            rejected += 1
    print(f"TAMPER_REJECTED {rejected}/{total}")

    bbr = next(w for w in witnesses if w["id"] == "bbr_weight_M6_N5")
    bbr_ok, bbr_reason = check_witness(bbr)
    if bbr_ok and bbr["N"] == 5 and bbr["d"] == 1 and bbr["K"] == 2 and bbr["M"] == 6:
        print("BBR_SANITY_OK")
    else:
        print(f"BBR_SANITY_FAIL {bbr_reason}", file=sys.stderr)

    gate = next(w for w in witnesses if w["id"] == "sum_pair_N5")
    gate_ok, gate_reason = check_witness(gate)
    if gate_ok and gate["N"] == 5 and gate["d"] == 1 and gate["K"] == 1:
        print("B_SUM_GATE_OK")
    else:
        print(f"B_SUM_GATE_FAIL {gate_reason}", file=sys.stderr)

    return 0 if ok == total and rejected == total and bbr_ok and gate_ok else 1


if __name__ == "__main__":
    sys.exit(main())
