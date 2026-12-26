#!/usr/bin/env python3
"""Independent Python verifier for a 14-wire comparator network.

Checks all 2^14 = 16384 Boolean inputs. A 50-comparator sorting network must:
  * contain exactly 50 comparators (i, j) with 0 <= i < j < 14
  * send every Boolean input to a non-decreasing output
By the 0-1 principle this is equivalent to sorting every totally ordered input.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

N = 14
N_INPUTS = 1 << N


def load_gates(path: Path) -> list[tuple[int, int]]:
    text = path.read_text()
    gates: list[tuple[int, int]] = []
    if path.suffix == ".json" or text.lstrip().startswith("{"):
        obj = json.loads(text)
        raw = obj["gates"] if isinstance(obj, dict) else obj
        for item in raw:
            if isinstance(item, dict):
                i, j = int(item["i"]), int(item["j"])
            else:
                i, j = int(item[0]), int(item[1])
            gates.append((i, j))
        return gates
    cleaned = (
        text.replace("[", " ")
        .replace("]", " ")
        .replace("(", " ")
        .replace(")", " ")
        .replace(",", " ")
        .replace(";", " ")
    )
    nums = [int(tok) for tok in cleaned.split() if tok.lstrip("-").isdigit()]
    if len(nums) % 2:
        raise SystemExit("odd number of integers in gate list")
    for k in range(0, len(nums), 2):
        gates.append((nums[k], nums[k + 1]))
    return gates


def apply_network(bits: list[int], gates: list[tuple[int, int]]) -> list[int]:
    w = bits[:]
    for i, j in gates:
        a, b = w[i], w[j]
        w[i], w[j] = (a, b) if a <= b else (b, a)
    return w


def is_sorted(w: list[int]) -> bool:
    return all(w[i] <= w[i + 1] for i in range(N - 1))


def output_key(w: list[int]) -> int:
    v = 0
    for i, bit in enumerate(w):
        if bit:
            v |= 1 << i
    return v


def evaluate(gates: list[tuple[int, int]], prefix: int | None = None) -> dict:
    use = gates if prefix is None else gates[:prefix]
    failing = 0
    distinct: set[int] = set()
    bad: set[int] = set()
    failing_examples: list[dict] = []
    for x in range(N_INPUTS):
        bits = [(x >> i) & 1 for i in range(N)]
        out = apply_network(bits, use)
        key = output_key(out)
        distinct.add(key)
        if prefix is None and not is_sorted(out):
            failing += 1
            bad.add(key)
            if len(failing_examples) < 16:
                failing_examples.append({"input": bits, "output": out, "input_index": x})
    return {
        "failing_inputs": failing if prefix is None else None,
        "sorted_inputs": (N_INPUTS - failing) if prefix is None else None,
        "distinct_outputs": len(distinct),
        "bad_output_classes": sorted(bad) if prefix is None else None,
        "n_bad_output_classes": len(bad) if prefix is None else None,
        "failing_examples": failing_examples,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("network")
    args = ap.parse_args()
    path = Path(args.network)
    gates = load_gates(path)

    invalid = []
    normalized = []
    for t, (i, j) in enumerate(gates):
        if not (0 <= i < N and 0 <= j < N and i != j):
            invalid.append((t, i, j))
        a, b = (i, j) if i < j else (j, i)
        normalized.append((a, b))

    full = evaluate(normalized)
    g26 = evaluate(normalized, prefix=26)["distinct_outputs"] if len(normalized) >= 26 else None

    print(f"parsed_comparators {len(gates)}")
    print(f"invalid_comparators {len(invalid)}")
    if invalid:
        print("invalid_list", invalid[:10])
    print(f"n_wires {N}")
    print(f"n_inputs {N_INPUTS}")
    print(f"failing_inputs {full['failing_inputs']}")
    print(f"sorted_inputs {full['sorted_inputs']}")
    print(f"distinct_outputs {full['distinct_outputs']}")
    print(f"bad_output_classes {full['n_bad_output_classes']}")
    print(f"bad_output_class_masks {full['bad_output_classes']}")
    print(f"gate26_distinct_outputs {g26}")
    ok = (
        full["failing_inputs"] == 0
        and len(gates) == 50
        and not invalid
        and full["distinct_outputs"] == 15
        and all(i < j for i, j in gates)
    )
    print("verdict", "SORTS_ALL_16384" if ok else "NOT_A_50_SORTER")
    if full["failing_examples"]:
        print("failing_examples", json.dumps(full["failing_examples"][:8]))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
