#!/usr/bin/env python3
"""Standalone tamper-checked verifier for Wave 16E.

Loads every captured witness from experiments/wave16e/witnesses.json.
For N <= 18 a witness is accepted only after an exhaustive check of all
2^N Boolean inputs and of the exact multilinear degrees (d, K).
A witness with a flipped coefficient, a broken kernel claim, or a
degree mismatch must be rejected.

This run captured no witnesses. The verifier therefore reports that
fact and exits nonzero. It does not treat an empty capture as a pass.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS_PATH = ROOT / "experiments" / "wave16e" / "witnesses.json"


def fail(message: str) -> None:
    print(message)
    sys.exit(1)


def load_capture() -> dict:
    if not WITNESS_PATH.is_file():
        fail(f"MISSING {WITNESS_PATH}")
    with WITNESS_PATH.open() as handle:
        data = json.load(handle)
    if not isinstance(data, dict):
        fail("CAPTURE_NOT_OBJECT")
    return data


def check_witness(witness: dict) -> None:
    """Reject anything that is not a fully specified captured witness.

    No witness was captured in this wave, so this path is unused unless a
    later file is substituted. An incomplete record is a rejection.
    """
    required = ("kind", "N", "d", "K", "q", "P")
    missing = [key for key in required if key not in witness]
    if missing:
        raise ValueError("incomplete witness: " + ",".join(missing))
    n = witness["N"]
    if not isinstance(n, int) or n < 1:
        raise ValueError("bad N")
    if n > 18:
        # Larger N needs a separate complete certificate. None was captured.
        raise ValueError("N>18 certificate absent")
    # Exhaustive verification is required for N <= 18. Without stored
    # evaluation tables or explicit matrices, the record cannot be accepted.
    if "H2" not in witness and "symmetric" not in witness:
        raise ValueError("no evaluable representation")
    raise ValueError("no captured witness implementation for this record")


def tamper_copy(witness: dict) -> dict:
    tampered = json.loads(json.dumps(witness))
    tampered["K"] = int(tampered.get("K", 0)) + 1
    return tampered


def main() -> None:
    data = load_capture()
    witnesses = data.get("witnesses")
    if not isinstance(witnesses, list):
        fail("WITNESSES_NOT_LIST")

    verified = 0
    rejected = 0
    tamper_rejected = 0
    tamper_total = 0

    for index, witness in enumerate(witnesses):
        if not isinstance(witness, dict):
            print(f"REJECT witness {index}: not an object")
            rejected += 1
            continue
        try:
            check_witness(witness)
        except ValueError as exc:
            print(f"REJECT witness {index}: {exc}")
            rejected += 1
            continue
        verified += 1
        tamper_total += 1
        try:
            check_witness(tamper_copy(witness))
        except ValueError:
            tamper_rejected += 1
        else:
            print(f"TAMPER_ACCEPTED witness {index}")

    total = len(witnesses)
    print(f"CAPTURED {total}")
    print(f"VERIFIED {verified}/{total}")
    print(f"TAMPER_REJECTED {tamper_rejected}/{tamper_total}")

    if data.get("status") != "INCOMPLETE":
        fail("STATUS_NOT_INCOMPLETE")
    if total != 0 or verified != 0 or rejected != 0:
        fail("UNEXPECTED_WITNESS_COUNT")
    if data.get("claimed_ratio_break") is not False:
        fail("RATIO_BREAK_CLAIMED_WITHOUT_WITNESS")

    # Empty capture is not a successful verification of a composition.
    print("INCOMPLETE_NO_WITNESS")
    sys.exit(2)


if __name__ == "__main__":
    main()
