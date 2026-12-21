#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
python3 "$root/experiments/wave29a_qweighted_dual/verify.py"
python3 - <<'PY'
# Tamper: the design ceiling must not be accepted as <= the flat ceiling.
def flat(d):
    A = 3 * (1 << (d - 1)) - 2
    R = ((1 << d) - 1) * (2 * ((1 << (d - 1)) * (2 * d)) + 2 * (d - 1)) + (1 << (d - 1))
    return R // A
def design(d):
    return d * ((1 << (d + 1)) + 1)
assert not (design(3) <= flat(3))
print("TAMPER_REJECTED")
PY
