# Wave 16E: code-folded and CRT-interleaved composition

**Verdict: INCOMPLETE. No composition witness was captured, and `N / (dK) > 1.75` was not verified at any `N` in `20..100`.**

Base commit: `08f772ab2feb0364dfe5addfb2e2bfa7e1a2b9f3`.
Branch: `wave16e/non-boolean-lifting-and-composition`.
No Lean was written.

## What was requested

1. Linear-code folding with `y_2 = H_2 x (mod 2)` and `y_3 = H_3 x (mod 3)`, and a census of how small `(m_2, m_3)` can be for `N = 10..32`.
2. Asymmetric CRT-interleaved gluing of base weak-OR gadgets at `N = 15..40`.
3. A standalone verifier `scripts/verify_wave16e.py` with exhaustive checks for `N <= 18` and tamper rejection.

## What was actually run

The wall-clock cap expired during repository orientation. No `g++` search, no CP-SAT model, no folding census, and no gluing search was started. No background search job was left running.

The capture file `experiments/wave16e/witnesses.json` records an empty witness list and `claimed_ratio_break: false`.

## Verifier

```sh
python3 -B scripts/verify_wave16e.py
```

The verifier loads the capture file. With zero witnesses it prints the empty counts and exits nonzero:

```
CAPTURED 0
VERIFIED 0/0
TAMPER_REJECTED 0/0
INCOMPLETE_NO_WITNESS
```

`VERIFIED 0/0` is not a successful check of a gadget. There was no witness on which to run a tamper test, so `TAMPER_REJECTED 0/0` is likewise not a passed tamper suite.

This task did not define `BBR_SANITY_OK` or `B_SUM_GATE_OK`, and those lines were not printed.

## Numbers that are not claimed

The following were named in the mission as already-known base gadgets. This wave did not re-verify them, and they are not Wave 16E results:

- `e1 + e4` at `N = 14`, `d = 4`, `K = 2`, ratio `1.75`
- `e1 + e4 + e5` at `N = 16`, `d = 5`, `K = 2`, ratio `1.60`
- the cut and block records at `N = 7`, `N = 13`, and `N = 25`

No new `(d, K)`, no new ratio, and no minimal `(m_2, m_3)` is reported, because none was computed and checked.

## Replay

```sh
python3 -B scripts/verify_wave16e.py
```

Expected exit code: `2`.
