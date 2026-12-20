# d = 7, N = 78: asymmetric vector-composition shapes — verdict UNKNOWN

**Verdict: UNKNOWN.** No N = 78 witness was found, and no exact UNSAT with a DRAT proof was
obtained on any tested shape class. Run under a strict 20-minute wall-clock cap with a hard
180 s cap per solver call. No asymptotic or scaling claim is made.

Base: `origin/main` at `08f772a`. The tooling is reused from `claude/d7-vector-composition`
(`hunt.py`, `vc.py`, `find_gadget.py`, `verify_orbit.py`, `verify_explicit.py`), checked out
unchanged except for the `make_blocks` patch below.

## What was tested

All runs are `hunt.py`: an outer-only CEGAR with CryptoMiniSat (native XOR), **fixed** inner
gadgets, every outer monomial allowed (so asymmetric outer coupling is not restricted), composed
degree ≤ 7. Spec syntax: `digit:n` is a block-symmetric digit core on n sites; `g:n:U:V` is a
random degree-≤2 vector gadget on n sites into F_2^|U| × F_3^|V| with coordinate tags U, V
(1 = linear, 2 = quadratic). `--r` is the outer degree (default r = d).

Shapes are disjoint from the ones already tested: (8,8,6), (10,10,6), (62,8,8), (7,71),
(26,26,13,13), (62,2⁸), (60,3⁶), (62,4⁴), (54,3⁸), (56,2¹¹), (60,6³), (62,1¹⁶), and the
8 × 10 joint class.

* **Digit core + skewed degree-2 gadget(s):** (71,7) with (a,b) = (2,3) and (3,2);
  (70,8); (66,7,5); (64,8,6); (62,9,7); (60,9,9); (66,6,6); (68,5,5), with each side's
  gadget dimensions skewed against the other.
* **Pure degree-2 VC, outer degree 3–4, asymmetric splits:** (9⁸,6) with r = 4;
  (9⁶,8³) with mixed gadget dimensions (u, v) ∈ {(12,122), (122,122), (12,1222), (1,122)}
  and r = 4; (9⁶,8³) with u = 122, v = 1222 and r = 3; (9⁶,8³) with u = 12, v = 122 and r = 4.

## Labels

* `UNSAT (gadget-restricted)` refutes only the **specific random gadgets** that were drawn. It
  is not a class refutation, and CryptoMiniSat writes no proof here. It is **not** a KILL.
* `UNKNOWN (180 s cap)` means the call was killed by the cap. It is not UNSAT.

## Tooling fix

`find_gadget.find` sometimes returns gadgets that do **not** separate the origin. A 10-site
`(12,122)` gadget mapped 6 nonzero inputs to the origin image, and the same was seen at n = 9
and n = 6. `fixed_block` caught this with an assertion, so nothing invalid entered a run. The
two first 10-site runs died that way. `hunt.make_blocks` now redraws up to 8 seeds and keeps
only gadgets that pass the check. The decode bug itself is not fixed.

## Verifier calibration (this run)

* `verify_orbit.py witnesses/digits_d7_6_71.orbit.json` (N = 77): 503 weight classes,
  0 violations, PASS.
* `verify_orbit.py witnesses/hcal2_6_71_s0.orbit_tampered.json`: 40 violations, FAIL, as
  expected.

## Table

TABLE_PLACEHOLDER

## Reproduce

```sh
pip install python-sat pycryptosat
./batch_n78_asym.sh NAME 7 SPEC... [--r R] [--seed S]   # one capped call; logs in results/n78_asym/
python3 n78_asym_table.py
```
