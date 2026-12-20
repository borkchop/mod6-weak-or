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
  gadget dimensions skewed against the other. Also (70,8) with (3,2) and (2,4), (69,9), and
  (72,6) as a control: the 72-site digit core alone already has the origin image at weight 72,
  so (72,6) fails in round 1 as expected.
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

57 capped calls: 5 ERROR, 10 UNKNOWN, 42 UNSAT. SAT: 0. Witnesses exported: 0. DRAT proofs: 0. Wall-clock time for the whole run was about 12 minutes.

| run | args (d, specs, flags) | wall | result | detail |
|---|---|---|---|---|
| a1_71_g7skew | 7 digit:71 g:7:12:122 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 5 rounds, 80 tuples |
| b1_10x6_9x2_r4 | 7 g:10:12:122 g:10:12:122 g:10:12:122 g:10:12:122 g:10:12:122 g:10:12:122 g:9:12:122 g:9:12:122 --r 4 | 0.9s | ERROR: finder gave non-separating gadget (pre-patch) |  |
| b2_mixdims_r4 | 7 g:10:12:122 g:10:12:122 g:10:12:122 g:10:12:122 g:10:12:1222 g:10:12:1222 g:9:122:122 g:9:122:122 --r 4 | 1.0s | ERROR: finder gave non-separating gadget (pre-patch) |  |
| a1_71_g7skew_s1 | 7 digit:71 g:7:12:122 --seed 1 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1b_71_g7skewT_s1 | 7 digit:71 g:7:122:12 --seed 1 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s1 | 7 digit:70 g:8:12:122 --seed 1 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a1_71_g7skew_s2 | 7 digit:71 g:7:12:122 --seed 2 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a1b_71_g7skewT_s2 | 7 digit:71 g:7:122:12 --seed 2 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s2 | 7 digit:70 g:8:12:122 --seed 2 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 5 rounds, 80 tuples |
| a1_71_g7skew_s3 | 7 digit:71 g:7:12:122 --seed 3 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a1b_71_g7skewT_s3 | 7 digit:71 g:7:122:12 --seed 3 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s3 | 7 digit:70 g:8:12:122 --seed 3 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a1_71_g7skew_s4 | 7 digit:71 g:7:12:122 --seed 4 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1b_71_g7skewT_s4 | 7 digit:71 g:7:122:12 --seed 4 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s4 | 7 digit:70 g:8:12:122 --seed 4 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a1_71_g7skew_s5 | 7 digit:71 g:7:12:122 --seed 5 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a1b_71_g7skewT_s5 | 7 digit:71 g:7:122:12 --seed 5 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s5 | 7 digit:70 g:8:12:122 --seed 5 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a1_71_g7skew_s6 | 7 digit:71 g:7:12:122 --seed 6 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a1b_71_g7skewT_s6 | 7 digit:71 g:7:122:12 --seed 6 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 3 rounds, 48 tuples |
| a1c_70_g8_s6 | 7 digit:70 g:8:12:122 --seed 6 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a1_71_g7skew_s7 | 7 digit:71 g:7:12:122 --seed 7 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 5 rounds, 80 tuples |
| a1b_71_g7skewT_s7 | 7 digit:71 g:7:122:12 --seed 7 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s7 | 7 digit:70 g:8:12:122 --seed 7 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a1_71_g7skew_s8 | 7 digit:71 g:7:12:122 --seed 8 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 8 rounds, 128 tuples |
| a1b_71_g7skewT_s8 | 7 digit:71 g:7:122:12 --seed 8 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a1c_70_g8_s8 | 7 digit:70 g:8:12:122 --seed 8 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a2_66_g7_g5skew | 7 digit:66 g:7:12:122 g:5:122:12 | 180.0s | UNKNOWN (180 s cap) |  |
| a3_64_g8_g6skew | 7 digit:64 g:8:12:122 g:6:122:12 | 180.0s | UNKNOWN (180 s cap) |  |
| b1_9x8_6_r4 | 7 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:6:122:12 --r 4 | 180.1s | UNKNOWN (180 s cap) |  |
| b2_9x6_8x3_mixdims_r4 | 7 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:122:122 g:9:122:122 g:8:12:1222 g:8:12:1222 g:8:1:122 --r 4 | 180.2s | UNKNOWN (170 s internal limit) | 16 rounds, 256 tuples |
| a7_68_g5_g5skew | 7 digit:68 g:5:12:122 g:5:122:12 | 10.7s | UNSAT (gadget-restricted, CMS, no proof) | 37 rounds, 592 tuples |
| a8_70_g8skewT_s0 | 7 digit:70 g:8:122:12 --seed 0 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a9_70_g8_v4_s0 | 7 digit:70 g:8:12:1222 --seed 0 | 39.3s | ERROR: CryptoMiniSat internal crash (gaussian.cpp assertion) |  |
| a10_69_g9_s0 | 7 digit:69 g:9:12:122 --seed 0 | 0.4s | UNSAT (gadget-restricted, CMS, no proof) | 7 rounds, 112 tuples |
| a11_72core_g6_s0 | 7 digit:72 g:6:12:122 --seed 0 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 1 rounds, 16 tuples |
| a8_70_g8skewT_s1 | 7 digit:70 g:8:122:12 --seed 1 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a9_70_g8_v4_s1 | 7 digit:70 g:8:12:1222 --seed 1 | 0.4s | UNSAT (gadget-restricted, CMS, no proof) | 10 rounds, 160 tuples |
| a10_69_g9_s1 | 7 digit:69 g:9:12:122 --seed 1 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a11_72core_g6_s1 | 7 digit:72 g:6:12:122 --seed 1 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 1 rounds, 16 tuples |
| a8_70_g8skewT_s2 | 7 digit:70 g:8:122:12 --seed 2 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a9_70_g8_v4_s2 | 7 digit:70 g:8:12:1222 --seed 2 | 0.4s | UNSAT (gadget-restricted, CMS, no proof) | 11 rounds, 176 tuples |
| a10_69_g9_s2 | 7 digit:69 g:9:12:122 --seed 2 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a11_72core_g6_s2 | 7 digit:72 g:6:12:122 --seed 2 | 0.1s | UNSAT (gadget-restricted, CMS, no proof) | 1 rounds, 16 tuples |
| a8_70_g8skewT_s3 | 7 digit:70 g:8:122:12 --seed 3 | 0.2s | UNSAT (gadget-restricted, CMS, no proof) | 4 rounds, 64 tuples |
| a9_70_g8_v4_s3 | 7 digit:70 g:8:12:1222 --seed 3 | 1.0s | UNSAT (gadget-restricted, CMS, no proof) | 13 rounds, 208 tuples |
| a10_69_g9_s3 | 7 digit:69 g:9:12:122 --seed 3 | 0.3s | UNSAT (gadget-restricted, CMS, no proof) | 6 rounds, 96 tuples |
| a11_72core_g6_s3 | 7 digit:72 g:6:12:122 --seed 3 | 0.1s | UNSAT (gadget-restricted, CMS, no proof) | 1 rounds, 16 tuples |
| a6_66_g6_g6skew | 7 digit:66 g:6:12:122 g:6:122:12 | 174.4s | UNKNOWN (170 s internal limit) | 88 rounds, 1408 tuples |
| a4_62_g9_g7skew | 7 digit:62 g:9:12:122 g:7:122:12 | 180.0s | UNKNOWN (180 s cap) |  |
| a5_60_g9_g9skew | 7 digit:60 g:9:12:1222 g:9:122:12 | 180.0s | UNKNOWN (180 s cap) |  |
| b3_9x6_8x3_r3 | 7 g:9:122:1222 g:9:122:1222 g:9:122:1222 g:9:122:1222 g:9:122:1222 g:9:122:1222 g:8:122:1222 g:8:122:1222 g:8:122:1222 --r 3 | 180.0s | UNKNOWN (180 s cap) |  |
| a12_68_g5_g5skew_s1 | 7 digit:68 g:5:12:122 g:5:122:12 --seed 1 | 44.7s | ERROR: CryptoMiniSat internal crash (gaussian.cpp assertion) |  |
| b4_9x6_8x3_r4 | 7 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:9:12:122 g:8:12:122 g:8:12:122 g:8:12:122 --r 4 | 180.0s | UNKNOWN (180 s cap) |  |
| a12_68_g5_g5skew_s2 | 7 digit:68 g:5:12:122 g:5:122:12 --seed 2 | 121.1s | UNSAT (gadget-restricted, CMS, no proof) | 82 rounds, 1312 tuples |
| a13_64_g7_g7skew | 7 digit:64 g:7:12:122 g:7:122:12 | 180.0s | UNKNOWN (180 s cap) |  |
| a12_68_g5_g5skew_s3 | 7 digit:68 g:5:12:122 g:5:122:12 --seed 3 | 47.1s | ERROR: CryptoMiniSat internal crash (gaussian.cpp assertion) |  |

## Reproduce

```sh
pip install python-sat pycryptosat
./batch_n78_asym.sh NAME 7 SPEC... [--r R] [--seed S]   # one capped call; logs in results/n78_asym/
python3 n78_asym_table.py
```
