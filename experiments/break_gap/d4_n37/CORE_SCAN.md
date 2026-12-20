# Mod-6 interchangeable-core scan at d = 4, N = 37 (and d = 3, 13+15)

Status: exact finite enumeration in C++, outside Lean. No witness was found. No candidate
survived at d = 4, N = 37 or at d = 3, N = 28.

## Model and code

This is a port of Codex's `profile_scan.cpp`
(`experiments/break_gap/cegar_d3/`, branch `codex/gated-cegar-d3`, commit `48e173b`; see its
`CORE.md`) to any degree D. The new file is [`core_scan.cpp`](core_scan.cpp).

* **The model.** c core sites are interchangeable in q and b, including in all mixed terms. The
  remaining s = N − c special sites are free. With y the special bits and w the core weight,
  every such pair has a unique form

      F(y, w) = Σ_{j<D} R_j(y) C(w, j) + k C(w, D)   (mod 6),   deg_y R_j ≤ D − j,   R_0(0) = 0.

  For D = 4 the row is (A, B, H, G) on C(w, 0..3), with y-degrees ≤ 4, 3, 2, 1, plus a global
  coefficient k on C(w, 4). q = F mod 2 and b = F mod 3, so a common zero is a zero mod 6.
* **The search.** It is Codex's ordered extension. Masks are visited in integer order. A mask of
  size t may change only the components j ≤ D − t, and masks of size > D are pure table lookups.
  Singleton rows are sorted, which is lossless because specials can be permuted. k and −k are
  identified by negating F, so k ranges over 0..3. Roots run in parallel on 4 threads under a
  shared wall-clock cap.
* **Unit obstruction (`unit=1`), generalised from Codex.** Over F₂, `U = (1+R_0)·R_1` has
  y-degree ≤ 2D − 1. If no legal row has R_0 even and R_1 odd, then U is the origin indicator,
  which is impossible for s > 2D − 1. If every such row has R_2 of parity opposite to R_2(0),
  multiply by `1 + R_2 + R_2(0)`, which is impossible for s > 3D − 3. For D = 3 only, Codex's
  residue/rank test (s ≥ 12) is copied verbatim.
* **Interaction tie-break (`tiebreak=1`).** This is Codex's rule for ordering equal singletons.
  It is optional. All d = 4 verdicts below used `tiebreak=0`.
* **Independent check.** [`verify_core.py`](verify_core.py) rebuilds F directly from the
  monomial table and tests every (y, w). It checks the degree bound and R_0(0) = 0, and also
  spot-checks the explicit N-variable polynomial. It rejects tampered tables (verified).

## Calibration

* **d = 3, N = 28, against Codex's `RUNS_21_7.md`.** All of 21+7 … 14+14 are UNSAT. 14+14 takes
  15.2 s without tie-break and 9.2 s with it (Codex: 19.4 s).
* **d = 4, N = 36.** 36+0, 35+1, 34+2 and 33+3 each return a valid pair. Each passes
  `verify_core.py` (`core_runs/cal_d4_N36_c*.txt`).
* **d = 4, N = 37, against the earlier SAT verdicts.** 37+0 (no root passes), 36+1, 35+2, 34+3
  and 33+4 are UNSAT, which agrees with `blocksat.py` on `1^t + (37−t)`, t ≤ 4.

## d = 4, N = 37 sweep (300 s cap, 4 threads, `tiebreak=0 unit=1`)

| core + specials | roots | result | wall s | completed nodes |
|:--|--:|:--|--:|--:|
| 37+0 | 0 | UNSAT | 0.001 | 0 |
| 36+1 | 2 | UNSAT | 0.001 | 2 |
| 35+2 | 2 | UNSAT | 0.001 | 12 |
| 34+3 | 2 | UNSAT | 0.001 | 178 |
| 33+4 | 2 | UNSAT | 0.001 | 2,331 |
| **32+5** | 2 | **UNSAT** | **0.001** | 19,548 |
| 31+6 | 4 | UNSAT | 0.003 | 128,281 |
| 30+7 | 4 | UNSAT | 0.093 | 9,152,470 |
| 29+8 | 4 | UNSAT (all 4 roots closed by the unit test, s = 8 > 7) | 0.001 | 0 |
| 28+9 | 8 | UNSAT (2 roots by the unit test) | 0.426 | 38,765,746 |
| 27+10 | 12 | **TIMEOUT**: 4/12 roots done | 300 | 4.24 × 10⁹ |
| 27+10, `tiebreak=1` | 12 | TIMEOUT: 4/12 roots done | 300 | 1.68 × 10⁹ |

The 32+5 split is the family `1⁵ + 32` on which CaDiCaL timed out at 900 s. The scan decides it
in 1 ms.

**27+10 open roots.** All four k = 1 roots finished. The eight roots still open are:

* k = 0: `(B,H,G) = (3,1,5), (3,5,1)`, 201 profiles. This is the d = 3 BBR pair on the 27-site
  core, extended by 10 specials through degree-4 mixed terms.
* k = 2: `(1,5,1), (3,1,5), (3,5,5), (5,3,1)`, 89 profiles.
* k = 3: `(3,3,1), (3,3,5)`, 130 profiles.

The unit test applies to none of them at s = 10, because rows with R_0 even, R_1 odd and both
R_2 parities exist. The sweep stopped here, per the 300 s rule.

Net effect: an interchangeable core of **≥ 28** sites is excluded at d = 4, N = 37. That is,
any valid pair needs at least 10 non-interchangeable sites. This matches Codex's d = 3 result
(core ≥ 13 excluded at N = 28 after the 13+15 run below, so at least 16 specials).

## d = 3, N = 28: Codex's fourth pure-core case 13+15 is closed

| run | result | wall s | nodes |
|:--|:--|--:|--:|
| `core_scan 3 28 13 600 4 1 1` (tie-break) | **UNSAT**, 6/6 roots | 194.1 | 1.43 × 10¹⁰ |
| `core_scan 3 28 13 600 4 0 1` (no tie-break) | **UNSAT**, 6/6 roots | 339.9 | 2.17 × 10¹⁰ |

The four k = 1 roots `(B,H) = (1,3), (3,3), (1,1), (3,5)` are closed by full enumeration.

The two k = 2 roots rely on Codex's unit obstruction:

* `(5,0)` is closed by the H-parity branch (s = 15 > 6).
* `(3,1)` is closed by the residue/rank branch, which needs s ≥ 12. This is the same dependency
  as Codex's 14+14 result.

So, on Codex's finite arguments, an interchangeable core of **≥ 13** is now excluded at
d = 3, N = 28.

## Reproduce

```sh
g++ -O3 -march=native -std=c++17 -pthread -o core_scan core_scan.cpp
./core_scan 4 36 34 > c.txt; python3 verify_core.py c.txt      # calibration witness
for c in $(seq 37 -1 27); do ./core_scan 4 37 $c 300 4 0 1 | tail -1; done
./core_scan 3 28 13 600 4 1 1                                   # ~3 min on 4 cores
```

Logs are in [`core_runs/`](core_runs/).
