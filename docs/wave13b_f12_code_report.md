# Wave 13B: `f_12(N)` binary codes and Delsarte LP

**Verdict: KILL.** The full MacWilliams/Delsarte LP lower bound `s_LP(N)` grows
**linearly** (`s_LP(30) = 44 ≈ 1.47 N`), so the LP does **not** force
exponential length. That does **not** shatter Grolmusz: the best verified
constructions in this window still jump with simplex-scale blocks, and
`f_12(12)` was not pushed below 34. Linear `s_LP` only says the Delsarte
relaxation is too weak to close the Matching-Vector route.

`f_12(N)` is the minimum length `s` of a binary linear `[s, N]` code with no
nonzero codeword of Hamming weight divisible by 12. A subexponential
`f_12(N)` would feed Theorem A / XOR-circulant factorizations and could beat
Grolmusz's `exp(√(m log m))` Matching-Vector record. An exponential lower
bound would kill that route.

All generator matrices below were re-checked by exhaustive Gray-code
enumeration of every nonzero message (`scripts/verify_wave13b.py`).

## 1. Delsarte / MacWilliams LP

Variables: weight distribution `A_0 = 1`, `A_w ≥ 0`, `A_{12k} = 0`,
`∑ A_w = 2^N`. Dual constraints: `B_j = 2^{-N} ∑_w A_w K_j(w; s) ≥ 0` for
binary Krawtchouk polynomials `K_j`. The tight LP adds `A_w ≤ C(s, w)` and
the no-zero-column moment `∑ w A_w = s · 2^{N-1}` (equivalently `B_1 = 0`).
Integer `A_w` was also tested for `N ≤ 16`.

Krawtchouk values were computed in integers. HiGHS feasibility was
re-checked from the stored `A_w`. Infeasibility of `s_LP(N) - 1` is
certified by an explicit Farkas dual (objective `-1` after normalisation).

| `N` | `s_LP` basic | `s_LP` tight | `s_ILP` tight | `s_LP / N` |
|---:|---:|---:|---:|---:|
| 12 | 14 | 14 | 14 | 1.167 |
| 13 | 15 | 15 | 15 | 1.154 |
| 14 | 17 | 17 | 17 | 1.214 |
| 15 | 19 | 19 | 19 | 1.267 |
| 16 | 20 | 20 | 21 | 1.250 |
| 18 | 23 | 23 | — | 1.278 |
| 20 | 26 | 26 | — | 1.300 |
| 24 | 32 | 32 | — | 1.333 |
| 30 | 44 | 44 | — | 1.467 |

**Scaling of `s_LP(N)`: linear.** From `N = 12` to `N = 30` the ratio
`s_LP / N` stays between 1.15 and 1.47. There is no polynomial-of-degree-`>1`
bend and no exponential bend. The full Krawtchouk system is only slightly
stronger than the `ω`-evaluation MacWilliams cut that forced `s ≥ 1.26 N`.

The LP is a relaxation: `s_LP(12) = 14` sits below the SAT lower bound
`f_12(12) ≥ 18` already recorded on this repository. Integer Delsarte for
`N = 16` lifts the relaxation from 20 to 21, still far below any known code.

Reproduce:

```
python3 scripts/wave13b_delsarte_lp.py
```

Witnesses and Farkas certificates: `data/wave13b/lp_bounds.json`.

## 2. Constructive hunt for `f_12(12) < 34`

Baseline, verified over all 4095 nonzero messages: the `[34, 12]` code
`I_7 ⊕ (S_5 punctured at {1,2,3,8})` has nonzero weights
`{1..7, 13..23}` and **zero** weights `0 mod 12`.

C++ Gray-code annealing / column repair on lengths
`s ∈ {33,32,30,28,26,24,22,20,18}` did **not** find a zero-defect generator.
Closest defects after search (and exhaustive 1-column repair when the
defect was ≤ 8):

| `s` | best `#` bad messages |
|---:|---:|
| 33 | 3 |
| 32 | 24 |
| 30 | 73 |
| 28 | 25 |
| 26 | 1 |
| 24 | 1 |
| 22 | 3 |
| 20 | 207 |
| 18 | 95 |

No coordinate puncture of the length-34 code preserves both rank 12 and
zero bad words. A Cadical SAT run at systematic length 18 hit the
3-minute command cap and is **unresolved** (not claimed UNSAT). Combined
with the existing SAT fact `f_12(12) ≥ 18` and the construction of length
34:

**`18 ≤ f_12(12) ≤ 34`.** Exact value unknown. Length `≤ 30` unknown.

Search log: `data/wave13b/hunt_summary.json`. Kernel:
`scripts/wave13b_search.cpp`.

## 3. Staircase `N = 12..16`

Verified upper bounds (explicit columns in `data/wave13b/codes.json`):

| `N` | `s_LP` | `s_upper` | construction |
|---:|---:|---:|---|
| 12 | 14 | **34** | `I_7 ⊕ punctured S_5` |
| 13 | 15 | **57** | puncture `I_3 ⊕ MacDonald(5,2)^{⊕2}` twice (was 59) |
| 14 | 17 | **124** | `I_2 ⊕ MacDonald(6,1) ⊕ MacDonald(6,2)` |
| 15 | 19 | **125** | `I_3 ⊕ MacDonald(6,1) ⊕ MacDonald(6,2)` |
| 16 | 20 | **248** | puncture `I_2 ⊕ MacDonald(7,2)^{⊕2}` twice |

Identity codes give `f_12(N) = N` for `N = 1..11`, re-verified here.

`s_upper(N)` does **not** stay close to `s_LP(N)`. After `N = 13` the
constructions jump from length 57 to 124, then 248 at `N = 16`, tracking
simplex/MacDonald block lengths rather than a linear law. Local search
did not find shorter codes at `N = 14, 15` in this wave. Those upper
bounds are weak: they do not prove that `f_12` itself jumps.

Comparison: LP lower bounds stay linear; constructive upper bounds in
this finite window still look block-exponential. Neither side yields a
Matching-Vector family of size `exp(m^{ω(1/2)})`.

## 4. What is proved vs open

Proved in this wave, by exact enumeration / LP certificates:

* `f_12(N) = N` for `N ≤ 11`.
* `f_12(12) ≤ 34`, `f_12(13) ≤ 57`, `f_12(14) ≤ 124`, `f_12(15) ≤ 125`,
  `f_12(16) ≤ 248`.
* Delsarte LP: `f_12(N) ≥ s_LP(N)` with the table above; in particular
  `f_12(12) ≥ 14`, `f_12(30) ≥ 44`.
* `s_LP(N)` grows linearly through `N = 30`.

Not proved: `f_12(12) < 34`; exact `f_12(12)`; polynomial or exponential
growth of `f_12(N)`; any improvement of Grolmusz's bound.

## 5. Verdict

**KILL** for this foothold as a Grolmusz-shattering route *on the evidence
of Wave 13B*:

1. Delsarte/MacWilliams LP stays linear, so it does not certify an
   exponential obstruction — but a linear relaxation lower bound is not a
   construction.
2. The constructive hunt did not produce `f_12(12) < 34`, and the verified
   lengths for `N = 14, 15, 16` remain on the simplex-block scale
   (`124, 125, 248`).
3. No family with `s = poly(N)` or `s = 2^{o(√N)}` was exhibited, so the
   `Z/6Z` Matching-Vector size `M = 2^N` does not beat
   `exp(√(m log m))`.

The finite gap `18 ≤ f_12(12) ≤ 34` remains open.

## Reproduce the verifier

```
python3 scripts/verify_wave13b.py
```

Expected terminal lines: `VERIFIED X/X` and `TAMPER_REJECTED Y/Y`.
