# Wave 42A: multi-block recursion off the degree-6 two-block crack

The crown-jewel target is a mod-6 weak-OR family with degree `d = o(√N)`.
This wave starts from the PR #151 witness `data/wave33b_twoblock_d6.json`:
a degree-6 two-block pair covering `[0, 4] × [0, 62]`, hence `N = 66`
against the equal-degree symmetric length `62`.

No Lean module is added. The finite records below stay at `N / d² < 2`
for every `d ≥ 6`, and no construction has `N = ω(d²)`.

Checker: `python3 experiments/wave42a_multiblock_recursion/verify.py`.
It prints `VERIFIED` and `TAMPER_REJECTED`.

## Mechanism of the degree-6 witness

A `k`-block pair is a binary polynomial and a ternary polynomial whose
monomials are products of block binomials

```
∏_b binom(w_b, e_b),    1 ≤ ∑ e_b ≤ d.
```

Evaluation depends only on the block weights, so a weak-OR pair is exactly
a cover of the rectangle `[0, n_1] × ⋯ × [0, n_k]` minus the origin.

On the PR witness the `a = 0` face is a symmetric length-62 cover:
`q(0, ·)` first vanishes at weight 7 and `F(0, ·)` first vanishes at
weight 9, and the mixed pair has no common zero on `[1, 62]`. For every
occupied small-block weight `a ∈ {1, 2, 3, 4}` the ternary slice never
vanishes:

```
F(a, b) ≠ 0    for all b ∈ [0, 62].
```

So `F` is a ternary detector of the small block. The four extra variables
are free once that detector stays nonzero. The same `F` already has zeros
at `a = 5`, and CaDiCaL proves that no degree-6 two-block pair covers
`(5, 62)` or `(4, 63)`.

The same detector appears in the new records below: at degree 8 the
pair on `(8, 80)` has `F(a, b) ≠ 0` for every `a ∈ {1, …, 8}`.

## Symmetric baselines

Exhaustive enumeration of every degree-`≤ d` binomial pair, independently
rechecked by `verify.py`:

| `d` | `W_sym` | `W_sym / d²` |
|---:|---:|---:|
| 4 | 36 | 2.2500 |
| 5 | 53 | 2.1200 |
| 6 | 62 | 1.7222 |
| 7 | 71 | 1.4490 |
| 8 | 80 | 1.2500 |
| 9 | 151 | 1.8642 |
| 10 | 184 | 1.8400 |

The jump at `d = 9` is the power-of-three ternary seed
`F(s) = binom(s, 1) + binom(s, 9) (mod 3)` mixed with the binary cover
`∑_{k=1}^7 binom(s, k) (mod 2)`. Every axis of a `k`-block rectangle is a
symmetric instance, so no block can exceed `W_sym(d)`.

## Two-block records

CaDiCaL decided every two-block split at `N = record + 1`. Combined with
explicit witnesses, the two-block maxima are:

| `d` | previous two-block / symmetric | new two-block `N` | witness | `N / d²` |
|---:|---:|---:|---|---:|
| 4 | 36 | 36 | every split of 37 UNSAT | 2.2500 |
| 5 | 53 | 53 | every split of 54 UNSAT | 2.1200 |
| 6 | 66 | 66 | every split of 67 UNSAT | 1.8333 |
| 7 | 77 | 77 | every split of 78 UNSAT | 1.5714 |
| 8 | 84 | **88** | `(8, 80)` | 1.3750 |
| 9 | 151 | **153** | `(2, 151)` | 1.8889 |
| 10 | 184 | 184 | every split of 185 UNSAT | 1.8400 |

The degree-8 and degree-9 witnesses are stored in `witnesses/`. Degree 8
improves the Lean two-block record `N = 84` by 4. Degree 9 improves the
symmetric length 151 by 2. Neither ratio crosses 2.

`N / d² > 2` already holds for the classical symmetric pairs at `d = 4`
and `d = 5`. It does not hold at any tested degree `d ≥ 6`.

## `k`-block stacking and recursion

A recursive pad tries to attach one more block to a record rectangle.

* Degree 6: `(1, 4, 62)` at `N = 67` is UNSAT. The degree-6 crack does
  not iterate.
* Degree 7: `(1, 6, 71)` and `(1, 1, 6, 70)` at `N = 78` are UNSAT.
* Degree 8: `(4, 4, 80)` is SAT at `N = 88`, matching the two-block
  record and not beating it. `(1, 7, 81)` at `N = 89` is UNSAT.
  The recursive pad `(1, 8, 80)` at `N = 89` remained UNKNOWN after
  CaDiCaL (600 s) and CryptoMiniSat (300 s); local search left 23
  uncovered weight tuples. That instance is not a witness.
* Degree 9: `(1, 2, 151)`, `(1, 1, 152)`, `(2, 2, 150)` and `(1, 3, 150)`
  at `N = 154` are UNSAT.
* Degree 4: every 3-block split of `N = 37` is UNSAT (114 ordered
  profiles). Combined with the two-block scan, no 2-block or 3-block
  weight pair reaches `N = 37`.
* Degree 10: recursive pads `(1, 1, 183)` and `(1, 2, 182)` at `N = 185`
  are UNSAT.

Stacking therefore adds a bounded pad, not a growing number of blocks of
linear size. Replacing each coordinate of an outer cover by an inner
block multiplies both `N` and `d`, which preserves the exponent `1/2`.
The CRT composition obstruction of Wave 33D still applies once the inner
pair is a genuine weak-OR gadget: some nonzero inner input has `F = 0`
and `q = 1`, and the outer `q` vanishes on some nonzero flag vector.

No verified family has `N = ω(d²)`, so this route does not give
`d = o(√N)`.

## Replay

```bash
bash experiments/wave42a_multiblock_recursion/run_all.sh
```

The script builds the OpenMP engine with `-O3 -march=native`, recomputes
the symmetric table, rechecks the stored witnesses, and reruns the
two-block frontier scans. CaDiCaL must be on `PATH`.
