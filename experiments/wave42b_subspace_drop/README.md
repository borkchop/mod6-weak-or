# Wave 42B: coupled `F_2`-subspace extraction and `F_3` degree drop

This wave extracts maximal `F_2`-linear and affine subspaces
`V ⊂ Z(q)` and measures the exact `F_3` degree of `P = 1 - F^2` on `V`.
The question is whether the simultaneous dimension and degree drop force
`N ≤ C · α^d` with `α < 2`, or `d = ω(log N)`.

## Verdict

The coupled subspace-and-drop attack does **not** prove `N ≤ C · α^d`
with `α < 2`, and it does not prove `d = ω(log N)`. The
Tardos–Barrington bound `d = Ω(log N)` is unchanged. No Lean module is
added.

Replay:

```
bash experiments/wave42b_subspace_drop/run_all.sh
```

The verifier prints `VERIFIED`, `MUSE_3_GATES_OK`, `TAMPER_REJECTED`,
`BASE_CRUSHED no`, `ALPHA_LT_2_NOT_PROVED`, and `OMEGA_LOG_NOT_PROVED`.

## Two degrees on a zero subspace

Let `(q, F)` be a weak-OR pair and let `V ⊂ Z(q)` be a linear subspace.
Then `P` equals the origin indicator on `V`: `P(0) = 1` and `P` vanishes
on `V \ {0}`.

Two `F_3` degrees are recorded.

* The intrinsic degree parametrizes `V` by an `F_2` basis and computes
  the multilinear degree of the pulled-back truth table. On every
  separated subspace checked here, that degree equals `dim V`. The
  origin indicator on an `m`-cube has degree `m`, so the intrinsic
  degree does not drop.
* The ambient representation degree is the least `D` such that some
  `F_3` polynomial of degree at most `D` agrees with `P` on the points
  of `V`. On a separated subspace this equals the origin-separator
  degree of `V`. This is the degree that enters the counting inequality
  `2^{dim V} ≤ sum_{j ≤ D} binom(N, j)`.

A drop means that the ambient representation degree is strictly smaller
than `2d`. The intrinsic degree is reported so that a drop is not
confused with the unavoidable `F_2`/`F_3` gap between `dim V` and the
ambient degree.

## What the extraction found

Cohen–Tal supplies a guaranteed floor: the least `m` with
`N ≤ m + S_r(m)`. Greedy extension, with deterministic and shuffled
orders, then grows a maximal subspace inside `Z(q)`.

| Instance | Cohen–Tal floor | Extracted dim | Intrinsic | Ambient origin degree | `2d` |
|---|---:|---:|---:|---:|---:|
| linear, `N = 5` | 4 | 4 | 4 | 2 | 2 |
| two-block, `N = 10` | 4 | 8 | 8 | 4 | 4 |
| cubic shadow, `N = 12` | 3 | 5 | 5 | 3 | 6 |
| cubic BBR, `N = 27` | 5 | 12 | 12 | 4, 5, or 6 | 6 |
| quartic BBR, `N = 36` | 4 | 5 | 5 | 2 | 8 |

On the linear witness the even-weight subspace has dimension 4, and the
counting inequality is tight: `16 ≤ sum_{j ≤ 2} binom(5, j) = 16`. The
two-block zero set is itself a linear subspace of dimension 8, and its
origin degree equals `2d = 4`. Neither Gate A nor the degree-2 Gate B
witness drops below the separator budget.

The cubic witness at `N = 27` has `|Z(q)| = 33,550,336` and maximal
extracted dimension 12, well above the Cohen–Tal floor 5. The ambient
origin degree on those maximal subspaces is not constant:

* one subspace has origin degree 6, so the drop against `2d` is 0;
* other subspaces of the same dimension have origin degree 4 or 5.

A 5-dimensional slice of the no-drop basis, matching the Cohen–Tal
floor, has origin degree 3. The counting inequality on that slice is
`32 ≤ 3304`, and on the maximal no-drop subspace it is
`4096 ≤ 397594`. Both hold. Adaptive selection of a dropped
dimension-12 subspace with origin degree 4 still leaves
`4096 ≤ 20854`.

The quartic witness at `N = 36` produced separated subspaces of
dimension 5 with origin degree 2. That is a drop relative to `2d = 8`,
and the counting inequality `32 ≤ 667` still holds. A drop on one
witness does not forbid the witness.

## Why the drop does not beat base 2

A universal upper bound needs a guaranteed dimension and a guaranteed
degree. Cohen–Tal guarantees the dimension from `q` alone. The degree
that can be inserted into the counting engine is at most `2d`, because
`P` itself is a separator. Replacing `2d` by a smaller number requires a
proof that the extracted subspace always drops.

The cubic witness blocks that replacement: a maximal zero subspace of
dimension 12 has ambient origin degree 6. Any argument that charges
every extracted subspace the budget `2d` recovers the known counting
bound, whose inversion remains compatible with `N = 2^{Θ(d)}`.

Where a drop is observed, the Gate B pairs still satisfy the stricter
counting inequality. The measured drop therefore does not contradict
`N = Θ(d^2)`, and the finite tables do not yield a constant `α < 2`.

Birch-style sampling of random 3-dimensional subspaces, scored by the
ambient `F_3` degree of `P`, found no subspace of representation degree
at most 2 that also lay entirely in `Z(q)`. A low-degree locus of `P`
is not automatically a zero subspace of `q`.

The affine search on the linear witness recovered maximum dimension 4,
equal to the linear maximum. Cosets that miss the origin have `P`
identically zero and do not separate the origin.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A | Linear pair survives at `N = 5`, fails at weight 6, and `5 ≤ 6·1+1` | pass |
| B | Witnesses `(2, 10)`, `(3, 27)`, `(4, 36)`; cubic fails at weight 28; quartic fails at weight 37 | pass |
| C | 18 random cubic samples at `N = 8, 10, 12`, scored by the `F_3` origin degree of the extracted subspace | pass |

The dead `q`-alone overlap constants
`B_t = (2t)^{2t}/(2t-1)^{2t-1}` are `4`, `9.481481`, and `14.929920`
for `t = 1, 2, 3`. They are recorded and excluded from the verdict.
Every degree in the table is an `F_3` representation degree of `P` or
of the origin indicator on a subspace of `Z(q)`.

## Not claimed

No new `N_max` record. No proof that `N_max(3) = 27` or `N_max(4) = 36`.
No Lean theorem. Do not merge.
