# M = 6 graph cuts: N_max = 7 (window {8, 9} closed)

Status: exact computer search (`signedgraph.c`, `signedgraphA.c`), not Lean.
This closes the last open window in the `M = 6` row of
`experiments/dec19_w2_cut_bounds.md`.

## Reduction (paper proof)

From `dec19_w2_cut_bounds.md` §2 (Lean-backed):

* `C mod 2` is the linear form `Σ_{i∈B} x_i`, where `B` is the set of odd vertices.
* `C mod 3` is an arbitrary quadratic `g` over F₃ with `g(0) = 0`.
* `|A| + ⌊|B|/2⌋ ≤ 4`, where `A` is the set of even vertices. So N = 9 forces `A = ∅`, and N = 8 forces `|A| ≤ 1`.

So `M = 6`, `N` vertices is the weak-OR problem with linear `q = Σ_{i∈B} x_i`
and a degree-2 `b = g` that must be nonzero on every nonempty `S` with
`|S ∩ B|` even.

Degree-2 interpolation turns this into a labelled-graph problem:

* Let `c_i = b({i}) ∈ F₃` and `e_ij = b({i,j})`.
* Let `E(S)` be the sum of `e_ij` over pairs in `S`, and `c(S)` the sum of `c_i` over `S`.
* Then for every `S` with `|S| = k`:

      b(S) = E(S) − (k − 2)·c(S)   (mod 3).

* For `|S ∩ B|` even, `S ≠ ∅`, we need `b(S) ≠ 0`.
* In particular `e_ij ∈ {1, 2}` for `i, j ∈ B`, and `c_a ≠ 0` for `a ∈ A`.

## Exact search

`signedgraphA N |A|` runs a vertex-by-vertex DFS.

* It enumerates all vertex labels in F₃ and all edge labels to earlier vertices.
* Each subset containing the new vertex is checked as soon as it is complete.
* Symmetry breaking: vertex labels are nondecreasing within `B` and within `A`. This is valid because `S_B × S_A` permutes all unknowns.

| N | `|A|` | result | DFS nodes |
|---|---|---|---|
| 7 | 0 | FOUND | 15,255 |
| 8 | 0 | **NONE (exhaustive)** | 323,023 |
| 8 | 1 | **NONE (exhaustive)** | 363,343 |
| 8 | 2 | NONE (exhaustive) | 517,903 |
| 9 | 1 | NONE (exhaustive) | 323,023 |

With the Lean constraint `|A| ≤ 1` at N = 8 and `A = ∅` at N = 9, this gives
**N_max(M = 6 cuts) = 7**. The Lean witness `cut_witness_six` attains it.

The N = 7 witness found by the search (`runs/signed7_witness.txt`):

* `c = (0,0,0,2,2,2,2)`;
* `b(ij) = 1` except `b(ij) = 2` for `{i,j} ⊆ {3,4,5,6}` with `{i,j} ∉ {{3,4},{5,6}}`.

An independent Python evaluation of `b` on all 63 even sets finds 0 zeros.

## Same search, all linear `q` with `deg b = 2`

Largest `|A|` for each `|B|` (exact):

| `|B|` | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| max `|A|` | 4 | 4 | 3 | 3 | 2 | 2 | 1 | 0 | none |

So a weak-OR pair with linear `q` and `deg b = 2` has `N ≤ 7`. The general cap
`6d + 1 = 13` (`qLinear_card_le`) is far from tight here. The symmetric optimum
is 5, so the non-symmetric `b` gains 2.

## Cross-checks

* The DFS agrees with an unrestricted (no symmetry) F₃ elimination DFS (`bdfs.c`) at N = 5, 6, 7.
* An unrestricted `bdfs 8 2 par` cross-check of the N = 8 UNSAT result was started but has not finished.
* Lean formalization of the N = 8 UNSAT case would need a `decide`-sized certificate (about 3.6·10⁵ DFS nodes). That has not been attempted.
