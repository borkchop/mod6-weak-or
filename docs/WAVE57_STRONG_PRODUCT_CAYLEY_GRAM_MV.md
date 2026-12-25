# Wave 57: strong products of quadratic Cayley graphs and Z/6Z matching vectors

## Verdict

No verified quadratic family in this wave beats the CRT product
`alpha_2(Q_2) * alpha_3(Q_3)`, and no verified family beats the standing
comparison curve. The matching-vector exponent remains `c = 0.475`.

At `r = 3` the collapse is complete. Every canonical factor satisfies
`vartheta(G_p) = alpha(G_p)`, every one of the `25` canonical pairs has
`floor(vartheta_2 * vartheta_3) = alpha_2 * alpha_3`, and an exact
independent-set computation on every pair returns the product size. The
maximum is `36`.

At `r = 4` and `r = 5` Lovasz theta leaves a positive headroom on the
forms that attain the largest prime independence numbers. The certified
ceilings are `126` at `r = 4` and `216` at `r = 5`. The verified quadratic
sizes remain the products `75` and `162`. Those sizes sit below the standing
values `126` and `196` at the compressed dimensions `6` and `7`.

A sparse cubic perturbation at `r = 3` produces a verified family of size
`54`. Its compressed dimension is `8`, where the standing size is `270`.
The cubic family is larger than the quadratic maximum `36` at the same
ambient radius, and it does not improve the standing matching-vector table.

No Lean module is added.

## Setting

Wave 56 builds Gram matrices from upper-triangular quadratic forms

```
Q(v) = sum_{1 <= i <= j <= r} a_{ij} v_i v_j  (mod 6)
```

on `(Z/6Z)^r`. A set `S` yields a matching family exactly when `S` is an
independent set in

```
H(Q) = Cay( (Z/6Z)^r , { v != 0 : Q(v) = 0 mod 6 } ).
```

Wave 55B records that the compressed dimension of such a family is
`max(rank_{F_2}(G), rank_{F_3}(G))`, and Wave 56 records the cap `n <= r + 2`
for these quadratic Grams.

The standing comparison curve used here is
`n = 4: 50`, `n = 5: 66`, `n = 6: 126`, `n = 7: 196`, `n = 8: 270`.

## The strong-product identity

**PROVED.** Write `v = (v_2, v_3)` under the Chinese remainder theorem
`(Z/6Z)^r ≅ F_2^r × F_3^r`. Then `Q(0) = 0` and

```
Q(v) = 0 (mod 6)  iff  Q_2(v_2) = 0 and Q_3(v_3) = 0.
```

Let `G_p(Q_p) = Cay(F_p^r, { v != 0 : Q_p(v) = 0 })`. Two distinct vertices
`(x_2, x_3)` and `(y_2, y_3)` are adjacent in `H(Q)` exactly when the
coordinate differences `d_2` and `d_3` satisfy

```
(d_2 = 0 or d_2 adjacent in G_2) and (d_3 = 0 or d_3 adjacent in G_3).
```

That is the definition of the strong product. Hence

```
H(Q) = G_2(Q_2) ⊠ G_3(Q_3).
```

**EXACT COMPUTATIONAL.** The adjacency matrices of `H(Q)` and of the strong
product agree on every pair of vertices for one test form at each radius
`r = 2, 3, 4, 5`. The `r = 5` check compares `5,034,960` edges and finds
zero mismatches.

If `A` is independent in `G_2` and `B` is independent in `G_3`, the CRT lift
of `A × B` is independent in `H(Q)`. Therefore

```
alpha(H(Q)) >= alpha(G_2) alpha(G_3).
```

The product defect of a set `S` is

```
D(S) = |S| - max { |A| |B| : A × B ⊆ S }.
```

A gain over the product lower bound is exactly a set with
`|S| > alpha(G_2) alpha(G_3)`. Such a set may have positive defect, and a
set of product size may also have positive defect.

Lovasz's theorem gives the matching upper bound

```
alpha(G_2 ⊠ G_3) <= vartheta(G_2 ⊠ G_3) = vartheta(G_2) vartheta(G_3).
```

Whenever `floor(vartheta(G_2) vartheta(G_3)) <= alpha(G_2) alpha(G_3)`, the
product construction is optimal for that pair.

## GL classification

Upper-triangular forms on `F_p^r` were enumerated, their nonzero zero sets
were collected, and the zero sets were partitioned into orbits under
`GL(r, F_p)`. The graph `G_p(Q_p)` depends only on the zero set, so one
representative from each orbit determines the graph up to isomorphism.

| `p` | `r` | forms | distinct zero sets | `GL` classes |
|---:|---:|---:|---:|---:|
| 2 | 3 | 64 | 64 | 5 |
| 2 | 4 | 1,024 | 1,024 | 7 |
| 2 | 5 | 32,768 | 32,768 | 8 |
| 3 | 3 | 729 | 339 | 5 |
| 3 | 4 | 59,049 | 29,265 | 7 |
| 3 | 5 | 14,348,907 | 7,172,034 | 8 |

The binary maximum independence numbers are `4, 5, 6` at `r = 3, 4, 5`.
The ternary maximum independence numbers are `9, 15, 27`. These recover the
Wave 56 product sizes `36, 75, 162`.

## Prime-field invariants

For every canonical class the computation records exact `alpha`, exact
`omega`, Lovasz theta, Schrijver theta-prime, the Hoffman ratio, and the
fractional independence number `alpha* = p^r / omega`. The last identity
holds because every Cayley graph in the table is vertex-transitive.

**EXACT COMPUTATIONAL.** At `r = 3` every canonical graph on both prime
fields satisfies `vartheta = alpha`. The same equality holds for every
canonical graph at `r = 4` and `r = 5` except the following gap classes.

| field | `r` | `alpha` | `omega` | `vartheta` | `vartheta'` | Hoffman | `alpha*` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `F_2` | 4 | 5 | 2 | 6 | 6 | 6 | 8 |
| `F_2` | 5 | 5 | 4 | 6 | 6 | 10 | 8 |
| `F_2` | 5 | 6 | 4 | 8 | 6 | 8 | 8 |
| `F_3` | 4 | 15 | 3 | 21 | 21 | 21 | 27 |
| `F_3` | 5 | 15 | 9 | 21 | 21 | 57 | 27 |

On the `F_2^5` class with `alpha = 6`, Schrijver's parameter equals `6`
while Lovasz theta equals `8`. On every other gap class in the table,
`vartheta' = vartheta`.

The theta values come from the translation-invariant linear program on the
abelian group. The minimum Fourier eigenvalue of each stored solution is
within `10^{-6}` of zero, and every stored value is an integer to that
tolerance. Direct evaluation of the same program on `H(Q)` recovers
`vartheta(G_2) vartheta(G_3)` for the recorded `r = 3` and `r = 4` product
forms, including the `r = 4` headroom value `126`.

## Pair screening

| `r` | canonical pairs | zero-gain certificates | headroom pairs | max product | max `vartheta_2 vartheta_3` |
|---:|---:|---:|---:|---:|---:|
| 3 | 25 | 25 | 0 | 36 | 36 |
| 4 | 49 | 36 | 13 | 75 | 126 |
| 5 | 64 | 42 | 22 | 162 | 216 |

**EXACT COMPUTATIONAL.** At `r = 3` the theta product equals the alpha
product on every canonical pair. Product collapse is therefore certified
for every quadratic form of radius `3`.

At `r = 4` the largest theta product is `126`, equal to the standing size
at compressed dimension `6`. The quadratic strong-product mechanism cannot
exceed that standing value, because every stored family of radius `4`
compresses to dimension at most `6`.

At `r = 5` the largest theta product is `216`, which lies above the standing
size `196` at compressed dimension `7`. The theta ceiling alone does not
exclude a standing-record candidate at radius `5`. The fractional ceiling
`alpha*_2 alpha*_3` equals `216` on the same maximum pair, so the fractional
bound is no tighter than theta on that instance.

## Exact and heuristic independent sets

**EXACT COMPUTATIONAL.** All `25` canonical pairs at `r = 3` were solved by
CP-SAT. Each optimum equals `alpha_2 alpha_3`, and the largest optimum is
`36`.

**EXACT COMPUTATIONAL.** At `r = 4`, one headroom pair with product `60` and
theta product `84` was solved to optimality. The optimum is `60`.

**HEURISTIC SEARCH.** The remaining `r = 4` headroom pairs with theta product
above `75` returned incumbents equal to their product sizes. The maximum
pair, with product `75` and theta product `126`, returned incumbent `75`
under the stored CP-SAT limit and under a separate `600`-second
maximization. Neither run produced an optimality proof. Defect-guided search
and product-seeded local search on that pair also stopped at or below `75`.

**HEURISTIC SEARCH.** At `r = 5` the stored searches on the pairs with theta
product above `162` returned sizes `99` and `81`, below the corresponding
products `162` and `90`. Product-seeded local search on the maximum pair
remained at `162`.

The stored product families are:

| `r` | `M` | `rank_2` | `rank_3` | `n` | standing | `D(S)` |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 36 | 4 | 4 | 4 | 50 | 0 |
| 4 | 75 | 4 | 6 | 6 | 126 | 0 |
| 5 | 162 | 6 | 7 | 7 | 196 | 0 |

Each family realizes all five nonzero residues. The verifier recomputes
every Gram entry, both ranks, the defect, and the compressed inner products,
and it rejects a coefficient flip and a coordinate flip.

## Barrier analysis

**PROVED.** For a vertex-transitive graph, the clique-constrained fractional
independence number equals `|V| / omega`. The strong product of two such
graphs is again vertex-transitive, and the clique number multiplies under
strong products. Therefore

```
alpha(G_2 ⊠ G_3) <= (2^r / omega(G_2)) (3^r / omega(G_3)).
```

On the maximum pairs this fractional ceiling equals `36`, `216`, and `216`
at `r = 3, 4, 5`. It certifies the `r = 3` maximum and remains above the
constructed sizes at `r = 4` and `r = 5`.

**PROVED.** Lovasz theta multiplies under strong products and upper-bounds
the independence number. Combined with the computed prime-field values, this
is the source of the zero-gain certificates and of the ceilings `126` and
`216`.

**EXACT COMPUTATIONAL.** At `r = 3` the collapse is explained by tightness of
theta on every factor: `vartheta(G_p) = alpha(G_p)` forces
`alpha(G_2 ⊠ G_3) = alpha(G_2) alpha(G_3)`. The same tightness holds for
every factor that is not one of the five gap classes listed above. Headroom
appears only when at least one factor is a gap class.

Hoffman ratios on the product graphs remain much larger than theta. For the
`r = 4` maximum pair the product Hoffman bound is `331.71`, matching the
Wave 56 spectral window. The translation-scheme Delsarte program is the
theta program used here, and on the `r = 4` maximum pair Schrijver's
strengthening returns the same value `126`. Neither bound closes the
interval from `75` to `126`.

The compressed rank cap `n <= r + 2` does not by itself force product
collapse. An off-diagonal residue may vanish modulo `2` or modulo `3`
separately, so the matching condition is weaker than simultaneous vanishing
in both characteristics. The strong-product description records that
weakness exactly: a pair of vertices is forbidden only when both prime
differences lie in the corresponding zero sets, allowing one coordinate to
remain fixed.

## Linear and cubic perturbations

**HEURISTIC SEARCH.** Linear perturbations of the tested `r = 3` quadratic
forms produced verified families of size at most `32`. The stored driver
maximum is `32`, below the quadratic maximum `36`.

**EXACT COMPUTATIONAL, after heuristic discovery.** The cubic form

```
Q(v) + v_1 v_2 v_3
```

with quadratic part `x^2 + y^2 + z^2` admits a verified independent set of
size `54` in `(Z/6Z)^3`. The Gram matrix has `F_2` rank `8` and `F_3` rank
`8`, so the compressed dimension is `8`. The standing size at dimension `8`
is `270`. A short sample of cubic perturbations at `r = 4` produced verified
sizes at most `40`, below the quadratic product `75`.

The cubic family shows that leaving the pure quadratic class can beat
`alpha_2 alpha_3` at ambient radius `3`. The rank increase from the cubic
term places the family in a larger compressed dimension, and the size
remains below the standing curve.

## Finite comparison

| family | `r` | `M` | `n` | standing at that `n` |
|---|---:|---:|---:|---:|
| quadratic product | 3 | 36 | 4 | 50 |
| quadratic product | 4 | 75 | 6 | 126 |
| quadratic product | 5 | 162 | 7 | 196 |
| cubic perturbation | 3 | 54 | 8 | 270 |

No stored family exceeds the standing comparison value at its compressed
dimension. The asymptotic record remains `c = 0.475`.

## What is proved, computed, and heuristic

| Statement | Status |
|---|---|
| `H(Q) = G_2(Q_2) ⊠ G_3(Q_3)` | PROVED, and checked on test forms through `r = 5` |
| `alpha(H(Q)) >= alpha_2 alpha_3` | PROVED |
| `alpha(H(Q)) <= vartheta_2 vartheta_3` | PROVED, using Lovasz multiplicativity |
| `alpha(H(Q)) <= alpha*_2 alpha*_3` | PROVED for these vertex-transitive factors |
| `vartheta = alpha` for every canonical factor at `r = 3` | EXACT COMPUTATIONAL |
| `alpha(H(Q)) = alpha_2 alpha_3` for every canonical pair at `r = 3` | EXACT COMPUTATIONAL |
| `r = 4` maximum pair has `75 <= alpha(H(Q)) <= 126` | lower bound verified; upper bound EXACT COMPUTATIONAL |
| `r = 5` maximum pair has `162 <= alpha(H(Q)) <= 216` | lower bound verified; upper bound EXACT COMPUTATIONAL |
| No search beat `75` at `r = 4` or `162` at `r = 5` | HEURISTIC SEARCH |
| Cubic family of size `54` at compressed dimension `8` | EXACT COMPUTATIONAL verification of a stored set |

## Replay

```bash
python3 experiments/wave57/run_wave57.py
python3 scripts/verify_wave57.py
```

The driver writes the canonical tables, pair tables, exact `r = 3` census,
product families, and perturbation witnesses under `data/wave57/`. The
verifier reloads those files, recomputes the stored Gram matrices and ranks,
checks the product defects, and rejects coefficient and coordinate flips.
It printed `ALL_OK`.

## Still open

| Question | Status |
|---|---|
| Exact `alpha(H(Q))` on the `r = 4` maximum pair | Verified lower bound `75`; certified upper bound `126` |
| Exact `alpha(H(Q))` on the `r = 5` maximum pair | Verified lower bound `162`; certified upper bound `216` |
| A quadratic strong-product family above the standing curve | Not found |
| An asymptotic exponent `c > 1/2` from this mechanism | Not obtained |
