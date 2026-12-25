# Wave 58C: non-Abelian representation Grams and cross-characteristic Shannon gain

## Verdict

No verified non-Abelian representation Gram in this wave beats the standing
`Z/6Z` matching-vector curve, and no verified family raises the matching-vector
exponent above the standing value `c = 0.475`. Wall 2 (`c > 1/2`) remains open.

The largest verified family is outer-twisted `A6` of size `40` in dimension `9`,
where the standing size is `387`. Across the Atlas scan the verified sizes stay
between `14` and `36` while the ambient dimension runs from `4` to `27`. The
ratio `M / (alpha_2 * alpha_3)` stays near `1` and does not grow as a power of
`n`.

Twisted `SL_3(F_2) x SL_3(F_3)` Grams are smaller still. The natural
three-dimensional twists have exact independent-set sizes `12` to `17`, and
Lovasz theta sits within `2` of those sizes. Direct-sum and tensor lifts raise
the dimension to `6` and `9` and leave `M` at `18` and `10`.

The fixed-`q` Lie-type counts are consistent with Muse's scaling warning.
`|SL_r(F_q)|` grows like `q^{r^2}`, while the observed matching sizes do not
track the group order. Non-diagonal tensoring changes the rank from `r` to
`r^2`, and the control sizes grow only from `3` to `8` on `SL_4(F_2)`. That
rank change does not produce a super-quadratic family in the instances checked
here.

No Lean module is added.

## Setting

A matching-vector family of size `M` in dimension `n` is a pair of lists
`U, V` in `(Z/6Z)^n` with `⟨u_i, v_i⟩ ≡ 0 (mod 6)` and
`⟨u_i, v_j⟩ ≢ 0 (mod 6)` for `i ≠ j`.

For a group `G` with aligned representations `rho_2` over `F_2` and `rho_3`
over `F_3`, a base quadruple `(u_0^{(2)}, v_0^{(2)}, u_0^{(3)}, v_0^{(3)})`
produces the orbit

```
u_g = CRT( rho_2(g) u_0^{(2)}, rho_3(g) u_0^{(3)} ),
v_g = CRT( rho_2(g)^* v_0^{(2)}, rho_3(g)^* v_0^{(3)} ).
```

The dual action is the inverse transpose. A twisted action replaces one left
representation by its dual. The candidate set is the set of distinct orbit
pairs, and `M` is a maximum matching subfamily of that set.

The prime independence numbers `alpha_2` and `alpha_3` are the maximum
matching subfamilies of the same candidate set under the mod-`2` and mod-`3`
conditions separately. The Shannon-gain ratio is `M / (alpha_2 * alpha_3)`.

The standing comparison curve used here is the mission curve
`n = 4: 50`, `n = 5: 66`, `n = 6: 126`, `n = 7: 196`, `n = 8: 270`,
`n = 9: 387`, `n = 10: 605`, `n = 11: 957`, `n = 12: 1211`, `n = 13: 2158`,
`n = 16: 6188`, extended by the repository records through dimension `24`.
The repository record at dimension `8` is `266`; the mission value `270` is
the stricter comparison and is the one used below. Compressed dimension is
`max(rank_{F_2}(G), rank_{F_3}(G))` of the stored Gram matrix.

## Calibration against the earlier non-Abelian claims

The morning claims recorded `PSL2(7) = 168` at `n = 7`, `PSL2(8) = 252` at
`n = 9`, and outer-twisted `A6 = 90` at `n = 6`. The aligned Atlas
representations in this wave do not reproduce those sizes.

| group / pair | verified `M` | dimension | standing |
|---|---:|---:|---:|
| `L3(2)` with `GL(3,2)` and `GL(7,3)` | 24 | 7 | 196 |
| `L2(8)` with `GL(8,2)` and `GL(7,3)` | 22 | 8 | 270 |
| `A6` with `GL(4a,2)` and `GL(6,3)` | 36 | 6 | 126 |
| outer `A6` with `GL(4b,2)` and `GL(6,3)` | 36 | 6 | 126 |
| outer `A6` with `GL(4b,2)` and `GL(9,3)` | 40 | 9 | 387 |

The `L3(2)` instance is exact: the orbit has `168` pairs, every diagonal
vanishes, and CP-SAT proves `M = 24`. The Hoffman bound on that conflict graph
is about `37.3`.

A `300`-pair sample of natural `2`-dimensional Grams on `SL_2(Z/6Z)` and
`GL_2(Z/6Z)` found `0` pairs with `M > alpha_2 * alpha_3`. The best size in
that sample is `5`. Flattening the same groups to four matrix coordinates
gives verified families of size `18` at compressed dimension `4`, equal to
the product `alpha_2 * alpha_3 = 18` and below the standing size `50`.

## Atlas scan at dimensions 4 through 27

Each row is the best verified family found for that aligned representation
pair. Orbit search used generator breadth-first search, greedy insertion,
local search, and CP-SAT on the stored best basepoint. Sizes marked exact
were proved optimal by CP-SAT. The other sizes are verified lower bounds.

| label | `M` | exact | `alpha_2` | `alpha_3` | gain | `n` | standing |
|---|---:|---|---:|---:|---:|---:|---:|
| `L3(2)_3x7` | 24 | yes | 3 | 8 | 1.000 | 7 | 196 |
| `L3(2)_8x6` | 21 | yes | 4 | 7 | 0.750 | 8 | 270 |
| `L3(2)_8x7` | 17 | yes | 5 | 9 | 0.378 | 8 | 270 |
| `L2(8)_6x7` | 22 | no | 6 | 10 | 0.407 | 7 | 196 |
| `L2(8)_8x7` | 22 | no | 7 | 8 | 0.393 | 8 | 270 |
| `L2(11)_10x5` | 24 | no | 7 | 7 | 0.490 | 10 | 605 |
| `L2(11)_10x10` | 20 | no | 7 | 12 | 0.238 | 10 | 605 |
| `L2(13)_14x13` | 25 | no | 6 | 12 | 0.347 | 14 | 3185 |
| `A6_4x4` | 15 | no | 5 | 5 | 0.600 | 4 | 50 |
| `A6_4x6` | 36 | no | 5 | 8 | 0.900 | 6 | 126 |
| `A6_4x9` | 22 | no | 5 | 8 | 0.550 | 9 | 387 |
| `A7_4x6` | 23 | no | 5 | 10 | 0.460 | 6 | 126 |
| `A7_6x6` | 26 | no | 6 | 8 | 0.542 | 6 | 126 |
| `A7_6x13` | 25 | no | 7 | 11 | 0.325 | 13 | 2158 |
| `M11_10x5` | 25 | no | 8 | 10 | 0.313 | 10 | 605 |
| `M11_10x10` | 22 | no | 7 | 9 | 0.349 | 10 | 605 |
| `U3(3)_6x7` | 24 | no | 6 | 10 | 0.400 | 7 | 196 |
| `L3(3)_12x7` | 20 | no | 9 | 8 | 0.278 | 12 | 1211 |
| `L3(3)_12x6` | 19 | no | 8 | 10 | 0.238 | 12 | 1211 |
| `L3(3)_12x15` | 20 | no | 8 | 10 | 0.250 | 15 | 4383 |
| `A8_4x7` | 23 | no | 5 | 11 | 0.418 | 7 | 196 |
| `A8_6x7` | 19 | no | 6 | 8 | 0.396 | 7 | 196 |
| `A8_14x14` | 27 | no | 7 | 12 | 0.321 | 14 | 3185 |
| `L2(16)_16x16` | 25 | no | 8 | 11 | 0.278 | 16 | 6188 |
| `L2(17)_8x16` | 24 | no | 8 | 11 | 0.273 | 16 | 6188 |
| `L2(17)_16x16` | 24 | no | 8 | 12 | 0.250 | 16 | 6188 |
| `L2(19)_20x19` | 22 | no | 6 | 14 | 0.262 | 20 | 19114 |
| `L2(23)_11x22` | 24 | no | 8 | 11 | 0.273 | 22 | 33649 |
| `L2(23)_22x22` | 23 | no | 7 | 12 | 0.274 | 22 | 33649 |
| `L2(27)_27x27` | 14 | no | 3 | 11 | 0.636 | 27 | — |
| `A9_8x7` | 15 | no | 4 | 8 | 0.417 | 8 | 270 |
| `A9_8x21` | 29 | no | 7 | 10 | 0.377 | 21 | 24360 |
| `M12_10x10` | 28 | no | 7 | 11 | 0.364 | 10 | 605 |
| `M12_10x15` | 24 | no | 7 | 11 | 0.312 | 15 | 4383 |
| outer `A6` `4b x 6` | 36 | no | 5 | 7 | 1.029 | 6 | 126 |
| outer `A6` `4b x 9` | 40 | no | 5 | 9 | 0.889 | 9 | 387 |

`L2(27)` has ambient dimension `27`, outside the standing table through `24`.
Its compressed dimension is `14`, where the standing size is `3185`.

The gain ratio does not increase with dimension. From dimension `8` to
dimension `22` the verified sizes remain in the twenties, while the standing
sizes grow from `270` to `33649`. A longer `45`-second CP-SAT run on
outer-twisted `A6` conflict graphs of order about `180` to `360` improved one
greedy incumbent from `22` to `23` and left another at `30`. Those searches
did not approach the standing sizes.

Single-characteristic Atlas rows for `3.A6`, `2.A6`, `2.A7`, `S4(3)` and
`J1` were exported and then skipped, because this wave pairs an `F_2`
representation with an `F_3` representation of the same group. `S6 = Sp4(2)`
has no Atlas matrix pair in characteristics `2` and `3` in the installed
table.

## Twisted `SL_3(F_2) x SL_3(F_3)` Grams

The product acts by the natural three-dimensional modules, with the second
factor acting trivially on the module of the first. Twists replace a left
action by the dual action. Every natural row below was solved to optimality
by CP-SAT. Hoffman numbers are omitted when the diagonal-zero conflict graph
is not regular.

| construction | `M` | theta | clique | `alpha_2` | `alpha_3` | gain | `n` |
|---|---:|---:|---:|---:|---:|---:|---:|
| split natural | 12 | 12.00 | 4 | 3 | 4 | 1.000 | 3 |
| dual pairing | 17 | 18.30 | 5 | 3 | 6 | 0.944 | 3 |
| twist on `F_2` | 17 | 17.27 | 6 | 3 | 6 | 0.944 | 3 |
| twist on `F_3` | 16 | 16.33 | 6 | 3 | 6 | 0.889 | 3 |
| twist on both | 17 | 17.00 | 6 | 3 | 6 | 0.944 | 3 |
| natural plus natural | 9 | 9.47 | 8 | 2 | 6 | 0.750 | 6 |
| natural tensor natural | 10 | — | 8 | 1 | 10 | 1.000 | 9 |
| natural plus dual | 18 | — | 9 | 3 | 6 | 1.000 | 6 |

On the five natural rows, Lovasz theta is an upper bound for `M` and lies
between `12.00` and `18.30`. The standing size at dimension `4` is already
`50`, and the standing size at dimension `6` is `126`. The product Grams stay
far below both. Tensoring the natural module with itself raises the dimension
from `3` to `9` and produces `M = 10`.

## Shannon-gain scaling

The mission asks whether `M / (alpha_2 * alpha_3)` grows as a power of `n`.
In the Atlas table the gain stays between `0.238` and `1.029`. The single
ratio above `1` is outer-twisted `A6` at dimension `6`, with `M = 36` and
product `35`. That excess is one vector. It does not persist as a growing
factor, and it does not lift `M` to the standing size `126`.

The prime bounds themselves stay small: `alpha_2` is at most `9` and
`alpha_3` is at most `14` on the stored Atlas rows. A product of those sizes
is at most a few hundred, while the standing curve is already `6188` at
dimension `16`. Even a gain that grew like a small power of `n` would have to
overcome that gap. The measured gains do not grow.

## Muse scaling for fixed-`q` Lie type

For fixed `q`, `|SL_r(F_q)|` is asymptotic to `q^{r^2}`. The natural module
has dimension `r`, the adjoint module has dimension `r^2 - 1`, and the
projective permutation module has dimension `(q^r - 1)/(q - 1)`.

| group | order | natural dim | adjoint dim | tensor dim | natural orbit |
|---|---:|---:|---:|---:|---:|
| `SL_2(F_2)` | 6 | 2 | 3 | 4 | 3 |
| `SL_3(F_2)` | 168 | 3 | 8 | 9 | 7 |
| `SL_4(F_2)` | 20160 | 4 | 15 | 16 | 15 |
| `SL_2(F_3)` | 24 | 2 | 3 | 4 | 8 |
| `SL_3(F_3)` | 5616 | 3 | 8 | 9 | 26 |

The group order races ahead of every one of those dimensions. A family whose
size tracked `|G|` at adjoint dimension would have a positive exponential
rate in that dimension. The matching constraints prevent that. The Atlas
rows for `L3(2) = SL_3(F_2)` and `A8 = SL_4(F_2)` have verified sizes `17`
to `27`, independent of the jump from order `168` to order `20160`.

Defining-characteristic controls, lifted into `Z/6Z` by the same integer
coordinates, show the same collapse:

| group | natural `M` | tensor `M` | natural-plus-dual `M` |
|---|---:|---:|---:|
| `SL_3(F_2)` | 2 | 6 | 3 |
| `SL_4(F_2)` | 3 | 8 | 3 |
| `SL_3(F_3)` | 6 | 10 | 15 |

Tensoring changes the rank accounting from `r` to `r^2`. On `SL_4(F_2)` the
dimension rises from `4` to `16` and the control size rises from `3` to `8`.
That is a larger family in a larger dimension, and it remains far below the
standing curve. The same pattern appears in the cross-characteristic tensor
row of `SL_3(F_2) x SL_3(F_3)`, where dimension `9` gives `M = 10`.

These computations support the fixed-`q` conclusion for the representation
Grams searched here: the families stay bounded by a slowly growing function
of the representation dimension, so the exponential matching-vector exponent
of this construction class is `0`. They do not prove a uniform Lovasz-theta
or Delsarte theorem for every Lie-type representation. Where Lovasz theta
was computed, it tracked the exact independent-set size closely and stayed
below the standing curve.

## Wreath products

`SL_2(F_2) wr S_2` has order `72` on a four-dimensional module.
`SL_2(F_3) wr S_2` has order `1152`. The cross-characteristic wreath
`SL_2(Z/6Z) wr S_2`, acting on `(Z/6Z)^4` and reduced modulo `2` and `3`,
gives a verified family of size `24` at dimension `4`, with gain about
`0.857` and standing size `50`.

## Verification

```bash
python3 scripts/verify_wave58c.py
```

The verifier reloads every `data/wave58c/witness_*.json` file, recomputes all
inner products modulo `6`, and requires a diagonal tamper and an off-diagonal
tamper to be rejected. It does not import the search driver.

```
VERIFIED 46/46
TAMPER_REJECTED 46/46
ALL_OK
```

The search driver is `python3 scripts/wave58c_run.py`. It reads the Atlas
generator export in `data/wave58c/atlas_export.jsonl`. Supplemental exact
rebuilds, flattened `SL_2(Z/6Z)` Grams, and the wreath scan are in
`python3 scripts/wave58c_supplement.py`.

UNSAT and optimality statements for the larger conflict graphs are solver
lower or upper bounds with a time limit. They are not DRAT certificates.
The stored families themselves are exact matching-vector witnesses.

## Scope

This wave searches aligned modular representation Grams, twisted product
Grams, and a small wreath. It does not exhaust every basepoint, every outer
automorphism, or every tensor of growing rank. The finite sizes are verified
lower bounds except on the rows marked exact. None of them beats the standing
curve, and none of them supports a gain that grows with dimension.
