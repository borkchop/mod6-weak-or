# Recursive glued-flat dual measures

The support bound `2^{k+1}` from `GluedCover` does not block a
superlogarithmic cutoff: a dual of degree `k = ω(log N)` may use
`N^{ω(1)}` points, and `|Z(q)|` is typically about `2^{N-1}`. What does
not work is a fixed finite template of flats, or a recursion that treats
high polar rank as a source of large derivative origin degree.

## Three constraints used by the testbed

1. **`F₃` gluing.** Slice measures are combined with exact `F₃`
   coefficients. Overlapping supports add in `F₃` and may cancel. An
   `F₂` face-parity union is only a control; it is not an `F₃` moment
   constraint. `OriginSeparator.f2_even_card_not_f3_mass` records a
   two-point even set whose constant `F₃` weight has mass `2`.
2. **Active-shift separators.** The product
   `G_a(x) = P(x) P(x+a) (1-x_i)` is the derivative separator only when
   `P(a) ≠ 0`. `OriginSeparator.shiftSeparator_origin_eq_zero_of_vanishing`
   proves that `P(a) = 0` forces `G_a(0) = 0`.
3. **High polar rank is the wrong selector.** On `q = e₁+e₂+e₃` at
   `N = 27`, weight-1 shifts have polar rank `26` and weight-2 shifts
   have polar rank `2`. The larger derivative origin degree sits on the
   rank-2 slices.

## The `N = 27` and `N = 28` gate

Let `b = e₂ + 2e₃` over `F₃` and `P = 1 - b²`. At `N = 27` this `P`
is an origin separator of `Z(q)`: it equals `1` at the origin and `0`
on every other weight divisible by `4`. The same formula fails at
weight `28`, so it is not an origin separator at `N = 28`.

| `N` | shift | polar rank | `P` on the shift | `o(Z(D_a q))` |
|---:|---|---:|---:|---:|
| 27 | weight 1 | 26 | 1 | 9 |
| 27 | weight 2 | 2 | 0 | 13 |
| 28 | weight 1 | 26 | 1 | not certified exactly |
| 28 | weight 2 | 2 | 0 | 14 |

The weight-2 values are exact. The zero set of `D_a q` for a weight-2
shift is the set of points whose two shift bits agree and whose
remaining bits have even weight. Pairing those remaining bits produces
a coordinate cube of dimension `⌊N/2⌋` inside that zero set, so the
origin degree is at least `⌊N/2⌋`. The matching upper bound is the
explicit separator `(1 - x_i) S`, where `S` is a symmetric origin
separator of the even-weight cube on the `N-2` outside bits. The
checker finds `deg S = 12` on `25` bits and `deg S = 13` on `26` bits,
and the product has degree `13` and `14`.

The weight-1 value at `N = 27` is also exact. `D_a q` vanishes exactly
when the `26` outside bits have weight `0` or `3` modulo `4`. Write
`W₂₆` for that set. An explicit `8`-dimensional linear subspace of
`W₂₆` gives `o(W₂₆) ≥ 8`, and a symmetric separator of degree `8`
gives the matching upper bound. The free shift bit then raises the
derivative origin degree by one, by the slice decomposition
`R = A + x_i B`: the face `x_i = 0` forces `deg A ≥ 8`, and the face
`x_i = 1` forces `deg B ≥ 8`, hence `deg R ≥ 9`. The construction
`(1 - x_i) S_W` meets that bound.

At `N = 28` the same weight-2 argument gives `o = 14`. The weight-1
slice reduces to `W₂₇`. A `9`-dimensional subspace of `W₂₇` gives
`o(W₂₇) ≥ 9`, but the symmetric interpolant on `W₂₇` has degree `27`,
so this lane does not certify an exact weight-1 value at `N = 28`.

The degree-6 separator vanishes on the weight-2 shifts, which are
exactly the slices with the larger certified origin degree at `N = 27`.
A minimal separator of lower degree need not follow the same vanishing
pattern; the tables below record the interpolator separator, not `P`.

## Small-cube growth

`experiments/recursive_glued_measures/run.py` selects derivative slices
by exact `o(Z(D_a q))`, combines folded flat measures over `F₃`, and
checks every candidate with an independent moment checker plus three
tampered witnesses. The `F₂` union control is rejected on every
instance except one cutoff-`0` BBR row.

On `e₁+e₂+e₃` and on the BBR layer of modulus `4`, the depth-0 `F₃`
combination already reaches cutoff `o(Z(q)) - 1`:

| family | `N` | `o(Z(q))` | cutoff | support | `2^{cutoff+1}` |
|---|---:|---:|---:|---:|---:|
| `e₁+e₂+e₃` | 8 | 2 | 1 | 16 | 4 |
| `e₁+e₂+e₃` | 12 | 3 | 2 | 32 | 8 |
| BBR mod 4 | 12 | 3 | 2 | 32 | 8 |
| cubic XOR, 3 triples | 9 | 6 | 4 | 40 | 32 |
| random cubic | 8 | 4 | 3 | 16–67 | 16 |
| random cubic | 12 | 6 | 3 | 32 | 16 |

Increasing recursive depth from `0` to `2` did not raise the certified
cutoff on these cubes. On the cubic XOR family the high-`o` slice is a
rank-2 shift, and the glued cutoff stays one below the tensor dual
cutoff `5` of PR #29. On random cubics and quartics at `N = 10` and
`N = 12`, the constructed cutoff stays at `3` while `o(Z(q))` is `5`
or `6`. Those rows are lower bounds from a capped atom list, not
evidence that the true origin degree has stopped growing.

The support ratios sit at or above the `2^{k+1}` floor. That floor is
compatible with further growth of `k`.

## Lean

`Mod6WeakOR/RecursiveGlue.lean` proves, with no `sorry` and no
`native_decide`:

* `Annihilates.add`, `Annihilates.smul`, and `Certificate.combination`:
  an `F₃` combination of dual certificates remains a certificate when
  the combined origin mass is nonzero and the combined support stays in
  `Z(q)`.
* `f2_even_card_not_f3_mass`: even `F₂` cardinality does not kill the
  `F₃` mass.
* `shiftSeparator_origin_eq_zero_of_vanishing` and
  `shiftSeparator_not_f3Sep_of_vanishing`: `P(a) = 0` destroys the
  derivative separator.

## Next step

The `N = 27` gate shows that a useful recursion has to follow slices
with large `o(Z(D_a q))`, including low-rank slices, and has to keep
the separator from vanishing on those slices. The small-cube gluing
recovers the exact dual cutoff on the symmetric layers, but it does
not yet lift the cubic XOR tensor cutoff or the random `N = 12`
cutoff. The next formal target is the slice identity
`o(Z(D_a q)) = o(W) + 1` for the weight-1 derivative of `e₁+e₂+e₃`,
together with an `F₃` combination lemma that uses high-`o` slice duals
without paying the factor `2` on every recursive step.

## Reproduction

```sh
python3 experiments/recursive_glued_measures/n27_gate.py
python3 experiments/recursive_glued_measures/run.py
lake build
lake env lean Mod6WeakOR/Axioms.lean
```
