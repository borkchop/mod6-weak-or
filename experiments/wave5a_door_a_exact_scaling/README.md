# Wave 5A: Door A exact scaling

**COLLAPSE.** After the known `parity_8` gap, `d_3^sq(Z(parity_m))` returns to the floor `ceil(o/2)` at every decided even arity through `m = 16`, so the ratio `d_3^sq / o` hits `1/2` at `m = 12` and `m = 16`. The ratio does not grow.

No Lean file was added. No pull request.

## Definitions

All degrees are unrestricted `F_3` degrees on `{0,1}^N`.

* `o(Z(q))`: least degree of `P` with `P(0) = 1` and `P = 0` on `Z(q)\{0}`.
* `d_3^{01}(q)`: the same interpolation, plus `P(x) in {0,1}` on the whole cube.
* `d_3^sq(q)`: least degree of `b` with `b(0) = 0` and `b(x) in {1,2}` on `Z(q)\{0}`.

The comparison `o <= 2 d_3^sq` gives the floor `d_3^sq >= ceil(o/2)`.

## Certified table

| family | N | o | d_3^{01} | d_3^sq | d_3^sq sym | ratio | antipodal drop |
|---|---:|---:|---|---:|---:|---:|---|
| parity | 6 | 3 | 3 | 2 | 3 | 2/3 | n/a |
| parity | 8 | 4 | 4..5 | 3 | 3 | 3/4 | 3 -> 2 |
| parity | 10 | 5 | 5..6 | 3 | 3 | 3/5 | 0 |
| parity | 12 | 6 | 6 | 3 | 3 | 1/2 | 0 |
| parity | 14 | 7 | 7..8 | 4 | 4 | 4/7 | 4 -> 3 |
| parity | 16 | 8 | 8 | 4 | 5 | 1/2 | 0 |
| parity | 18 | 9 | 9..12 | 5..6 | 9 | 5/9..2/3 | drop d_3^sq <= 5 |
| elliptic Dickson r=5 | 10 | 5 | 5..6 | 3 | n/a | 3/5 | n/a |
| elliptic Dickson r=6 | 12 | 6 | 6 | 3 | n/a | 1/2 | n/a |
| e1+e2+e3 | 18 | 4 | 4..6 | 3 | 3 | 3/4 | n/a |
| e1+e2+e3 | 20 | 5 | 5..6 | 3 | 3 | 3/5 | n/a |
| e1+e2+e3 | 23 | 5 | 5..6 | 3 | 3 | 3/5 | n/a |

`parity_16` is the first decided arity where a non-symmetric partner beats the symmetric degree: the symmetric square-form degree is `5`, while an `S_5 x S_11` partner has degree `4`. `parity_18` likewise has symmetric degree `9` and a general witness of degree `6`.

## Scaling test

`o(parity_m) = floor(m/2)`. The square-form degrees are:

* `m = 8`: `3 > 2 = ceil(o/2)`
* `m = 10, 12, 14, 16`: equal to `ceil(o/2)`
* `m = 18`: at least `5 = ceil(o/2)` and at most `6`

The strict gap over `ceil(o/2)` does not persist. At even `m = 12` and `m = 16` the ratio equals `1/2`.

## Antipodal forcing

Dropping the single point `1^m` from `Z(parity_m)`:

* `m = 8`: `d_3^sq` falls from `3` to `2`
* `m = 10`: degree `2` stays UNSAT, and the punctured origin degree is `4`, so `d_3^sq` stays `3`
* `m = 12`: punctured origin degree `5` already forces `d_3^sq >= 3`, so the value stays `3`
* `m = 14`: a degree-`3` partner appears, and the punctured origin degree `6` forces `d_3^sq = 3`
* `m = 16`: punctured origin degree `7` forces `d_3^sq >= 4`, equal to the unpunctured value

The `parity_8` antipode is therefore not a uniform obstruction. At `m = 10, 12, 16` the drop does not lower `d_3^sq`. At `m = 14` it does. The `m = 18` symmetric jump from degree `5` to degree `9` is a Lucas weight-`18` effect on symmetric partners only; a non-symmetric degree-`6` partner exists.

## Dickson and e1+e2+e3

Elliptic Dickson `r = 5` and `r = 6` have `d_3^sq = 3`. The degree does not climb to `4` or `5`. For `r = 5` this equals `ceil(o/2) = 3`. For `r = 6`, `o = 6` and `d_3^{01} = 6`, since `1 - b^2` is a `{0,1}` separator of degree at most `6`.

For `e1+e2+e3`:

* `N = 18`: pair pullback is `parity_9`, and `d_3^sq(parity_9) = 3`, so `d_3^sq >= 3`. The symmetric partner `C(|x|, 3)` matches, so `d_3^sq = 3`.
* `N = 20`: pair pullback is `parity_10`, same conclusion, `d_3^sq = 3`.
* `N = 23`: `o = 5 <= 6`, and the symmetric partner `C(|x|, 2) + 2 C(|x|, 3)` has degree `3`. This is the BBR gate. `N_sym(3) = 27 >= 23`.

## BBR gate

`BBR_SANITY_OK`. The degree-1 partner of `e1+e2+e3` at `N = 8` is accepted, and the degree-3 partner at `N = 23` is accepted. A zeroed copy of the `N = 23` partner is rejected.

## Replay

```sh
python3 -B experiments/wave5a_door_a_exact_scaling/verify.py
```

Expected tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
VERIFIED 46/46
```

The verifier rebuilds every zero set, checks witnesses by an `F_3` Mobius transform, checks origin separators and restriction lower bounds, re-runs the independent degree-2 DFS on the three square-form claims not already forced by `ceil(o/2)`, and rejects tampered partners.
