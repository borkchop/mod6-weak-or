# Wave 7B — obstruction polynomials `f_alpha`

**STRUCTURAL OBSTRUCTION IDENTIFIED**

When the character Gram fails the origin pivot, the witness is an explicit
degree-`<= K` polynomial `f_alpha` over `F_3` with `f_alpha(0) = 1` and
`G^(alpha) f_alpha = 0`. On the decisive completed rows that polynomial is
not an arbitrary kernel vector. For `e1+e2+e3` at `N = 12` it is the
coordinate slice `1 - x_i`. For Dickson at `N = 12`, `K = 1` it is
`1 + sum_j x_{2j}`. A weight-1 character, whose `F_3` form is the degree-1
weight `1 + x_i`, does not destroy these obstructions. The pivot returns
only after the character itself changes: weight 6 on `e1+e2+e3` at `N = 12`,
and the parity or alternating character on Dickson at `N = 12`, `K = 2`.

No Lean file was added. No pull request.

The `N = 20` and `N = 23` character scans, and the non-character degree-1/2
`F_3` weight scan, were stopped at the wrap-up cap and are not in the
verified tables.

## Definitions

`Z'(q) = Z(q) \ {0}`. Columns are the multilinear monomials of degree at
most `K`, constant first. The character Gram is

```
G^(alpha)_{S,T} = sum_{x in Z'(q)} (-1)^{<alpha,x>} x^{S union T}  (mod 3),
```

with `(-1)` represented by `2`. The origin pivot succeeds when
`G^(alpha) c = e_empty` is solvable. It fails if and only if there is
`f_alpha` of degree at most `K` with `f_alpha(0) = 1` and
`G^(alpha) f_alpha = 0`. Then

```
sum_{x in Z'(q)} (-1)^{<alpha,x>} f_alpha(x) g(x) = 0 (mod 3)
```

for every monomial `g` of degree at most `K`.

`dim ker` is `M - rank(G^(alpha))`. When `rank(E) = M`, this equals the
Wave 6C deficiency `Delta`. The stored `f_alpha` is the canonical solution
with free variables set to `0` and `f(0) = 1`. If `dim ker = 1`, that
polynomial is the unique obstruction.

If one and the same `f` worked for every character, the Walsh transform of
`f * 1_{Z'}` would vanish, so `f` would vanish on `Z'` and be a
degree-`<= K` origin separator. Every completed row with `o > K` has at
least one tested character whose pivot succeeds, so that simultaneous
collapse does not occur.

## Completed scan

Each row has `o > K`. `fail` counts tested characters whose pivot fails,
including the unweighted Gram. The tested family is
`{0, all-ones, alternating, 63}` together with every weight-1 character,
and every weight-2 character when that batch stayed inside the scan budget.

| instance | N | K | unw pivot | Delta | fail | rescue characters |
|---|---:|---:|---:|---:|---:|---|
| Dickson | 8 | 1 | yes | 4 | 25 | unweighted, parity, all `e_i` |
| Dickson | 8 | 2 | yes | 9 | 1 | all tested except alternating |
| Dickson | 8 | 3 | yes | 20 | 1 | all tested except alternating |
| Dickson | 12 | 1 | no | 7 | 62 | parity, alternating, all `e_i`, and the six pair masks |
| Dickson | 12 | 2 | no | 25 | 80 | parity, alternating |
| Dickson | 12 | 3 | yes | 115 | 2 | unweighted; fails only parity and alternating |
| Dickson | 12 | 4 | yes | 225 | 2 | same two failures |
| Dickson | 12 | 5 | yes | 271 | 2 | same two failures |
| Dickson | 14 | 2 | yes | 42 | 22 | unweighted succeeds |
| Dickson | 14 | 4 | yes | 511 | 0 | every tested character |
| Dickson | 14 | 6 | yes | 1029 | 2 | unweighted succeeds; parity and alternating fail |
| `e2` | 12 | 1 | yes | 0 | 1 | only parity fails; `f = 1` |
| `e2` | 12 | 2 | yes | 65 | 0 | every tested character |
| `e2` | 12 | 3 | yes | 12 | 2 | alternating and `63` |
| `e2` | 12 | 4 | yes | 507 | 2 | alternating and `63` |
| `e2` | 12 | 5 | yes | 12 | 2 | alternating and `63` |
| `e2` | 14 | 3 | yes | 350 | 0 | every tested character |
| `e2` | 14 | 5 | yes | 2092 | 0 | every tested character |
| `e2` | 16 | 3 | yes | 560 | 1 | alternating fails |
| `e2` | 16 | 5 | yes | 4030 | 1 | `63` fails |
| bent+cubic | 14 | 3 | no | 97 | 12 | unweighted fails |
| bent+cubic | 14 | 6 | yes | 321 | 0 | every tested character |
| bent+cubic | 16 | 4 | yes | 406 | 0 | every tested character |
| bent+cubic | 16 | 5 | yes | 1279 | 0 | every tested character |
| `e1+e2+e3` | 12 | 1 | no | 12 | 80 | alternating and `63` |
| `e1+e2+e3` | 12 | 2 | no | 24 | 80 | alternating and `63` |
| `e1+e2+e3` | 14 | 1 | yes | 0 | 91 | unweighted succeeds; every weight-2 character fails |
| `e1+e2+e3` | 14 | 2 | yes | 1 | 0 | every tested character |
| `e1+e2+e3` | 16 | 2 | yes | 104 | 120 | unweighted succeeds |
| `e1+e2+e3` | 16 | 3 | yes | 119 | 0 | every tested character |
| lowcube | 14 | 3 | no | 1 | 28 | alternating and `63` rescue |
| random cubic | 14 | 2 | no | 1 | 24 | `e_0` and parity rescue |

Large `Delta` is not an obstruction. `e2` at `N = 14`, `K = 5` has
`Delta = 2092`, and bent+cubic at `N = 16`, `K = 5` has `Delta = 1279`,
yet every tested character, including the unweighted Gram, solves the
origin pivot. The kernel is then orthogonal to `e_empty`.

## The obstruction polynomials

**`e1+e2+e3`, `N = 12`.** At `K = 1` and `K = 2` the unweighted canonical
obstruction is

```
f = 1 + 2 x_0 = 1 - x_0.
```

It has two nonzero coefficients, degree 1, and support `495` of the `991`
punctured zeros: exactly the zeros with `x_0 = 0`. The same polynomial is
the canonical obstruction for the all-ones character and for `char 1`.
`dim ker` is `12` at `K = 1` and `24` at `K = 2`, so the kernel contains
more than this one slice, but the slice already certifies pivot failure.
Every weight-1 and weight-2 character fails. The only rescues in the
tested family are the weight-6 masks `63` and alternating. Those two Grams
have full rank `M`, so `f_alpha` does not exist for them.

**Dickson, `N = 12`, `K = 1`.** The unweighted canonical obstruction is

```
f = 1 + x_0 + x_2 + x_4 + x_6 + x_8 + x_10,
```

the sum of one coordinate from each Dickson pair. Degree 1, seven nonzero
coefficients, support `1407` of `2079`. At this degree every weight-1
character rescues, and so do parity and alternating. At `K = 2` the
picture changes: `80` of `82` tested characters fail, the `80` canonical
polynomials are pairwise distinct, and only parity and alternating rescue.

**`e2`, `N = 12`, `K = 1`.** The unique failure is the parity character.
`dim ker = 1` and `f = 1`, support equal to all of `Z'`. The parity-weighted
sum of every degree-`<= 1` monomial vanishes on the zeros of `e2`.

**Unique kernels.** The Wave 6B random cubic at `N = 14`, `K = 2` and the
low-cube cubic at `N = 14`, `K = 3` have unweighted `dim ker = 1` and a
failed pivot, so `f` is unique. Both are dense and non-symmetric:
support `5421/8239` and degree `2` for the random cubic, support
`5364/8047` and degree `3` for lowcube. Across the failing characters of
each of those two rows, the canonical polynomials are linearly independent:
rank `24` of `24`, and rank `28` of `28`. Shifting `alpha` replaces one
unique obstruction by a different unique obstruction, until a character
makes the pivot succeed and the kernel drops the constant direction.

## Why shifting `alpha` breaks the obstruction

`f_alpha` is orthogonal to the degree-`<= K` monomials under the
`alpha`-weighted pairing on `Z'`. It is not a separator: its support on
`Z'` is a proper nonempty subset, which is mandatory once `o > K`.
Changing `alpha` changes the signs in that pairing. On `e1+e2+e3` at
`N = 12`, every character of `F_3`-degree at most `2` leaves the slice
obstruction in place. The weight-6 characters change enough of those signs
that the Gram becomes invertible, and the obstruction space is empty.
On Dickson at `N = 12`, `K = 2`, the same role is played by parity and by
the alternating character: each of the other `80` tested characters keeps
a distinct `f_alpha` of degree `2`.

Degree-1 characters are exactly the degree-1 `F_3` weights `1 + x_i`,
because `(-1)^{x_i} = 1 + x_i` on the cube. Those weights do not suffice
on `e1+e2+e3` at `N = 12` or on Dickson at `N = 12`, `K = 2`. The
non-character weights `1 + 2 x_i`, `1 + sum x_i`, and the quadratic
`F_3` and quadratic-phase weights were not scanned before the wrap-up.

## Gates and verifier

```
VERIFIED 2130/2130
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
```

`verify.py` rebuilds every stored family, recomputes every stored
`f_alpha` and every stored rescued dual from the weighted-moment
definition, and rejects a corrupted constant coefficient. The BBR gate
checks the degree-5 symmetric separator of `e1+e2+e3` at `N = 23`. The
sum gate checks that the zero set of `sum x_i` in `F_3` has origin degree
at least `floor(N/3)` for `N = 6, 8, 9, 10, 12`.

The stored scans are `artifacts/scan_small.json`, `artifacts/scan_mid.json`,
and `artifacts/scan_mid_b.json`.

## Replay

```sh
python3 -B experiments/wave7b_obstruction_algebra/verify.py
```

## What this does not include

* `e1+e2+e3` at `N = 20` and `N = 23` was not written into the verified
  scan files.
* Non-character degree-1 and degree-2 `F_3` weights were not scanned.
* Canonical `f_alpha` for `dim ker > 1` is one normalized kernel vector,
  not a basis of the whole obstruction space.
* No asymptotic bound past `Omega(log N)` is claimed.
