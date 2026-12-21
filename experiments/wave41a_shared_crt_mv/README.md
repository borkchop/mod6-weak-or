# Wave 41A: shared-coordinate CRT packing for Z/6Z matching vectors

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The standing finite records used for comparison are

| m | standing M |
|---:|---:|
| 16 | 6,188 |
| 17 | 8,228 |
| 18 | 9,844 |
| 20 | 19,114 |
| 21 | 21,679 |
| 22 | 33,649 |
| 23 | 33,925 |
| 24 | 44,853 |

## Verdict

No verified construction in this sprint pushes the matching-vector constant
strictly past `c = 1/2`, and no verified family beats the standing finite
records above.

The exact asymptotic constant of the slice constructions tested here is

```
c = λ/4 ≤ 1/2,
```

with the pure ternary seed of degree 81 giving `λ = 163/82 < 2` and
`c = 163/328 < 1/2`. Shared-coordinate packing changes dimension by a factor
at most 2 relative to concatenation. That factor does not change the leading
constant in

```
M = exp( (c − o(1)) (log m)^2 / log log m ).
```

Finite effective ratios `c_eff(L) = log M · log L / L^2` exceed `1/2` at
`L = log m = 10^3` for the degree-27 and degree-81 seeds. Those finite
ratios are not the limit. By `L = 10^6` the same seeds sit below their
limits, which themselves remain below `1/2`.

No Lean file was added.

## Shared packing

If `u = 3 u_2 + 4 u_3` and `v = 3 v_2 + 4 v_3` are packed into the same
coordinates, the cross term `3·4 = 12` vanishes modulo 6, and

```
<u, v> ≡ 3 <u_2, v_2> + 4 <u_3, v_3>  (mod 6).
```

The right-hand side is `0` modulo 6 if and only if the mod-2 inner product
is `0` and the mod-3 inner product is `0`. The ambient dimension is
`max(m_2, m_3)`. Concatenating the two factors instead uses dimension
`m_2 + m_3` and produces the same inner products.

On the weight-5 Johnson slice with the degree-1 pair `g_2(s) = s mod 2`,
`g_3(s) = s mod 3`, the measured ranks include:

| n | M | shared m | concat m |
|---:|---:|---:|---:|
| 17 | 6,188 | 16 | 32 |
| 18 | 8,568 | 18 | 36 |
| 23 | 33,649 | 22 | 44 |
| 24 | 42,504 | 24 | 48 |

The `n = 17` family is stored and checked: size `6,188` in dimension `16`.
The concatenated form of the same family needs dimension `32`.

## Finite slices

The degree-1 pair covers every difference weight in `[1, 5]` and first
vanishes on both sides at weight `6`. Scanning weights `1..5` and lengths
`n = 8..28`, then padding a family of shared dimension `m_0` up to the
target dimension, gives:

| target m | standing M | best slice M | source | result |
|---:|---:|---:|---|---|
| 16 | 6,188 | 6,188 | `J(17,5)`, shared dimension 16 | tie |
| 17 | 8,228 | 6,188 | `J(17,5)` | below |
| 18 | 9,844 | 8,568 | `J(18,5)` | below |
| 20 | 19,114 | 15,504 | `J(20,5)` | below |
| 21 | 21,679 | 20,349 | `J(21,5)` | below |
| 22 | 33,649 | 33,649 | `J(23,5)`, shared dimension 22 | tie |
| 23 | 33,925 | 33,649 | `J(23,5)` | below |
| 24 | 44,853 | 42,504 | `J(24,5)` | below |

Higher-degree univariate pairs cover longer ranges, but the mod-3 Gram rank
then tracks a binomial `C(n, d_3)` and does not fit dimensions 17 through 24
at a record-beating size.

## Multi-slice families

The univariate difference polynomial on mixed weights fails. On weights
`{3,4}` at length 8 the same degree-1 pair leaves `280` bad ordered pairs,
because a proper inclusion has difference weight `0`.

A bivariate pair in the two difference weights `|x \ y|` and `|y \ x|`
repairs that collision.

- Radius 4, degrees `(2,1)`: the union of weights `0..4` is a matching
  family. At length 15 the size is `1,941` and the shared dimension is `16`.
- Radius 5, degrees `(2,2)`: the union of weights `0..5` is a matching
  family. At length 15 the size is `4,944` and the shared dimension is `106`.

Neither family, nor any other checked multi-slice family whose shared
dimension is at most 24, beats the standing records. Residue classes
`w ≡ r (mod 6)` do not remove the inclusion obstruction by themselves:
weights `5` and `11` still admit a proper inclusion.

Exhaustive bivariate search through total degree 2 reaches radius `5` and
does not reach radius `6`. A bounded random search found covers through
radius `8`. The proxy `(R+1)/((d_2+1)(d_3+1))` on those hits stays at most
`5/6`, below the univariate degree-`(1,1)` value `3/2` and below the
`λ = 2` wall.

## Block lifts

Two-block and three-block products of constant-weight slices are matching
families under the radius-5 bivariate detector. On the checked instances
the shared rank is larger, and the family size smaller, than the single
weight-5 slice on the same Boolean length. Examples:

| blocks | M | shared m | `C(n,5)` on the same length |
|---|---:|---:|---:|
| `2` blocks of length 6, weight 2 | 225 | 28 | 792 |
| `3` blocks of length 5, weight 2 | 1,000 | 44 | 3,003 |

The product size grows, but the detector degree raises the rank. At equal
dimension the single slice remains larger on this range.

## Non-uniform prime-power balances

Lifts of a seed `(B, b_2, b_3)` use degrees `b_2 2^i − 1` and `b_3 3^j − 1`
and covered range `B 2^i 3^j − 1`. The balanced scan and the unbalanced
scan `0 ≤ j ≤ 11` produced the same best finite `c_eff` on every tested
seed and every tested `L ∈ {10^3, 10^4, 10^5, 10^6}`. The limiting constants
are:

| seed | λ | c = λ/4 |
|---|---:|---:|
| BBR-type | 1 | 0.25 |
| Bhowmick–Lovett exact-3 | 1.5 | 0.375 |
| pure F_3 degree 9 | 1.9 | 0.475 |
| pure F_3 degree 27 | 55/28 | 0.49107… |
| pure F_3 degree 81 | 163/82 | 0.49695… |

Every listed limit is strictly below `1/2`.

## Replay

```bash
bash experiments/wave41a_shared_crt_mv/run_all.sh
```

The independent checker is

```bash
python3 -B experiments/wave41a_shared_crt_mv/verify.py
```

It reprints `VERIFIED`, `TAMPER_REJECTED`, `NO_C_PAST_HALF`, and
`NO_FINITE_RECORD`. It rebuilds the stored witnesses, recomputes the
degree-1 slice ranks, rechecks the multi-slice and block families, and
rejects a one-coordinate tamper of each stored witness.

Do not merge unless separately requested.
