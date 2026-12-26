# Wave 41A: shared-coordinate CRT packing

Shared-coordinate packing is valid. It does not push the matching-vector
constant past `c = 1/2`, and it does not beat the standing finite records.

A `Z/6Z` matching-vector family of size `M` in dimension `m` is a list of
pairs `(u_i, v_i)` with `<u_i, v_i> ≡ 0 (mod 6)` and `<u_i, v_j> ≢ 0 (mod 6)`
for `i ≠ j`.

## Packing

The residues satisfy `x ≡ 3 x_2 + 4 x_3 (mod 6)` when `x ≡ x_2 (mod 2)` and
`x ≡ x_3 (mod 3)`. Packing the mod-2 and mod-3 monomial vectors into the
same coordinates gives

```
<u, v> ≡ 3 <u_2, v_2> + 4 <u_3, v_3>  (mod 6)
```

and ambient dimension `m = max(m_2, m_3)`. Concatenating the two blocks
gives dimension `m_2 + m_3` and the same inner products. On the stored
slice `h = 8`, `w = 3`, both families have size `56`; the shared dimension
is `93` and the concatenated dimension is `130`.

A constant-factor change of dimension does not change the leading constant
in

```
M = exp( (c - o(1)) (log m)^2 / log log m ).
```

The scan confirms that: at degree `512` and covering ratio `2`, the shared
and concatenated effective constants differ by less than `0.001`.

## What was tested

| Ingredient | Outcome |
|---|---|
| Shared packing `u = 3 u_2 + 4 u_3` | Valid. Dimension drops from `m_2 + m_3` to `max(m_2, m_3)`. |
| Multi-slice unions `w ≡ r (mod 6)` or two distinct weights | Full slice unions collide. A weight-`w` target is contained in some larger set, and the deficit inner product vanishes. An antichain sample of size `13` is a matching-vector family and stays below the single weight-3 slice of size `56`. |
| BBR prime-power balances `(2^a, 3^b)` | Raw first joint zero is `2^a 3^b`, so `λ = (W+1)/((d_2+1)(d_3+1)) = 1` on every untruncated row. Balanced and unbalanced exponents both give `λ = 1`. |
| Exhaustive covers through degrees `(6,4)` and `(5,5)` | Largest ratio `λ = 1.75` at degrees `(3,3)`, covering length `27`. No searched pair exceeds `2`. |
| Bivariate and trivariate random covers | Covered rectangles and boxes stay at or below the univariate shadow. The area and volume ratios do not exceed the univariate ratio. |
| Tensor lifts `r = 2, 3` | Size and dimension are both raised to the power `r`, and the effective constant falls. |
| Finite hunt at compressed dimensions | Best stored sizes at `m = 21` and `m = 22` are `20` and `21`, against standing records `21679` and `33649`. No standing record is beaten. |

## Asymptotic constant

For a balanced slice of degree `D` and covering length `W`, the Johnson
optimum sits near universe size `D^3`. The leading constant is

```
c = λ / 4,    λ = (W + 1) / ((d_2 + 1)(d_3 + 1)).
```

Raw BBR balances have `λ = 1`, hence `c = 1/4`. The largest exhaustive
ratio in this run is `λ = 1.75`, hence `c = 0.4375`. The ceiling `λ → 2`
is the known route to `c → 1/2`. This run found no covering with `λ > 2`.

The finite ratio

```
c_eff = log(M) * log(log m) / (log m)^2
```

lies above the limit at accessible degrees, because `log log m / log D > 1`.
For the `λ = 2` surrogate the shared ratios decrease through

```
0.7215, 0.6893, 0.6689, 0.6549, 0.6446
```

at degrees `32, 64, 128, 256, 512`. Those values are above `1/2`. They are
not an asymptotic break: the same sequence is decreasing, the unbalanced
BBR rows have `λ = 1`, and a factor-of-two dimension saving leaves the
limit unchanged.

## Standing finite records

The comparison targets are the standing sizes
`m=17 → 8228`, `m=18 → 9844`, `m=20 → 19114`, `m=21 → 21679`,
`m=22 → 33649`, `m=23 → 33925`, `m=24 → 44853`.
The shared-packed slices built here are far smaller after coordinate
deletion. No Lean file was added.

## Replay

```bash
bash experiments/wave41a_shared_crt_mv/run_all.sh
```

`verify.py` rebuilds the witnesses from the stored coefficients, recomputes
the covering ratios and the `λ = 2` trend, and rejects a one-coordinate
tamper of each witness. It prints `VERIFIED` and `TAMPER_REJECTED`.

Do not merge unless separately requested.
