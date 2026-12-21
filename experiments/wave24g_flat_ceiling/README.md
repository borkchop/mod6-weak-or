# Wave 24G: flat-weight ceiling below the design bound

The Wave 24F design ceiling is `N ≤ d · (2^{d+1} + 1)`. The flat-weight
inequality already proved in `FlatWeightSharp` is strictly smaller for every
`d ≥ 2`.

For separator degree `K = 2d`,

```
flatHalfA d * N ≤ flatHalfB d * (2d) + flatHalfC d,
```

so

```
N ≤ flatCeiling d = flatNumerator d / flatHalfA d.
```

| `d` | flat ceiling | design ceiling | witnesses |
|---:|---:|---:|---|
| 2 | 14 | 18 | `N = 10` |
| 3 | 36 | 51 | `N = 27` |
| 4 | 91 | 132 | `N = 36` |
| 5 | 221 | 325 | |
| 6 | 521 | 774 | symmetric `N = 62` |

The leading term is `(4/3) d 2^d`, against `2 d 2^d` for the design ceiling.
The base is still `2`. This does not prove `d = ω(log N)`, and it does not
prove `N_max(3) = 27` or `N_max(4) = 36`.

The factor of `2` per step remains in both engines:

* the design descent replaces a separator `P` by `P(x) P(x+a)`, and that
  product attains degree `2 deg(P)`;
* the flat-weight argument multiplies the `2^{d-1}` translates on one
  hyperplane of an active flat;
* Tardos–Barrington Lemma 3 spends `Θ(2^j)` variables on the `j`-th block,
  and the partial binomial sum at the mod-6 threshold is still a positive
  fraction of `2^k`.

The `{0,1}`-valued separator `1 - F²` does not remove that doubling: over
`F_3`, the sum of the translated values wraps around, so the conjunction
still costs a product.

Replay:

```
bash experiments/wave24g_flat_ceiling/run_all.sh
```

The verifier prints `VERIFIED`, `BBR_SANITY_OK`, `BASE_STILL_EXPONENTIAL`
and `TAMPER_REJECTED`.
