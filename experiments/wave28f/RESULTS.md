# Wave 28F results

No weak-OR witness was captured. The Barrington–Beigel–Rudich `O(sqrt N)`
exponent is unchanged. No Lean file was added.

## Completed algebraic facts

`2^37-1 = 223 * 616318177`.
`Tr(z^15)` on `F_{2^37}` has cyclotomic minimum weight `4`, and
`gcd(15, 2^37-1) = 1`. The power map is therefore bijective, so this
monomial trace is balanced: `|Z| = 2^36`.

The degree-`<= 4` non-permutation leaders on `F_{2^37}` are exactly

```
5129, 32781, 163905, 1048769, 3146753, 4259969, 8398849, 8454153
```

each with cyclotomic minimum weight `4` and a factor `223`. The verifier
enumerates every exponent of weight at most `4` and closes each orbit
under rotation.

`2^59-1 = 179951 * 3203431780337`.
`Tr(z^31)` on `F_{2^59}` has degree `5` and is a permutation exponent.

`2^67-1 = 193707721 * 761838257287`.
`Tr(z^63)` on `F_{2^67}` has degree `6` and is a permutation exponent.

On `F_{2^11}`, `Tr(z^7)` has `1024` zeros and Boolean degree `3`, and
`Tr(z^15)` has `1024` zeros and Boolean degree `4`. The Frobenius-necklace
enumerator matched brute force on that field (`188` necklaces).

## Not completed

The `N=37` necklace scan of `Tr(z^15)` and of the biased leaders did
not finish. No zero-weight histogram and no symmetric `F_3` partner were
certified at `N=37`, `N=59`, or `N=67`.

Even lengths, including `N=28`, were dropped after the prime-length
redirect. The earlier even-length scan did not produce a completed row.

## Standing records used as sanity seeds

* degree `3`: `q = e1+e2+e3`, `F = 2 e2 + e3` is a weak-OR pair at `N=27`
  and fails at `N=28`.
* degree `4`: `q = e1+e2+e3+e4`, `F = e2+e3+e4` is a weak-OR pair at
  `N=36` and fails at `N=37`.

## Replay

```
python3 -B experiments/wave28f/verify.py
```

The verifier prints `VERIFIED X/X`, `TAMPER_REJECTED`, `BBR_SANITY_OK`,
`B_SUM_GATE_OK`, and `CAPTURES 0`.
