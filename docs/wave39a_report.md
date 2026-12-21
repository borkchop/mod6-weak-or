# Wave 39A: higher-modulus and extension projections to Z/6Z

## Verdict

No verified projection beats the matching-vector constant `c = 1/2`, and no
verified projection smashes the standing finite records
`m = 6 → 124`, `m = 17 → 8228`, `m = 18 → 9844`, `m = 20 → 19114`.
Lean 4 was not started.

The standalone checker is `python3 scripts/verify_wave39a.py`. It rebuilds the
covering polynomials, the Grolmusz families and the finite-field seeds, and it
rejects a one-coordinate tamper.

## Why a third prime does not survive reduction

A value is zero modulo 6 only when it is zero modulo 2 and modulo 3. The
modulus 30 has nonzero residues `6, 12, 18, 24` that are already zero modulo 6.
The same leak is present for modulus 12, with residue `6`, and for modulus 18,
with residues `6` and `12`.

The Barrington–Beigel–Rudich polynomial modulo 30 realises the longer covering
range coming from the prime 5. On the tested grid
`1 ≤ e2 ≤ 4`, `1 ≤ e3 ≤ 3`, `1 ≤ e5 ≤ 2`, reduction of that polynomial modulo 6
never covers a longer initial range than the native `Z/6Z` polynomial with the
same 2- and 3-exponents. Every unit multiple modulo 30 has the same reduced
range. The first leaked weight for exponents `(1,1,1)` is weight 6, where the
polynomial equals `6`.

The indicator that records “nonzero modulo 30” keeps the long range, but on
each tested period it has full symmetric degree over both `F_2` and `F_3`.
That degree is the period minus one, which is larger than the square-root
degree of the native `Z/6Z` construction. In the covering normalisation
`λ = (W+1) / ((d2+1)(d3+1))`, the reduced polynomials on this grid have
`λ ≤ 1`. A value `λ > 2` was not obtained.

## Finite families

Grolmusz linearizations were built for Boolean lengths `4` through `8`.

* At length 4, reduction of the `Z/30Z` family modulo 6 is still a matching
  family, because every positive weight below 6 avoids the leak.
* At length 6, the same reduction fails: the native family is matching modulo
  30, and 64 ordered off-diagonal inner products become zero modulo 6. No
  affine map `x ↦ ax+b (mod 6)` repairs the family.
* At length 8, with exponents `(2,1,1)`, the reduced range still covers weight
  8, and the reduced family is matching modulo 6. Its size is `256` and its
  dimension is larger than 8. That size does not beat the standing record at
  any recorded dimension.

Digit expansion and the successful affine recombinations likewise produce
matching families whose size is `2^h` and whose dimension is at least the
Veronese dimension. Those sizes stay below the standing records.

## Finite fields

A greedy seed over `F_4^3` and a greedy seed over `F_9^2` were expanded by the
coordinate basis and by the field trace, then combined by the Chinese
Remainder Theorem into `(Z/6Z)^6`. Neither projection is a matching family.
The field seeds themselves are far smaller than the dimension-6 record of
size 124. The norm detects a zero field inner product, but the norm is not a
`Z/6Z` inner product of projected coordinates.

`F_2^a × F_3^b` with a prime-power factor is the same CRT setting as
`Z/12Z` and `Z/18Z`. Those reductions preserve the two-prime covering range
and do not introduce a longer `Z/6Z` range.

## Replay

```bash
bash experiments/wave39a/run_all.sh
```

The checker prints `VERIFIED`, `TAMPER_REJECTED` and `NO_CAPTURE`.
