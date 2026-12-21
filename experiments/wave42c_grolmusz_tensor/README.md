# Wave 42C: asymmetric Grolmusz tensor and lifting

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `<u_i, v_i> ≡ 0 (mod 6)` and
`<u_i, v_j> ≢ 0 (mod 6)` for `i ≠ j`.

The comparison sizes for this wave are `m = 6 → 124`, `m = 17 → 8228`,
`m = 18 → 9844`, `m = 20 → 19114` and `m = 24 → 44853`.

## Result

The residue-class orbit union for `m ≡ 0 (mod 6)` materializes to a
matching-vector family of size **45357** in dimension 24:

```
C(24,5) + C(24,3) + 3 C(24,2) + 1 = 42504 + 2024 + 828 + 1 = 45357.
```

The patterns are

```
(0,5) with five marks (1,1)
(2,5) with three marks (1,1)
(3,2) with marks (1,1), (4,4)
(1,5) with marks (1,2), (1,2)
(1,1) with no marks
```

`verify.py` rebuilds the family from these patterns, recomputes all
`45357^2` inner products, and rejects a one-coordinate tamper. The size
exceeds 44853. Support-at-most-5 orbit extensions of the same union did
not add a further pair. The other listed comparison sizes were not beaten.

No checked covering has `λ > 2` in the accounting
`λ = (W+1)/((d_2+1)(d_3+1))`. The alternating ternary seeds still satisfy
`λ = (2·3^b + 1)/(3^b + 1) < 2`, and the largest verified value is
`1.998630` at degree 729. Asymmetric `(2^a, 3^b)` linearizations,
concatenated or CRT-combined, produced matching families of size `2^h`
for the Boolean lengths whose covering range contains `1..h`. Those
families stay far below the finite comparison sizes, and their finite
effective ratios are not an asymptotic constant above `1/2`.

Bilinear lifts, square lifts, zero padding, coordinate repetition and
direct sums of the stored seeds did not beat a comparison size. The
bilinear map `a + b + c a b` fails on at least one nonzero residue pair
for every `c`, and `a^2 + b^2` fails at `(3,3)`.

Dimension-6 insertion on the size-124 seed added no pair. Ruin-and-recreate
from that seed did not produce a larger verified family.

No Lean file is added. The construction does not give an infinite family
with asymptotic constant strictly larger than `1/2`.

## Replay

```bash
bash experiments/wave42c_grolmusz_tensor/run_all.sh
```

The checker is independent of the search binary:

```bash
python3 experiments/wave42c_grolmusz_tensor/verify.py
```

It prints `VERIFIED`, `TAMPER_REJECTED` and `CAPTURE`.
