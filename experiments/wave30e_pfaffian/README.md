# Pfaffian and matchgate search for mod-6 weak-OR pairs

This note records a bounded search for a degree-`d` weak-OR pair in which the
binary polynomial is a Pfaffian or determinant of a linear matrix, or a short
combination of such polynomials. The standing seeds remain

* degree 3 on `N = 27`,
* degree 4 on `N = 36`,
* degree 5 on `N = 53`.

No pair was found at degree 3 on `N ≥ 28`, degree 4 on `N ≥ 37`, or degree 5
on `N ≥ 54`. No `o(√N)` family was produced. No Lean file was added.

## Rank obstruction for one linear block

A `2d × 2d` skew-symmetric matrix with `F₂`-linear entries is determined by
`r = d(2d − 1)` linear forms. The Pfaffian is therefore constant on every
coset of the kernel of those forms. If the Pfaffian vanishes at the origin,
it vanishes on the whole kernel. A degree-`d` ternary partner cannot isolate
the origin on a linear subspace of dimension `d + 1`, so any such pair
satisfies `N ≤ r + d = 2d²`.

The same argument for a `d × d` determinant gives `N ≤ d² + d`.

The stored certificates check this at the target sizes:

| family | `d` | `N` | rank | kernel dimension |
|---|---:|---:|---:|---:|
| Pfaffian | 3 | 28 | 15 | 13 |
| Pfaffian | 4 | 37 | 28 | 9 |
| Pfaffian | 5 | 54 | 45 | 9 |
| determinant | 3 | 28 | 9 | 19 |
| determinant | 4 | 37 | 16 | 21 |
| determinant | 5 | 54 | 25 | 29 |

Each kernel contains a zero subspace of dimension `d + 1`. These sizes lie
below the standing seeds, and the bound `N ≤ 2d²` is `O(d²)`, the same order
as the Barrington–Beigel–Rudich construction.

## Coupled families

The following families were scanned against every symmetric ternary partner
of degree `d`. A recorded `bad` count is the number of nonzero common zeros
for the best symmetric partner in that scan.

* Sum of two `6 × 6` Pfaffians, degree 3, `N = 8..16` and four trials at
  `N = 28`. The best `N = 28` trial left `33,061,380` common zeros.
* Pfaffian XOR the symmetric cubic, and a two-block Pfaffian plus symmetric
  cubic, both at degree 3 and `N = 28`.
* The product of a linear form and a `4 × 4` Pfaffian, degree 3, `N = 10..16`
  and `N = 28`.
* Sum of two `8 × 8` Pfaffians, degree 4, full cube at `N = 24` and `N = 28`.
  At `N = 37` a `2^20`-point sample of every symmetric partner left at least
  `117,994` bad sample points. The sample is not a full-cube certificate.
* Sum of two `10 × 10` Pfaffians, degree 5, full cube at `N = 20`. Six coupled
  trials at `N = 54` had kernel dimension at most 5, so the single-block
  obstruction did not apply; those trials were not fully scanned.

A CEGAR search for a non-symmetric degree-3 partner of a sum of two
Pfaffians found no pair for `N = 10..18`, and one `N = 28` trial left
`38,325,439` common zeros.

The reverse direction fixed a random `F₃` Pfaffian and asked for a degree-`d`
binary polynomial equal to 1 on every nonzero zero of that Pfaffian. The
linear systems were inconsistent in every recorded trial, including degree 3
at `N = 28`.

## Replay

```
python3 -B experiments/wave30e_pfaffian/verify.py
```

The checker reprints the seed witnesses, rebuilds each kernel certificate,
and rejects a tampered seed and a tampered kernel.
