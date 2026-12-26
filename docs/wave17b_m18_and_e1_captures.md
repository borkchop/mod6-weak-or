# Wave 17B: M = 18 cyclic extensions and elementary weak-OR pairs

Verified by `scripts/verify_wave17b.py` against `data/wave17b/witnesses.json`.
Every code below was rebuilt from its generator and checked by enumerating
the message space. Every symmetric pair was checked on every weight
`1..N`. The degree-4 obstruction was re-proved by Gaussian elimination.

## New verified records

### Weak-OR pairs with `N/d > 3.5`

Wave 13F's best ratios with a degree-1 ternary partner were `14/4 = 3.5`
for `q = e1+e4` and `17/5 = 3.4` for `q = e1+e4+e5`. Raising the ternary
degree to 3 or 4 crosses `3.5` by a wide margin. Each row is a symmetric
pair, so the common-zero check on weights is exhaustive.

| q | F over F3 | d | K | N | N/d | N/(d·K) | fails at |
|---|---|---:|---:|---:|---:|---:|---:|
| e1 | e1+e3 | 1 | 3 | 13 | 13.000 | 4.333 | 14 |
| e1 | e1+2e3+2e4 | 1 | 4 | 15 | 15.000 | 3.750 | 16 |
| e2 | e1 | 2 | 1 | 8 | 4.000 | 4.000 | 9 |
| e1+e2+e3 | e1 | 3 | 1 | 11 | 3.667 | 3.667 | 12 |
| e1+e2+e3+e4 | e3 | 4 | 3 | **28** | **7.000** | **2.333** | 29 |
| e1+e2+e3+e4 | e2+e3+e4 | 4 | 4 | **36** | **9.000** | **2.250** | 37 |
| e1+…+e5 | e3 | 5 | 3 | **37** | **7.400** | **2.467** | 38 |
| e1+…+e5 | e2+e3+e4 | 5 | 4 | **45** | **9.000** | **2.250** | 46 |
| e1+…+e6 | e3 | 6 | 3 | 46 | 7.667 | 2.556 | 47 |
| e1+…+e7 | e3 | 7 | 3 | 55 | 7.857 | 2.619 | 56 |
| e2+…+e8 | 2e1+2e2+2e3+e4 | 8 | 4 | 64 | 8.000 | 2.000 | 65 |
| e1+e2+e4+…+e10 | e1+e2+e3+2e4 | 10 | 4 | 82 | 8.200 | 2.050 | 83 |
| e1+e2+e3+e4+e6+…+e12 | e1+e2+e3+2e4 | 12 | 4 | 100 | 8.333 | 2.083 | 101 |

The degree-4 pair `(e1+e2+e3+e4, e3)` on 28 points has `N/d = 7` and
`N/(d·K) = 2.333`. Both beat the mission thresholds `N/d > 3.5` and
`N/(d·K) > 1.75`.

### M = 18 codes

| N | previous s | new s | s/N | construction |
|---:|---:|---:|---:|---|
| 21 | 44 | **42** | 2.000 | puncture cyclic `[42,20]`, generator `0x7776c7`, then one identity column |
| 23 | — | **46** | 2.000 | puncture cyclic `[46,22]`, generator `0x1104155`, then one identity column |
| 24 | — | **56** | 2.333 | cyclic `[56,24]`, generator `0x101010001` |
| 25 | — | **57** | 2.280 | that `[56,24]` plus one identity column |

The punctured `[41,20]` and `[45,22]` codes have weights
`{7,8,11,12,15,16,19,20,23,24,27,28,31,32}`. Weight 16 forbids a second
identity column, and weight 16+1 is harmless, so exactly one identity
column may be added. The `[56,24]` code has every nonzero weight in
`{4,8,12,16,20,24,28,32}`, and the same one-column extension applies.

All four lengths satisfy `s ≤ 2.5 N`.

### M = 36

`I_27 ⊕ S_9` has length 538. Puncturing the simplex on the four columns
`{60, 87, 443, 492}` leaves a `[507,9]` code whose nonzero weights are
`{253,254,255,256}`. Adding 27 identity columns gives a `[534,36]` code
with no weight divisible by 36.

**`f_36(36) ≤ 534`.**

## What did not improve

- `f_18(18) ≤ 39`, `f_18(19) ≤ 40`, `f_18(20) ≤ 41`, and `f_18(22) ≤ 45`
  were not beaten. Double punctures of the Wave 13F parents did not
  produce a shorter code at those dimensions.
- No degree-`≤ 4` binary `q` pairs with `F = e1` on 15 points. The same
  exhaustive search rules out every symmetric ternary `F` of degree at
  most 2, at both `N = 15` and `N = 16`. So the `d = 4`, `K = 1` pair
  stays at `N = 14`, and the `d = 5`, `K = 1` pair stays at `N = 17`.
- A cyclic search through length 63, Reed–Muller codes of length at most
  64, and codimension-2 parity-check codes of length 38 through 48 did
  not produce an `M = 36` code of dimension 36 shorter than 534. The
  length-534 code is above 100.

## Reproduce

```
python3 scripts/verify_wave17b.py
```

The verifier prints `VERIFIED X/X` and `TAMPER_REJECTED`.
