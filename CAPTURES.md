# Verified matching-vector captures

This ledger lists only tamper-checked `Z/6Z` matching-vector captures and the Lean theorems that certify the constructions. A family of size `L` in dimension `m` is a pair of lists in `(Z/6Z)^m` with diagonal inner product `0` and every off-diagonal inner product nonzero.

Reproduce the Wave 15B check with:

```bash
python3 scripts/verify_wave15b.py
```

The verifier printed `TABLE_RECHECK_OK 59/59`, `VERIFIED 10/10`, and `TAMPER_REJECTED 10/10`.

## Wave 15B square-orbit families

Explicit witnesses are stored in `data/wave15b_witnesses.json`. Each row was checked on all `L^2` inner products.

| m | L | classic Grolmusz | elementary shell |
|---:|---:|---:|---:|
| 6 | 50 | 5 | 21 |
| 7 | 90 | 6 | 36 |
| 8 | 147 | 7 | 63 |
| 9 | 238 | 8 | 112 |
| 10 | 378 | 9 | 198 |
| 11 | 570 | 10 | 342 |
| 12 | 825 | 11 | 572 |
| 13 | 1155 | 12 | 924 |
| 14 | 1573 | 13 | 1443 |

For `m = 6, 7, 8` the orbit uses patterns `(4,4,3)` and `(5,4)`. For `m = 9..14` it uses `(5,1,1)` and `(1,1,1,1)`. Every listed size beats both baselines.

Lean certificates live in `Mod6WeakOR/MatchingVector/`:

* `MVFamilyZ6` — the matching-vector predicate.
* `squareOrbitFamily` — the algebraic lift `u = (1, -w)`, `v = (‖w‖², w)`.
* `safe_443`, `safe_54`, `safe_443_54`, `safe_511`, `safe_1111`, `safe_511_1111` — the pattern pairs above have nonzero lifted inner products.
* `orbitSize443_values`, `orbitSize911_values`, `wave15b_beats_baselines`, `wave15b_headline` — the sizes and the baseline comparisons.

## CRT tensor-product lift

The naive Kronecker product of two `0`-diagonal families is not a matching-vector family. The square gadget

`a² + b² + 3 a² b²`

vanishes on `Z/6Z` exactly when both inputs vanish. `tensor_product_lift` turns an `(m1, M1)` family and an `(m2, M2)` family into a family of size `M1 * M2` in dimension `m1² + m2² + m1² m2²`.

`crt_rank_compress` embeds a family into dimension `max r2 r3` when its mod-2 projection is supported on `r2` coordinates and its mod-3 projection is supported on `r3` coordinates. `crt_rank_compress_of_dual` is the same statement after an invertible dual change of coordinates.

The arithmetic identity for a product of sizes `87` and `196`, compressed at ranks `48` and `48`, is `tensor_product_lift_blitz_size` and `local_blitz_product_arith`: `87 * 196 = 17052` and `max 48 48 = 48`. Those two base sizes are not stored as witnesses on this branch, so they are not listed as rechecked captures here.

## Build

```bash
lake build
```

The matching-vector modules contain no `sorry`.
