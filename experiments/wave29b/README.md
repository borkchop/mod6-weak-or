# Wave 29B: matching-vector / S-decoding bridge into mod-6 weak-OR

**Verdict: NO CAPTURE.**

This run tried to turn the verified `Z/6Z` matching-vector families of size
`116` in dimension `6` and size `6188` in dimension `16` into non-symmetric
mod-6 weak-OR pairs, using CRT splits, S-decoding, bilinear lifts, and
block compositions. No pair beat the standing finite ceilings

| degree | standing N | target |
| ---: | ---: | ---: |
| 4 | 36 | 37 |
| 5 | 53 | 54 |
| 6 | 66 | 67 |
| 7 | 77 | 78 |

and no family of degree `o(sqrt N)` appeared.

## Why the reverse Grolmusz map does not apply

A degree-`r` weak-OR polynomial on `n` Boolean variables produces, by the
Grolmusz construction, a matching-vector family of size `2^n` in dimension
`sum_{k<=r} binom(n,k)`. The recorded families have sizes `116` and `6188`,
neither a power of two. A degree-4 pair on 37 variables would need
matching-vector dimension `74518`, against the available dimensions `6` and
`16`. S-decoding is a univariate selector over a field containing a
primitive sixth root of unity; expanding `gamma^{linear form}` on the
Boolean cube has degree equal to the support size, which is linear in `N`.

## What was searched

- CRT-linear, matching-quadratic, weighted-parity, product-of-linears, and
  bilinear-lift maps from the `m=6` and `m=16` families, checked on the full
  Boolean cube. Every map left a nonempty common zero.
- Exhaustive symmetric coefficient scans at `d=4 N=37`, `d=5 N=54`,
  `d=6 N=67`, and `d=7 N=78`: zero hits.
- Exhaustive two-block search at `d=4 N=37` for every partition: zero hits.
  The same exact engine rediscovers two-block pairs at the standing
  `d=4 N=36` and `d=5 N=53` sizes.
- Exact one-block-extension searches: `d=5 (1,53)` and `(2,52)`,
  `d=6 (1,66)`, `d=7 (1,77)`: zero hits.
- Random two-block trials and three-block probes with block sizes drawn
  from the matching-vector dimensions: zero hits.

The Barrington–Beigel–Rudich / Bhowmick–Lovett constructions remain
`Theta(sqrt N)`. Nested CRT trees, quadratic `q`, and the previously
recorded dead `d=3 N=28` routes were not reopened.

## Replay

```bash
cd experiments/wave29b
make
./bridge
./bridge2
python3 -B verify.py
./verify_cpp
```

`verify.py` and `verify_cpp` are independent of the searchers. Each
recomputes binomial evaluations, exact degrees, origin vanishing, and the
absence of nonempty common zeros, then rejects a one-coefficient tamper.

Expected checker tail:

```
VERIFIED 7/7
TAMPER_REJECTED 7/7
BBR_SANITY_OK
CAPTURES 0
NO_CAPTURE
```

No Lean file was added.
