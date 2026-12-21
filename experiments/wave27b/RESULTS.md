# Wave 27B results (locked)

Search stopped at the wall-clock cap. No `bad = 0` capture. No Lean formalization.

Independent checker: `g++ -O3 -std=c++17 scripts/verify_wave27b.cpp -o /tmp/verify_wave27b && /tmp/verify_wave27b`.

## Verdict

**NO CAPTURE.** Neither a non-symmetric `bad = 0` pair at `d = 3`, `N >= 28` or `d = 4`, `N >= 37`, nor an `o(sqrt N)` family.

Family 1 (`q1(x) + x0 * q2(y)`) was dropped after the live instruction that it is UNSAT at `d = 3`, `N = 28`. The earlier local scan of that family had already found no `bad = 0` pair; the smallest recorded 2-block count was `2925` at `N = 28`. That scan is not a proof of UNSAT.

## Trace forms

Field models, checked irreducible:

| n | polynomial |
|---:|---|
| 28 | `x^28 + x^3 + 1` |
| 29 | `x^29 + x^2 + 1` |
| 32 | `x^32 + x^7 + x^5 + x^3 + x^2 + x + 1` |
| 37 | `x^37 + x^5 + x^4 + x^3 + x^2 + x + 1` |

Boolean degrees on restrictions: `Tr(z^7)` has degree 3 and `Tr(z^15)` has degree 4.

### Confirmed kill

`Tr(z^7)` on `F_{2^28}`, restricted to coordinates `0..12`:

- restricted ANF degree `3`
- `4128` zeros on the `13`-cube
- no `F_3` origin separator of degree `<= 6`
- a degree-`7` separator does exist on that restriction

Hence the unrestricted origin degree of `Z(Tr(z^7))` at `N = 28` is at least `7`. A degree-`3` weak-OR partner would make `1 - F^2` a separator of degree at most `6`. **No degree-`3` partner exists.** The independent checker confirmed this and printed
`TR7_N28_ORIGIN_KILL_CONFIRMED`, `VERIFIED 2/2`, and `TAMPER_REJECTED 3/3`.

The same restriction argument kills every `N > 28` extension that still contains those `28` coordinates of this fixed Boolean function. Trace functions on larger fields are different functions and are not covered by this one certificate.

### Search-log kills, not independently rechecked

`trace_origin` printed kills before the process was stopped:

- `Tr(z^11)` and `Tr(z^13)` at `N = 28`
- `Tr(z^7)` at `N = 29` and `N = 32`

Those lines are **unverified**. They are not used as confirmed kills.

### Still open at the cap

- `Tr(z^15)` at `N = 37`, `d = 4`: `13`-bit restrictions still admitted degree-`8` separators in the trials that finished. No origin-degree kill.
- Structured `F_3` partner search for traces did not finish inside the earlier trace-scan cap.
- Combinations `Tr(z^7 + z^3 + z)` were not reached before the stop.

## Nested and nonlinear gadgets

Family 1 / linear coupled scan, completed:

| d | N | min recorded bad | note |
|---:|---:|---:|---|
| 3 | 28 | 2925 | 2-block coupled, `n=27`, `m=1` |
| 3 | 29 | 13934700 | 2-block |
| 3 | 30 | 41798250 | 2-block |
| 3 | 31 | 103217985 | 2-block |
| 3 | 32 | 255974940 | 2-block |
| 4 | 38 | 5066625192 | 2-block |
| 4 | 43 | 643482012972 | 2-block |

The printed `d = 4`, `N = 37` value `bad = 1` is not a real minimum. It came from a placeholder count of the literal gadget, which has an explicit common zero at `(x, y) = (0, 1)`.

Symmetric origin isolation holds for `m <= 6` at `d = 3` and `m <= 7` at `d = 4`. No symmetric isolator exists at the next width. The degree obstruction `m <= 2d` remains necessary, because the `x = 0` slice forces an origin isolator on the `y` block whenever the coupling vanishes at `x = 0`.

One-level nesting is therefore capped by `N <= N_max(d) + 2d`, hence `N/d^2 = O(1)` if the inner record stays `O(d^2)`. That cap does not improve the `O(sqrt N)` exponent.

The higher-degree nonlinear scanner was written and **not run** before the stop. No nonlinear `bad` counts are claimed.

## Captures

`CAPTURES 0`.
