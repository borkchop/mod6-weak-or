# Wave 28E locked results

Verdict: **no capture**. The Barrington–Beigel–Rudich `O(sqrt N)` exponent is unchanged. No non-symmetric `bad = 0` witness was found at `d = 3`, `N >= 28` or at `d = 4`, `N >= 37`. No family beat the `0.8165 sqrt(N)` leading constant.

Searches were stopped at the wall-clock cap. Incomplete F-first solves at `N = 28` are not results.

## Symmetric ceilings

Exact enumeration of symmetric degree-`d` pairs, both sides degree at most `d`:

| d | N_sym | first failure |
|---:|---:|---:|
| 1 | 5 | 6 |
| 2 | 8 | 9 |
| 3 | 27 | 28 |
| 4 | 36 | 37 |
| 5 | 53 | 54 |
| 6 | 62 | 63 |
| 7 | 71 | 72 |
| 8 | 80 | 81 |

The `d = 3` seed is `q = e1+e2+e3`, `F = 2 e2 + e3`. On all `2^27` inputs it has `bad = 0`. The same coefficients at `N = 28` fail on exactly one weight, the all-ones weight `28`. The `d = 4` seed `q = e1+e2+e3+e4`, `F = e2+e3+e4` has `bad = 0` at `N = 36` and fails only at weight `37`.

## Completed negative searches

- Two-block degree `<= 3` pairs at `N = 28`: every split `1+27` through `14+14` is UNSAT. `TWO_BLOCK_HITS 0`.
- Two-block degree `<= 4` pairs at `N = 37`: every split `1+36` through `18+19` is UNSAT for a two-block binary partner of any two-block ternary `F`. `TWO_BLOCK_FFIRST_HITS 0`.
- Sample screen at `N = 28`, degree `3`, 4000 random inputs per pair: plateaued bent-plus-cubic forms, Maiorana–McFarland cubics, cyclic cubics, and 7-bit trace/Dickson block forms, each paired with symmetric, cyclic, or lifted `F3` partners. `survivors_after_sample = 0`. This screen is not an UNSAT proof for those families.
- Quadratic binary `q` is unavailable at these targets: the repository theorem `quadratic_origin` forces origin-separator degree at least `floor(N/3)`, hence at least `9` at `N = 28` and at least `12` at `N = 37`, above `2d` for `d = 3` and `d = 4`.

## Not completed

The unrestricted F-first solver recovered the known `N = 27` partner (`rank = 3303`, `bad = 0`) and did not finish the `N = 28` catalogue. That unfinished run is not an exclusion.

## Replay

```
gcc -O3 -fopenmp -std=c11 -o /tmp/wave28e_verify experiments/wave28e/verify.c
/tmp/wave28e_verify
```
