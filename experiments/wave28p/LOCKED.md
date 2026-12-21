# Wave 28P locked verdict

Searches are stopped. This file records only results that finished.

## Target

No `bad = 0` witness was captured at degree `3` on `N ≥ 28` or degree
`4` on `N ≥ 37`. No `o(√N)` family was produced. The BBR `O(√N)`
upper bound is unchanged.

## Completed negative verdicts

* Direct `Z/6Z` and CRT pairs are equivalent. Leading terms cannot
  cancel in `H = 3q + 2F`. Hensel lifts through `Z/36Z` do not change
  values modulo `6`.
* Symmetric ceilings: degree `3` stops at `N = 27`; degree `4` stops
  at `N = 36`.
* Degree `3`, `N = 28`: all `14` two-block, `65` three-block and
  `169` four-block splits are UNSAT.
* Degree `4`, `N = 37`: all `18` two-block and `114` three-block
  splits are UNSAT. Eight selected four-block splits are UNSAT.
* Integer two-block cubics with coefficients in `{-1,…,4}` reach
  `N = 27` and miss `N = 28`.
* Weighted linear products stop at `N = 5`.

## Incomplete searches

Unrestricted CEGAR at degree `3`, `N = 28` and cyclic CEGAR timed
out. Those questions remain open. Timeout is not an UNSAT certificate.

## Control witnesses

The locked witnesses in `witnesses_locked.json` are controls at or
below the known ceilings, not records past the target sizes.
`verify.py` rechecks them with no search.
