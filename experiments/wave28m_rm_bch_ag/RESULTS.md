# Wave 28M: RM / BCH / AG zero-set attack

Status: stopped at the wall-clock cap. No target witness was captured.

Target: a non-symmetric mod-6 weak-OR pair with `bad = 0` at `d = 3`, `N >= 28`, or at `d = 4`, `N >= 37`. The symmetric ceilings are `N = 27` and `N = 36`.

## Completed positive checks

These pairs have `bad = 0`. None of them beats the target thresholds.

| family | d | N | note |
|---|---:|---:|---|
| symmetric | 3 | 27 | `q = e1+e2+e3`, `F = 2 e2 + e3` |
| symmetric | 4 | 36 | `q = e1+e2+e3+e4`, `F = e2+e3+e4` |
| two-block | 3 | 27 | blocks `(1, 26)` |
| two-block | 4 | 36 | blocks `(1, 35)` |
| AGL(1,N)-invariant | 3 | 7, 11, 13, 17, 19, 23 | below the symmetric ceiling |

`verify.py` rechecks these witnesses, rejects tampered copies, and checks the BBR ceiling gates.

## Completed negative checks

* Two-block complete scan: `d = 3` misses `N = 28, 29, 30`; `d = 4` misses `N = 37, 38`.
* Three-block CaDiCaL scan: every shape is UNSAT for `d = 3`, `N = 28` (65 shapes) and for `d = 4`, `N = 37` (114 shapes).
* Four-block CaDiCaL scan: 12 selected shapes are UNSAT for `d = 3`, `N = 28`. This is not a complete four-block census.
* Symmetric one-bit extensions of every degree-`d` symmetric base pair fail at `d = 3`, `N = 28` and `d = 4`, `N = 37`.
* Code-weight scans of identity, BCH, and Reed-Muller prefixes at `d = 3`, `N = 28` found no covering weight spectrum in the completed portion of the scan.

## Rejected construction

The even-weight code pullback `q = e2+e4`, `F = e2+e3+e4` has `bad = 0` as a function of the even codeword weight, but the ternary degree in the message bits grows with `N`. Measured `F_3` degrees: `4, 5, 6, 6, 6, 6, 10, 11, 12` for message lengths `4` through `12`. It is not a degree-4 pair.

## Incomplete at the cap

* AGL(1,29) invariant scan for `d = 3` was stopped at 12.5 percent. It is not a result.
* AGL(1,31) was not started.
* Four-block census for `d = 4`, `N = 37` was not started.

## Verdict

No explicit non-symmetric `bad = 0` witness was captured at `d = 3`, `N >= 28` or at `d = 4`, `N >= 37`. The BBR `O(sqrt N)` exponent is unchanged by this wave.
