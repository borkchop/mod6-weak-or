# Wave 41D: N = 37, d = 4 and N = 54, d = 5

Verdict: **NO CAPTURE**.

No verified weak-OR pair was found at degree 4 on 37 points, or at
degree 5 on 54 points. The standing records remain the symmetric pairs

* `d = 4`, `N = 36`: `q = e1+e2+e3+e4`, `F = e2+e3+e4`;
* `d = 5`, `N = 53`: `q = e1+e2+e3+e4+e5`, `F = e1+e3+2 e4+e5`.

No Lean file was added.

## Search

`search.cpp` is an F-first engine on swap-block quotients. For each
candidate ternary polynomial `F` of degree at most `d`, it solves the
`F_2` system `q = 1` on `Z(F) \ {0}` by incremental bitset
row-echelon, adjoining newly forced zeros from high weight downward.
A leaf is accepted only after the zero set and the pair are rebuilt
from the coefficient vectors.

The campaign decides these families completely:

| family | target | profiles | result |
|---|---|---:|---|
| two-block | `d = 4`, `N = 37` | 18 | all UNSAT |
| two-block | `d = 5`, `N = 54` | 27 | all UNSAT |
| three-block | `d = 4`, `N = 37` | 114 | all UNSAT |
| three-block | `d = 5`, `N = 54` | 243 | all UNSAT |
| apex, core witness frozen | `d = 4`, `36+1` | 1 | UNSAT |
| apex, core witness frozen | `d = 5`, `53+1` | 1 | UNSAT |

The apex instances freeze the standing symmetric `F` on the core and
free every degree-`d` coupling to the new coordinate. The binary
partner is solved on the two-block quotient, so the UNSAT verdict
covers every apex coupling of that degree.

These are exclusions of block-symmetric families. They are not a proof
that no unrestricted pair exists at the target sizes.

## Calibration

The same engine recovers pairs at the standing sizes, including the
two-block profiles `(5,5)` at `d = 2`, `(18,18)` at `d = 4`, and
`(26,27)` at `d = 5`. Each stored witness is rechecked on the count
grid. The `(5,5)` witness is also rechecked on the full `2^10` cube.

## Replay

```
bash experiments/wave41d_n37_n54/run_all.sh
```

`verify.py` rebuilds every evaluation from binomial products, re-proves
the two-block cliffs with a separate Python search, and re-proves the
two-block and three-block cliffs with `verify_independent.cpp`. It prints

```
VERIFIED
TAMPER_REJECTED
BBR_SANITY_OK
NO_CAPTURE
```
