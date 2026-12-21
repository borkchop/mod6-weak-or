# Wave 28L: flat-weight ceiling versus the design ceiling

The direct-sum, block-restriction and directional-derivative attack on
PR #99 does not produce a recursion `N(d) ≤ f(d) N(d-1)` with growth
strictly below `2^d`. A coordinate restriction preserves weak-OR and
does not drop degree. A directional derivative drops `deg q` by one,
but the repaired separator `f(x) f(x+h)` still grows, and the
intersection of zero sets does not yield a smaller weak-OR instance.
Direct sum of known pairs is a construction, not a lower bound: two
copies of the `N = 10` degree-2 pair give a degree-4 pair on 20 points
when the ternary factors are combined by sums of squares.

The existing hyperplane-gate bound `Design.flat_weakOR` does give a
strictly smaller universal ceiling than the design ceiling
`N ≤ d · (2^{d+1} + 1)` for every `d ≥ 2`.

```
N ≤ flatCeiling d < d · (2^{d+1} + 1)
```

| `d` | design ceiling | flat ceiling |
|---:|---:|---:|
| 2 | 18 | 14 |
| 3 | 51 | 36 |
| 4 | 132 | 91 |
| 5 | 325 | 221 |

The flat ceiling is still at least `2^d`, so this is not a proof of
`ω(log N)`.

Sanity checks:

* degree 1, `N = 5`: parity with partner `w^2` is a weak-OR pair, and
  the sharp linear bound is `N ≤ 5`.
* degree 2, `N = 10`: `q = OR(par_A, par_B)`, `F = w_A^2 + w_B^2` on
  two blocks of size 5. This is below `flatCeiling 2 = 14`.
* degree 3, `N = 27`: `q = e_1+e_2+e_3`, `F = e_2+2 e_3`. This is
  below `flatCeiling 3 = 36`. Weight 28 fails.

Replay:

```
python3 experiments/wave28l_flat_ceiling/verify.py
```

The Lean module is `Mod6WeakOR/Wave28lFlatCeiling.lean`.
