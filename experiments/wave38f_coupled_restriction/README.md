# Wave 38F: coupled `(q, F)` adaptive-restriction potential

This wave tests a joint restriction potential that tracks both
`deg(q|_ρ)` and collapse of `P = 1 - F²` on `Z(q) \ {0}`. The target was a
uniform bound `N ≤ C · α^d` with `α < 2`, or `d = ω(log N)`.

Replay:

```
bash experiments/wave38f_coupled_restriction/run_all.sh
```

The independent verifier prints `VERIFIED`, `MUSE_3_GATES_OK`,
`BASE_CRUSHED no`, and `TAMPER_REJECTED`. Each script is capped at three
minutes.

## Verdict

The coupled potential does not beat base 2. No bound `N ≤ C · α^d` with
`α < 2` is proved, and `d = ω(log N)` is not proved. The unrestricted
ceiling on `main` remains the flat-weight bound with leading term
`(4/3) d 2^d`. No Lean module is added.

## Potential

On an origin-preserving coordinate restriction `ρ`,

```
Φ(q, F) = 2^{deg(q|_ρ)} · (deg(P|_ρ) + 1).
```

A degree drop of `q` by one halves the first factor. The second factor
records the `F_3` degree of the collapsed separator. Coordinate
restrictions do not raise `F_3` degree. Arbitrary `F_2` linear
reparametrizations can raise it, so `deg(F)` and `deg(P)` are scored only
after coordinate restrictions.

On the linear, two-block, and symmetric-cubic witnesses, every
coordinate restriction `x_i = 0` leaves both degrees unchanged, and the
restricted pair remains weak-OR. The observed ratio is `Φ_new / Φ = 1`.

| pair | `N` | `d` | `deg q` | `deg P` | best one-bit ratio | degree drops |
|---|---:|---:|---:|---:|---:|---:|
| linear parity | 5 | 1 | 1 | 2 | 1.00 | 0 |
| two-block | 10 | 2 | 2 | 4 | 1.00 | 0 |
| `e_1+e_2+e_3` | 12 | 3 | 3 | 6 | 1.00 | 0 |

For the two-block witness, the least number of coordinates that must be
set to `0` before `deg(q)` drops is `5`. The remaining length is `5`, and
`10/5 = 2`.

## Affine collapse

A degree-1 affine slice is a hyperplane through the origin. A degree-2
affine slice is a codimension-2 linear flat.

| instance | vanishing hyperplanes | `F² = 1` forced on the slice |
|---|---:|---|
| linear `N=5` | 1 | yes, on all 15 nonzero points |
| two-block `N=10` | 0 | no hyperplane collapse |
| cubic `N=12` | 0 | no hyperplane collapse |
| random cubic/quartic `N=10,12` | 0 | no hyperplane collapse |
| cubic `N=27`, 24 samples plus coordinates | 0 | no hyperplane collapse |

On the unique linear vanishing hyperplane, `q` collapses and `F² = 1`
off the origin. Reparametrizing that hyperplane by free Boolean
coordinates raises `deg_{F_3}(F)` from `1` to `4`. The linear ceiling
`N ≤ 6d+1` already covers this case.

The two-block zero set is the codimension-2 flat on which both block
parities vanish. Exactly three codimension-2 flats make `q` vanish, and
on each of them `F² = 1` at all `255` nonzero points. The slice has
dimension `8`, while `2d = 4`. That comparison does not give a
Chevalley–Warning contradiction: the domain is the Boolean cube, not
`F_3^8`, and the ambient origin degree of `Z(q)` is exactly `4`.
Alon–Füredi and Schwartz–Zippel likewise see a degree-`4` separator with
`121` nonzeros on a `1024`-point cube, which is compatible with
`2^{N-2d} = 64`.

On the symmetric cubic at `N=12`, all `66` coordinate codimension-2
slices and `4000` sampled linear pairs leave `q` non-vanishing.
Coordinate slices `x_i = 1` of the two-block witness also leave `q`
non-vanishing.

## Derivative ratios

For linear parity, every direction with `q(a) ≠ 0` has `D_a q`
identically `1`, so the derivative zero set is empty.

For the two-block witness, directions of weight at most `2` with
`q(a) ≠ 0`, together with the all-ones direction, have translated
derivative origin degree at least `5`, against origin degree `4`. The
ratio `5/4` is below `2` on this sample. That local ratio is not a
uniform recurrence: the proved design induction still replaces a
separator `P` by `P(x)P(x+a)` and doubles the degree budget. Wave 33C
already recorded that naive derivative descent stays at branching
factor `2`.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A. Degree 1 | Linear pair at `N=5 ≤ 6·1+1`, origin degree `2`; weight `6` fails | pass |
| B. BBR at `N = Θ(d²)` | Pairs at `N=4,9,16` with `K ≤ 2d`; witnesses `N=10,27,36` with `deg(P) ≤ 2d` | pass |
| C. Random `q` | Random cubics at `N=10` have origin degree `5`; structured cubic at `N=12` has origin degree `3`; random cubic at `N=12` still admits a degree-`6` separator | pass |

Gate C records that random `q` is harder than the biased full-support
seeds, matching the Wave 32A obstruction. It does not produce a smaller
exponential base.

## Not claimed

No bound `N ≤ C · α^d` with `α < 2`. No bound `2^{o(d)}`. No proof that
`d = ω(log N)`. No new `N_max` record. The witnesses `N=10,27,36` remain
compatible with the base-2 ceiling.
