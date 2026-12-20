# Strike 4 — non-subcube zero-forcing sets

Tardos–Barrington gets `Ω(log N)` by finding a large coordinate subcube inside
`Z(q)` and then using the `F₃` origin-indicator bound on that cube: a cube of
dimension `m` forces partner degree `d₃ ≥ ⌈m/2⌉`. This strike asks whether a
smaller or non-subcube set `S ⊆ Z(q)` still forces every low-degree ternary
partner to vanish.

Conventions, all with value `0` at the origin:

* `o(S)` is the least `F₃`-degree of a polynomial that is `1` at `0` and `0` on
  `S \ {0}`.
* `d₃(S)` is the least `F₃`-degree of a polynomial that is nonzero on
  `S \ {0}`. This is the weak-OR partner degree. Always `⌈o(S)/2⌉ ≤ d₃(S) ≤ o(S)`.
* `coord_cube(S)` is the largest coordinate subcube through `0` contained in `S`.

A coordinate cube of dimension `m` forces `o ≥ m` and `d₃ ≥ ⌈m/2⌉`. A general
linear subspace does **not**: the even-weight hyperplane has dimension `N-1`,
coordinate-cube dimension `0`, and `o = ⌊N/2⌋` for every `N = 2..7` in the table.

## Replay

Each script sets `alarm(180)`.

```sh
python3 -B experiments/strike4_zero_forcing/run_strike4.py
python3 -B experiments/strike4_zero_forcing/run_r6.py
python3 -B experiments/strike4_zero_forcing/verify.py
```

`verify.py` rebuilds every zero set, recomputes `o` by independent `F₃`
elimination, checks separators, duals, partners, and coordinate cubes, and
re-exhausts degree `2` on the three records whose partner lower bound exceeds
`⌈o/2⌉`. Tampered witnesses are the zero partner, the constant separator, and a
shifted dual. Result of the recorded run: `VERIFIED 36/36`, tamper rejected
`36/36`.

## Table

`d₃` is exact when `status = exact`. `incomplete` means the lower bound is
`⌈o/2⌉` or a finished exhaustion, and the upper bound is the best partner found,
at most `o`.

| family | N | \|Z\| | o | coord cube | d₃ | note |
|---|---:|---:|---:|---:|---|---|
| full cube | 1..6 | 2^N | N | N | ⌈N/2⌉ | baseline |
| even weights | 2..7 | 2^{N-1} | ⌊N/2⌋ | 0 | 1,1,1,1,2,2 | subspace dim N-1 is not an o-bound |
| weight slice w=2,4 | 6,8 | — | 1 | 0 | 1 | w ≢ 0 (mod 3) |
| weight slice w=3 | 6..9 | — | 3 | 0 | 2 | non-cube, forces degree 2 |
| weight slice w=6 | 9 | 85 | 3 | 0 | [2,3] | open upper end |
| ball weight ≤2 | 6..8 | — | 2 | 2 | 1 | cube already explains d₃ |
| Dickson hyperbolic r=2,3 | 4,6 | 10,36 | r | r | ⌈r/2⌉ | variety matches the cube |
| Dickson hyperbolic r=4 | 8 | 136 | 4 | 4 | **3** | variety beats the cube |
| Dickson + x₀, r=4 | 8 | 136 | 4 | 4 | **3** | same gap |
| Dickson r=5,6 | 10,12 | 528,2080 | r | r | [3,5], [3,6] | o equals the cube; d₃ open |
| elliptic r=2,3 | 4,6 | 6,28 | 2,3 | 1,2 | 1,2 | |
| elliptic r=4 | 8 | 120 | 4 | 3 | **3** | o and d₃ both beat the cube |
| block cubic, 2 triples | 6 | 50 | 4 | 4 | 2 | matches ⌈cube/2⌉ |
| block cubic, 3 triples | 9 | 364 | 6 | 6 | [3,6] | open |
| e1+e2+e3 | 8,10,12 | 72,256,992 | 2,2,3 | 0 | 1, 1, [2,3] | BBR cubic member |

Dickson hyperbolic form: `q = x₀x₁ + x₂x₃ + ⋯ + x_{2r-2}x_{2r-1}`. Its zero set
has size `2^{2r-1} + 2^{r-1}` and contains the coordinate cube on the even
indices, of dimension `r`.

## What the table decides

**Weight slices with `w ≢ 0 (mod 3)` are dead.** The linear form `|x| mod 3`
equals `w mod 3 ≠ 0` on the slice, so `d₃ = 1`. Such a slice cannot replace the
Tardos–Barrington cube.

**Origin degree and partner degree separate.** On `Z(e1+e2+e3)` at `N = 8` and
`N = 10`, the coordinate cube through `0` is empty and `o = 2`, but the weights
are `0,4,8` and `|x| mod 3` is a degree-1 partner. A set can force a separator
without forcing a weak-OR partner of comparable degree. The gap-closing
invariant is `d₃`, not `o`.

**Hyperbolic Dickson origin degree matches the cube.** For `r = 2..6`,
`o(Z(q_r)) = r`, equal to the isotropic coordinate cube already sitting inside
`Z(q_r)`. The extra `∼ 2^{2r-1}` zeros do not raise the separator degree on this
range. The known quadratic bound `o ≥ ⌊N/3⌋` is weaker than this cube.

**Partner degree can beat the cube.** For the cube of dimension `4`,
`d₃ = 2`. For Dickson rank `4`, degree `2` was exhausted independently and a
degree-3 partner was checked on every zero, so `d₃(Z(q_4)) = 3`. The same
exact value holds after adding the linear term `x₀`. Elliptic rank `4` has
coordinate cube only `3`, hence cube bound `d₃ ≥ 2`, while the variety has
`o = 4` and `d₃ = 3`.

**BBR is not ruled out.** `e1+e2+e3` is the degree-3 member of the
Barrington–Beigel–Rudich family. Its partner degree is `1` at `N = 8,10` and at
most `3` at `N = 12`. Nothing in this table excludes the symmetric calibration
`N = 2d(d+1)-1`.

## Verdict: UNKNOWN

Not a kill: at rank `4` the full quadratic zero variety forces partner degree
`3`, while its largest coordinate subcube forces only degree `2`. The
affine-subcube bottleneck is therefore not tight for `d₃`.

Not a win: on hyperbolic Dickson forms the origin degree stays equal to the
subcube dimension through `r = 6`, and the partner brackets at `r = 5,6` are
`[3,5]` and `[3,6]`. No tested non-subcube family yields a zero-forcing
threshold that stays large while the containing cube stays logarithmic. The
`+1` partner gap at rank `4` is not yet a better function of the ambient
degree.

## Next theorem

Prove or refute, for every hyperbolic Dickson rank `r ≥ 4`,

```
d₃(Z(q_r)) ≥ ⌈r/2⌉ + 1
```

and decide whether `o(Z(q_r)) = r` for all `r`. If `d₃(Z(q_r))` remains
`⌈r/2⌉ + O(1)`, the variety does not improve the Tardos–Barrington partner
threshold `r ≤ 2d`. If the gap grows with `r`, the next step is a
Chevalley–Warning or Nullstellensatz statement on the Dickson zero set itself,
with the rank-4 exhaustion as the base certificate.
