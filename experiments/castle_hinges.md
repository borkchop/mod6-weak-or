# Castle hinges: shift gain and cubic integrability

Exact `F₃` checks. No Lean proof depends on these scripts.

```
python3 -B -u experiments/shift_gain_scaling.py
python3 -B -u experiments/cubic_integrability.py
```

## Hinge 1 — gain `δ(m, r)` as multiplicity `m → ∞`

A polar column repeated `m` times, on a core of dimension `d = 2r`, is

```
Q(x, z) = q₀(x + v · parity(z)) + ε · parity(z),    N = d + m.
```

The four-parity ceiling is `U(N) = ⌊(N+5)/2⌋`. The gate budget is
`B(N) = N - 2⌊N/4⌋`. The class-adapted gain below the ceiling is `U(N) - D`.

### Hot column, no twist (`ε = 0`, `q₀(v) = 1`)

Codex witness `v = 0b011100`, frontier of Walsh caps `(2,5)` and `(4,3)`.

| m | N | D | B | U | U−D | D−B |
|---|---|---|---|---|-----|-----|
| 1 | 7 | 4 | 5 | 6 | 2 | −1 |
| 2 | 8 | 5 | 4 | 6 | 1 | +1 |
| 3 | 9 | 5 | 5 | 7 | 2 | 0 |
| 4 | 10 | 6 | 6 | 7 | 1 | 0 |

For every `m = 1..64`, `D = ⌊N/2⌋ + 1`. So `U − D ∈ {1,2}` and `D − B ∈ {−1,0,1}`.
The derivative is costly (`D = B + 1`) exactly when `4 ∣ N`.
The gain against a gate that ignores the class is `⌊(m−1)/2⌋ → ∞`, but that
baseline is not the four-parity ceiling: the ceiling already splits the fiber,
and the further gain does not grow with `m`.

87 further hot rank-6 pairs (standard forms and 25 random full-rank sextics,
three hot columns each) and 16 hot rank-8 pairs give the same shape:
`U − D ∈ {2,3}`, `D − ⌊N/2⌋ ∈ {0,1}`, and `U − D` does not increase from the
smallest `m` to `m = 32` (rank 6) or `m = 16` (rank 8).

Partial twists that leave an untwisted rest stay near `⌊N/2⌋`.
A twist of weight 1 with rest 2 has `N = 9`, `D = 5`. A twist of weight 3
with rest 1 has `N = 10`, `D = 4`.

### Foldable column

* Cold: `ε = 0` and `q₀(v) = 0`.
* Hot with the full parity twist: `ε = 1` and `q₀(v) = 1`.

The core origin indicator is a gate of degree `d` for every `m`.
Dense checks: the standard hyperbolic sextic has `D = 3` (cold) and `D = 4`
(hot + twist) at `m = 1,2,4`, while `U − D` grows (`3,3,4` cold and `2,2,3`
twisted). Four standard sextics were checked densely at `m = 1,2,3`.

### Verdict

**NO-GO** for hot untwisted columns: `δ(m,3) ≤ 5` for every `m`, and the
witness realizes only `{1,2}`. Multiplicity does not climb past the
four-parity ceiling.

**GO** for foldable columns: the degree stays `≤ d` as `m → ∞`, and one
active derivative of that shape gives the weak-OR bound `N ≤ 4k + d + 1`.

## Hinge 2 — integrating the witness into a cubic

`q = x₆ · (Q + 1)` on `N = 6 + m` bits, shift `a = e₆ + e₇` (`m ≥ 2`).

| N | ε | `q(a)` | active points | worst active polar rank | zero-subspace dim of this `q` |
|---|---|--------|---------------|-------------------------|-------------------------------|
| 8 | 0 | 1 | 56 | 6 | 7 |
| 9 | 0 | 1 | 112 | 6 | 8 |
| 10 | 0 | 1 | 224 | 6 | 9 |
| 11 | 0 | 1 | 448 | 6 | — |
| 12 | 0 | 1 | 896 | 6 | — |

The derivative at `a` is exactly `Q`, and no active derivative has polar
rank above 6. The same holds for the pure pullback at `N = 8`: the affine
space of cubics with that derivative has `2⁶⁴` elements, and 17 random
rank-feasible samples have largest linear zero subspace of dimension 3 or 4.

A function `F₂ᵐ → F₃` of degree `≤ 2` that vanishes only at the origin
exists for `m ≤ 4` (114 solutions at `m = 4`) and for no `m ∈ {5,6,7}`.
The canonical cubic vanishes on the hyperplane `x₆ = 0`, of dimension
`N − 1 ≥ 7`, so it has no weak-OR partner of degree `≤ 2`. Two further
rank-feasible cubics at `N = 8` (123 and 127 nonzero zeros) were searched
exhaustively in the degree-`≤ 2` coefficient space and have no partner
either; a third search stopped at the node limit `5·10⁶` without finding one.
Degree 1 is impossible whenever a zero subspace has dimension `≥ 3`, which
held for every rank-feasible sample.

### Verdict

**The costly quadratic does integrate** into a normalized cubic whose active
derivatives all have polar rank `≤ 6`. Polar rank is not the obstruction.

**The weak-OR partner is the obstruction.** The canonical integral factors
through `x₆` and forces partner degree at least `⌈(N−1)/2⌉`, above both
`k = 2` and `k ≤ ⌊N/8⌋` for every `N ≥ 8`.
