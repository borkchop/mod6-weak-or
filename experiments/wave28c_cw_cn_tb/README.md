# Wave 28C: Chevalley–Warning / Nullstellensatz amplification of the design ceiling

This wave tests whether `F_2` Chevalley–Warning zero counts, codimension-`k`
restrictions, and Alon–Füredi / Combinatorial Nullstellensatz bounds on
`Z(q)` push the unrestricted mod-6 weak-OR degree from `Ω(log N)` to
`ω(log N)`, or at least replace PR #99's ceiling
`N ≤ d · (2^{d+1} + 1)` by a bound of shape `o(d · 2^d)`.

Replay:

```
python3 experiments/wave28c_cw_cn_tb/verify.py
```

The script prints `VERIFIED`, `TAMPER_REJECTED`, `OMEGA_LOG_NOT_PROVED`,
and `PR99_CEILING_NOT_BEATEN`. It is capped at 180 seconds.

## Verdict

The amplification does not break Tardos–Barrington and does not beat the
PR #99 design ceiling for every `d ≥ 2`. No Lean module is added.

PR #99 already records the comparison
`d · (2^{d+1} + 1) < (d+1)(2^{d+1} − 1)` for `d ≥ 2`, and the quadratic
partner bound `N/3 ≤ 2d`. For unrestricted degree `d` the separator is
`1 − F²` of degree at most `2d`, and `Design.separator_bound` still pays a
factor `2` in the separator degree each time the binary degree drops by
one. That factor is the same exponential that produces `Ω(log N)`.

## Why the three proposed inputs do not close

**Ax–Katz / Chevalley–Warning.** A degree-`d` binary polynomial with
`q(0) = 0` has `|Z(q)|` divisible by `2^μ` with
`μ = ⌈N/d⌉ − 1`, hence `|Z(q)| ≥ 2^μ`. The verifier checks the congruence
on the `N = 10` pairs and on the symmetric pairs at `d = 2, 3, 4`. The
congruence holds, including on every coordinate restriction of codimension
at most `3` for the two `N = 10` witnesses. A valid weak-OR pair stays
valid on those restrictions, so the congruence never exhibits a zero that
the ternary partner fails to cover.

**Alon–Füredi on the ambient cube.** A nonzero function of degree at most
`K` has at least `2^{N−K}` nonzeros. A separator of `Z(q)` has at most
`2^N − |Z(q)| + 1` nonzeros. The two bounds collide only when
`|Z(q)| > 2^N − 2^{N−K} + 1`, i.e. when the zero set has density greater
than `1 − 2^{−K}`. Ax–Katz supplies density about `2^{N/d − N}`, far
smaller. On every recorded witness the Alon–Füredi minimum lies below the
separator nonzero upper bound, so the collision does not occur. The same
comparison on a coordinate face of dimension `m` forces degree greater
than `K` only when that face is almost entirely contained in `Z(q)`. A
nonvanishing degree-`d` restriction has at most `2^m − 2^{m−d}` zeros, and
for `K = 2d` this maximum is compatible with the Alon–Füredi threshold.
The face argument therefore collapses to the existing zero-face bound.

**Weight shells.** A Hamming shell is not a grid, so Combinatorial
Nullstellensatz does not apply to a shell by itself. On the symmetric
witnesses the zero shells are complete weight layers, and the partner is
nonzero on each such layer. That is the construction, not a degree lower
bound.

**Subspace amplification.** The two-block witness at `N = 10` has zero set
equal to a linear subspace of dimension `8`, and origin degree `4`. The
matching witness at `N = 10` also has origin degree `4`, but its
translation stabilizer is trivial. A rule that needs `Z(q)` to be a union
of cosets of a large subspace therefore misses an extremal pair already at
`d = 2`.

## Witness gates

| pair | `N` | `d` | `|Z(q)|` | origin degree | Alon–Füredi forces `deg > 2d` |
|---|---:|---:|---:|---:|---|
| two-block | 10 | 2 | 256 | 4 | no |
| matching | 10 | 2 | 496 | 4 | no |
| symmetric `e_2`, `e_1` | 8 | 2 | checked by congruence | — | no |
| symmetric `e_1+e_2+e_3` | 27 | 3 | 33550336 | — | no |
| symmetric degree 4 | 36 | 4 | checked by congruence | — | no |
| two-block record | 66 | 6 | weight check | — | — |

Any universal ceiling must clear `N = 10, 27, 36, 66, 77, 84` at degrees
`2, 3, 4, 6, 7, 8`. In particular `2^d` and `c^d` with `c < 2` already fail
at the degree-3 witness `N = 27`. The numerical shape `2^{d+2}` is smaller
than the PR #99 ceiling for `2 ≤ d ≤ 8` and clears those witnesses, but
this wave does not prove it.

## What remains

A bound `N(d) = 2^{o(d)}` would give `deg = ω(log N)`. The constructions
above only force `N(d) = Ω(d^2)`. The Chevalley–Warning congruence and the
Alon–Füredi nonzero count, including after the tested restrictions, do not
remove the factor `2^d` from the design induction.
