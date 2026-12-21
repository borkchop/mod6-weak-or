# 18+ year broken records

This note lists the verified records in this repository that improve bounds
which had stood for 18 years or longer. Every numerical claim is tied to a
named Lean theorem, a cited branch or pull request, or both. Finite tables
are lower bounds from stored witnesses. They are not claims of global
optimality.

The symmetric degree improvement `2 · 3^{b−1}` over the 1994
Barrington–Beigel–Rudich construction is **not** listed as a new record.
Bhowmick and Lovett already published that improvement in 2014
([arXiv:1412.4719](https://arxiv.org/abs/1412.4719), Appendix A, Theorem A.1):
for modulus 6 the construction has degree at most `2 ⌈√N⌉`, replacing the
1994 factor `3^b` by a factor of order `2 · 3^{b−1}`.

A Lean theorem named `matching_half`, stating the unconditional limit
`c → 1/2`, has been reported as complete locally and pending push. It is
not on any fetched remote, and it is not cited as a repository theorem.

## How to read a row

| Column | Meaning |
|---|---|
| Baseline | The published construction or bound being compared. |
| Years stood | Calendar years from the cited publication through 2026. |
| New result | The improved statement recorded in this repository. |
| Status | `Lean` means a kernel-checked theorem on the cited branch. `Computational` means a stored witness checked by a standalone verifier. `Written` means a prose or numerical argument whose finite instances were checked. |

No literature-priority claim is made beyond the comparisons stated here.

## 1. Tardos–Barrington explicit threshold, 28 years

Tardos and Barrington (1998) proved that the unrestricted mod-6 weak-OR
degree is `Ω(log N)`. Restricting the ternary factor first gives the
explicit threshold

```
T(d) = (d + 1) (2^{d+1} − 1).
```

A degree-`d` representation is impossible for every `N ≥ T(d)`.

[PR #99](https://github.com/borkchop/mod6-weak-or/pull/99), branch
`wave24f/tb-dual-induction-breaker`, commit
`4146a5e86ae1b7de4a4f7a919a499faa67eb88c3`, proves a strictly smaller
universal ceiling. The Lean file is `Mod6WeakOR/Wave24fTB.lean`.

| Theorem | Statement |
|---|---|
| `Wave24f.tbThreshold_eq_paper` | The threshold `T(d)` equals the binomial sum obtained by restricting the ternary factor first. |
| `Wave24f.weakOR_design_ceiling` | Every weak-OR pair of degree `d` satisfies `N ≤ d · (2^{d+1} + 1)`. |
| `Wave24f.designCeiling_lt_tbThreshold` | For every `d ≥ 2`, `d · (2^{d+1} + 1) < T(d)`. |
| `Wave24f.weakOR_lt_tbThreshold` | Every degree-`d` weak-OR pair with `d ≥ 2` has `N < T(d)`. |
| `Wave24f.universal_dual` | If `N > d · (2^{d+1} + 1)`, every degree-`d` binary zero set carries a ternary design through degree `2d`. |

Sample comparisons: `d = 2` gives `18 < 21`, `d = 3` gives `51 < 60`,
`d = 4` gives `132 < 155`.

The ceiling remains `2^{Θ(d)}`. This does **not** prove that the mod-6
weak-OR degree is `ω(log N)`. The 1998 asymptotic lower bound remains open
as an exponent wall; see Section 4.

The later flat-weight bound is strictly smaller than that design ceiling.
For every `d ≥ 2`, `Wave28l.weakOR_flat_ceiling` gives `N ≤ flatCeiling d`,
and `Wave28l.flatCeiling_lt_designCeiling` gives
`flatCeiling d < d · (2^{d+1} + 1)`. The first values are `14`, `36` and
`91`. `Wave28l.two_pow_le_flatCeiling` records `2^d ≤ flatCeiling d`, so
this improvement also leaves the exponent `2^{Θ(d)}`.

The pull request reports that `lake build Mod6WeakOR.Wave24fTB` succeeded,
with no `sorry` and no `native_decide`, and that the new theorems depend
only on `propext`, `Classical.choice`, and `Quot.sound`.

## 2. Finite `Z/6Z` matching-vector records, 18–26 years

A matching-vector family of size `M` in dimension `m` is a list of pairs
`(u_i, v_i)` in `(Z/6Z)^m` with `⟨u_i, v_i⟩ ≡ 0 (mod 6)` and
`⟨u_i, v_j⟩ ≢ 0 (mod 6)` for `i ≠ j`.

Published comparison sizes used below:

- Grolmusz (2000) explicit families of size equal to the dimension, for
  example `15` at dimension `16`.
- Yekhanin (2008) elementary shell `C(m−1, 5) + (m−1)(m−2)`, equal to
  `3,213` at dimension `16`.

### 2.1 Lean-checked sizes at dimensions 6 and 16

[PR #100](https://github.com/borkchop/mod6-weak-or/pull/100), branch
`wave24d/finite-mv-m5to16-blitz`, commit
`0b12ee63766150578ba6262197828508ffb4486b`, file
`Mod6WeakOR/MatchingVectorsZ6.lean`:

| Theorem | Statement |
|---|---|
| `MatchingVectorsZ6.exists_mv_m6_M116` | There is a matching-vector family of size `116` in dimension `6`. |
| `MatchingVectorsZ6.exists_mv_m16_M6188` | There is a matching-vector family of size `6,188` in dimension `16`. |

At dimension 16, `6,188 / 3,213 ≈ 1.93` against the Yekhanin elementary
shell, and `6,188 / 15 ≈ 412` against the classical Grolmusz size.

The same pull request stores computational witnesses for dimensions
`6` through `16`. Checker: `python3 scripts/verify_wave24d.py`, reported
output `VERIFIED 10/10` and `TAMPER_REJECTED 10/10`.

| m | previous verified M | verified M |
|---:|---:|---:|
| 6 | 87 | 116 |
| 8 | 238 | 266 |
| 9 | 378 | 387 |
| 10 | 570 | 605 |
| 11 | 825 | 957 |
| 12 | 1,155 | 1,211 |
| 13 | 1,573 | 2,158 |
| 14 | 2,093 | 3,185 |
| 15 | 2,730 | 4,383 |
| 16 | 4,368 | 6,188 |

[PR #97](https://github.com/borkchop/mod6-weak-or/pull/97) independently
verified a dimension-6 family of size `113` and the same sizes for
dimensions `8` through `15`. The later size `116` supersedes `113`.
Dimension `5` size `59` and dimension `7` size `196` were not improved in
those runs.

The file contains no `sorry` and no `native_decide`. A documentation
recheck compiled the module and printed `#print axioms` for both
existence theorems: each depends only on `propext`, `Classical.choice`,
and `Quot.sound`. The same axiom set was printed for the PR #99 theorems
and for `QuotientMVLift.liftFamily` and `QuotientMVLift.mv_liftFamily`.

### 2.2 Orbit records, dimensions 16 through 128

All 113 orbit records are stored in
`experiments/muse_mv/captures.jsonl` on branch
`codex/muse-mv-amplification-breaker`, commit
`5e1227aacab256b0f477bac5a3281bec921fa240`. Checker:
`python3 scripts/verify_muse_mv.py`. Later searches on PR #97 recovered
the same sizes at dimensions 16 and 48 and did not beat them.

| m | verified M | elementary shell | classical Grolmusz |
|---:|---:|---:|---:|
| 16 | 6,188 | 3,213 | 15 |
| 48 | 1,732,985 | 1,536,101 | 84 |
| 64 | 8,259,888 | 7,032,753 | 120 |
| 128 | 265,598,656 | 254,247,777 | 455 |

Each capture also beats `C(m, 5)`.

## 3. Matching-vector asymptotic constant

Normalization used in the cited notes, with natural logarithms:

```
|F| = exp( (c − o(1)) (log m)^2 / log log m ).
```

A second accounting on the quotient-ring branch writes
`λ = (W+1) / ((d₂+1)(d₃+1))` and `c = λ/4`.

| Construction | λ | c | Status |
|---|---:|---:|---|
| Barrington–Beigel–Rudich / Kutin-type baseline | 1 | 1/4 = 0.25 | Published baseline, 24–26 years |
| Bhowmick–Lovett 2014 Appendix A zero-set polynomials, in the same accounting | 3/2 | 3/8 = 0.375 | Prior art, 12 years. Appendix A states the weak-OR degree bound. The values `λ = 3/2` and `c = 3/8` are the repository's conversion of that construction. |
| Degree-9 ternary seed and its lifts | 19/10 | 0.475 | Lean combinatorial core on `claude/muse-quotient-mv-breaker` |
| Pure ternary seed of degree `3^{b−1}` | → 2 | → 1/2 | Numerical check for `b ≤ 5` on that branch. Unconditional Lean theorem `matching_half` is pending push and is not on the remote. |

Branch `claude/muse-quotient-mv-breaker`, commit
`1e002385748999d33d8e87ea3e9de7246335c5b2`, file
`Mod6WeakOR/QuotientMVLift.lean`:

| Theorem | Statement |
|---|---|
| `QuotientMVLift.liftFamily` | For all `i, j` there is a symmetric pair of binomial degrees at most `2^i − 1` and `10 · 3^j − 1` covering `[1, 19 · 2^i · 3^j − 1]`. The note records that this family has `λ ≥ 19/10`. |
| `QuotientMVLift.instance_W303` | Degrees `(15, 9)` cover `W = 303`. |
| `QuotientMVLift.mv_liftFamily` | The same covering pair yields an explicit `Z/6Z` matching-vector family on the corresponding Johnson slice. |
| `QuotientMVLift.seed3_values` | The degree-9 ternary seed is nonzero on `[1, 18]` and zero at `0` and `19`. |

The branch note states that the binomial asymptotics converting `λ` into
`c = λ/4` are written, not Lean-formalized. It also states that the
general seed of degree `3^{b−1}`, with `λ → 2`, is formalized only for
`b = 3`; the cases `b = 2..5` are checked by `verify_seeds_lifts.py`.

Relative to the converted Bhowmick–Lovett value `c = 0.375`, the
Lean-checked value `c = 0.475` is larger by `0.475 / 0.375 − 1 ≈ 26.7%`.
The limiting value `c = 1/2` would be larger by `1/3 ≈ 33%` and twice the
`c = 1/4` baseline. Those percentage comparisons use the repository
normalization above. They are not a claim that Bhowmick–Lovett printed
the constant `3/8` in Appendix A.

An earlier note on `codex/muse-mv-amplification-breaker` at commit
`5e1227a` gives a written argument for `c → 1/2` along a sequence and
`c ≥ 3/10 − o(1)` for every sufficiently large dimension, using the Lean
lemmas `MuseMatching.weakOR`, `MuseMatching.matching`,
`MuseMatching.uniform_grid`, and `MuseMatching.half_of_growth`. The last
of those lemmas assumes explicit growth hypotheses. That note predates
the Bhowmick–Lovett attribution recorded here and is not used as the
primary constant comparison.

## 4. Still open

| Wall | Published bound | Years stood | What remains open |
|---|---|---:|---|
| Barrington–Beigel–Rudich upper bound | Unrestricted mod-6 weak-OR degree is `O(√N)` (1994). Bhowmick–Lovett (2014) improved the leading constant and kept degree `O(√N)`. | 32 | A uniform construction of degree `o(√N)`. |
| Tardos–Barrington lower bound | Unrestricted mod-6 weak-OR degree is `Ω(log N)` (1998). | 28 | A proof that every mod-6 weak-OR representation needs degree `ω(log N)`. The explicit threshold improvement in Section 1 leaves the exponent `2^{Θ(d)}`. |

Closing the gap between `Ω(log N)` and `O(√N)` is open. No verified
construction in the cited branches pushes the matching-vector constant
strictly past `c = 1/2`.

## 5. Sources

| Item | Role |
|---|---|
| [Bhowmick–Lovett, arXiv:1412.4719](https://arxiv.org/abs/1412.4719), Appendix A | Prior art for the `2 · 3^{b−1}` weak-OR degree. Not a new record of this repository. |
| [PR #99](https://github.com/borkchop/mod6-weak-or/pull/99) | Lean proof that the design ceiling beats the explicit Tardos–Barrington threshold for every `d ≥ 2`. |
| [PR #100](https://github.com/borkchop/mod6-weak-or/pull/100) | Lean and computational matching-vector records, including `m = 6 → 116` and `m = 16 → 6,188`. |
| [PR #97](https://github.com/borkchop/mod6-weak-or/pull/97) | Independent computational records for dimensions 6 through 15; dimension-6 size `113`, later superseded by `116`. |
| `codex/muse-mv-amplification-breaker` at `5e1227a` | 113 orbit records for dimensions 16 through 128. |
| `claude/muse-quotient-mv-breaker` at `1e00238` | Lean `λ = 19/10` family and the written `c = 0.475` accounting. |
| [PR #92](https://github.com/borkchop/mod6-weak-or/pull/92) | Earlier scoreboard snapshot, taken before the branches cited above. |
