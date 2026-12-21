# Wave 33D: super-quadratic amplification and CRT-coupled composition

Target: a verified infinite family of mod-6 weak-OR pairs with `d = o(√N)`,
breaking the Barrington–Beigel–Rudich exponent.

Result: **no such family**. Finite gadgets already satisfy `N > d²`
(`N=10,d=2`; `N=27,d=3`), so a domain-preserving composition with degree
blowup `D = d` would iterate to `d = N^{log d / log N} = o(√N)`. Every
composition route checked here either produces a nonempty common zero or
pays a conversion degree `D` with `D² ≥ N`.

No Lean file is added.

## Exact obstruction: CRT-coupled composition

Let `(q₂, F₂)` be a weak-OR pair on `N₂` variables with degree `d₂ < N₂/2`.
Then `1 - F₂²` is an origin separator of degree at most `2d₂ < N₂`, so it
cannot be the origin indicator of the whole cube. Hence some nonzero `x*`
has `F₂(x*) = 0`. Weak-OR forces `q₂(x*) = 1`.

Let `(q₁, F₁)` be a weak-OR pair on `N₁ ≥ 2` variables with `deg q₁ < N₁`.
The unique Boolean function that vanishes only at the origin is OR, of
`F₂`-degree `N₁`. Hence some nonzero `u ∈ {0,1}^{N₁}` has `q₁(u) = 0`.

Build a global input with `N₁` inner blocks: block `i` equals `x*` if
`u_i = 1` and equals `0` otherwise. The CRT-coupled outputs are

```
q-vector = u,    F-vector = 0,
```

so `q₁(q-vector) = 0` and `F₁(F-vector) = 0`, while the global input is
nonzero. Signed values `F ∈ {0,1,-1}` do not help: the witness uses
`F = 0`, not the sign of a nonzero residue.

The same split kills `{0,1}`-valued `F`. Boolean-ness of `F` would only
matter after the two output vectors had already been merged into one
Boolean flag.

Checked witnesses:

| inner | outer | common-zero mask |
|---|---|---:|
| BBR5 | BBR5 | 231 |
| matching-10 | BBR5 | present |
| `e₁+e₂+e₃`, `2e₂+e₃` at `N=27` | BBR5 | present |

BBR2 composes with itself under CRT-coupling only because `N=2` and
`F` vanishes only at the origin, so the `F`-vector is already a strong
block flag. That gadget has `N = d`, not `N > d²`.

## Conversion cost if the outputs are merged

A single Boolean flag that is `0` iff an inner block is zero is exactly
OR of the inner bits, hence degree `N₂` over both fields. Squared-flag
composition is weak-OR, and the degree blowup is `Θ(N₂)`.

The multi-output alternative feeds `(q₂, F₂²)` into the outer pair.
That requires the opposite-field degrees `deg_{F₃}(q₂)` and
`deg_{F₂}(F₂²)`. If `F₂` is not `{0,1}`-valued, `F₂²` already has
`F₃`-degree up to `2d₂`, so `D ≥ 2d₂` and one needs `N₂ > 4 d₂²`.
The standing records `N(2) ≥ 10` and `N(3) = 27` miss `16` and `36`.

Measured opposite-field degrees:

| gadget | `N` | `d` | `deg_{F₂}(F²)` | `deg_{F₃}(q)` | `N > D²` |
|---|---:|---:|---:|---:|---|
| BBR5 | 5 | 2 | 5 | 5 | no |
| matching-10 | 10 | 2 | 10 | 10 | no |
| `N=27` cubic pair | 27 | 3 | 27 | 27 | no |
| BBR11 | 11 | 3 | 11 | 11 | no |

At `N=5`, exhaustive-style sampling found pairs with multi-output
conversion degree `3`, but `5 < 9`. For every sampled weak-OR pair on
`6 ≤ N ≤ 9`, the conversion degree stayed at least `N-1`. Interpolation
and local search from matching-10 and BBR11 did not lower those degrees.
`{0,1}`-valued `F` partners were rare and still had `D ≈ N`.

There is no univariate polynomial `Z/6Z → Z/6Z` sending `0` to `0` and
every nonzero residue to `1`. Substituting BBR5 residues into the BBR2
`Z/6Z` polynomial left 100 zeros on the 10-cube.

## Direct families

Norm-trace / field twists, projective line triples, Hamming syndromes,
cycle/matching graphs, two-block elementary combinations, and OR/parity
block products produced either no weak-OR pair or a ratio `N/d²` that
did not grow with the size parameter. OR-of-blocks on BBR5 blocks gave
`N/d² = 1.250, 0.625, 0.417` for `k=1,2,3`.

The BBR envelope has finite step jumps such as `N(8)=71 > 4·N(4)=44`,
because `N(d)` is a step function. From `d=8` to `d=16` the ratio
`N(2d)/(4 N(d))` is already below `1`. Listed finite records satisfy
`N(4)=36 < 4·10`, `N(6)=66 < 4·27`, `N(8)=84 < 4·36`.

## Replay

```
g++ -O3 -std=c++17 -o /tmp/wave33d_verify experiments/wave33d/verify.cpp
/tmp/wave33d_verify
```

The verifier rebuilds BBR5, BBR2, matching-10, and the `N=27` pair from
the definitions, checks every input of those cubes, recomputes the
conversion degrees, reconstructs the CRT-coupled common zeros, and
rejects eight tampered tables. Last run:

```
SUMMARY VERIFIED 18
SUMMARY TAMPER_REJECTED 8/8
SUMMARY FAIL 0
VERIFIED
TAMPER_REJECTED
```

Supporting scans, each under three minutes except the first conversion
census, which spent about three minutes on `N=27` Möbius transforms:

```
g++ -O3 -std=c++17 -o /tmp/wave33d_search experiments/wave33d/search.cpp && /tmp/wave33d_search
g++ -O3 -std=c++17 -o /tmp/wave33d_lowconv experiments/wave33d/lowconv.cpp && /tmp/wave33d_lowconv
g++ -O3 -std=c++17 -o /tmp/wave33d_boolf experiments/wave33d/boolf.cpp && /tmp/wave33d_boolf
g++ -O3 -std=c++17 -o /tmp/wave33d_blocks experiments/wave33d/blocks.cpp && /tmp/wave33d_blocks
```
