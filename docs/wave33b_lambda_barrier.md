# Wave 33B: covering-pair barrier at λ = 2

The crown-jewel targets are a `Z/6Z` matching-vector constant `c > 1/2` and a
mod-6 weak-OR degree `d = o(√N)`. In the symmetric covering normalization used
by the slice construction,

```
λ = (W + 1) / ((d2 + 1)(d3 + 1)),    c = λ/4.
```

A finite pair with `λ > 2` would lift to `c > 1/2`. Wave 30C reached
`λ = 1.995902` at ternary degree 243 and stayed below 2. This wave did not
cross that line. No Lean module is added.

Checker: `python3 scripts/verify_wave33b.py`. It prints `VERIFIED` and
`TAMPER_REJECTED`.

## Why the standard seeds stop at λ → 2

A symmetric pair is a binomial function `g2` of degree `d2` over `F_2` and a
binomial function `g3` of degree `d3` over `F_3`, both zero at weight 0, such
that every weight in `[1, W]` is nonzero for at least one of them.

Over `F_2` the longest such run has length exactly `d2`. The unique degree-`≤ d2`
function with value 0 at 0 and value 1 on `[1, d2]` is
`g2(s) = Σ_{k=1}^{d2} binom(s, k) mod 2`, and it vanishes at `d2 + 1`.

Over `F_3` the longest run is at most `2 d3`. The proof for the critical degrees
`d3 = 3^b` is the residue decomposition below. The alternating seed

```
g3(s) = Σ_{k=1}^{3^b} (-1)^{k+1} binom(s, k)  (mod 3)
```

is nonzero on `[1, 2 · 3^b]` and zero at `2 · 3^b + 1`. The exact enumeration
`experiments/wave33b/w3_27.cpp` finds that this seed and its double are the only
degree-`≤ 27` functions with run length 54, and that no such function reaches 55.
Thus the pure seed has

```
λ = (2 · 3^b + 1) / (3^b + 1) < 2.
```

At `b = 5` this is `487/244 = 1.995902`, the Wave 30C figure. The doubling and
tripling lifts preserve `λ`, so the lifted family stays strictly below 2.

### Residue proof for degree 3^b

Write `P = 3^b`, `Q = 3^{b-1}`, and `s = 3t + r`. Lucas' theorem gives

```
g(3t)   = A0(t),
g(3t+1) = A0(t) + A1(t),
g(3t+2) = A0(t) + 2 A1(t) + A2(t),
```

where `A0` has binomial degree at most `Q` and `A1`, `A2` have degree at most
`Q - 1`. Degree at most `Q - 1` implies period `Q`.

The induction hypothesis is: the only degree-`≤ Q` functions that vanish at 0
and stay nonzero on `[1, 2Q]` are the alternating seed `E_Q` and `2 E_Q`, and
both vanish at `2Q + 1`. The base `Q = 1` is `g(s) = c s mod 3` with `c ≠ 0`.

If `g` is nonzero on `[1, 2P]`, then `A0` is nonzero on `[1, 2Q]`, hence
`A0 = E_Q` or `A0 = 2 E_Q`. Take `A0 = E_Q`. The nonzero conditions on the
three residue classes, together with period `Q`, force

```
A1(t) = 1 if t ≡ 0 (mod Q), else 0,
A2(t) = 2 if t ≡ 0 (mod Q), else 0,
```

on the range needed below. Then

```
g(2P + 1) = A0(2Q) + A1(2Q) = 2 + 1 = 0 (mod 3).
```

So the run cannot pass `2P`. The same values are forced for `2 E_Q`. Therefore
`W3(3^b) = 2 · 3^b`, and the only maximizers are the alternating seed and its
double.

For a general degree the same multiples-of-3 bound gives
`W3(d) ≤ 3 W3(⌊d/3⌋) + 2`. Combined with the power-of-three theorem, this
keeps every checked degree through 36 from covering `[1, 2d + 2]`, which is the
pure-ternary threshold for `λ > 2`. The verifier recomputes the exhaustive
tables through degree 8 and the degree-27 enumeration.

## Mixed pairs

The binary side can cover zeros of `g3`, so a mixed pair can cover a longer
interval than either pure run. On every exhaustive table computed here, through
binary degree 4 and ternary degree 8, and on the earlier published table through
binary degree 63 and ternary degree 13, the first common zero obeys

```
W + 1 ≤ (W3(d3) + 1)(d2 + 1).
```

Whenever that inequality holds and `W3(d3) ≤ 2 d3`,

```
λ ≤ (W3(d3) + 1) / (d3 + 1) ≤ (2 d3 + 1) / (d3 + 1) < 2.
```

The inequality is sharp for the lifted power-of-three seeds: one doubling lift
of the degree-27 seed covers `W = 109` at binary degree 1, and
`(54 + 1) · 2 = 110`. Direct SMT checks at ternary degree 27 found the same
ceiling for binary degrees 0, 1, 3, 4, 5, 6, 7, 8 and 15, and found no pair with
`λ > 2`. Those SMT queries are recorded as checks, not as the exhaustive
certificate. The exhaustive certificate in the verifier is the small mixed
table plus the degree-27 pure enumeration.

No symmetric covering pair in this search has `λ > 2`.

## Decoupled block weights

A two-block weight function

```
Σ_{i+j ≤ D} c_{ij} binom(a, i) binom(b, j)
```

has bit degree at most `D`. It lets the `F_2` and `F_3` sides see two block
weights instead of one total weight.

| D | symmetric equal-degree W | best two-block N found |
|---:|---:|---:|
| 1 | 5 | 5 |
| 2 | 8 | 10 |
| 3 | 27 | 27 |
| 4 | 36 | 36 |
| 5 | 53 | 53 |
| 6 | 62 | 66 |

The degree-2 value `N = 10` is the already-noted finite weak-OR pair of degree
2. The degree-6 pair on the rectangle `[0, 4] × [0, 62]` is stored in
`data/wave33b_twoblock_d6.json` and covers `N = 66`. Every split of weight-sum
67 was unsatisfiable in the rectangle scan, and a cover of sum 68 would contain
a cover of sum 67. The gain is finite. The ratio `N / D^2` stays below 2, so
the construction remains degree `Θ(√N)`.

Changing the allowed off-diagonal residue set `S ⊂ Z/6Z \ {0}` does not change
this accounting. A degree-`d` representation still produces a family of size
`2^N` in dimension `Σ_{k ≤ d} binom(N, k)`. The exponent is the degree, and the
symmetric degree remains `Θ(√N)` while `λ` stays bounded by 2.

## What did not move

No verified construction has `λ > 2`, `c > 1/2`, or weak-OR degree `o(√N)`.
Along this covering-pair route the matching-vector exponent stays at most
`c = λ/4 < 1/2` (for comparison, the published Grolmusz/DGY route gives
`c = 1/4`; see `docs/wave44_mv_constant_literature.md`). The
Barrington–Beigel–Rudich degree remains `O(√N)`.

## Replay

```bash
python3 scripts/verify_wave33b.py
```

Do not merge unless separately requested.
