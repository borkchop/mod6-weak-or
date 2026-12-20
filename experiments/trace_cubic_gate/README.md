# Trace cubic and non-symmetric cubic unrestricted origin-degree gate

Exact unrestricted `F₃` origin degrees. Every reported `o(Z(q))` has a
verified separator of degree `o` and a verified dual measure of degree
`o-1`, with tampered-witness rejection.

`Tr(x^3)` is a quadratic control: its binary weight is `2`, so
`deg_{F₂} Tr(x^3) = 2`. The cubic traces are `Tr(x^7)`, `Tr(x^{11})`,
`Tr(x^{13})` and `Tr(x^7+x^3+x)`, whose exponents have binary weight `3`.
This distinction is checked from the algebraic normal form on every field
`F_{2^m}`, `m = 4..16`.

Field models use the polynomial basis and the irreducibles in `gf2.py`.
On `F_{16}`, `Tr(x^5)` is identically zero, so that instance is skipped.
A puncture that sets the last coordinate to `1` can make `q(0) = 1`; those
instances are skipped because the origin-degree convention requires
`q(0) = 0`.

## Replay

```sh
python3 -B experiments/trace_cubic_gate/run_gate.py --phase origin
python3 -B experiments/trace_cubic_gate/run_gate.py --phase spectrum --workers 4
python3 -B experiments/trace_cubic_gate/check_artifacts.py
```

`run_gate.py` builds `origin_f3.cpp` and `dual_f3.c`. The origin degree is
the unrestricted interpolant degree from the same algorithm as
`experiments/origin_interpolate.cpp`, with the arity cap raised to `16`.
The dual is an independent packed `F₃` elimination.

## Boolean degree

| function | binary weight of the exponent | `deg_{F₂}` for `m = 5..16` |
|---|---:|---|
| `Tr(x^3)` | 2 | 2 |
| `Tr(x^5)` | 2 | 2, except identically 0 on `F_{16}` |
| `Tr(x^7)` | 3 | 3 |
| `Tr(x^{11})` | 3 | 3 |
| `Tr(x^{13})` | 3 | 3 |
| `Tr(x^7+x^3+x)` | — | 3 |

The eight-bit ANF of `Tr(x^7)` is the Lean polynomial `trace7m8`. The
eight-bit ANF of `Tr(x^3)` is `trace3m8`. Both lists match the field
traces.

## Exact origin degrees

Every row below was checked by a separator of that degree, with 0
violations, and by a dual of degree `o-1`.

| m | `Tr(x^3)` | `Tr(x^5)` | `Tr(x^7)` | `Tr(x^{11})` | `Tr(x^{13})` | `Tr(x^7+x^3+x)` | `e1+e2+e3` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | skip | 2 | 2 | 2 | 3 | — |
| 5 | 2 | 2 | 2 | 2 | 2 | 2 | — |
| 6 | 4 | 4 | 4 | 3 | 3 | 3 | — |
| 7 | 3 | 3 | 3 | 4 | 3 | 3 | — |
| 8 | 4 | 4 | 4 | 4 | 4 | 4 | 2 |
| 9 | 4 | 4 | 5 | 5 | 4 | 5 | 2 |
| 10 | 6 | 5 | 5 | 6 | 5 | 5 | 2 |
| 11 | 5 | 5 | 5 | 5 | 6 | 6 | 2 |
| 12 | 7 | 7 | 6 | 6 | 6 | 6 | 3 |
| 13 | 6 | 6 | 6 | 6 | 6 | 6 | 3 |
| 14 | 8 | 7 | 7 | 7 | 7 | 7 | 3 |
| 15 | 7 | 7 | 7 | 7 | 7 | 7 | 3 |
| 16 | 8 | 9 | 8 | 8 | 8 | 8 | 4 |

For every `N = 8..16`, `o(Z(Tr(x^7)))/N` is strictly larger than
`o(Z(e1+e2+e3))/N`. The cubic ratios lie between `0.45` and `0.56`.
The symmetric cubic stays between `0.18` and `0.25`.

Three random cubics at each arity `N = 8..15`, seed `20261220`, have
origin degrees `4,4,4`; `4,5,5`; `5,5,5`; `5,5,5`; `6,6,6`; `6,6,7`;
`7,7,7`; `7,7,8`. These match the trace-cubic range and sit well above
`e1+e2+e3`.

Coordinate restrictions of the 16-bit traces onto `N = 8..15`, and
punctures that set the last coordinate to `0`, stay in the same range.
The full table is `origin.tsv`.

Saved certificates, rechecked by `check_artifacts.py`:

| instance | o | dual support | moments |
|---|---:|---:|---:|
| `tr_x7_m8` | 4 | 51 | 93 |
| `tr_x3_m8` | 4 | 36 | 93 |
| `tr_x7_m12` | 6 | 882 | 1586 |
| `tr_x7_m14` | 7 | 2741 | 6476 |
| `tr_x7_m16` | 8 | 14489 | 26333 |
| `e123_N12` | 3 | 65 | 79 |
| `rand_cubic_N12_s0` | 6 | 822 | 1586 |

## Derivative spectra and the hard-shift set

`S(q,K) = { a : q(a)=1 and o(Z(D_a q)) ≥ 2K+2 }`, with `K = o(Z(q))`.
The spectrum is the unrestricted origin degree of every positive
derivative.

On every trace cubic, quadratic control, and random cubic in
`spectrum.tsv`, `S` is empty. The largest derivative origin degree stays
strictly below `2K+2`. For the cubics this is often forced by the arity:
`K` is about `N/2`, so `2K+2 > N`, and `originDegree_le_arity` already
rules the threshold out.

The symmetric cubic is the contrast. At `N = 14`, `e1+e2+e3` has `K = 3`
and threshold `8`. Its unrestricted spectrum is `6:378, 7:11532, 8:378`,
so `S` contains 378 shifts.

Extremal derivative degrees, rechecked with a separator and a dual:

| instance | min `o(D_a q)` | max `o(D_a q)` | threshold `2K+2` |
|---|---:|---:|---:|
| `Tr(x^7)` on 8 bits | 4 | 5 | 10 |
| `Tr(x^3)` on 8 bits | 5 | 7 | 10 |
| `Tr(x^7)` on 12 bits | 6 | 7 | 14 |
| `e1+e2+e3` on 14 bits | 6 | 8 | 8 |

## Lean

`Mod6WeakOR/TraceCubicGate.lean` proves:

* `originDegree_le_arity`: every origin degree is at most the arity.
* `not_hard_shift_of_arity_lt`: if `N < 2K+2`, no derivative meets the
  hard-shift hypothesis.
* `trace7m8_separator_degree_ge_four`: the eight-bit cubic `Tr(x^7)` has
  a disjoint zero 4-cube, so every origin separator has degree at least 4.
* `trace7m8_certificate`: a degree-3 dual certificate exists.
* `trace3m8_no_cubic`: the eight-bit control `Tr(x^3)` has no cubic term.
* `trace3m8_origin_ge_two`: that quadratic inherits the quadratic origin
  bound `⌊8/3⌋ = 2`.

The computational upper bound `o = 4` for the eight-bit cubic matches the
Lean lower bound. The Lean theorem itself is the lower bound and the dual
existence statement.
