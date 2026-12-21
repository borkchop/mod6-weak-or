# Wave 43D: lifted `Z/6Z` annihilators and mixed-prime valuations

The exponential base is not crushed. No bound `N <= C * alpha^d` with
`alpha < 2` is proved, and `d = ω(log N)` is not proved. The
universal ceiling on `main` remains the flat-weight bound with leading
term `(4/3) d 2^d`. No Lean module is added.

Replay:

```
bash experiments/wave43d_lifted_z6/run_all.sh
```

The independent Python verifier prints `VERIFIED`, `MUSE_3_GATES_OK`,
`BASE_CRUSHED no`, and `TAMPER_REJECTED`.

## Lift

Let `Q` and `F_Z` be the integer lifts of the `F_2` and `F_3` algebraic
normal forms, so `Q(x) ≡ q(x) (mod 2)` and `F_Z(x) ≡ F(x) (mod 3)` on
the Boolean cube. Write `Q01` and `P01` for the `{0,1}`-valued indicators with
`Q01 = 1` when `q ≠ 0`, and `P01 = 1` when `F = 0`.

The polynomial proposed as a coupled lift,

```
H(x) = 3 Q01(x) + 2 P01(x),
```

vanishes modulo 6 precisely on `{q = 0 and F ≠ 0}`. It does not vanish
on the common zeros. The product `Q01(x) P01(x)` is nonzero at every
point with `q ≠ 0` and `F = 0`, so it is not an annihilator of the
nonzero Boolean points of a weak-OR pair.

The correct Boolean origin indicator of a weak-OR pair is

```
I(x) = (1 - Q01(x)) P01(x).
```

On every recorded witness, `I` sums to 1 and equals the origin delta.
The integer polynomial

```
Phi(x) = 3 Q(x)^2 + 2 F_Z(x)^2
```

has degree at most `2d` and satisfies `Phi(x) ≡ 0 (mod 6)` if and only
if `x` is a common zero of `q` and `F`. That congruence is checked on
every witness.

The `{0,1}`-valued origin indicator, and the correct annihilator `I`,
have `Z`-multilinear degree `N` on the linear `N = 5` witness and on
the two-block `N = 10` witness. Degree reduction over `Z` therefore
does not come for free from the `F_2` and `F_3` degrees.

## Mixed-prime valuations

Ax–Katz on the Boolean cube applies to `q`: if `mu = ceil((N - d)/d)`,
then `2^mu` divides `|Z(q)|`. This holds on every witness and on every
random sample. It constrains `|Z(q)|`, not the intersection.

The same theorems do not apply to Boolean zeros of `F`. Ax–Katz over
`F_3` counts zeros in `F_3^N`. On the linear witness at `N = 5`, that
ambient count is 81, while the Boolean count is 11. On every Muse
witness the Boolean count `|Z(F) ∩ {0,1}^N|` is not divisible by 3.

A weak-OR pair has `|Z(q) ∩ Z(F) ∩ {0,1}^N| = 1`. The value 1 is
divisible by neither 2 nor 3. Therefore no valid mixed-prime theorem
can force the Boolean common-zero count to be divisible by 2 or by 3.
The witnesses are:

| instance | `N` | `d` | `|Z(q)|` | `|Z(F)|` Boolean | intersection |
|---|---:|---:|---:|---:|---:|
| linear | 5 | 1 | 16 | 11 | 1 |
| two-block | 10 | 2 | 256 | 121 | 1 |
| symmetric | 27 | 3 | 33550336 | 40186619 | 1 |
| symmetric | 36 | 4 | 31961192704 | 18145365694 | 1 |
| symmetric | 62 | 6 | 1167449707304206336 | 492050740667276512 | 1 |
| two-block | 66 | 6 | 34650743239828733952 | 492050740667276512 | 1 |

Higher-moment sums of `H`, `Phi`, and the annihilators have recorded
2-adic and 3-adic valuations. Those valuations are compatible with
intersection size 1 and do not produce an upper bound below base 2.

Moreno–Moreno `p`-weight degree coincides with ordinary degree for the
multilinear lifts used here, so it does not improve the Ax–Katz
exponent on these Boolean instances. Wilson / Frankl–Wilson rank over
modulus 6 still counts monomials of degree at most `D` by a binomial
sum, which remains compatible with `N = Theta(d 2^d)`.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A | Linear `q`, witness `N = 5`, envelope `N <= 6d+1`, failure at `N = 6` | pass |
| B | Witnesses `N = 10, 27, 36, 66`, and symmetric `N = 62` at `d = 6` | pass |
| C | Twelve random degree-`d` samples; Ax–Katz holds; 8 samples still have origin degree `<= 2d` | pass |

Any candidate with `alpha < 2` and leading coefficient 1 already fails
Gate B: `1.99^4 < 36` and `1.99^6 < 66`.

## Not claimed

No `alpha < 2`. No `2^{o(d)}`. No `d = ω(log N)`. No new `N_max`
record. No Lean formalization.
