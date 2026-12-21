# Wave 36B: coupled `(q, 1-F^2)` Nullstellensatz / Hilbert / mixed-modulus test

This wave lifts a weak-OR pair into joint `(q, F)` invariants and tests
whether any of them proves `d = ω(log N)` or `N ≤ C · α^d` with `α < 2`.
The `q`-alone routes stay unused: every invariant below sees both the
binary factor and the separator `P = 1 - F^2`.

Replay:

```
bash experiments/wave36b_coupled_ns/run_all.sh
```

The engine finishes in a few seconds. The independent verifier prints
`VERIFIED`, `TAMPER_REJECTED`, `OMEGA_LOG_NOT_PROVED`, and
`ALPHA_LT_2_NOT_PROVED`. No Lean module is added.

## Coupled lifts

On the Boolean cube a weak-OR pair satisfies the product identity

```
(1 - λ(q)(x)) · 1_{F(x)=0} = δ_0(x),
```

so the global sum

```
S = ∑_x (1 - λ(q)(x)) (1 - F(x)^2)
```

equals `1`. The same common-zero set is the Boolean zero locus of the
degree-`≤ d` polynomial over `Z/6Z`

```
Ψ = 3 q_Z + 2 F_Z,
```

where `q_Z` and `F_Z` are the integer evaluations of the `F_2` and `F_3`
algebraic normal forms. Thus `Ψ(x) ≡ 0 (mod 6)` if and only if
`q(x) = F(x) = 0`.

The `{0,1}`-lift `λ(q)` is the function that appears in the product
identity. Its multilinear degree over `Z/6Z` is the first Hilbert /
Nullstellensatz invariant. The low-degree polynomial `Ψ` is the
mixed-modulus Chevalley–Warning object.

## Measurements

| instance | `N` | `d` | `S` | `Ψ` zeros | `Z/6` degree of `λ(q)` | origin degree |
|---|---:|---:|---:|---:|---:|---:|
| degree-1 witness | 5 | 1 | 1 | 1 | 5 | 2 |
| symmetric | 8 | 2 | 1 | 1 | 8 | 2 |
| two-block | 10 | 2 | 1 | 1 | 10 | 4 |
| symmetric BBR | 27 | 3 | 1 | 1 | 27 | — |
| symmetric BBR | 36 | 4 | 1 | 1 | — | — |

Random degree-`d` polynomials at `N = 8, 10, 12` have `Z/6` lift degree
`N` or `N-1`. Parity on `N` bits has lift degree exactly `N` for every
`N ≤ 12`. The two-block partner has `{0,1,2}`-lift degree `5` over
`Z/6Z`, and the `{0,1}`-lift of `P` has degree `10`.

The coupled `F_3` Nullstellensatz multiplier degree equals the origin
degree on the degree-1 and degree-2 witnesses (`2` and `2`). The
Hilbert function of evaluation on `Z(q)` saturates at `|Z(q)|` by
degree `4` on those same witnesses, which is the separator scale
already forced by `1 - F^2`.

## Why the mixed-modulus count does not bite

Marshall–Ramage divisibility applies to zeros in the full space
`(Z/6Z)^N`. For the degree-1 polynomial `Ψ = 5 e_1` the full-space
counts for `N = 1..5` are `1, 6, 36, 216, 1296`, while the Boolean
counts stay equal to `1`. Random degree-2 polynomials over `Z/6Z` on
the `N = 8` cube have Boolean zero counts such as `33, 45, 55`, which
are not forced to be divisible by `2` or by `3`. The BBR witnesses
themselves are degree-`d` polynomials over `Z/6Z` with exactly one
Boolean zero at `N = 27` and `N = 36`.

The global sum `S` equals `1` on every recorded pair, so
`v_2(S) = v_3(S) = 0`. No Ax–Katz or Moreno–Moreno valuation of `S`
is positive.

## Muse gates

1. **Degree-1.** The pair `(e_1, e_1)` on `5` bits is a weak-OR pair and
   satisfies `N ≤ 6d + 1`. The lift-degree bound
   `N ≤ deg_{Z/6}(λ(q)) + deg(P)` is vacuous here because the lift
   degree is already `5`.
2. **BBR at `N = Θ(d^2)`.** The pairs at `(d, N) = (2, 8), (2, 10),
   (3, 27), (4, 36)` all satisfy `S = 1` and `Ψ` zeros `= 1`. Any
   proposed obstruction that fires on a unique Boolean zero of a
   degree-`d` map is refuted by these pairs. In particular `N = 36`
   already exceeds `1.9^4`.
3. **Random `q`.** Unstructured degree-`d` polynomials have the same
   near-full `Z/6` lift degree as the BBR factors, so a bound that
   needs a small lift degree fails on random `q` as well as on the
   structured witnesses.

## Verdict

The unrestricted mod-6 weak-OR degree is **not** improved from
Tardos–Barrington `Ω(log N)` to `ω(log N)`. The coupled product
identity, the `Z/6Z` lift degrees, the Hilbert / Nullstellensatz
multiplier degrees, and the mixed-modulus zero count of `Ψ` are
consistent with the known witnesses and do not produce `α < 2`.

No new `N_max` record is claimed. No proof that `N_max(3) = 27` or
`N_max(4) = 36` is claimed.
