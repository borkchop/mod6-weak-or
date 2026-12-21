# Wave 43D: lifted Z/6Z annihilators and mixed-prime valuation bounds

The unrestricted ceiling on `main` remains the flat-weight bound with leading
term `(4/3) d 2^d`. This wave lifts a weak-OR pair to a single congruence
modulo 6 and tests Ax–Katz, Moreno–Moreno, and Marshall–Ramage divisibility
against that lift. The exponential base is not reduced below 2.

## Lift

Let `Q` and `F` be the integer coefficient lifts of the binary polynomial `q`
and the ternary polynomial `F`. On the Boolean cube define

```
H(x) = 3 Q(x) + 2 (1 - F(x)^2).
```

Then `H(x) ≡ 2 (mod 6)` if and only if `q(x) = 0` and `F(x) = 0`. For a
weak-OR pair the only Boolean solution is the origin, where `H(0) = 2`.
The same congruence is detected by the multiplicative form only after the
0-1 indicators are restored; the raw product `Q(x) (1 - F(x)^2)` is not an
origin annihilator, because the integer lift `Q` takes even values other
than 0 and 2.

The multilinear degree of `H` is at most `2d`.

## Where the valuation theorems apply

Ax–Katz on `F_2^N` applies directly to `q`, because `F_2^N` is the Boolean
cube. Every recorded witness and every random sample satisfies

```
|Z(q)| ≡ 0 (mod 2^{ceil(N/d) - 1}).
```

Moreno–Moreno replaces degree by `p`-weight degree. The lifts used here are
multilinear, so every exponent is 0 or 1 and the weight degree equals the
ordinary degree. The weight-degree improvement is idle.

Marshall–Ramage extends Ax to `Z/6Z`. For `H - 2`, of degree at most `2d`,
the number of solutions of `H(x) ≡ 2 (mod 6)` in `(Z/6Z)^N` is divisible by
`6^{ceil(N/(2d)) - 1}` once that exponent is positive. The verifier checks
this on the linear pair at `N = 5` and the two-block pair at `N = 10`.
Those ambient counts factor as `|Z(q) in F_2^N|` times `|Z(F) in F_3^N|`,
because a multilinear polynomial modulo 2 depends only on the coordinates
modulo 2, and a multilinear polynomial modulo 3 depends only on the
coordinates modulo 3.

The Boolean count is a different number. Weak-OR forces

```
|{x in {0,1}^N : H(x) ≡ 2 (mod 6)}| = 1.
```

The singleton is not divisible by 2 or by 3. Transferring the ambient
Marshall–Ramage modulus to the cube is therefore false, and the witnesses
with `N > 2d` refute it.

Restricting `F` to the Boolean cube inside `F_3^N` adds the equations
`x_i^2 - x_i = 0`, each of degree 2. The Ax–Katz degree sum is then
`d + 2N`, so the divisibility exponent is negative and gives no information
about Boolean `|Z(F)|`.

## Why the coupled count does not inherit 2-divisibility

Ax–Katz supplies a lower bound `|Z(q)| ≥ 2^{ceil(N/d) - 1}`. The counting
engine bounds a set `S` by `sum_{j ≤ 2d} binom(N, j)` only when
`F(s XOR t) = 0` if and only if `s = t` for `s, t` in `S`. The zero set
`Z(q)` does not satisfy that hypothesis. At the symmetric witness
`N = 27`, `d = 3`, one has `|Z(q)| = 33,550,336`, while
`sum_{j ≤ 6} binom(27, j) = 397,594`.

Integer moment sums `sum H(x)` and `sum Q(x)(1 - F(x)^2)` have 2-adic and
3-adic valuations that vary across the witnesses. None of those valuations
is a uniform modulus on a quantity that weak-OR forces to equal 1.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A | Linear `d = 1`, pair at `N = 5`; envelope `N ≤ 6d+1 = 7` | pass |
| B | Witnesses `N = 10, 27, 36, 66` at degrees `2, 3, 4, 6` | pass |
| C | Eight random degree-3 polynomials at `N = 10`; Ax holds; origin degrees recorded and not promoted to a universal bound | pass |

A candidate ceiling `N ≤ 1.5^d` already fails Gate B at `d = 4`, and
`N ≤ 1.9^d` fails at `d = 6`. The BBR scale `N = Θ(d^2)` is compatible with
`α < 2` for a sufficiently large constant, so Gate B is not the obstruction.
The obstruction is the Boolean restriction of the mixed-prime congruence.

Random degree-3 samples at `N = 10` have `F_3` origin degree 5, while the
symmetric cubic has origin degree 2. A ceiling read from random origin
degree would miss the adversarial zero sets.

## Replay

```
bash experiments/wave43d_mixed_prime_axkatz/run_all.sh
```

The verifier prints `VERIFIED`, `MUSE_3_GATES_OK`, `BASE_CRUSHED no`, and
`TAMPER_REJECTED`.

## Not claimed

No bound `N ≤ C α^d` with `α < 2`. No bound `d = ω(log N)`. No Lean module
is added. The ceiling on `main` remains `N ≤ (4/3) d 2^d` in leading term.
