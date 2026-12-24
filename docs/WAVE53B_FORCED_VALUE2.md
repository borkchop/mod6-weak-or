# Wave 53B: forced value 2 and Boolean F₃ separators

**Question.** At `s = d` and `N = α^d`, does every binary polynomial of degree at most `d` force either `o₃(Z) > 2d`, or the value `2` on every degree-`2d` separator, for some explicit `α < 2`?

**Verdict.** No such `α` is proved here. The Boolean constraint is strictly stronger than the linear separator test on finite instances, and the design induction remains base 2 after that constraint is imposed. Explicit witnesses show that Boolean degree-`2d` separators still exist at `N ≥ 2^d` for every `d ≤ 6`. For `d = 7` no witness with `N ≥ 2^7` was found. The asymptotic claim is **UNKNOWN**.

No Lean module is added.

## Convention

The repository origin convention is used throughout. The binary polynomial is `q` with `q(0) = 0`. The task statement writes `h` with `h(0) = 1`; those are the same pairs under `q = 1 + h`, and the covered set is

```
Z(q) = {x : q(x) = 0} = {x : h(x) = 1}.
```

A degree-`K` separator is a multilinear `Q` over `F₃` with `Q(0) = 1` and `Q = 0` on `Z(q) \ {0}`. It is Boolean when `Q(x) ∈ {0,1}` for every Boolean `x`. The origin degree `o₃(Z(q))` is the least `K` admitting any separator, Boolean or not.

If a degree-`s` partner `F` exists, then `Q = 1 - F²` is a Boolean separator of degree at most `2s`. The converse degree bound is weaker: a Boolean separator of degree at most `K` produces the partner `F = 1 - Q` of degree at most `K`, not necessarily of degree at most `K/2`.

## What is proved

**PROVED.** If `F` has degree at most `s`, then `1 - F²` has degree at most `2s` and takes values in `{0,1}` on `{0,1}^N`. Hence every weak-OR pair of ternary degree `s` supplies a Boolean separator of degree at most `2s`.

**PROVED.** If `Q` is a Boolean separator of degree at most `K`, then `F = 1 - Q` has degree at most `K`, `F(0) = 0`, and `F` is nonzero on `Z(q) \ {0}`. Boolean separators of degree `2d` are therefore equivalent to ternary partners of degree `2d`, not to partners of degree `d`.

**PROVED.** Write `B_bool(2d, d)` for the largest `N` at which some degree-`d` binary polynomial has a Boolean separator of degree at most `2d`, and `M(d, s)` for the largest weak-OR length with those degrees. Then

```
M(d, d) ≤ B_bool(2d, d) ≤ M(d, 2d).
```

**PROVED.** The design induction applies to Boolean separators. If `Q` is `{0,1}`-valued and `Q(a) ≠ 0`, then `Q(a) = 1`, and the product `Q(x) Q(x + a)` is again `{0,1}`-valued. The binary degree still drops by one and the ternary degree still at most doubles. The repository bound `N ≤ 2^d K + d` therefore remains valid for Boolean separators. At `K = 2d`,

```
B_bool(2d, d) ≤ d · 2^{d+1} + d.
```

The base of this ceiling is 2. The Boolean constraint does not improve the induction.

**PROVED.** A single forced point is sufficient for nonexistence of a Boolean separator, and it is not necessary. The symmetric cubic `q = e₁+e₂+e₃` at `N = 14` has a degree-4 linear separator, no coordinate is forced to the value 2, and a complete enumeration of the 14-dimensional separator space finds no Boolean separator. The node count of that independent enumeration is recorded by `scripts/verify_wave53b.py`.

## Finite thresholds

`R_sym(2d, d)` is the largest `N` at which some symmetric degree-`d` polynomial has a symmetric linear separator of degree at most `2d`. `B_sym(2d, d)` is the same quantity with the Boolean restriction. Both scans are exhaustive over symmetric coefficient tuples.

| `d` | `W(d)` | `B_sym(2d, d)` | `R_sym(2d, d)` | symmetric partner of degree `2d` | `2^d` |
|---:|---:|---:|---:|---:|---:|
| 1 | 5 | 5 | 5 | 5 | 2 |
| 2 | 8 | 8 | 10 | 22 | 4 |
| 3 | 27 | 27 | 27 | 35 | 8 |
| 4 | 44 | 44 | 44 | 44 | 16 |
| 5 | 53 | 53 | 53 | 105 | 32 |
| 6 | 62 | 62 | 76 | 148 | 64 |
| 7 | 71 | 71 | 119 | 191 | 128 |

**CHECKED.** For `1 ≤ d ≤ 7`, the symmetric Boolean threshold equals the equal-degree symmetric length `W(d)`. The Boolean restriction removes the extra length that a degree-`2d` partner can buy. For `d = 3`, the partner of degree 6 at `N = 35` produces `Q = 1 - F²` of symmetric degree 8, not 6.

**CHECKED.** The gap between the linear and Boolean symmetric thresholds is zero for `d ∈ {1,3,4,5}` and positive for `d ∈ {2,6,7}`: `10 > 8`, `76 > 62`, `119 > 71`.

**CHECKED.** The stored two-block pair of degree 6 at blocks `(4, 62)` covers every nonzero point of the weight box. Thus `B_bool(12, 6) ≥ 66 ≥ 2^6`. Combined with the equal-degree lengths `W(d) ≥ 2^d` for `d ≤ 5`, Boolean degree-`2d` separators exist at some `N ≥ 2^d` for every `d ≤ 6`.

**CHECKED.** The stored two-block lengths at degrees 7, 8 and 9 are `77`, `88` and `153`, each strictly below `2^d`. The symmetric Boolean scan at `d = 7` stops at `71`.

**UNKNOWN.** Whether `B_bool(14, 7) ≥ 128`. A two-block local search at `N = 128` reached 3 escapes on blocks `(8, 120)` and did not reach 0 escapes. That search is incomplete and is not a nonexistence proof.

## The quoted `N = 14` anchor

The natural family of 64 two-block cubics is the set of sums of subsets of `{e₁, e₂, e₃}` on each block of a `7+7` split, including the zero polynomial.

**CHECKED.** At `N = 14` and separator degree 4, none of those 64 polynomials has a linear separator. The same family has linear separators for 30 of the 64 polynomials at `N = 8`, and for 0 of the 64 at `N = 10`.

**CHECKED.** The symmetric cubic at `N = 14` does have `o₃ = 3`, hence a degree-4 linear separator, and the complete Boolean search rejects it. No coordinate is forced to 2.

The figures “linear separators for all 64”, “29 distinct functions”, and “27 refutations, 7 by a forced point” were not reproduced by this family or by the neighbouring splits tested here. They are not used as evidence.

## Sanity gates

**CHECKED, `F = Σ x_i`.** For each `d ≤ 6` and `N = 3d + 2`, a symmetric binary polynomial of degree `d` covers the nonzero weights divisible by 3. The partner `F = Σ x_i` has degree 1, so `Q = 1 - F²` is a Boolean separator of degree 2. A one-coefficient tamper of the binary side produces a common zero. The gate construction is intact.

**CHECKED, BBR.** The stored modulus-splitting witnesses `bbr_N16`, `bbr_N25` and `bbr_N36` have no common zero on weights `1..N`. Each has `N = Θ(d²)`. Incrementing the degree-1 coefficient of `F` produces a common zero. The corresponding `Q = 1 - F²` is Boolean of degree at most `2d`.

**Random `h`.** Twelve random cubics at `N = 8` all admit a degree-6 linear separator. The separator spaces have dimension between 115 and 131, and the capped enumeration returned UNKNOWN on every one. No random instance was used as a universal obstruction. The symmetric scans are reported only as statements about the symmetric class.

## What remains open

**UNKNOWN.** An explicit `α < 2` such that every degree-`d` polynomial at `N = α^d` lacks a Boolean separator of degree `2d`.

**UNKNOWN.** A family of Boolean separators with `N ≥ 2^d` for infinitely many `d`. The checked witnesses stop at `d = 6`.

**CONJECTURE.** The equality `B_sym(2d, d) = W(d)` continues past `d = 7`. It is checked only through `d = 7`.

The linear null-certificate method was already base 2 in Wave 52B. The Boolean constraint refutes some linear separators, including the symmetric cubic at `N = 14` and separator degree 4, and it does not by itself produce a sub-base-2 ceiling.

## Reproduction

```sh
python3 experiments/wave53b_forced_value2/run_wave53b.py
python3 scripts/verify_wave53b.py
```

The driver writes `experiments/wave53b_forced_value2/data/summary.json`. The verifier recomputes the symmetric linear thresholds, recompiles and reruns the symmetric Boolean scan, checks the two-block, `s = 1` and BBR witnesses, re-enumerates the `N = 14` cubic separator space, and rechecks that the `7+7` family has no degree-4 linear separator at `N = 14`. It prints `VERIFIED` and `TAMPER_REJECTED`.
