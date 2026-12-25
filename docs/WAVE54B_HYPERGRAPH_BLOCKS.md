# Wave 54B: hypergraph and projective-incidence block coupling

## Verdict

No verified construction in this wave has weak-OR degree `o(√N)`, and no
verified pair beats the standing two-block lengths `66` at degree `6`, `77`
at degree `7`, or `88` at degree `8`.

The finite searches do show that non-symmetric cross-block coupling is a
real degree of freedom: uncoupled equal blocks collapse far below the
single-block length `W(d)`, while coupled blocks recover strictly larger
covers. That recovery stayed inside the standing records on every instance
that was decided.

No Lean module is added.

## Setting

The repository origin convention is used. A weak-OR pair is a binary
polynomial `q` and a ternary polynomial `F`, both of degree at most `d` and
both zero at the origin, such that every nonzero Boolean point is nonzero
for at least one of them.

The points are partitioned into `b` blocks of sizes `n_1, …, n_b`. Both
polynomials are block-symmetric: they depend on a Boolean input only
through the block weights `a = (a_1, …, a_b)`. In the binomial basis,

```
q(a) = Σ_e q_e Π_i binom(a_i, e_i)   (mod 2),
F(a) = Σ_e F_e Π_i binom(a_i, e_i)   (mod 3),
```

with `1 ≤ Σ e_i ≤ d`. A coupling family restricts the allowed supports
`{i : e_i > 0}`:

- `uni`: support of size at most `1` (no cross-block monomials);
- graph families: support contained in an edge of a cycle, path, star,
  matching, or complete graph;
- Fano / STS(9) / PG(2,3): support contained in a line of the incidence
  geometry;
- `complete`: every monomial of total degree at most `d`.

`S_b`-invariant coupling means that coefficient vectors are constant on
orbits of the automorphism group of the support family. The unrestricted
family already contains every symmetric and every non-symmetric coupling
of degree `d`.

By Lucas, `q` depends on each block weight modulo `P_2(d)`, the least
power of `2` greater than `d`, and `F` depends on each block weight modulo
`P_3(d)`, the least power of `3` greater than `d`.

Standing comparison lengths, rechecked in this wave where noted:

| `d` | `W(d)` | two-block max `N` | `W(d)/d^2` |
|---:|---:|---:|---:|
| 6 | 62 | 66 | 1.722 |
| 7 | 71 | 77 | 1.449 |
| 8 | 80 | 88 | 1.250 |
| 9 | 151 | 153 | 1.864 |
| 10 | 184 | — | 1.840 |
| 11 | 227 | — | 1.876 |
| 12 | 270 | — | 1.875 |

The two-block maxima are the Wave 44 exhaustive values. The values
`W(d)` for `d ≤ 12` were recomputed here by exhaustive enumeration of the
ternary coefficients and an `F_2` linear solve for `q`.

## What is proved

**PROVED (single-block restriction).** Fix a weak-OR pair of degree `d` on
blocks of sizes `n_1, …, n_b`. Set every block except block `i` to weight
`0`. The restricted pair is a degree-`d` symmetric pair on block `i`,
zero at weight `0`, and nonzero on every weight in `[1, n_i]`. Therefore

```
n_i ≤ W(d)
```

for every block. Coupling terms of total degree at most `d` restrict to
univariate binomials of degree at most `d` on the surviving block, so the
same cap applies to every coupling family considered here.

**PROVED (zero-block restriction).** Setting any subset of blocks to
weight `0` yields a degree-`d` weak-OR pair on the remaining blocks.
Every `k`-subset therefore has total size at most the unrestricted
`k`-block maximum `N_k(d)`. In particular Wave 44's exhaustive three-block
decision at degree `6` gives `N_3(6) ≤ 66`.

**PROVED (period collision).** If `n_i ≥ lcm(P_2(d), P_3(d))`, the point
with `a_i = lcm(P_2(d), P_3(d))` and all other weights `0` has the same
`(q, F)` value as the origin. Every block therefore satisfies
`n_i < lcm(P_2(d), P_3(d))`. For the degrees in the table above this cap
is weaker than `n_i ≤ W(d)`.

**PROVED (fixed number of blocks).** If `b` does not grow with `d`, then

```
N = Σ n_i ≤ b · W(d).
```

The recomputed values satisfy `W(d) < 2 d^2` for every `6 ≤ d ≤ 12`.
Any uniform bound `W(d) = O(d^2)` therefore forces `N = O(d^2)` and
`d = Ω(√N)` for every fixed `b`, including every fixed graph or
projective-incidence coupling on a fixed number of blocks. An
`o(√N)` construction in this model requires `b = b(d) → ∞`.

**PROVED (diagonal restriction is weaker than the single-block cap).**
The equal-weight slice `a_1 = ⋯ = a_b = w` must be covered for
`1 ≤ w ≤ min n_i`. The restricted functions are periodic of periods
`P_2(d)` and `P_3(d)`, so `min n_i < lcm(P_2(d), P_3(d))`. Products of
binomials can raise binomial degree, so the diagonal pair need not be a
degree-`d` symmetric pair and need not inherit the cap `W(d)`. The
single-block restriction already supplies the stronger inequality
`n_i ≤ W(d)`.

**PROVED (line restriction).** If every monomial support is contained in
a line of size `s`, then setting every block outside one line to weight
`0` yields an unrestricted `s`-block pair of degree `d`. For the Fano
plane, `s = 3`, so `3m ≤ N_3(d)` on equal blocks of size `m`. At degree
`6` this is `m ≤ 22`. The mission target `7 × 11 = 77` is not excluded
by that inequality.

**PROVED (fixed `b` cannot reach `N = ω(d^2)`).** This is the fixed-`b`
statement above. It does not rule out a growing family
`b(d) · m(d) = ω(d^2)` with `m(d) ≤ W(d)`.

## Uncoupled blocks

**CHECKED.** Equal uncoupled blocks have the following exact thresholds.
Each SAT line is a stored witness, checked on the full weight box. Each
UNSAT line is a Kissat decision on the Wave 54B encoder.

| family | `d` | largest SAT `m` | `N` | first UNSAT `m` |
|---|---:|---:|---:|---:|
| 4 equal blocks, `uni` | 6 | 6 | 24 | 7 |
| 4 equal blocks, `uni` | 7 | 7 | 28 | 8 |
| 4 equal blocks, `uni` | 8 | 8 | 32 | 9 |
| 7 equal blocks, `uni` | 6 | — | — | 1 and 2 |
| 9 equal blocks, `uni` | 6 | — | — | 1 and 2 |
| 13 equal blocks, `uni` | 6 | — | — | 1 |

The `m = 1` UNSAT claims for `7` and `9` blocks at degree `6` were
reproved by exhaustive enumeration of all `3^b` ternary coefficient
tuples, independent of the SAT solver. On blocks of size `1` the degree
bound does not matter once `d ≥ 1`.

Uncoupled equal blocks therefore sit far below `W(d)`. Cancellation in
the sums `Σ h_i(a_i)` and `Σ F_i(a_i)` is an obstruction, and the
obstruction gets stronger as `b` grows: seven uncoupled bits of degree
`6` are already impossible.

A univariate witness is also a witness for every larger coupling family
on the same blocks, because univariate monomials remain legal. Thus
unrestricted, star, path, cycle, and matching 4-block families at degree
`6` all admit `N = 24`. That lower bound is far below the two-block
record `66`.

## Coupled 4-block searches at degree 6

**CHECKED, witnesses.** The following covers were found and then
rechecked on every nonzero weight tuple:

| family | blocks | `N` | `N/d^2` |
|---|---|---:|---:|
| star | `(5,5,5,5)` | 20 | 0.556 |
| matching | `(5,5,5,5)` | 20 | 0.556 |
| unrestricted | `(5,5,5,5)` | 20 | 0.556 |
| `S_4`-invariant unrestricted | `(5,5,5,5)` | 20 | 0.556 |
| unrestricted, from the univariate cover | `(6,6,6,6)` | 24 | 0.667 |
| star, from the univariate cover | `(6,6,6,6)` | 24 | 0.667 |

The `S_4`-invariant search found a cover at the same length as the
non-symmetric unrestricted search. No comparison at a larger equal
length was completed.

**CHECKED, N = 67.** Kissat proved UNSAT for the unrestricted 4-block
shapes

```
(1,1,1,64), (1,1,2,63), (1,1,3,62), (1,3,3,60), (3,3,3,58).
```

The shape `(1,1,65)` is a three-block shape and is likewise UNSAT,
matching Wave 44. The shapes

```
(1,1,4,61), (1,2,2,62), (2,2,2,61), (4,4,4,55), (1,4,31,31), (5,5,5,52)
```

timed out and remain UNKNOWN. In particular the mission targets
`4 × 17`, `4 × 18`, `4 × 19`, and `4 × 20` were not decided.

The decided shapes show that the two-block record `(4, 62)` cannot be
padded by one, two, or three extra points arranged as additional blocks
of sizes `1` or `3`. They do not decide the 4-block maximum.

**CHECKED, three blocks at degree 6.** The equal shape `(22, 22, 22)` is
UNSAT, so three equal blocks do not reach `N = 66`. The unbalanced
shapes `(4, 31, 31)` and `(2, 2, 62)` are SAT and give stored covers of
length `66`. Combined with Wave 44, the three-block maximum at degree
`6` is exactly `66`.

## Degree 7 and degree 8

**CHECKED.** The balanced three-block shape `(25, 25, 25)` at degree `7`
is SAT. The stored witness covers `N = 75`, with `N/d^2 = 1.531`. This
matches the local claim that the balanced three-block split is
satisfiable, and it stays below the two-block record `77`.

**CHECKED.** Unrestricted 4-block covers exist at `(7,7,7,7)` for degree
`7` and `(8,8,8,8)` for degree `8`, both inherited from the univariate
witnesses. A longer anneal at degree `7` on `(8,8,8,8)` stopped with
`22` inconsistent `F_2` rows and did not find a cover. That search
failure is not an UNSAT proof.

The targets `4 × 25 = 100` at degree `7` and `4 × 33 = 132` at degree
`8` remain OPEN. The three-block restriction does not kill `4 × 25`:
every triple of those blocks has size `75`, and `(25, 25, 25)` is SAT.

## Fano, STS(9), and PG(2,3)

**CHECKED.** Without coupling, seven blocks of size `1` or `2` are
UNSAT at degrees `6`, `7`, and `8`, and nine or thirteen blocks of size
`1` are UNSAT at degree `6`. Any growing-`b` construction in this model
must use cross-block monomials.

**OPEN.** Fano-line coupling at degree `6` was not decided even at
`m = 2`. The SAT encoding at that size already has about `2.4` million
clauses and timed out. Residue-pair annealing reached `6` inconsistent
rows and did not find a cover. The same encoding barrier blocked
STS(9) and PG(2,3) at the mission lengths `7 × 11`, `7 × 15`,
`9 × m`, and `13 × m`.

No growing ratio `N / d^2 > 2` was obtained, and no infinite family
with `b · m = ω(d^2)` was constructed.

## Theoretical status of an `ω(d^2)` escape

The single-block restriction caps each block by `W(d)`, not the total
length. If `b(d) → ∞` and each block stays near `W(d)`, the product
`b(d) W(d)` is `ω(d^2)` whenever `W(d) = Θ(d^2)`. The low-support
restrictions proved above do not forbid that regime.

What they do forbid is an escape that keeps `b` bounded, and an escape
that uses no cross-block monomials. The finite evidence is consistent
with a hard ceiling near the two-block records, and it is also
consistent with a larger coupled cover that the present SAT encodings
did not reach. The asymptotic question for growing `b` remains OPEN.

A diagonal or low-support restriction that forced `N = O(d^2)` for
every `b` was not found. The obstruction that is proved is the fixed-`b`
bound `N ≤ b W(d)`.

## What remains open

**OPEN.** The unrestricted 4-block maxima at degrees `6`, `7`, and `8`.

**OPEN.** Whether four blocks of sizes `17` to `20` can beat `N = 66`
at degree `6`.

**OPEN.** Whether `(25, 25, 25, 25)` is satisfiable at degree `7`.

**OPEN.** Fano, STS(9), and PG(2,3) coupling at the mission lengths.

**OPEN.** An infinite coupled family with `N / d^2 → ∞`.

**OPEN.** A restriction theorem that caps growing-`b` hypergraph
coupling by `O(d^2)`.

## Reproduction

```bash
g++ -O3 -std=c++17 -o experiments/wave54b/engine experiments/wave54b/engine.cpp
g++ -O3 -std=c++17 -o experiments/wave54b/sat_decide experiments/wave54b/sat_decide.cpp
g++ -O3 -std=c++17 -o experiments/wave54b/wd experiments/wave54b/wd.cpp
python3 scripts/verify_wave54b.py
```

The verifier reloads every stored witness, recomputes `math.comb` on the
raw block weights, checks the full box, rechecks the standing two-block
pair of length `66`, reproves the `m = 1` uncoupled obstructions for
`7` and `9` blocks, and rejects a one-coefficient tamper of each
witness. It prints `VERIFIED` and `TAMPER_REJECTED`.

SAT decisions used Kissat 4.0.5. Those UNSAT lines have no DRAT
certificates. UNKNOWN means the solver hit its time limit.
