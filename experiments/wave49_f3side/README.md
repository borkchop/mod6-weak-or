# Wave 49: the F₃ side, `o₂(Z(F))` versus `s`, and the `1 − F²` square structure

**Question.** Can a lower bound `o₂(Z(F)) ≥ N/β^s` with `β < 2`, proved from the ternary side, beat the
Tardos–Barrington base 2? Two candidate sources were tested: the direct ternary-side descent, and the
square structure `1 − F²` that made `(d, s) = (1, 2)` stop at `N = 7`.

**Verdict.** Neither source gives an opening toward `β < 2`.

1. **The direct descent is Tardos–Barrington.** The natural ternary-side descent greedily builds a
   zero cube of `F`; its ceiling is exactly the Tardos–Barrington threshold. It is base 2, not 3.
2. **The mirrored wall is exactly base 2, and it is rigorous.** Any proof through product (zero-cube)
   duals needs `N ≳ 2^{s+1}/log₃(s+2)` at `d = s`, by a first-moment count. TB is within a factor
   `(s+1)·log₃(s+2)` of that wall.
3. **The square mechanism is a rigidity at Chevalley–Warning equality.** At `(1,2)` it is a global
   inconsistency of degree ≥ 2 in the coefficients of `F`. It does not recur at `s = 3`: there,
   explicit symmetric pairs attain the product bound exactly at `d = 0, 1, 3, 7`.

The one route the ternary side leaves open is **non-product duals**. On this side there is no
relaxation to blame, so no wall is known for them. But no technique for them exists either.

## Setting

A pair is a binary `g` (degree `≤ d`, `g(0) = 1`) and a ternary `F` (degree `≤ s`, `F(0) = 0`) with no
common nonzero point where `F = 0` and `g = 1`. Then `d_q = min_F o₂(Z(F))`, and this reduction is
**exact**. The binary-side route instead bounds `o₃(Z(q))`, which relaxes the separator `1 − F²` to an
arbitrary degree-`2s` polynomial. That relaxation is where the other session's `2^{Θ(d)}` wall lives.
The ternary side has no relaxation. So a ternary-side wall can only be a limit of a proof technique, or
an actual construction.

## 1. The direct ternary-side descent

**Lemma (greedy zero cube).** Let `F` have degree `≤ s` and `F(0) = 0`, and put
`B_t = Σ_{j=0}^{min(t,s−1)} C(t,j)(s−j)`.

- If `N ≥ Σ_{t<T} (2B_t + 1)`, then `F` vanishes on every union of some `T` disjoint nonempty blocks.
- Hence `o₂(Z(F)) ≥ T`, and
  `M(d,s) ≤ G(d,s) := Σ_{t=0}^{d} (2B_t+1) − 1 = (d+1) + 2 Σ_{i=1}^{s} (s+1−i)·C(d+1,i) − 1`.

*Proof.* Suppose blocks `B_0, …, B_{t−1}` already form a zero cube, and let `S` range over a fresh pool
of `2B_t + 1` variables.

- For `|I| ≤ s−1`, define the mixed differences
  `D_I(S) = Σ_{J⊆I} (−1)^{|I∖J|} [F(S ∪ B_J) − F(B_J)]`.
- Only monomials of `F` that meet `S` and every block of `I` survive. So `D_I` has degree `≤ s − |I|`
  in the indicator of `S`, vanishes at `S = ∅`, and vanishes identically when `|I| ≥ s`.
- Boolean Chevalley–Warning for this system (`Π(1 − D_I²) = δ₀` would have degree `≤ 2B_t`) gives a
  common zero `S ≠ ∅`.
- Möbius inversion gives `F(S ∪ B_I) = F(B_I) + Σ_{J⊆I} D_J(S) = 0`.

Collapsing onto the `T` blocks turns `g` into `δ₀` on `{0,1}^T`, which has F₂-degree `T`. ∎

The ceiling matches every known exact edge, and on the diagonal it is the TB threshold:

| check | result |
|---|---|
| `s = 1` row | `G(d,1) = 3d + 2`, Wave 47's theorem, tight |
| `d = 0` column | `G(0,s) = 2s`, tight |
| diagonal `d = s` | `G(d,d) = (d+1)(2^{d+1} − 1) − 1`, the TB threshold of Wave 24F, for every `d` |

So TB's 1998 argument ("restrict the ternary factor first") *is* the ternary-side greedy product-dual
descent. Its base is 2, because a `T`-dimensional zero cube must control `Σ_{j≤s} C(T,j)` unions, which is
`2^T − 1` when `T = s + 1`.

For fixed `s` the ceiling is polynomial in `d`. At `s = 2` it is `M(d,2) ≤ d² + 6d + 4`, against the
binary-side design ceiling `4·2^d + d`.

A derivative-style descent that mirrors `CubicDesign.separator_bound` is worse. Forcing a ternary zero
needs a 3-term progression `F(x), F(x) + c, F(x) + 2c`, so each ternary degree would cost a factor 3 on the
binary degree. This is a heuristic; that descent was not formalized here.

## 2. The mirrored wall for product duals (rigorous)

Let `F` be uniformly random of degree `≤ s`, and fix `T` disjoint blocks.

- The collapsed coefficients `(F∘φ)_I` for `1 ≤ |I| ≤ s` are independent and uniform: each `I` owns the
  transversal monomial that has one representative per block.
- So the probability that the blocks form a zero cube is `3^{−Σ_{j=1}^{s} C(T,j)}`.
- There are at most `(T+1)^N` block families.

Hence, if `N·log₃(d+2) < Σ_{j=1}^{s} C(d+1, j)`, some `F` has no zero cube of dimension `d + 1`. No
product-dual argument can then certify `d_q > d`.

| `d = s` | product bound | TB = greedy `G` | design `2^d·2s + d` | product-dual wall |
|---:|---:|---:|---:|---:|
| 2 | 14 | 20 | 18 | 5 |
| 3 | 27 | 59 | 51 | 10 |
| 4 | 44 | 154 | 132 | 19 |
| 6 | 90 | 888 | 774 | 67 |
| 8 | 152 | 4598 | 4104 | 244 |

The wall grows like `2^{s+1}/log₃(s+2)`, so **β < 2 is impossible for every product-dual proof**; only the
polynomial prefactor `(s+1)·log₃(s+2)` is open. At fixed `s` the wall is `~ d^s/(s!·log₃ d)`. So even a
*linear-in-d* bound (for example `M(d,2) = O(d)`) needs non-product duals.

## 3. The square structure `1 − F²`

### Why `N = 8` fails at `(1,2)`

1. **Reduction.** Write `g = 1 + Σ_{i∈A} x_i`, with `a = |A|` and `b = N − a`.
2. **Pairing collapses.** Pairing up `A` gives cubes of dimension `⌊a/2⌋ + b` inside `{g = 1}`. Boolean
   Chevalley–Warning forces `⌊a/2⌋ + b ≤ 4`. At `N = 8` only `(a,b) = (8,0)` and `(7,1)` survive.
3. **Equality.** In both cases each of the 105 collapses sits **exactly at the CW threshold**
   `4 = 2s`, so the collapsed quadratic `G_M` satisfies `1 − G_M² = δ₀` identically.
   - Exactly 114 quadratics on `{0,1}^4` have this property ([log](data/anisotropic4.log)).
   - The top coefficient gives the hafnian identity `C₁₂C₃₄ + C₁₃C₂₄ + C₁₄C₂₃ = 1`, where `C_ij`
     are block sums of `F`'s quadratic coefficients.
4. **Contradiction** (SAT, [log](data/haf_sat.log)).
   - `(7,1)`: the hafnian identities alone are already inconsistent.
   - `(8,0)`: the hafnian identities are consistent, but the full identities `1 − G_M² = δ₀` are not.
5. **The contradiction is global** ([cores](data/haf_cores.log)).
   - Shrunken cores have 64 collapses for `(7,1)` and 38 for `(8,0)`.
   - For `(7,1)`, the 15 hafnian identities of the collapses inside one 6-set are satisfiable.
   - Linearising the `(7,1)` system, with each product `q_e r_u` treated as a new unknown, gives a
     consistent system.
   - So any Nullstellensatz certificate needs degree ≥ 2: it uses the rank-one (square) structure,
     not just degree.
6. **Contrast with the relaxation.** Replacing `1 − G²` by an arbitrary degree-4 `P` makes every
   identity linear and satisfiable, which is Wave 48's `o₃(S_A) ≤ 4`.

The arithmetic behind it is Lucas's theorem.

- A quadratic sees only `w mod 3`, since `C(w,2) ≡ C(w₀,2)`.
- The next ternary digit `w₁ ≡ C(w,3)` is cubic, so degree-4 separators see it but squares of
  quadratics do not.

### It does not generalize

At `s = 3`, `F` sees `w₁`. Fully symmetric pairs then **attain the product bound**
`N + 1 = (d+1)(2s+1)` ([witnesses](witnesses/), [table](data/symsym.jsonl)):

| d | N | F | g |
|---:|---:|---|---|
| 0 | 6 | `e₁ + 2e₂ + e₃` | `1` |
| 1 | 13 | `e₁ + e₃` | `1 + e₁` |
| 3 | 27 | `e₂ + 2e₃` | `Σ_{j≤3} e_j` |
| 7 | 55 | `e₃` | `Σ_{j≤7} e_j` |

So at `(1,3)` every collapse is again at CW equality, and the equality identities are satisfiable.

The square effect amounts to the gap between what degree `s` and degree `2s` can see, which is at most one
ternary digit. That means a constant factor (≤ 3) or an additive equality rigidity, never a change of
exponential base. The product bound is tight wherever this table and Waves 47–48 reach it:

| row or cells | tight |
|---|---|
| `s = 1` | every `d` |
| `d = 0` | every `s` |
| `s = 3` | `d = 1, 3, 7` |

It is not tight at `s = 2`, where the conjecture is `3d + 4`.

## 4. Measurements of `o₂(Z(F))` (`o2lib.c`, exact F₂ elimination)

| N | `s=2` random | `s=2` best structured | `s=2` bound | `s=3` random | `s=3` best structured | `s=3` bound |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 3.2 | 2 | 1 | 3.2 | 1 | 1 |
| 10 | 4.0 | 2 | 2 | 4.0 | 1 | 1 |
| 12 | 5.0 | 3 | 2 | 5.0 | 1 | 1 |
| 13 | 6.0 | 3 | 2 | 6.0 | 1 | 1 |
| 14 | 6.0 | 4 | 2 | 6.0 | 2 | 2 |

- **Random and high-rank (homogeneous) `F`.** `o₂ ≈ N/2 − 1`, independent of `s`
  ([s=2](data/s2_survey.jsonl), [s=3](data/s3_survey.jsonl)).
- **Worst cases are structured.** These are the norm family `N = 3d + 2s` and, at `s = 3`, symmetric `F`
  on the product bound. Simulated annealing ([s=2](data/ls_s2.jsonl), [s=3](data/ls_s3.jsonl)) found
  nothing below them.
- **How the worst case scales with `s`.** The worst `o₂/N` decays polynomially in `s` (≈ `1/(2s+1)` at
  best), not like `β^{−s}`.

**Product duals against the truth** ([N=10](data/rank_N10.jsonl), [12](data/rank_N12.jsonl),
[14](data/rank_N14.jsonl)). For quadratics, the largest zero cube matches `o₂` for low-rank or
structured `F`. It falls behind for generic `F`:

| N | `o₂` (generic) | largest zero cube |
|---:|---:|---:|
| 12 | 5 | 4 |
| 14 | 6 | 5 |

For generic `F` the gap keeps growing: `o₂` is measured at about `N/2`, while the first-moment count caps the zero-cube dimension at `O(√(N log N))`. So the hard instances for the
inequality (structured `F`) are exactly where product duals work. The instances where product duals fail
(generic `F`) have large `o₂` for counting reasons.

**The opening, if any, is a structure-versus-randomness dichotomy for ternary polynomials**: product
duals on the structured side, dimension-counting F₂-duals on the pseudorandom side. Its cost is unknown.
General polynomial regularity loses tower-type bounds. A clean test case is a rank dichotomy proving
`M(d,2) = O(d)`, which product duals provably cannot give.

## Verification

`scripts/verify_f3side.py` shares no code with this directory. Both checks print `VERIFIED` and
`TAMPER_REJECTED` ([log](data/verify.log)).

- **`witness` mode.** It checks the four `s = 3` witnesses on all weights, and for `N ≤ 16` also on the
  full cube, monomial by monomial. Tampers: `g + 1`, claim `N + 1`, perturb `a₁`, claim `deg g ≤ d − 1`.
- **`ceiling` mode.** It re-derives `G` and checks it against the TB threshold for `d ≤ 79`, the `s = 1`
  row, and the `d = 0` column. Tamper: an off-by-one claim.
- **`(1,2)` cross-check.** The full-identity SAT instances above are UNSAT, which reproduces Wave 48's
  `M(1,2) = 7` with an independent encoding.

## Reproduce

```sh
gcc -O3 -march=native -shared -fPIC -o o2lib.so o2lib.c
python3 calib.py                                   # o2 engine against s = 1 and norm-family values
python3 survey.py 2 6,7,8,9,10,11,12,13,14 1       # random / homogeneous / sparse / norm / symmetric
python3 symsym.py 8 8                              # symmetric maxima vs product bound
python3 greedy_cube.py                             # ceilings, barrier, greedy on random F
python3 haf_sat.py                                 # square structure at (1,2), N = 8
python3 sym_witness.py && python3 ../../scripts/verify_f3side.py witness witnesses/*.json
python3 ../../scripts/verify_f3side.py ceiling
```
