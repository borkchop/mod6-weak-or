# Wave 42D: coupled Dirac-delta Fourier–Walsh and `F_3` uncertainty

## Verdict

The coupled identity is exact, and its real Walsh transform is flat. Combining
low `F_2`-degree of `q` with low `F_3`-degree of `P = 1 - F^2` does **not**
prove `N ≤ C · α^d` with `α < 2`, and does **not** prove `d = ω(log N)`.
The unrestricted lower bound remains the Tardos–Barrington scale `Ω(log N)`.
No Lean module is added.

## Coupled identity

Let `(q, F)` be a weak-OR pair on `{0,1}^N`, with `q(0) = F(0) = 0`. Write

```
a(x) = (1 + (-1)^{q(x)}) / 2 = 1_{q(x) = 0},
P(x) = 1_{F(x) = 0}.
```

Over `F_3`, `1 - F^2` equals this `{0,1}` lift. As an integer, `1 - F^2`
equals `-3` when `F = 2`. Every check uses the Boolean lift. Weak-OR is
exactly

```
δ_0(x) = a(x) · P(x).
```

The un-normalized Walsh transform of `δ_0` is identically `1`, so the
normalized spectrum is flat at `2^{-N}` on every character. Equivalently,
the Walsh transforms of `a` and `P` convolve to that flat spectrum.

The separator `P` has `F_3`-degree at most `2d`, and `a = 1 - q` has
`F_2`-degree at most `d`. Those algebraic degrees live in different
characteristics from the real Walsh basis.

## Why the `L_1 / L_2 / L_∞` upgrade stops

1. **Flatness is a rephrasing.** The convolution identity holds if and only
   if the pair is weak-OR. On the locked witnesses the Walsh error is `0`.
2. **Low algebraic degree does not sparsify the real spectrum.** On every
   listed witness, both `a` and `P` have real Fourier degree `N`. On the
   two-block pair at `N = 10`, `P` has `F_3`-degree `4` and full Walsh
   support of size `1024`. On the symmetric pairs at `N = 27` and `N = 36`,
   every Krawtchouk level of `a` and of `P` is nonzero, so both Walsh
   supports are full.
3. **Cross-characteristic degrees sit at the ambient dimension.** On those
   same witnesses, `deg_{F_3}(a) = N` and `deg_{F_2}(P)` is `N` or `N - 2`.
   The mixed lower bounds `deg_{F_3}(a) ≥ N - 2d` and `deg_{F_2}(P) ≥ N - d`
   hold and give no new ceiling.
4. **Young's inequality is compatible with growing `N`.** The flat spectrum
   forces `||â||_1 · ||P̂||_1 ≥ 1`. The inequality holds on every witness.
   The slack is already `> 10` at `N = 27` and larger at `N = 36`. Low
   `F_2`-degree of `a` does not cap `||â||_1` independently of `N`: a
   quadratic on `8` bits already has Walsh `L_1` strictly larger than `2^d`.
5. **`L_∞` of a `{0,1}` factor is its density.** For nonnegative `a` and
   `P`, `||â||_∞ = E[a]` and `||P̂||_∞ = E[P]`. The Cauchy–Schwarz and
   `L_1`–`L_∞` convolution bounds reduce to density comparisons and do not
   constrain `N` by a function of `d`.
6. **`F_3` characters are not a sparse dual basis on the cube.** The
   characters `ω^{α · x}` are not orthogonal on `{0,1}^N`. Low `F_3`-degree
   of `P` does not confine those character sums to support weight `≤ 2d`.
   On the `N = 5` and `N = 10` witnesses the `F_3`-character transform of
   `P` has full support `3^N`.
7. **Origin-separator degree does not count `|Z(q)|` by a binomial sum.**
   At `N = 27`, `|Z(q)| = 33,550,336` while `Σ_{k ≤ 6} C(27, k) = 397,594`.
   The counting engine applies only after extra difference-set structure,
   such as a linear zero subspace. That route returns the classical
   `Ω(log N)` bound.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| A. `N ≤ 6d + 1`, witness at `N = 5` | `(parity, weight mod 3)` is weak-OR at `N = 5`. No linear `F_3` partner exists at `N = 6` or `N = 7`. | Pass. The Dirac identities hold on the valid pair and do not claim a bound below `6d + 1`. |
| B. BBR scale `(2,10)`, `(3,27)`, `(4,36)` | Two-block pair `N = 10`, `d = 2`. Symmetric pairs `N = 27`, `d = 3` and `N = 36`, `d = 4`. The same symmetric formulae fail at `N = 28` and `N = 37`. | Pass. All three witnesses satisfy the coupled identity, and every uncertainty inequality that holds on them remains compatible with `N = Θ(d^2)`. |
| C. Coupled `q` and `P`; no `q`-alone `t`-overlaps | Replacing `P` by the constant `1` leaves the factor `a`. On seeded random `q`, that `q`-alone product is not `δ_0` and its Walsh transform is not flat. No overlap statistic of `Z(q)` is used. | Pass. Flatness and the convolution identity use both factors. |

## Locked witnesses

| pair | `N` | `d` | `deg_{F_2}(a)` | `deg_{F_3}(P)` | real deg `P` | Walsh support of `P` |
|---|---:|---:|---:|---:|---:|---|
| parity / residue mod 3 | 5 | 1 | 1 | 2 | 5 | full |
| two-block | 10 | 2 | 2 | 4 | 10 | full |
| symmetric `e_1+e_2+e_3` | 27 | 3 | 3 | 6 | 27 | full |
| symmetric `e_1+…+e_4` | 36 | 4 | 4 | 8 | 36 | full |

## Replay

```
bash experiments/wave42d_dirac_uncertainty/run_all.sh
```

The Python verifier prints `VERIFIED` and `TAMPER_REJECTED`.

## Not claimed

No bound `d = ω(log N)`. No bound `N ≤ C · α^d` with `α < 2`. No new
`N_max(d)` record. No Lean theorem.
