# Wave 35B: Huang signed hypercube and sensitivity on joint `(q, F)`

This wave applies Huang's signed-hypercube matrix, Cauchy interlacing,
Nisan–Szegedy / Tal sensitivity-versus-degree, and the induced discrete
Laplacian to the **joint** pair `(Z(q), P = 1 - F²)`. Routes that use
`Z(q)` alone are excluded.

Replay:

```
bash experiments/wave35b_huang_sensitivity/run_all.sh
```

The independent verifier prints `VERIFIED` and `TAMPER_REJECTED`.

## Verdict

No bound `N ≤ C · α^d` with `α < 2` is obtained, and `d = ω(log N)` is not
proved. The 1998 Tardos–Barrington barrier `Ω(log N)` is unchanged. No Lean
module is added.

The three Muse gates pass as consistency checks, not as a new ceiling:

| Gate | Check | Result |
|---|---|---|
| Degree 1 | Linear parity pairs exist through `N = 5 ≤ 6·1+1` | pass |
| BBR at `N = Θ(d²)` | Degree-2 pair at `N = 4`, degree-3 pair at `N = 9`, degree-3 pair at `N = 16` | pass |
| Random `q` | Degree-`d` samples at `N = 8,9,10` admit an `F_3` origin separator `P`; joint Huang/sensitivity stats recorded | pass |

## Joint invariant

Huang's matrix `A_N` satisfies `A_N² = N I`. For a weak-OR pair the
separator `P = 1 - F²` is `{0,1}`-valued on the cube, `P(0) = 1`, and
`P = 0` on `Z(q) \ {0}`. The joint vertex set used here is

```
U = Z(q) ∪ {x : P(x) ≠ 0}.
```

Cauchy interlacing forces every eigenvalue of the principal submatrix
`A_N[U]` into `[-√N, √N]`. On the BBR and symmetric witnesses the spectral
radius of `A_N[U]` saturates at `√N`. That identity is compatible with
every surviving length, including the degree-3 pair at `N = 16`.

## Why sensitivity-versus-degree does not transfer

Nisan–Szegedy, Tal, and Huang bound sensitivity against **real** degree.
The separator of a low-degree pair has small `F_3` degree and large real
degree:

| Pair | `N` | pair degree | `deg_{F_3}(P)` | real degree of `P` | `s(P)` |
|---|---:|---:|---:|---:|---:|
| linear parity | 5 | 1 | 2 | 5 | 5 |
| two-block | 10 | 2 | 4 | 10 | 10 |
| BBR indicator | 9 | 3 | 2 | 8 | 9 |
| `wt ≡ 0 (mod 4)` with `F = C(wt,3)` | 16 | 3 | 6 | 16 | 14 |

The real-degree gap is the obstruction. A transfer of the form
`real_deg(P) ≤ 2d` is already false at `N = 5`, `d = 1`. The inequality
`s(P) ≤ 2d` is likewise false on the same witness.

On random `q` the minimal `F_3` separator is typically not `{0,1}`-valued,
so it is not of the form `1 - F²`. Its `F_3` degree stays near `4` or `5`
at these lengths, while the real degree of the interpolant is typically
`N` and the joint spectral radius remains `√N`.

## `q`-alone Huang is inactive on the BBR zero set

For the weight-layer sets used by BBR, `Z(q)` is an independent set in the
hypercube: flipping one bit changes the weight by one. The induced maximum
degree is `0`, so Huang's `√N` conclusion does not apply to `Z(q)` alone.
The joint union `U` does pick up edges, and then `ρ(A_N[U]) = √N`.

## Not claimed

The design ceiling `N ≤ d(2^{d+1}+1)` and the flat-weight ceiling remain
the proved unrestricted bounds on `main`. This experiment does not improve
`N_max(d)` and does not produce a Lean theorem.
