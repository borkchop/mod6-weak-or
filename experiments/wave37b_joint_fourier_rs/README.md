# Wave 37B: joint `(q, F)` Fourier / Razborov–Smolensky coupling

## Verdict

The joint product identity is real, and its real Walsh transform is flat.
That coupling does **not** prove `d = ω(log N)` and does **not** prove
`N ≤ C · α^d` with `α < 2`. The unrestricted lower bound remains the
Tardos–Barrington scale `Ω(log N)`. No Lean module is added.

## Joint identity

Let `(q, F)` be a weak-OR pair on `{0,1}^N`, with `q(0) = F(0) = 0`.
Write

```
a(x) = 1_{q(x) = 0},
b(x) = 1_{F(x) = 0}.
```

Both functions take values in `{0,1}`, both equal `1` at the origin, and
weak-OR is exactly the statement `a(x) b(x) = δ_0(x)`. The un-normalized
Walsh transform of `δ_0` is identically `1`, so the expectation transform
is flat at `2^{-N}` on every character.

The Boolean lift matters. Over `F_3`, `1 - F^2` equals `b`. As an integer,
`1 - F^2` equals `-3` when `F = 2`. Every check below uses the `{0,1}` lift.

The separator polynomial `1 - F^2` has `F_3`-degree at most `2d`, so
`deg_{F_3}(b) ≤ 2d`. The origin indicator has `F_3`-degree `N` and
`F_2`-degree `N`. Multilinearity on the cube therefore gives the necessary
mixed-characteristic bounds

```
deg_{F_3}(a) ≥ N - 2d,
deg_{F_2}(b) ≥ N - deg(q).
```

These inequalities use both factors. They lower-bound mixed degree. They do
not upper-bound `N` by a function of `d`.

## Why the Fourier / Smolensky upgrade stops

1. **Flatness is a rephrasing.** The identity `hat(a · b) ≡ 2^{-N}` holds
   if and only if the pair is weak-OR. On the locked witnesses the Walsh
   error is `0`.
2. **Mixed degrees sit at the ambient dimension.** On the two-block pair
   at `N = 10`, `d = 2`, one has `deg_{F_3}(a) = 10` and `deg_{F_2}(b) = 10`.
   The necessary bounds `≥ 6` and `≥ 8` hold and give no new ceiling.
   The BBR pair at `N = 16` has `deg_{F_3}(a) = 14`, still far above
   `N - 2d = 0`.
3. **Real Fourier support of `b` is compatible with low `F_3` degree.**
   The two-block separator has `deg_{F_3}(b) = 4` and full Walsh support
   of size `1024`. Low `F_3` degree does not sparsify the real spectrum.
4. **Hamming approximation loses the origin.** `δ_0` agrees with the zero
   function on `2^N - 1` points. A Razborov–Smolensky argument that only
   preserves correlation or agreement on most inputs therefore drops the
   unique common zero. The exact product is required, and the exact product
   returns the mixed-degree lower bounds above.
5. **Mixed degree of the factors is the ambient dimension.** On the
   degree-1 pair at `N = 5`, `deg_{F_3}(a) = 5`. On the two-block pair,
   both mixed degrees equal `N`. A mixed-degree or real-degree bound that
   depends only on `d` is therefore unavailable, and the product identity
   cannot force `d = ω(log N)`.
6. **Coordinate restrictions preserve weak-OR.** Setting the last `k`
   coordinates of the two-block pair to `0` leaves a weak-OR pair. The
   restricted Fourier data satisfy the same identities and do not produce
   a branching factor below `2`.
7. **A subspace on which `q` vanishes returns the classical separator
   constraint.** On such a set, `b` is the origin indicator, so the
   `F_3` origin degree is at most `2d`. That is the counting engine already
   behind `Ω(log N)`.

## Muse gates

| Gate | Check | Result |
|---|---|---|
| Degree 1, `N ≤ 6d + 1` | `(parity, weight mod 3)` is weak-OR at `N = 5`. No linear `F_3` partner exists at `N = 6` or `N = 7`. | Pass. The joint identities hold on the valid pair and do not claim a bound below `6d + 1`. |
| BBR, `N = Θ(d^2)` | Two-block pair `N = 10`, `d = 2`. Weight-mod-4 / weight-mod-3 pair `N = 11`, `d = 3`. | Pass. Both witnesses satisfy `N ≥ d^2`, and the joint identities hold on them. |
| Random `q` | Seeded random degree-`d` polynomials have `deg_{F_3}(1 - q) ≥ N - 2d` with no partner. The product `a · b` is flat if and only if a partner is present. | Pass. The invariant uses both `q` and `F`. The mixed-degree inequality alone is not a sufficient obstruction. |

The `q`-alone routes stay unused: every recorded obstruction is a statement
about the product `a · b`, the joint mixed degrees, or the partner `F`.

## Locked witnesses

| pair | `N` | `d` | `deg_{F_3}(a)` | `deg_{F_2}(b)` | Walsh flat |
|---|---:|---:|---:|---:|---|
| parity / residue mod 3 | 5 | 1 | 5 | 5 | yes |
| two-block | 10 | 2 | 10 | 10 | yes |
| weight mod 4 / residue mod 3 | 8 | 3 | 6 | 8 | yes |
| weight mod 4 / residue mod 3 | 11 | 3 | 11 | 11 | yes |
| weight mod 4 / indicator mod 9 | 16 | 8 | 14 | 16 | yes |

## Replay

```
bash experiments/wave37b_joint_fourier_rs/run_all.sh
```

The Python verifier and the independent C verifier each print `VERIFIED`
and `TAMPER_REJECTED`.

## Not claimed

No bound `d = ω(log N)`. No bound `N ≤ C · α^d` with `α < 2`. No new
`N_max(d)` record. No Lean theorem.
