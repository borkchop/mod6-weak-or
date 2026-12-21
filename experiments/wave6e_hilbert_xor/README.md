# Wave 6E — Hilbert function, Groebner footprint, XOR amplification

**HILBERT FULL / XOR AMPLIFIES**

On every instance whose Hilbert function was computed through degree `o-1`,
the first `F_3` monomial dependence on `Z'(q)` appears at exactly the origin
degree: `k_dep(q) = o_{F_3}(Z(q))`. There is no gap in which `ker(E)` is large
but trapped inside `{P : P(0) = 0}`. Through degree `o-1` the evaluation
matrix has full column rank, so every polynomial of degree `<= o-1` that
vanishes on `Z'(q)` is identically zero.

XOR direct sum does not collapse. For the tested pairs,
`o(Z(q_1 xor q_2))` is at least `o(Z(q_1) x Z(q_2))` and usually at least
`o_1 + o_2`. The symmetric cubic, whose own origin degree stays at `1` or
`2` on 5 to 8 bits, jumps to `6..10` after one XOR. The off-diagonal block
`Z^c(q_1) x Z^c(q_2)` does not produce BBR `sqrt(N)` collapse on these
arities.

No Lean file was added. No pull request.

## Definitions

`Z'(q) = Z(q) \ {0}`. `h(k)` is the rank increase, over `F_3`, of the
evaluation of multilinear monomials of degree `k` on `Z'(q)`.
`k_dep(q)` is the least `k` with `h(k) < C(N,k)`.
`o_{F_3}(Z(q))` is the least degree of a multilinear `P` with `P(0)=1` and
`P=0` on `Z'(q)`.

Always `k_dep(q) <= o(Z(q))`, because a separator of degree `o` is a nonzero
polynomial vanishing on `Z'(q)`. If the Hilbert function is full through
degree `K`, then `o > K`.

The Groebner footprint is the set of non-pivot monomials of degree `k_dep`
in graded combination order.

## Track 1

| instance | N | o | k_dep | gap | h at k_dep | C(N,k_dep) | lead |
|---|---:|---:|---:|---:|---:|---:|---:|
| low-cube cubic | 14 | 7 | 7 | 0 | 1571 | 3432 | 1861 |
| GL cubic | 12 | 6 | 6 | 0 | 413 | 924 | 511 |
| GL cubic | 16 | 8 | >6 | — | full through 6 | — | 0 |
| `e1+e2+e3` | 12 | 3 | 3 | 0 | 208 | 220 | 12 |
| `e1+e2+e3` | 14 | 3 | 3 | 0 | 363 | 364 | 1 |
| `e1+e2+e3` | 16 | 4 | 4 | 0 | 1804 | 1820 | 16 |
| `e1+e2+e3` | 18 | 4 | 4 | 0 | 3059 | 3060 | 1 |
| `e1+e2+e3` | 20 | 5 | 5 | 0 | full through 4 | — | — |
| `Tr(x^7)` | 12 | 6 | 6 | 0 | 437 | 924 | 487 |
| `Tr(x^7)` | 15 | 7 | 7 | 0 | full through 6 | — | — |
| `Tr(x^7)` | 16 | 8 | >6 | — | full through 6 | — | 0 |
| elliptic r=6 | 12 | 6 | 6 | 0 | 429 | 924 | 495 |
| elliptic r=8 | 16 | 8 | >6 | — | full through 6 | — | 0 |
| Dickson r=6 | 12 | 6 | 6 | 0 | 431 | 924 | 431 |
| Dickson r=8 | 16 | 8 | >6 | — | full through 6 | — | 0 |
| random cubic | 12 | 6 | 6 | 0 | 453 | 924 | 471 |
| random quartic | 12 | 6 | 6 | 0 | — | 924 | 419 |
| random cubic | 14 | 7 | 7 | 0 | — | 3432 | 1669 |
| random quartic | 14 | 7 | 7 | 0 | — | 3432 | 1717 |
| random cubic | 16 | 8 | 8 | 0 | full through 7 | — | — |
| random quartic | 16 | 8 | >6 | — | full through 6 | — | 0 |

The Wave 5B low-cube cubic at `N=14` has coordinate cube dimension `2` and
`o=7`, matching the earlier scaling row. Its Hilbert function is full
through degree `6`.

For `e1+e2+e3`, the first deficiency is tiny: `1` when `N ≡ 2 (mod 4)` and
`N` when `N ≡ 0 (mod 4)`, at degree `o`. The same `k_dep = o` pattern holds
for the low-cube, GL, trace, elliptic, Dickson, and random rows that were
decided through degree `o`.

`N=18` random origin degrees did not finish inside the per-script cap.
Several `N=16` rows are full through degree `6` with `o=8`, so
`7 <= k_dep <= 8`. The random cubic at `N=16` was continued through degree
`7`, stayed full, and therefore has `k_dep = 8 = o`.

## Track 2

| pair | N | o1 | o2 | o(xor) | o(product) | o1+o2 | rank(E) | rank(G') | K |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `e2 xor e2` | 4+4 | 1 | 1 | 4 | 2 | 2 | 92 | 77 | 3 |
| `e2 xor e2` | 5+5 | 2 | 2 | 6 | 4 | 4 | 359 | 295 | 4 |
| `e2 xor e2` | 6+6 | 2 | 2 | 6 | 4 | 4 | 794 | 745 | 4 |
| `e2 xor e2` | 7+7 | 2 | 2 | 7 | 4 | 4 | 1471 | 1365 | 4 |
| `e2 xor e2` | 8+8 | 2 | 2 | 8 | 4 | 4 | 2517 | 2460 | 4 |
| `e2 xor e2` | 6+10 | 2 | 4 | 8 | 6 | 6 | 2517 | 1600 | 4 |
| parity xor parity | 4+4 | 2 | 2 | 4 | 4 | 4 | 93 | 93 | 3 |
| parity xor parity | 8+8 | 4 | 4 | 8 | 8 | 8 | 2517 | 2517 | 4 |
| random quad xor | 6+6 | 3 | 4 | 7 | 7 | 7 | 794 | 782 | 4 |
| random quad xor | 8+8 | 4 | 5 | 9 | 9 | 9 | 2517 | 2506 | 4 |
| `e3 xor e3` | 5+5 | 2 | 2 | 5 | 4 | 4 | 360 | 310 | 4 |
| `e3 xor e3` | 8+8 | 5 | 5 | 10 | 10 | 10 | 2517 | 2055 | 4 |
| `e123 xor e123` | 5+5 | 1 | 1 | 6 | 2 | 2 | 385 | 384 | 4 |
| `e123 xor e123` | 6+6 | 1 | 1 | 6 | 2 | 2 | 794 | 647 | 4 |
| `e123 xor e123` | 7+7 | 1 | 1 | 8 | 2 | 2 | 1471 | 1393 | 4 |
| `e123 xor e123` | 8+8 | 2 | 2 | 10 | 4 | 4 | 2517 | 2393 | 4 |
| random cubic xor | 5+5 | 2 | 2 | 6 | 4 | 4 | 385 | 385 | 4 |
| random cubic xor | 7+7 | 3 | 4 | 7 | 7 | 7 | 1471 | 1471 | 4 |

`Z(q_1) x Z(q_2)` sits inside `Z(q_1 xor q_2)`, so `o(product) <= o(xor)`
on every row. Equality holds for the random and `e3` pairs once both sides
are large enough. The symmetric cubic is the opposite extreme: the product
stays at `o=2` or `4`, while the XOR zero set, enlarged by the complement
block, forces `o=6..10`.

At the recorded degree `K`, `rank(G') <= rank(E)` throughout. Gram
deficiency appears even when the evaluation matrix still has full column
rank, so a drop in `rank(G')` is not the first monomial dependence.

## Gates

```
VERIFIED 48/48
TAMPER_REJECTED
BBR_SANITY_OK e123_N23 o<=5<=6
B_SUM_GATE_OK
```

The BBR gate checks the symmetric degree-5 separator of `e1+e2+e3` at
`N=23`. The sum gate checks that `b(x) = |x| mod 3` is a degree-1 partner
of `e1+e2+e3` at `N=8`, and rejects a tampered copy.

## Lever

The computational identity `o(Z(q)) = k_dep(q)` says origin degree is the
first degree at which multilinear monomials become dependent on `Z'(q)`.
A global lower bound `k_dep(q) = omega(log N)` for every degree-`d` zero
set would give the same bound for `o`, with no subcube or flat extraction.
XOR is a candidate amplifier: one direct sum already lifts the low-`o`
symmetric cubic well above `o_1 + o_2` on the arities tested here.

## Replay

```sh
python3 -B experiments/wave6e_hilbert_xor/run_track1.py
python3 -B experiments/wave6e_hilbert_xor/run_track1b.py
python3 -B experiments/wave6e_hilbert_xor/run_track2.py
python3 -B experiments/wave6e_hilbert_xor/verify.py
```
