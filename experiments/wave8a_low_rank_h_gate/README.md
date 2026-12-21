# Wave 8A — low-rank explicit H-gate ansatz

**KILL: symmetric H-gate FAILS AT e1+e2+e3 N=27**

At the BBR wall `e1+e2+e3`, `N=27`, the exact origin degree is `o=6` and the exact gate degree is `d_H=21`. The minimal symmetric gate has `d_{H,sym}=27=N`, so `N-d_{H,sym}=0`. A degree-27 symmetric gate proves only `o≥0`. The same collapse occurs at `N=81`.

The gap `N-d_{H,sym}` is a Lucas / base-3 sawtooth. It is not `Θ(√N)`, not `Θ(N)`, and not `O(log N)`: it returns to `0` on every Lucas-rigid length, and between those lengths it exceeds both `√N` and `log N`. On `e2` at `N=100`, `d_{H,sym}=54` and the gap is `46`.

Block and linear-form products match the exact gate degree on Dickson, the mod-3 weight gate, disjoint triple cubics, bent+cubic, and the recorded low-rank cubics. They miss `e123 xor e123` at `N=16` (`d_H=6`, best tested product degree `10`) and `e2` at `N=14` (`d_H=6`, support-3 linear cover degree `12`). The symmetric gate does match `e2` through `N=16`.

No Lean file was added. No pull request was merged.

## Definitions

`H` is a multilinear polynomial over `F_3` with `H(0)=1` and `H(x)=0` whenever `q(x)=1`. Wave 7C recorded the duality `o(Z(q))+d_H(q)=N` on its locked rows. Every exact row in this wave again has `o+d_H=N`.

The symmetric ansatz is `H=sum_{j=0}^{D} c_j e_j(x) mod 3`, with `e_j(x)=binom(|x|,j)`. The minimal such `D` is `d_{H,sym}`. The symmetric separator degree `o_sym` uses the same weight system with the zero weights constrained.

A length `N` is Lucas-rigid for a symmetric `q` when `q(N)=1` and every nonzero `w` whose base-3 digits are digitwise `≤` those of `N` also satisfies `q(w)=1`.

## Closed-form Lucas facts

**Rigidity.** For every symmetric family scanned here, `d_{H,sym}(N)=N` if and only if `N` is Lucas-rigid. The verifier recomputes both sides on all `278` locked symmetric rows.

The forward direction is the top Pascal coefficient. If `H(w)=sum_j c_j binom(w,j)` and every zero weight in the Lucas downset of `N` is absent, then no free value multiplies `binom(N,w)`, so the degree-`N` coefficient stays `(-1)^N ≠ 0`.

**Zero inheritance.** If `q(N)=0`, then `d_{H,sym}(N)=d_{H,sym}(N-1)`. A new zero weight adds no vanishing constraint.

**Rigid lower bound.** `d_{H,sym}(N) ≥ max{ j ≤ N : j is Lucas-rigid }`. The bound is valid and not always tight: `e1+e2+e3` at `N=45` has maximal rigid index `33` and `d_{H,sym}=39`.

**`e1+e2+e3` recurrence.** On `N≤100`, if `q(N)=1` then
`d_{H,sym}(N) = 3 d_{H,sym}(floor(N/3)) + ρ(N)` with `ρ(N) ∈ {0,1,2}`.
The residual digit is not a function of `N mod 4` and `N mod 3` alone. The exact value is the Lucas linear system.

**Dickson product.** For even `N`,
`H(x)=prod_i (1-x_{2i})`
is a gate of degree `N/2`: a Dickson one-point has at least one complete pair, hence some even coordinate equal to `1`. On `N=8,10,12,14,16` the exact degree equals `N/2`, so the product is tight there and `o=N/2`.

**Mod-3 weight gate.** If `q(x)=0` iff `|x|≡0 (mod 3)`, then `b=|x| mod 3` and
`H=1-b^2=(1-b)(1-2b)`
has degree `2`. Exact computation gives `d_H=2` and `o=N-2` for every `N=8..16`.

## Symmetric table

`o_exact` is the unrestricted origin degree. For `e1+e2+e3` at `N=20,23,24,27,28` it is the Wave 7D value; `d_H_exact=N-o` uses the Wave 7C duality. Rows with `N≤16` were recomputed in this wave. A blank means the unrestricted degree was not recomputed.

| family | N | d | o_exact | d_H_exact | d_H_sym | N-d_H_sym | o_sym |
|---|---:|---:|---:|---:|---:|---:|---:|
| e123 | 8 | 3 | 2 | 6 | 6 | 2 | 2 |
| e123 | 12 | 3 | 3 | 9 | 11 | 1 | 3 |
| e123 | 16 | 3 | 4 | 12 | 13 | 3 | 4 |
| e123 | 20 | 3 | 5 | 15 | 19 | 1 | 5 |
| e123 | 23 | 3 | 5 | 18 | 20 | 3 | 5 |
| e123 | 24 | 3 | 6 | 18 | 20 | 4 | 6 |
| e123 | 27 | 3 | 6 | 21 | 27 | 0 | 6 |
| e123 | 28 | 3 | 7 | 21 | 27 | 1 | 7 |
| e123 | 32 | 3 |  |  | 30 | 2 | 8 |
| e123 | 36 | 3 |  |  | 33 | 3 | 9 |
| e123 | 40 | 3 |  |  | 33 | 7 | 10 |
| e123 | 48 | 3 |  |  | 39 | 9 | 12 |
| e123 | 64 | 3 |  |  | 57 | 7 | 16 |
| e123 | 81 | 3 |  |  | 81 | 0 | 20 |
| e123 | 100 | 3 |  |  | 99 | 1 | 25 |
| e2 | 8 | 2 | 2 | 6 | 6 | 2 | 2 |
| e2 | 12 | 2 | 6 | 6 | 6 | 6 | 9 |
| e2 | 14 | 2 | 8 | 6 | 6 | 8 | 10 |
| e2 | 16 | 2 | 10 | 6 | 6 | 10 | 10 |
| e2 | 27 | 2 |  |  | 27 | 0 | 13 |
| e2 | 54 | 2 |  |  | 54 | 0 | 20 |
| e2 | 81 | 2 |  |  | 54 | 27 | 81 |
| e2 | 100 | 2 |  |  | 54 | 46 | 85 |
| e1+..+e4 | 16 | 4 |  |  | 12 | 4 | 5 |
| e1+..+e4 | 36 | 4 |  |  | 36 | 0 | 7 |
| e1+..+e4 | 64 | 4 |  |  | 36 | 28 | 32 |
| e1+..+e4 | 81 | 4 |  |  | 81 | 0 | 40 |
| e1+..+e4 | 100 | 4 |  |  | 100 | 0 | 42 |
| e1+..+e5 | 16 | 5 |  |  | 13 | 3 | 4 |
| e1+..+e5 | 45 | 5 |  |  | 45 | 0 | 8 |
| e1+..+e5 | 64 | 5 |  |  | 45 | 19 | 28 |
| e1+..+e5 | 81 | 5 |  |  | 81 | 0 | 30 |
| e1+..+e5 | 100 | 5 |  |  | 100 | 0 | 32 |

On `e2`, the symmetric gate matches the exact degree `6` for every `N=8..16`, even where `o_sym` exceeds the unrestricted origin degree. The full `N=8..100` sweep is `artifacts/sym_locked.tsv`.

`e1+e2+e3` gaps on the requested lengths are `2,1,3,1,3,4,0,1,2,3,7,9,7,0,1`. The zero at `N=27` is the kill. The value `9` at `N=48` is already larger than `√48`.

## Block and linear-form table

`d_H_block_ansatz` is the best degree among: a greedy cover of `{q=1}` by level sets `{L=1}` of `F_3` linear forms, a product of restricted block gates, and for XOR sums the product of the two half-gates. For `N≤11` the linear forms are exhaustive. For `N≥12` they are the forms of support at most `3`, together with block weight sums. `gap = d_H_ansatz - d_H_exact`.

| family | N | d | o_exact | d_H_exact | d_H_sym | N-d_H_sym | d_H_block_ansatz | gap | gate sparsity | gate support |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dickson | 8 | 2 | 4 | 4 |  |  | 4 | 0 | 155 | 44 |
| Dickson | 10 | 2 | 5 | 5 |  |  | 5 | 0 | 616 | 206 |
| Dickson | 12 | 2 | 6 | 6 |  |  | 6 | 0 | 2407 | 793 |
| Dickson | 14 | 2 | 7 | 7 |  |  | 7 | 0 | 9270 | 3486 |
| Dickson | 16 | 2 | 8 | 8 |  |  | 8 | 0 | 35452 | 14469 |
| b=sum x_i | 8 |  | 6 | 2 |  |  | 2 | 0 | 37 | 85 |
| b=sum x_i | 12 |  | 10 | 2 |  |  | 2 | 0 | 79 | 1366 |
| b=sum x_i | 16 |  | 14 | 2 |  |  | 2 | 0 | 137 | 21845 |
| bent+cubic | 12 | 3 | 6 | 6 |  |  | 6 | 0 | 2185 | 987 |
| bent+cubic | 14 | 3 | 7 | 7 |  |  | 7 | 0 | 8473 | 4129 |
| bent+cubic | 16 | 3 | 8 | 8 |  |  | 8 | 0 | 32926 | 16634 |
| e2 | 8 | 2 | 2 | 6 | 6 | 2 | 6 | 0 | 228 | 8 |
| e2 | 12 | 2 | 6 | 6 | 6 | 6 | 6 | 0 | 1718 | 1211 |
| e2 | 14 | 2 | 8 | 6 | 6 | 8 | 12 | 6 | 4474 | 6021 |
| e123 xor e123 | 12 | 3 | 6 | 6 |  |  | 8 | 2 | 2498 | 1122 |
| e123 xor e123 | 14 | 3 | 8 | 6 |  |  | 8 | 2 | 4810 | 5661 |
| e123 xor e123 | 16 | 3 | 10 | 6 |  |  | 10 | 4 | 9457 | 25003 |
| e2 xor e2 | 12 | 2 | 6 | 6 |  |  | 7 | 1 | 2178 | 916 |
| e2 xor e2 | 14 | 2 | 7 | 7 |  |  | 9 | 2 | 7776 | 3389 |
| e2 xor e2 | 16 | 2 | 8 | 8 |  |  | 8 | 0 | 39203 | 11441 |
| block cubic | 12 | 3 | 8 | 4 |  |  | 4 | 0 | 256 | 625 |
| block cubic | 14 | 3 | 9 | 5 |  |  | 5 | 0 | 768 | 1250 |
| block cubic | 16 | 3 | 10 | 6 |  |  | 6 | 0 | 2048 | 3125 |
| lowrank r=1 | 12 | 3 | 11 | 1 |  |  | 1 | 0 | 2 | 2048 |
| lowrank r=1 | 16 | 3 | 15 | 1 |  |  | 1 | 0 | 2 | 32768 |
| lowrank r=2 | 12 | 3 | 10 | 2 |  |  | 2 | 0 | 4 | 1024 |
| lowrank r=2 | 16 | 3 | 14 | 2 |  |  | 2 | 0 | 4 | 16384 |
| e123 | 8 | 3 | 2 | 6 | 6 | 2 | 6 | 0 | 221 | 10 |
| e123 | 12 | 3 | 3 | 9 | 11 | 1 | 9 | 0 | 3762 | 65 |
| e123 | 16 | 3 | 4 | 12 | 13 | 3 | 15 | 3 | 61626 | 502 |

The stored minimal gates are dense on Dickson, bent+cubic, and `e123` at `N=16`. The low-rank gates are the sparse exceptions. At `N=12`, the rank-1 gate is `1-x_0`, and the rank-2 gate is `(1-x_0)(1-x_1)`.

The XOR half-gate product is a valid gate, and it is not minimal: on `e123 xor e123` at `N=16` it has degree `12`, while `d_H=6`. Exact `d_H` stays `6` at `N=12,14,16`, so `o=N-6` on those three rows.

Disjoint triple cubics have `d_H=ceil(N/3)` on `N=12,14,16`.

## What the kill does and does not say

The symmetric ansatz does not give a uniform explicit gate of degree `N-ω(log N)` for `e1+e2+e3`. The lower bound `N-d_{H,sym}` is `0` at `N=27` and `N=81`, and `1` at the BBR crossing `N=28`.

The same scan does not kill every structured gate. Dickson, the mod-3 weight gate, and the recorded low-rank cubics have explicit products whose degree matches the exact `d_H` on every computed row. Those identities are finite checks plus, for Dickson and the mod-3 gate, the displayed formulae. They are not an `ω(log N)` theorem for arbitrary degree-`d` polynomials.

## Replay

```sh
python3 -B experiments/wave8a_low_rank_h_gate/run_sym.py
python3 -B experiments/wave8a_low_rank_h_gate/run_block.py
python3 -B experiments/wave8a_low_rank_h_gate/verify.py
```

Each script is capped at 180 seconds. Expected verifier tail:

```
TAMPER_REJECTED
BBR_SANITY_OK
B_SUM_GATE_OK
VERIFIED 320/320
```
