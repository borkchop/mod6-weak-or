# Joint `(q, b)` square-form rigidity

Exact comparison, on the Boolean cube, of three separator notions for a binary
zero set `Z(q)`:

* `o(Z(q))`: least degree of an `F_3` polynomial `P` with `P(0)=1` and
  `P=0` on `Z(q)\{0}`.
* `o01(Z(q))`: the same minimum restricted to separators with values in
  `{0,1}` on the whole cube.
* `bdeg`: least degree of a partner `b` with `b(0)=0` and `b(x)≠0` on
  `Z(q)\{0}`. The square-form separator of that partner is `1-b^2`, of degree
  `sqdeg ≤ 2·bdeg`.

The true weak-OR partner degree for a fixed `q` is `bdeg`, not `o(Z(q))`.

## Replay

Each command stays inside the three-minute script budget.

```sh
python3 -B experiments/joint_square_form/run.py
python3 -B experiments/joint_square_form/verify.py --self-test
python3 -B experiments/joint_square_form/verify.py
```

`run.py` rebuilds `joint_degree.cpp` and writes `results.tsv` plus witness
files under `artifacts/`. `verify.py` recomputes degrees from the algebraic
normal form, checks every witness, and rejects tampered separators, partners
and squares.

## Lean

`Mod6WeakOR/JointSquare.lean` proves the sandwich

```
partnerDegree q ≤ originDegree q ≤ 2 * partnerDegree q
```

and that `1 - F^2` is a `{0,1}`-separator of degree at most `2 * partnerDegree q`.
In particular the nonlinear conditions `b(0)=0` and `b≠0` on `Z(q)\{0}` cannot
force the partner degree above the unrestricted origin-separator degree.

## Exact symmetric rows

On `e1+e2+e3`, and on the BBR binary half wherever the two zero sets agree:

| N | o | o01 | bdeg | sqdeg | 2·bdeg | sqdeg − o |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 2 | 1 | 2 | 2 | 0 |
| 9 | 2 | 2 | 1 | 2 | 2 | 0 |
| 10 | 2 | 2 | 1 | 2 | 2 | 0 |
| 11 | 2 | 2 | 1 | 2 | 2 | 0 |
| 12 | 3 | 3 | 2 | 4 | 4 | 1 |
| 13 | 3 | 4 | 2 | 4 | 4 | 1 |
| 14 | 3 | 5 | 2..3 | — | — | — |
| 15 | 3 | 3..6 | 2..3 | — | — | — |
| 16 | 4 | 4..8 | 2..4 | — | — | — |

BBR at `N=16` uses modulus 8 and is a separate row: `o=o01=2`, `bdeg=1`,
`sqdeg=2`.

Degree 1 is impossible for `e1+e2+e3` at `N=14,15,16` by exhaustive `F_3`
search (`unsat`, 164 nodes). The degree-2 partner search did not finish, so
those partner degrees stay intervals.

Two further exact rows:

| family | N | o | o01 | bdeg | sqdeg |
|---|---:|---:|---:|---:|---:|
| `e1+e2` | 8 | 4 | 5 | 3 | 6 |
| random quadratic, seed 0 | 8 | 4 | 5 | 3 | 6 |

## What the gaps say

The partner degree is often strictly smaller than the origin degree. On
`e1+e2+e3` at `N=8..11` a linear partner exists while every separator needs
degree 2. At `N=12,13` a quadratic partner exists while the origin degree is 3.
The converse `b = 1-P` remains available, so a separator of degree `K` always
produces a partner of degree `K`.

The square-form degree can still exceed `o(Z(q))`. At `N=12` the minimum
partner has degree 2 and `1-b^2` has degree 4, while a different separator of
degree 3 exists. The `{0,1}` restriction is a separate gap: at `N=13` every
degree-3 separator takes the value 2, and `o01=4`; at `N=14`, `o01=5`.

No identity of the form `b(x)^2=1` on `Z(q)\{0}` forces `deg(b)` above
`o(Z(q))`. That identity is exactly the statement that `1-b^2` separates the
origin, and it yields only `o(Z(q)) ≤ 2 deg(b)`.

## Verdict

**KILL** for the claim that the square-form constraint forces partner degree
strictly above linear separation. The proved sandwich puts `bdeg` at most
`o(Z(q))`, and the exact rows show the inequality is often strict.

**UNKNOWN** for the asymptotic joint degree. The computations through `N=13`
do not produce a partner-degree lower bound stronger than the origin-degree
bounds already in the repository, and they do not close the
`Ω(log N)` versus `O(√N)` gap.

Next theorem step: a direct lower bound on `partnerDegree` for `e1+e2+e3`,
independent of the factor-of-two loss in `originDegree ≤ 2 * partnerDegree`.
At `N=28` the known bound `o(Z(q)) ≥ 7` only transfers to partner degree at
least 4.
