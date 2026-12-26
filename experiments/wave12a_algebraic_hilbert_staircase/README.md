# Wave 12A — algebraic Hilbert function and Gröbner staircase

**KILL** the naive Hilbert / Nullstellensatz / footprint lower bound on `o(Z(q))`. On the origin traps, a degree-`o` separator coexists with `|Z(q)| >= 2^{N-3}` while the Alon–Füredi bound stays at most `2`, the lifted `F_3` degree of `q` is essentially `N`, and `alpha_Z(q)` is either equal to `o` or strictly larger than `o`. Saturation degree and footprint maximum degree are upper bounds on `o`, and those upper bounds are loose on `e1+e2+e3` and on `e1+e2+e3 + x_0`.

**ADVANCE, finite algebraic map only:** on the five balanced families at `N = 8, 10, 12, 14`, the evaluation map stays full rank through degree `N/2 - 1`, then saturates at degree `N/2`. There `o = alpha_Z = k_sat = N/2`. On every one of the 28 locked rows, `alpha(Z(q) \ {0}) = o(Z(q))` and `o + d_H = N`. One minimum annihilator never generates `I(Z(q))`, and the product of a minimum separator with a minimum annihilator has degree between `4` and `N`.

This does not prove `o(Z(q)) = omega(log N)`.

No Lean file was added. Do not merge unless requested.

## Definitions

Degrees are multilinear degrees over `F_3` in `R = F_3[x_1,...,x_N]/(x_i^2 - x_i)`.

* `h_Z(k) = dim Poly_{<=k}|_{Z(q)}` and `h_1(k) = dim Poly_{<=k}|_{{q=1}}`.
* `alpha_Z(q)` is the least degree of a nonzero polynomial vanishing on `Z(q)`.
* `alpha(Z \ {0})` is the least degree of a nonzero polynomial vanishing on `Z(q) \ {0}`.
* `k_sat(Z) = min{k : h_Z(k) = |Z(q)|}`.
* The grevlex footprint uses `x_0 > x_1 > ... > x_{N-1}`. For this graded order, footprint maximum degree equals `k_sat(Z)`.
* `d_H(q)` is recomputed as the least degree of `H` with `H(0)=1` and `H=0` on `{q=1}`.

The locked families are the Wave 11A tables: random cubic, `Tr(x^7)`, `Tr(x^3+x^7)`, Dickson, bent+cubic, and `e1+e2+e3`, plus the origin trap `e1+e2+e3 + x_0`. Dickson, as locked by those waves, has `F_2` degree `2`.

## Separation gap

| family | N | \|Z\| | o | d_H | alpha_Z | alpha(Z\{0}) | k_sat | AF | deg_F3(q) | grevlex max | lex max |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| random cubic | 8 | 116 | 4 | 4 | 4 | 4 | 4 | 1 | 8 | 4 | 5 |
| Tr(x^7) | 8 | 128 | 4 | 4 | 4 | 4 | 4 | 1 | 7 | 4 | 6 |
| Tr(x^3+x^7) | 8 | 144 | 4 | 4 | 4 | 4 | 4 | 2 | 7 | 4 | 6 |
| Dickson | 8 | 136 | 4 | 4 | 4 | 4 | 4 | 2 | 8 | 4 | 6 |
| bent+cubic | 8 | 136 | 4 | 4 | 4 | 4 | 4 | 2 | 8 | 4 | 5 |
| e1+e2+e3 | 8 | 72 | 2 | 6 | 2 | 2 | 4 | 1 | 6 | 4 | 5 |
| e1+e2+e3+x_0 | 8 | 128 | 2 | 6 | 3 | 2 | 5 | 1 | 7 | 5 | 6 |
| random cubic | 10 | 504 | 5 | 5 | 5 | 5 | 5 | 1 | 10 | 5 | 7 |
| Tr(x^7) | 10 | 512 | 5 | 5 | 5 | 5 | 5 | 1 | 9 | 5 | 7 |
| Tr(x^3+x^7) | 10 | 552 | 5 | 5 | 5 | 5 | 5 | 2 | 9 | 5 | 7 |
| Dickson | 10 | 528 | 5 | 5 | 5 | 5 | 5 | 2 | 10 | 5 | 8 |
| bent+cubic | 10 | 528 | 5 | 5 | 5 | 5 | 5 | 2 | 10 | 5 | 7 |
| e1+e2+e3 | 10 | 256 | 2 | 8 | 3 | 2 | 4 | 1 | 10 | 4 | 7 |
| e1+e2+e3+x_0 | 10 | 528 | 3 | 7 | 4 | 3 | 7 | 2 | 10 | 7 | 8 |
| random cubic | 12 | 2064 | 6 | 6 | 6 | 6 | 6 | 2 | 12 | 6 | 9 |
| Tr(x^7) | 12 | 2024 | 6 | 6 | 6 | 6 | 6 | 1 | 12 | 6 | 9 |
| Tr(x^3+x^7) | 12 | 2088 | 6 | 6 | 6 | 6 | 6 | 2 | 12 | 6 | 9 |
| Dickson | 12 | 2080 | 6 | 6 | 6 | 6 | 6 | 2 | 12 | 6 | 10 |
| bent+cubic | 12 | 2080 | 6 | 6 | 6 | 6 | 6 | 2 | 12 | 6 | 9 |
| e1+e2+e3 | 12 | 992 | 3 | 9 | 3 | 3 | 5 | 1 | 12 | 5 | 9 |
| e1+e2+e3+x_0 | 12 | 2048 | 3 | 9 | 4 | 3 | 8 | 1 | 11 | 8 | 10 |
| random cubic | 14 | 8240 | 7 | 7 | 7 | 7 | 7 | 2 | 14 | 7 | 11 |
| Tr(x^7) | 14 | 8192 | 7 | 7 | 7 | 7 | 7 | 1 | 14 | 7 | 11 |
| Tr(x^3+x^7) | 14 | 8192 | 7 | 7 | 7 | 7 | 7 | 1 | 14 | 7 | 11 |
| Dickson | 14 | 8256 | 7 | 7 | 7 | 7 | 7 | 2 | 14 | 7 | 12 |
| bent+cubic | 14 | 8256 | 7 | 7 | 7 | 7 | 7 | 2 | 14 | 7 | 11 |
| e1+e2+e3 | 14 | 4096 | 3 | 11 | 4 | 3 | 6 | 1 | 14 | 6 | 11 |
| e1+e2+e3+x_0 | 14 | 8128 | 4 | 10 | 5 | 4 | 10 | 1 | 14 | 10 | 12 |

`AF` is the Alon–Füredi lower bound `N - floor(log2(|{q=1}|+1))`. It never exceeds `2`. The Warning bound `|Z(q)| >= 2^{N-deg(q)}` holds on every row and does not constrain `o` beyond that size.

## Hilbert functions on the traps

`e1+e2+e3`:

| N | h_Z(k), k=0..N |
|---:|---|
| 8 | 1,9,30,58,72,72,72,72,72 |
| 10 | 1,11,56,166,256,256,256,256,256,256,256 |
| 12 | 1,13,79,288,717,992,992,992,992,992,992,992,992 |
| 14 | 1,15,106,470,1457,3095,4096,4096,4096,4096,4096,4096,4096,4096,4096 |

At `N=14`, rank stays full through degree `3` (`h_Z(3)=470=sum_{j<=3} C(14,j)`), so `alpha_Z=4`, while a degree-`3` origin separator already exists. The first Hilbert deficiency is therefore strictly above `o`.

`e1+e2+e3 + x_0`:

| N | h_Z(k), k=0..N |
|---:|---|
| 8 | 1,9,37,86,121,128,128,128,128 |
| 10 | 1,11,56,176,350,518,527,528,528,528,528 |
| 12 | 1,13,79,299,783,1520,1982,2037,2048,2048,2048,2048,2048 |
| 14 | 1,15,106,470,1471,3395,6112,7399,8114,8127,8128,8128,8128,8128,8128 |

On this trap, `alpha_Z = o+1` at every scanned `N`, and `k_sat` rises from `5` to `10` while `o` only rises from `2` to `4`.

The complementary functions `h_1(k)` are stored in `artifacts/hilbert.tsv`. On the balanced cubics they track the same full-rank profile until the one-set saturates.

## Why the staircase does not force large o

* `alpha_Z <= o` is false. It fails on `e1+e2+e3` at `N=10` and `N=14`, and on every scanned row of `e1+e2+e3 + x_0`.
* `alpha_Z` is also not a usable surrogate for a growing lower bound: on `e1+e2+e3` it equals `2,3,3,4`.
* `k_sat` and grevlex footprint maximum degree equal each other and upper-bound `o`. The gap is `2,2,2,3` on `e1+e2+e3` and `3,4,5,6` on the linear trap.
* Lex footprint maximum degree is larger still, up to `12` at `N=14`, and does not track `o`.
* Lifting `q` to `F_3` does not produce a low-degree annihilator: `deg_{F_3}(q)` is `N` on most rows, and never below `6`.
* A minimum separator times a minimum annihilator has degree `proddeg` recorded in the table artifact. That product degree reaches `N` on several balanced rows, so multiplication supplies no degree drop that would force `o` upward.
* The principal ideal of one minimum annihilator never spans `I(Z(q))`: every recovered annihilator has extra zeros off `Z(q)`, and the multiple-span rank stays strictly below `|I(Z(q))|`.

The equality `alpha(Z \ {0}) = o` held on all 28 rows. That identity restates the separator degree. It is not an independent Hilbert obstruction coming from `|Z(q)|` or from the leading-term staircase.

## Replay

```sh
python3 -B experiments/wave12a_algebraic_hilbert_staircase/run.py
python3 -B experiments/wave12a_algebraic_hilbert_staircase/verify.py
```

The verifier rebuilds the tables, recomputes every engine field, checks the `N=8` Hilbert functions by independent `F_3` elimination, and prints `TAMPER_REJECTED`, `BBR_SANITY_OK`, `B_SUM_GATE_OK`, and `VERIFIED`.
