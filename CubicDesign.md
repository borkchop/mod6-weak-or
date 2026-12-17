# Ternary designs on binary zero sets

## Proved in Lean

Let $q$ be a binary polynomial of degree at most $r$ with $q(0)=0$.
Write $Z(q)$ for its zeros on the Boolean cube. A ternary separator $P$
takes a nonzero value at the origin and vanishes on $Z(q)\setminus\{0\}$.
If $P$ has degree at most $K$, then

$$
N\le 2^r K+r.
$$

For cubics this gives **$N\le 8K+3$**. In particular, for $N\ge4$,

$$
k_{\max}(Z(q)) \ge \left\lfloor\frac{N-4}{8}\right\rfloor .
$$

For a weak-OR partner $F$ of ternary degree $d$, take $P=1-F^2$.
Every nonzero ternary field element squares to one. Thus $N\le 2^{r+1}d+r$,
and in particular **$d\ge (N-3)/16$ for cubics**.

The implementation is in [CubicDesign.lean](Mod6WeakOR/CubicDesign.lean)
under `Mod6Statements.Design`. The descent adapts the XOR overlap proof
in the separate `pequalnp` research tree
(`research/mod6-barrier-attack/IntrinsicZeroSet.lean`, theorem
`xor_bound`). This file proves the result using the local derivative
definition and ternary function spaces. It has no dependency on that tree.

### Lane A · Direct column obstruction

Maintain the separator property on a coordinate face with $m$ free bits,
initially the whole cube. If $P$ is supported only at the origin on this
face, $m\le K$. Indeed, the alternating sum of a function depending on
fewer than $m$ bits vanishes by pairing across an unused bit. A delta at
the origin has nonzero alternating sum. This also handles binary degree
zero since then $q$ vanishes identically.

Otherwise choose $a\ne0$ in the face with $P(a)\ne0$. Necessarily $q(a)=1$.
Choose any bit $i$ with $a_i=1$, fix $x_i=0$, and set

$$
q'(x)=1+q(x+a)-q(x), \qquad P'(x)=P(x)P(x+a).
$$

Addition in the arguments is XOR. The binary degree drops by at least
one. The ternary degree at most doubles because translating a monomial
still gives a function of the same bits. At the origin $q'(0)=0$ and
$P'(0)\ne0$. If $x\ne0$ in the smaller face satisfies $q'(x)=0$, exactly
one of $x,x+a$ is a zero of $q$. Both points are nonzero because
$(x+a)_i=1$. Thus $P'(x)=0$. Induction gives

$$
m-1\le 2^{r-1}(2K)+(r-1), \qquad m\le 2^rK+r.
$$

Let $A_K$ have rows indexed by $Z(q)$, with the origin included, and
columns indexed by all squarefree monomials through degree $K$, including
the constant. When $N>2^rK+r$, membership of $e_0$ in its ternary column
space would supply a separator. A linear functional that kills the space
and takes value one at $e_0$ gives weights $w$ with

$$
w(0)=1,\qquad \sum_{x\in Z(q)} w(x)\prod_{i\in T}x_i=0\quad (|T|\le K).
$$

Here each Boolean bit in a ternary product is interpreted as 0 or 1.
The Lean results `separator_bound`, `delta_not_mem` and `weights` prove
these steps.

### Lane B · A small explicit set for every cubic

Take the first $8K+4$ coordinates, set all other coordinates to zero, and
let $S$ consist of all zeros on this face. Any choice of these coordinates
works. Applying the proof on this face gives a design on $S$. A monomial
using a fixed coordinate vanishes there. The weights extend by zero
outside $S$.

For $K\ge4$ and $N\ge1025K$, `cubic_sparse_design` proves

$$
2^K |S|\le 2^{9K+4}\le 2^{10K}
  \le \binom NK\le D_K,\qquad D_K=\sum_{j=0}^K\binom Nj .
$$

The penultimate inequality follows from $N+1-K\ge1024K$ and $K!\le K^K$.
In particular $K=\lfloor\sqrt N\rfloor$ meets the conditions for
$N\ge1025^2$. The set is explicit. Weights can be recovered by solving
$A_K(S)^\top w=0$ with $w(0)=1$. The Lean proof obtains them by linear
separation.

## Checked in Python

Run `python3 experiments/cubic_design.py` with the standard library.
The script uses exact finite-field elimination. It verifies every moment
of a recovered design or evaluates the recovered separator. When the
tested degree admits a design, the script separately exercises the descent
with a higher-degree separator equal to one at the origin and on $q=1$.
It checks both degrees by subset Möbius inversion and evaluates every point
of each successive face. The decision record is in [decision.tsv](decision.tsv).

| Test | Observed result |
| --- | --- |
| Simplex blocks | Three $[3,2]$ parity-check cylinders in union at $N=9$ admit a degree-3 design. Their intersection admits a degree-3 separator. Two disjoint $[7,3]$ codes and an overlapping version with a free bit have binary defining degrees 14 and 13, respectively. Those two stress tests lie outside the cubic guarantee. |
| $e_1+e_2$, $N=12$, $K=5$ | Off-origin ranks are 1585 modulo 3 and 1586 modulo 31. The latter certifies full real rank via an integer minor. Including the origin gives ternary rank 1586. The recovered separator is $\sum_{j=0}^5(-1)^j e_j$. |
| $e_1+e_2+e_3$, $N=12$ | A degree-2 design and a degree-3 separator give exact design degree 2. The eight unions of three disjoint four-bit blocks also pass all degree-2 moments with alternating weights. |
| Seeded random cubics | One sample at each $N=10,\ldots,14$ with seed 20261217 admits a degree-3 design. For $N=12,13,14$ the first 12 bits support a degree-1 design. |

## Open

The optimal universal linear constant for cubic design degree is left
undetermined. For growing binary degree $r$, the factor $2^r$ remains
in the separator bound.
