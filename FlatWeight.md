# Averaging the hyperplane gates

**Proved in Lean.** Let $q(0)=0$ on $M$ binary coordinates, with binary
degree at most $d\ge2$. Let $P$ be a ternary function of degree at most
$K$ with $P(0)\ne0$ that vanishes on the other zeros of $q$. Write
$H=2^{d-1}$ and $L=2^d-1=2H-1$. Then

$$
(3H-2)M\ \le\ L\big(2HK+2(d-1)\big)+H.
$$

For a weak-OR pair substitute $K=2b$ using $P=1-F^2$.

| Binary degree | Separator bound | Weak-OR bound |
|---|---|---|
| 3 | $5M\le 28K+16$ | $5M\le56b+16$ |
| 4 | $11M\le120K+49$ | $11M\le240b+49$ |

The general theorems are `flat_weight`, `flat_origin` and `flat_weakOR`
in [FlatWeight.lean](Mod6WeakOR/FlatWeight.lean). There are no
symmetry assumptions on either polynomial. For quartics the coefficient
of $b$ falls from $32$ to $240/11$. The integer bound agrees with the
old estimate at $b=0$ and is strictly stronger for $b\ge1$.

## Proved in Lean — the exact count

If $M<H K+d$ the inequality already holds. Otherwise the existing
nonzero-flat construction gives an injective linear map
$\phi:\mathbb F_2^d\to\mathbb F_2^M$ on whose image $P$ never vanishes.
Thus $q(\phi v)=1$ for each $v\ne0$. For normal $\ell\ne0$ let
$U=\ker\ell$, with $|U|=H$, and set

$$
C_\ell(x)=\sum_{v\in U}\Delta_x q(\phi v)
         =\sum_{v\in\mathbb F_2^d}\ell(v)\Delta_x q(\phi v).
$$

The difference of the two sums is the sum of a polynomial of degree
at most $d-1$ on the whole $d$-cube, hence zero. The right hand side
is linear in the normal. Additivity in $x$ follows because the defect
is the cube sum of $\ell(v)\Delta_x\Delta_y q(\phi v)$ of degree at
most $1+d-2$. Write $w_\ell$ for the coordinate weight of $C_\ell$.

The product $\prod_{v\in U}P(x+\phi v)$ has degree at most $HK$.
Outside $\phi U$, if it survives, all $H$ translated binary values
are one. Before translation exactly the value at zero was missing.
Consequently $C_\ell(x)=1$. Multiplying by a split parity gate for
$C_\ell=0$ leaves a function nonzero at zero with support at most $H$.
The ternary support bound gives

$$
M\le HK+(d-1)+\left\lceil w_\ell/2\right\rceil .
$$

For each coordinate $e_i$, the function $\ell\mapsto C_\ell(e_i)$
is zero or balanced, hence contributes at most $H$ to the weight sum.
The rounding charge $w_\ell\bmod2$ is precisely $C_\ell(\mathbf1)$,
subject to the same count. This gives

$$
2\sum_{\ell\ne0}\lceil w_\ell/2\rceil \le H(M+1).
$$

Summing proves the displayed theorem. Charging all $L$ normals for
rounding separately would give $22M\le240K+105$ at $d=4$. The joint
count gives $22M\le240K+98$ and improves the previous cubic constant
from $17$ to $16$.

## Proved algebraically — why the exponential survives

The weak-OR slope is $4HL/(3H-2)\sim(4/3)2^d$, with $O(d)$ additive
cost. Averaging over $L$ normals saves a constant fraction of the gate
cost. The product still uses $H$ translates **per normal**, so dividing
by $2L-H$ leaves a factor proportional to $H$. Even assigning zero
cost to all parity gates would give $M\le HK+d-1$ from these
inequalities. A subexponential estimate needs new control of the
translate product or a different way to exploit simultaneous survival.

The weight count itself can be tight. Take a surjection $A$ to
$\mathbb F_2^d$ with the first $d$ columns the identity and all
remaining columns $e_1$. Take $\phi$ the first-coordinate inclusion
and $q(x)=\mathrm{OR}(Ax)$. The indicator of $\mathrm{im}\,\phi$
is a separator making this flat active. In the weighted sum the only
possible differences are at $v=0$ and $v=Ax$, so $C_\ell(x)=\ell(Ax)$.
All columns and $A\mathbf1$ are nonzero for $d\ge2$. Every charge
attains $H$. This example demonstrates equality for the averaging step
alone. It gives no lower bound on the optimal separator constant.

## Proved in Lean — restrictions on an expensive Fano plane

For cubics put $Q_a(x)=q(x+a)+q(x)+q(a)$,
$G(M)=M-2\lfloor M/4\rfloor$ and $t=2\lfloor M/4\rfloor-1$. For $M\ge4$ a nonzero shift is expensive
exactly when $o_{\mathbb F_3}(Z(Q_a))\le t$ by [gate duality](GateStrike.md).
Fix any three generators. For every $x$, **at least one of the seven
derivatives vanishes at $x$**. In the shift variable $a\mapsto Q_a(x)$
is a quadratic vanishing at zero, so it cannot be one on the other
seven inputs of a three-dimensional cube. This cover uses no hypothesis
on the values of $q$ at the seven points.

### Repeated columns

[FanoColumns.lean](Mod6WeakOR/FanoColumns.lean) uses the quotient
by the period subspace of $Q_a$. Coordinates have the same column
when flipping either one has the same effect at every input. The
classes and even their number $m_a$ may differ between derivatives.

Suppose $Q_a(e_i)=0$, and let $B$ be the class of $i$. If every
other class has even input parity, the quotient image is either zero
or the column of $i$. Both give zeros of $Q_a$. Multiplying a separator
by the parity gates for all the other classes produces a delta, so

$$
M\le t+\sum_{C\ne B}\lceil |C|/2\rceil
 \le t+(M-|B|+m_a-1)/2.
$$

Therefore $|B|+3\le m_a$. At most $m_a\max(m_a-3,0)$ coordinate
units are zeros of this derivative. The seven sets cover all $M$ units.
In particular if $m_a\le m$ for each shift, then

$$
M\le 7m\max(m-3,0).
$$

This is `fano_column_bound`. If each derivative reads at most
$r$ linear forms, each has at most $2^r$ columns and
`fano_forms_bound` applies with $m=2^r$. A strict violation
of the column bound on all shifts with $q(a)=1$ gives $K\ge\lfloor
M/4\rfloor$ and $M\le8b+3$ by `few_columns_separator` and `few_columns_weakOR`.

### One product plus a linear term

[FanoTwo.lean](Mod6WeakOR/FanoTwo.lean) excludes a plane of expensive
shifts in which every derivative has the form $Q_a=L R+S$ for binary
linear forms $L,R,S$. The forms are chosen separately for each shift.
There is no requirement that the number of variables be large.

Choose a unit $e_i$. The cover supplies $a$ with $Q_a(e_i)=0$.
Two linear equations, both zero on this unit, suffice to force
$Q_a=0$. Use $L=S=0$ if $L(e_i)=0$, and $R=S=0$ if $R(e_i)=0$.
If both values are one, use $L+R=L+S=0$ since $L^2=L$.

For these two equations group the nonzero columns by types $10,01,11$
into sets $A,B,C$. Their total size is at most $M-1$. Both equations
hold precisely when the three group parities agree. Split each group
into a smaller and a larger half with ternary parity signs $u_j,v_j$.
Use the gate

$$
u_Au_Bu_C+u_Av_Bv_C+v_Au_Bv_C+v_Av_Bu_C.
$$

Dividing by the nonvanishing $u_Au_Bu_C$ gives $1+s_Bs_C+s_As_C+s_As_B$,
where $s_j$ is the sign of the full group. It is nonzero exactly for
equal parities. Every term uses at most two larger halves, so twice
its degree is at most $M-1+2$. The degree is at most $\lceil M/2\rceil$,
within the gate budget. Theorems `no_one_product_plane` and `one_product_separator`
give the exclusion and the corresponding $\lfloor M/4\rfloor$ separator
bound if the one-product condition holds on the ones of $q$.

## Three parity constraints

**Proved in Lean** as `three_parity_gate` and `flat_parity_gate` in
[FanoFour.lean](Mod6WeakOR/FanoFour.lean). The same 128-subset sign
search is a kernel `decide`, matching
[the script](experiments/three_parity.py).
The script enumerates all 128 subsets of the seven nonzero column types in
$\mathbb F_2^3$. For each type, pair its copies and split each pair
between the two halves. Let $O$ be the set of types of odd multiplicity.
The minimum possible maximum imbalance over the eight characters is

$$
b(O)=\min_{\epsilon_v\in\{-1,1\}}\max_{u\in\mathbb F_2^3}
\sum_{v\in O}\epsilon_v(-1)^{u\cdot v}.
$$

| Number of odd types | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Worst $b(O)$ | 0 | 1 | 2 | 3 | 2 | 3 | 2 | 1 |

**Paper deduction using the check.** For a three-row constraint matrix
$A$ with $z$ zero columns, multiply the sum of its eight row characters
by a character selecting the chosen halves. The sum is eight on
$\ker A$ and zero elsewhere, and eight is invertible over $\mathbb F_3$.
Each character has degree its Hamming weight, by expanding its product
of factors $1-2x_i$. Twice the maximum degree is $M-z+b(O)$.
Since $2G(M)=M+(M\bmod4)$, the gate fits whenever $z\ge2$.
For $z=1$ it also fits unless $4\mid M$, since $|O|\equiv M-z\bmod2$.

One free bit can fail. The three-row matrix with columns
$(0,1,1,1,2,3,4,5)$ in binary has minimum maximum character weight
five, checked over all 256 shifts. In fact every nonzero ternary
function supported on its kernel has degree at least five. Its character
coefficients are constant on cosets of the row space, because every
row character is one on the kernel. Any nonzero coset of coefficients
therefore includes a character of weight at least five. The character
basis and multilinear monomials span the same degree filtration since
their change of basis is triangular with nonzero diagonal. This
obstruction concerns a gate supported in a particular kernel.

**Proved in Lean — what the gate gives, and what it does not.**
`three_parity_gate` turns three linear forms whose common kernel lies
in the zero set of $Q$ into a gate of degree $G(M)$, whenever there
are at least two zero columns, or one zero column and $4\nmid M$.
`flat_parity_gate` improves the odd-type imbalance from $3$ to $1$
when every column type lies in a fixed coordinate $2$-flat, so a
single zero column fits at every arity, including multiples of four.
`gated_separator` and `gated_weakOR` are degree-blind: if every
positive derivative admits some gate of degree $G(M)$, then
$M/4\le K$ and a weak-OR pair satisfies $M\le 8b+3$. The factor
$2^d$ does not appear in these two statements.

**Still open.** Extracting those three forms from the polar form is
not a theorem at any rank, including rank at most two. A zero unit of a rank-at-most-four
form sits in an isotropic subspace of codimension at most two, and the
quadratic is linear there, so its kernel has codimension at most three.
That identification is the missing step between `flat_parity_gate` and
an unconditional bound. Until it is formalized, a Fano plane of
expensive derivatives of polar rank exactly four can remain only at
$M\in\{12,16,20,24,28,32\}$: one zero unit is not enough when $4\mid M$,
two orthogonal zero units would be, and a pairwise nonorthogonal set of
zero units has size at most five because the polar matrix is $J+I$.
The seven-shift cover then forces $M\le 35$, hence $M\le 32$ when
$4\mid M$. The coupled laws (the seven derivatives sum to zero, each
pair of coordinates appears in $0$ or $4$ of them, and each coordinate
is a zero of an odd number of them) are compatible with that list.
They do not by themselves rule the six arities out. Run
`python3 experiments/three_parity.py` to reproduce the sign table.
