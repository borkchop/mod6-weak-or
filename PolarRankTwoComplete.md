# Positive derivative ranks two and four

**Proved in Lean.** For a cubic $q$ on $N$ binary variables and a
degree-$k$ ternary weak-OR partner, put
$Q_a(x)=q(x+a)+q(x)+q(a)$. The rank is the codimension of the radical
of the alternating polar form of $Q_a$. Only shifts with $q(a)=1$ have
a rank hypothesis.

| Hypothesis at every positive shift | Conclusion | Theorem |
|---|---|---|
| Rank at most 2 | $N\le 8k+3$ | `polar_rank_two_weakOR` |
| Rank at most 4 and $4\nmid N$ | $N\le 8k+3$ | `polar_rank_four_off_four` |
| Rank at most 4 and $N≥26$ | $N≤8k+3$ | [`PolarPlane.rank_four_weakOR`](GluedOrigin.md) |
| Rank at most 4 | $N\le 8k+4$ | `polar_rank_four_weakOR` |

These statements have no condition on the linear terms. They do not
use the finite computation below.

## Proved in Lean — retaining a specified zero

[PinnedWitt.lean](Mod6WeakOR/PinnedWitt.lean) gives a common argument.
Take a maximal isotropic space $W$ of codimension $s$ for the rank-$2s$
polar form $B$, and prescribe a zero $v$ of the derivative. When
$v\notin W$, replace $W$ by

$$
(W\cap\ker B(v,-))+\langle v\rangle .
$$

The intersection loses at most one dimension and adjoining $v$ restores
one. The new space is isotropic and contains $v$. On this space the
quadratic is linear. Taking the kernel of that linear restriction leaves
$v$ in a zero space of codimension at most $s+1$. In particular if $v$
is a coordinate unit then all the resulting equations have a common
zero column.

A separator below $\lfloor N/4\rfloor$ forces an active plane of seven
expensive shifts. Fix any single coordinate unit $v$. The function
$a\mapsto Q_a(v)$ is quadratic through zero. Its sum on the three-bit
parameter cube vanishes, so it cannot be one at all seven nonzero inputs.
For a shift with $Q_a(v)=0$, the construction gives at most two equations
in rank two, or three in rank four. The existing two-equation gate
handles the first case at every arity. The three-equation gate handles
the second case whenever $4\nmid N$. This contradicts expensiveness.
The weak-OR separator has degree at most $2k$.

[PolarRankTwoComplete.lean](Mod6WeakOR/PolarRankTwoComplete.lean)
proves rank monotonicity for **any** linear substitution $T$. The kernel
of $T$ followed by quotienting by the old radical lies inside the new
radical. Thus the new rank is bounded by the dimension of the old
quotient. When $4\mid N$ and $N>0$, set the first bit to zero and use
`CoupledEquiv.weakOR_monotone`. The pulled-back cubic and its partner
satisfy $N-1\le8k+3$. The rank-two proof already works without this loss.

## Proved in Lean — individual gates

Write $G(N)=N-2\lfloor N/4\rfloor$. A gate is nonzero at zero, vanishes
where the binary function is one, and has ternary degree at most $G(N)$.

* For $Q=LR+S$ it suffices to impose $L=S=0$. The existing
  `orTwo_not_multiple` theorem gates that kernel whenever $4\nmid N$,
  including independent $S$. The theorem `polar_rank_two_gate`
  obtains the same conclusion from rank alone. The known hot rank-two
  example explains why an individual gate statement needs care at
  multiples of four.
* For $Q=AB+CD+E$, imposing $A=C=E=0$ works in residues two and three.
  With $z$ zero columns and $s$ odd nonzero column classes, the existing
  Walsh bound is $2+(s\bmod2)$ and $s\equiv N-z\pmod2$. In these
  residues $2+(s\bmod2)\le z+(N\bmod4)$ even if $z=0$.
* If $Q(e_i)=0$, use one equation per product that is zero on $e_i$.
  When both factors are one there, their sum vanishes and their product
  becomes linear on its kernel. The final linear constraint also
  vanishes on $e_i$. Thus `two_products_remaining` leaves only
  $N\equiv1\pmod4$ with $Q(e_i)=1$ for every $i$ among the requested
  nonmultiples of four.

## Checked in Python — the remaining individual gate

Run `python3 experiments/rank_four_gates.py` from the repository root.
[The script](experiments/rank_four_gates.py) uses integer arithmetic
modulo three. This part is outside the Lean audit.

Write $T(x)=(A(x),B(x),C(x),D(x),E(x))$ and
$p(a,b,c,d,e)=ab+cd+e$ over $\mathbb F_2$. In the remaining case every
column of $T$ is one of the 16 vectors with $p(v)=1$. Pair identical
columns and keep the odd leftovers $O$. For odd $N$ there are exactly
$2^{15}$ possible odd sets $O$, regardless of the sizes of the classes.

For each $O$ the check constructs coefficients $c_u$ over $\mathbb F_3$
for all $u\in\mathbb F_2^5$, and a subset $S\subseteq O$. It verifies

$$
h(y)=\sum_u c_u(-1)^{u\cdot y},\quad
h(0)=1,\quad p(y)=1\Longrightarrow h(y)=0,
$$
$$
c_u\ne0\Longrightarrow
2|\{v\in O:u\cdot v=1\}\mathbin{\triangle}S|\le |O|+1.
$$

The solver works with the 16 values of $h$ on $p=0$. It forces the
overweight Fourier coefficients to zero and keeps the origin column
last in elimination. A pivot there rules out the current shift. After
solving, the script independently evaluates all the displayed conditions
on the output coefficients.

**Why this covers arbitrary multiplicities.** Multiply $h(Tx)$ by the
sign of the parity of one coordinate from each pair and each leftover
whose column lies in $S$. A sign product cancels repeated factors.
For each character exactly one coordinate per pair remains, regardless
of its type. The last inequality bounds the remaining character weight.
Thus the total degree is at most
$(N-|O|)/2+(|O|+1)/2=(N+1)/2$, which is within $G(N)$ for odd $N$.
The argument permits dependent forms and a nonsurjective $T$.

| Check | Result |
|---|---:|
| Odd column sets | 32,768 |
| Empty shift works | 32,758 |
| Single leftover shift needed | 10, all of size 9 |
| No certificate found | 0 |
| Missed by the narrower test of 15 singular planes | 3,072 |

For the singular-plane comparison, project the columns modulo each
two-dimensional subspace on which $p$ vanishes. Split each of the seven
nonzero quotient classes as evenly as possible. In residue one, the
allowed maximum imbalance is one. For odd class counts one and seven,
or three forming a line, this works. Three independent types can all
be aligned, giving imbalance three. Five odd types cannot work. Their
eight signed character sums have mean zero and mean square five. If
all were at most one, the bound $-5\le x\le1$ would force equality in
$x^2\le5-4x$ everywhere, hence only values $-5,1$, incompatible with
mean zero on eight entries. The misses concern this particular
construction.

Adding identical pairs to each of the ten exceptional sets gives
the following direct checks of the shifted character weights.

| $N$ | Maximum degree across the ten lifts | $G(N)$ |
|---|---:|---:|
| 11 | 6 | 7 |
| 13 | 7 | 7 |
| 15 | 8 | 9 |
| 17 | 9 | 9 |

**Open in Lean.** The finite Fourier calculation for residue one
with every unit hot has not been formalized. No such calculation is
needed for either weak-OR theorem. Cubics with unrestricted positive
derivative rank are outside these bounds.
