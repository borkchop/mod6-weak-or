# An expensive line and an unconditional cubic bound

**Proved in Lean.** The expensive shifts of a cubic can contain an
additive line. For every cubic $q$ on $M$ bits with $q(0)=0$, every
ternary origin separator of degree $K$ nevertheless satisfies

$$
5M\le 28K+17.
$$

For a weak-OR pair with binary degree at most three and ternary degree
at most $b$ this gives $5M\le56b+17$. The previous bounds from XOR
descent were $M\le8K+3$ and $M\le16b+3$. The new proof counts the
seven **lines** of a plane of active shifts. It needs no gate conjecture.

**Checked.** Every cubic on 8 through 11 bits passes the weaker test
that its expensive directions contain no entire seven-point Fano plane.
The search uses exact finite-field elimination and a complete
classification in these arities. The enumeration is separate from Lean.

**Open.** Prove the Fano test for arbitrary cubics or find an expensive
plane. For growing binary degree, the transfer below would imply a
polynomial bound under an analogous hypothesis. The general
logarithmic barrier remains.

## Proved — counterexample on eight bits

Use bits $x_0,\ldots,x_7$ with coordinate zero the least significant
bit. All operations in the next display are binary.

$$
\begin{aligned}
g(x)={}&x_2[(x_0+x_3+x_4)(1+x_7)+x_1+x_5(x_3+x_4)]\\
 &+x_6[x_0(1+x_1)+(1+x_0)(x_2+x_5)\\
 &\qquad +(1+x_0+x_1+x_2)(x_3+x_4)+x_7].
\end{aligned}
$$

In monomial masks the ANF is

```
5 6 12 20 44 52 65 67 68 69 72 73 74 76 80 81 82 84 96 97 133 140 148 192
```

Set $D_a g(x)=g(x+a)+g(x)+g(a)$, and let $\gamma(Q)$ be the least
degree of a ternary function nonzero at zero which vanishes wherever
$Q=1$. A direction $a\ne0$ is expensive if
$\gamma(D_a g)>G(M)=M-2\lfloor M/4\rfloor$.

| Direction | Mask | $g(a)$ | $\gamma(D_a g)$ | $o(Z(D_a g))$ | Nonzero dual weights |
|---|---:|---:|---:|---:|---:|
| $e_2+e_3$ | 12 | 1 | 5 | 3 | 91 |
| $e_3+e_6$ | 72 | 1 | 5 | 3 | 99 |
| $e_2+e_6$ | 68 | 1 | 5 | 3 | 146 |

The first two shifts sum to the third. All three are non-coordinate.
[BadLine.lean](Mod6WeakOR/BadLine.lean) checks cubic degree, the
origin value, the sum, and three explicit ternary degree-three
separators on the derivative zero sets. The product bound below
certifies that all three gate degrees exceed four. For the matching
upper bounds put $u_i=1-x_i$ and $v_{ij}=1-x_i-x_j$ over the ternary
field. The gates in shift order $12,72,68$ are

$$
v_{01}v_{23}v_{67}u_4u_5,\qquad v_{12}v_{34}u_5u_6u_7,\qquad
v_{12}v_{34}v_{56}u_0u_7.
$$

Each $v_{ij}$ is nonzero exactly when the bits agree. The Lean theorems
are `Design.BadLine.exact_line` and `Design.BadLine.counterexample`. The definition
`Design.NoCostlyLine` states the line exclusion directly so the proof
can be used without importing an unmerged conjecture.

**Checked independently.** [The witness script](experiments/gate_witness.py)
computed the exact degrees in the table by column elimination, also
solved for the ternary certificates by row elimination, and checked all
degree-four dual moments. For this $g$, $o(Z(g))=6$ and

$$
E=\{12,20,68,72,80,92\}.
$$

Its four lines are $(12,68,72),(12,80,92),(20,68,80),(20,72,92)$.
No seven-point plane fits. The example refutes the gate conjecture
even with $g=1$ on the chosen line. It does not violate the proposed
cubic origin bound.

## Proved — what the dual design actually detects

For every binary function $Q$ through the origin, on $M$ bits,

$$
\gamma(Q)+o(Z(Q))=M.
$$

[GateDual.lean](Mod6WeakOR/GateDual.lean) proves the complementary
threshold statement `gate_duality`. For $k+r+1=M$, a gate of degree
at most $k$ fails to exist exactly when a separator of degree at most
$r$ exists. The two directions are as follows.

1. A gate times a separator is a nonzero multiple of the origin delta
   on the whole cube. The alternating sum forces degree at least $M$.
2. When the gate does not exist, linear separation gives a weight
   $\mu$ supported on $\{0\}\cup\{Q=1\}$ with $\mu(0)\ne0$ and all
   degree-$\le k$ moments zero. Multiply by $(-1)^{|x|}$. For any
   monomial indexed by $T$ with $|T|>r$, its coefficient in this signed
   function is, up to sign, $\sum_{x\subseteq T}\mu(x)$. This is zero
   by testing $\prod_{j\notin T}(1-x_j)$, of degree at most $k$.
   Signed subset inversion now gives the separator.

The finite dual-design equivalence is `gate_design_iff`. The proof
only uses finite linear algebra. A contradiction from three dual
designs alone is impossible by the line above.

**Support constraint.** If $a$ is a period of $Q$ transverse to a
zero coordinate face $U$, then $o(Z(Q))\ge |U|+1$. Independently vary
the coordinates of $U$ and use one extra bit to switch on the entire
exterior part of $a$. This preserves ternary degree and gives a cube
of zeros. In particular an expensive $a$ for a cubic on $M\ge4$ bits
forces $|U|\le2\lfloor M/4\rfloor-2$ for every transverse face on
which $g(x+a)=g(x)+g(a)$. See `transverse_period` and `costly_face`
in [GateTransfer.lean](Mod6WeakOR/GateTransfer.lean).

[CubicGate.lean](Mod6WeakOR/CubicGate.lean) proves $D_a g(a)=0$,
that $a$ is in the radical, and that its polar form is $T_3(g;a,-,-)$,
linear in $a$. It also proves the exact line identity

$$
D_{a+b}g=D_a g+D_b g+B_{D_a g}(b,\cdot).
$$

For $g(x)=L(x)u(x)$ with $L$ any binary linear form, shifts in
$\ker L$ admit a gate of degree at most $\lceil|\mathrm{supp}(L)|/2\rceil$
by splitting its parity into two signs. This is at most $G(M)$.
Thus all expensive shifts lie in $L=1$. The result applies to arbitrary
$u$ and includes $x_0 e_2$ (`factor_line`, `star_line`).

## Proved — seven lines give a stronger unconditional bound

Let $P$ be a separator of degree $K$. Call $a$ active if
$a\ne0$ and $P(a)\ne0$. Then $g(a)=1$.

If $M>4K+2$, a plane of seven active points exists. First find $a$.
Then find a nonzero $b$ with $P(b)P(b+a)\ne0$ on a face deleting one
pivot of $a$. Finally choose $c$ outside the span of $a,b$ by the same
argument with the fourfold product and two deleted pivots. At each step
a function nonzero at zero whose degree is below the face dimension
cannot vanish everywhere else.

For any active line $a,b,a+b$, write $w_{ab}$ for the coordinate weight
of the linear form $T_3(g;a,b,x)$. Delete two pivot coordinates so no
nonzero member of the line lies on the remaining face. Away from zero,
the product of the four translates can only survive where all four
binary values are one. Their sum is zero in characteristic two, while
the corresponding sum at the origin is one. Thus $T_3(g;a,b,x)=1$
wherever that product survives away from zero. A split parity gate
kills these points at degree cost $\lceil w_{ab}/2\rceil$. Hence

$$
M-2\le 4K+\lceil w_{ab}/2\rceil,\qquad
2M\le 8K+5+w_{ab}.
$$

For a fixed exterior coordinate, the seven contractions on plane lines
are the seven nonempty subset sums of three bits. Either zero or four
of them equal one. Thus $\sum_{\text{lines}} w_{ab}\le4M$.
Summing the last inequality gives $14M\le56K+35+4M$ and therefore
$5M\le28K+17$. The case $M\le4K+2$ is immediate.

[FanoWeight.lean](Mod6WeakOR/FanoWeight.lean) proves the contraction
bound, the sum over seven lines, the origin bound and its weak-OR
consequence. `weighted_cubic_design` in GateTransfer supplies actual
designs when $28K+17<5M$.

## Checked — covering all directions at 8 through 11 bits

[The exact search](experiments/gate_strike.cpp) began with 40,000
coordinate and 40,000 sheared triples at each of $M=8,9,10$. These
trials did not find a line. A direct classification of expensive
derivatives then located the counterexample and allowed the Fano test.

For $8\le M\le11$, $M-G(M)-1=3$. The search needs exactly the
zero-constant binary quadratics with $o(Z(Q))\le3$.

* At eight bits, generate simple graphs up to permutations of vertices.
  A graph encodes the quadratic part. Start with one vertex and add
  every possible neighborhood at each step. Canonical labeling refines
  a partition by neighbor counts and branches within any remaining tied
  cell. Only interchangeable twins may be skipped. Test all 256 linear
  parts of each of the 12,346 graph representatives. This can repeat
  equivalent colored graphs, which is harmless for covering the family.
* On adding a bit, $Q(y,z)=Q_0(y)+zL(y)$ for an arbitrary affine $L$.
  A separator restricts to one for $Q_0$ at $z=0$. Thus only surviving
  shorter forms need extensions. Try every $L$ and remove duplicates
  by canonical labeling with vertex colors given by the linear part.
  In all cases test the constant row against the span of nonzero zero
  rows through degree three. The independent Python column solver
  rechecks every retained form and enumerates its nonzero periods.
* Mark each surviving form $Q$ with every $a\ne0$ having
  $B_Q(a,-)=0$ and $Q(a)=0$. For the first derivative one representative
  and all its marks suffice. For every other derivative, expand **all**
  permutations of coordinates, retaining the marks. No invariance under
  a change of binary basis is assumed.

| $M$ | Before deduplication | Ternary solves | Passing rows | With marks | Marked forms after all permutations |
|---:|---:|---:|---:|---:|---:|
| 8 | 3,160,576 | 3,160,576 | 464 | 245 | 467,554 |
| 9 | 237,568 | 28,123 | 36 | 15 | 11,080 |
| 10 | 36,864 | 2,737 | 0 | 0 | 0 |
| 11 | 0 | 0 | 0 | 0 | 0 |

For $Q=D_a g$ and $R=D_b g$, any candidate pair must satisfy
$a\ne b$, $Q(b)=R(a)$ and $B_Q(b,-)=B_R(a,-)=L$. Require that
$Q+R+L$ belongs to the expanded list. These are necessary tests,
so failure of all candidates rules out a cubic regardless of the
unexamined coefficients of $g$.

| $M$ | Ordered marked pair records | Compatible pairs | Expensive line records | Both shifts coordinate units, compatible | Both coordinate units, expensive line |
|---:|---:|---:|---:|---:|---:|
| 8 | 1,290,876,426 | 19,556,758 | 32,592 | 21 | 0 |
| 9 | 166,200 | 18,370 | 0 | 8 | 0 |

The counts are records with the first form reduced by permutations.
They need not count nonisomorphic cubics. In particular the coordinate
case covers arbitrary $A,B,\ell$ in the question, since those three
expressions arise from $x_0A+x_1B+x_0x_1\ell$.

For the Fano test, fix $(Q,a)$ and pair two surviving partners
$(R,b),(S,c)$ with $c\notin\{a,b,a+b\}$. Check compatibility of
$R,S$ and require the remaining two forms to occur in the expanded list:

$$
R+S+B_R(c,-),\qquad
Q+R+S+B_Q(b,-)+B_Q(c,-)+B_R(c,-).
$$

At eight bits, 277 marked first records had partners. The 9,837,976
ordered plane candidates produced **zero** passing records. At nine
bits no line survived. At ten and eleven bits there are no qualifying
derivatives. This is a finite computational result, with no extrapolation
to $M\ge12$.

## Proved conditionally — transfer for growing degree

For $4t\le M$, call $a\ne0$ short if $D_a g$ has an origin separator
of degree $\le2t-1$. If $K<t$, every active $a$ is short.
Use $P(x)P(x+a)$ and fix a nonzero bit of $a$ to zero by multiplying
by the corresponding linear indicator. The result isolates zero on
$Z(D_a g)$ at degree $\le2K+1$. Since $4K+2<M$, the active plane
argument supplies a plane entirely of short directions.

Consequently it suffices to rule out planes of short directions **on
which $g$ equals one at all seven points** to force $K\ge t$.
For $t=\lfloor M/4\rfloor$ with $M\ge4$, short directions are exactly
the expensive directions. Plain Fano avoidance is therefore sufficient.
At binary degree $d\ge3$, take $t=\lfloor M/(d+1)\rfloor$.
`plane_weakOR` gives $M\le(d+1)2b+d$ under this hypothesis.
When $b=d$, that would give $M\le2d^2+3d$. No unconditional
growing-degree estimate follows from the finite search.

**Next test.** A plane forced by a separator also satisfies
$T_3(g;a,b,c)=1$ for cubics, since its seven nonzero points have
value one. Thus even a plane of expensive shifts with zero third
derivative would leave a viable weaker conjecture. Target only
third-derivative-one triples at the next threshold jump $M=12$,
where the complementary degree becomes five. The transverse-period
bound excludes any direction admitting a transverse zero face on
five coordinates. A general proof still needs a simultaneous
restriction on the seven derivative separators. The seven-line proof
uses linearity of second polarizations for cubics. For degree four
these become quadratic, so the split parity gates used in that proof
no longer apply directly.

## Reproduction

Run from the repository root. The search uses Python 3 and a C++17
compiler. It creates its executable under the Lake work directory.
[The recorded counts](experiments/gate_audit.txt) include both stages.
The final search rechecks the generated Lean certificate against the
checked-in file.

```sh
python3 -B experiments/gate_audit.py
lake build
lake env lean Mod6WeakOR/Axioms.lean
```
