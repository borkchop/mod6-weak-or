# A single shifted Gram for disjoint cubics

Status: hand proof, not Lean-verified. This is a special-family Plan A
witness, not a proof of the unrestricted mod-6 lower bound.

Let q = sum_{i=1}^t x_{i,1} x_{i,2} x_{i,3} over F2, t >= 5,
f(x)=(-1)^q(x), and f_a(x)=f(x xor a), embedded in F3. Take a=e
in the first block. Let E have columns chi_S(x)=(-1)^{sum_{j in S}x_j}
for |S|<=2 and rows x in Z(q)\\{0}. Then G_a=E^T diag(f_a) E
is invertible over F3. Thus the shifted determinant polynomial is
nonzero for this family at K=2.

On the full cube, 1_Z=(1+f)/2. Put R=f f_a. Since R differs from 1
only in the first block, the unpunctured Gram is half the moment matrix
of R: the other term, f_a, has zero moments through degree 4. Indeed
any such character touches at most four blocks, leaving a block whose
shifted f-factor has sum 6=0 in F3.

Group characters by their outside-block mask T. Distinct T are orthogonal.
The block for T is 2^(t-2) A_r, where r=2-|T| and A_r is the first-block
R-moment matrix on characters of degree <=r. For the unit shift R=-1
at 111 and 111 xor a, and R=1 elsewhere. Its sum is 4=1 in F3.

A_0=1. For A_1, let w0=(1,chi_1,chi_2,chi_3)(111) and
wa=(1,chi_1,chi_2,chi_3)(111 xor a). Then A_1=2I+w0 w0^T+wa wa^T,
w0.w0=wa.wa=1, and w0.wa=2. The determinant lemma gives det(A_1)=2.
The full 8-character moment matrix A=H diag(R) H has A^2=I in F3.
Its inverse diagonal at chi_123 is sum R=1, so the degree-<=2
principal compression A_2 is invertible by the complementary minor identity.

Puncturing x=0 subtracts J=11^T, since f_a(0)=1 and all characters
equal 1 there. In the inverse quadratic form, outside masks of size 1
or 2 occur 3(t-1) and binom(3(t-1),2) times, both zero in F3.
The remaining local term is 1^T A_2^(-1) 1. The full inverse and
Schur complement give 1^T A_2^(-1) 1 = R(0)-1 = 0.
Hence the rank-one determinant factor is 1 and G_a is invertible.

This does not contradict the based-pair obstruction in
block_based_two_shift.md: G_0 +/- G_a can be singular while G_a alone
is invertible. The explicit 2t-dimensional zero subcube gives a stronger
origin-degree lower bound for this easy family. The general case remains open.
