# Bounds without any symmetry assumption

These are paper proofs for the [local code experiment](README.md).
Write T(x)=|Gx| and H(x)=1−T(x)² over F₃, the indicator of divisibility
by three. Its multilinear degree is at most K=2w. Translation x ↦ x+a
over F₂ complements some bits, hence preserves the ternary degree bound.
The delta function at zero on an m-bit cube has degree m over F₃ by
expanding the product of the m factors 1−x_i.

For a fixed a let I_a(x) count the common ones of Gx and Ga. Then

    T(x+a) = T(x)+T(a)−2 I_a(x).

Both T and I_a count ones among linear bits. Their parities are linear,
and their second binary digits are quadratic (the sum of pair products).

## Modulus 12, sharp at 27 for width three

In fact N ≤ 4K+3 whenever H has degree at most K, H(0)=1, and H vanishes
on every nonzero x with 4 | T(x).

Assume N≥4K+4. There is a nonzero a with H(a)≠0 and even T(a).
Otherwise H isolates zero on the parity kernel. Pair the variables of
coefficient one and leave coefficient-zero variables as singletons.
Tying the bits in each pair gives a cube of dimension at least floor(N/2),
contradicting the delta degree. Necessarily T(a)=2 modulo 4.

Fix one input coordinate where a is one to zero. On this (N−1)-bit face
impose the two linear equations T(x)=I_a(x)=0 modulo 2. There T(x) and
T(x+a) differ by two modulo four, so their product of indicators
H(x)H(x+a) vanishes for x≠0. The fixed coordinate guarantees x+a≠0.
At zero the product is nonzero.

Any two binary homogeneous linear equations on m bits contain a cube
of at least floor((m−1)/2) disjoint nonempty blocks. Use zero columns as
singletons and pair equal nonzero columns. If all three nonzero types
remain, take them as one triple (their sum is zero). Otherwise at most two
columns are discarded. For m≥4K+3 this gives at least 2K+1 blocks.
On tying the bits within each block and setting unused bits to zero, the
product still has degree at most 2K. This contradicts the delta degree.

At K=6 the bound is 27. All pairs and triples on 27 inputs attain it,
as checked in the [run](results.txt). The proof uses no length bound.

## Modulus 24 at N=65 forces s≥103, even without locality

### No 20-dimensional binary length-51 code avoids positive multiples of 12

Let D be such a code of dimension d≥20 and E its even subcode. The
characters χ_u(x)=(−1)^(u·x) of a binary vector space form a basis over
F₃ by orthogonality, since its order is invertible. A delta requires
all characters. An indicator of a subgroup of size two has nonzero
coefficients at exactly half of them.

On any l positions, the test for weight divisible by three uses at most

    V(l) = 1 + l + C(l,2)

characters, since a bit equals (1−χ)/2 and the test is quadratic.
Restricting to a subspace cannot increase this count. There is a nonzero
a in E of weight divisible by three, since otherwise this test on E
would be a delta and 2^(d−1) > V(51). Its weight u is one of 6,18,30,42.

On W = {x in E : x·a=0}, both the weight i inside the support of a and
the weight j outside it are even. Consider the product of the divisibility
by three tests on these two parts. It is one at 0 and a. Wherever it is
one, both i+j and u−i+j are multiples of six differing by 6 modulo 12,
since 6 divides i. One of x and x+a must therefore be zero. The product
is the indicator of {0,a} on W, requiring ≥2^(d−3) ≥ 131,072 characters.
Its expansion uses at most V(u)V(51−u). For the four possible u these
numbers are 22,792, 96,664, 108,112 and 41,584. This is impossible.

### Pairing coordinates while saving six dual checks

Pad a putative [s,65] code with zero coordinates to length 102 if needed.
Its dual has dimension 37. We construct six independent dual vectors for
which every column type occurs evenly often. Initially all 102 positions
are in one cell. After t vectors the cells are the positions with each
common t-bit label. To split every even cell into two even cells impose
one parity equation on the next dual vector per nonempty cell.

Through t=4 there are at most 16 cells. When choosing the fifth vector,
if there are exactly 16, require it also to vanish on a smallest cell,
of size at most six. This costs at most 22 linear conditions altogether,
leaving dimension at least 15, so an independent fifth vector exists.
If there were fewer cells, parity alone suffices. In either case there are
now at most 31 cells. The sixth vector has at least 37−31=6 dimensions
available, more than the span of the first five.

Pair equal labels within every cell. The subspace of words constant on
these 51 pairs automatically satisfies six independent dual checks.
The other 31 checks leave dimension at least 20. Contract each pair to
a single bit. We have obtained a length-51 code avoiding all positive
multiples of 12, since doubling the weight would violate avoidance of 24.
This contradicts the previous bound. In particular r≤37 is impossible.

## Modulus 24, unrestricted upper bound 140 for width four

Here K=8. It suffices to consider N≥141. By the first argument with K=8
there is a nonzero a with H(a)≠0 and 4 | T(a). Otherwise that argument
would give N≤35. Thus T(a)=4 modulo 8. Fix one coordinate of its support
to zero and impose the two homogeneous parities of T and I_a. The
polynomial F=H(x)H(x+a) has degree ≤16 and is nonzero at zero.
It isolates zero among the common zeros of the second digits Q of
T and I_a on this domain. Indeed, there both counts are divisible by
four, so T(x+a) differs from T(x) by four modulo eight.

Use the following reduction twice. On a domain defined by fixed zero
coordinates and homogeneous parities, suppose F isolates zero on the
zero locus of a vector Q of k binary quadratics with Q(0)=0. If F already
isolates zero on the domain, stop. Otherwise choose nonzero b in the
domain with F(b)≠0. Then Q(b)≠0. Impose the k linear polar equations

    Q(x+b) + Q(x) + Q(b) = 0

and fix one further coordinate where b is one to zero. Replace F by
F(x)F(x+b), and Q by its projection modulo the span of Q(b), leaving
k−1 quadratics. If the projection vanishes then Q(x) equals 0 or Q(b).
In the latter case Q(x+b)=0, and x+b is nonzero by construction.
In the former case the original isolation property applies. Both old
arguments of F lie in the old domain. The new product is nonzero at zero.

The end result isolates zero in degree ≤64 with at most three fixed
coordinates and at most 2+2+1=5 parities. For completeness, the
[five-parity argument](../../Mod6WeakOR/MultiParity.lean) gives the
following quantitative contradiction. On m≥N−3 unfixed coordinates
let R be the binary span of the parity masks. There is a mask J such
that every J+r with r in R has weight ≤(m+9)/2. Pair identical nonzero
column types, selecting one member of each pair for J. Never select zero
columns. Among the t≤31 unpaired distinct nonzero columns, if t≥23,
select none, since every linear form hits at most 16. If t≤22 a uniform
random selection works with positive probability by the union bound

    32 Σ_{2i>t+9} C(t,i) < 2^t.

[The runner](reproduce.py) checks these 23 integer inequalities. Multiply
the isolator by χ_J times the indicator of the parity kernel. The latter
shifted indicator is the average of χ_(J+r) over r in R, hence has degree
at most (m+9)/2. The result is a nonzero multiple of delta on the full
m-cube. Thus m ≤ 64+(m+9)/2, giving m≤137 and N≤140. The remaining
unrestricted range for the maximum is **63 through 140**.
