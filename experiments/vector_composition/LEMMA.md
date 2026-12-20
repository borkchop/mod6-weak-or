# Counting lemma for vector composition

These are paper proofs, outside Lean. [`lemma_table.py`](lemma_table.py) applies them,
and [`validate_vc.py`](validate_vc.py) checks the solver against them on small cases.

## Class

Split the N sites into disjoint blocks. Block i has n_i sites and a gadget
g_i = (u_i, v_i). Here u_i = (u_i1, …, u_ia) are binary polynomials and
v_i = (v_i1, …, v_ib) are ternary polynomials in the block's own bits. Each
coordinate has a degree **tag**, 1 or 2, that bounds its degree.

The composed pair is q = Q(u_1, …, u_m) over F_2 and b = B(v_1, …, v_m) over F_3.
Q is multilinear in the binary coordinates. B has exponents at most 2 in the ternary
coordinates. Both have zero constant term. The **outer degree** of a monomial is its
number of factors, counted with multiplicity, and must be at most r. The **composed
degree** is the sum of the tags of its factors, and must be at most d. Hence
deg q ≤ d and deg b ≤ d.

We may assume g_i(0) = 0. Replacing u by u − u(0) and expanding Q keeps both the
outer degree and the composed degree within bounds.

## Lemma 1 (origin separation)

Z(u_i) ∩ Z(v_i) = {0}, where Z means the common zeros in {0,1}^{n_i}.

*Proof.* Suppose y ≠ 0 lies in both. Put y in block i and zeros elsewhere. Every block
image is then 0, so q = Q(0) = 0 and b = B(0) = 0. ∎

## Lemma 2 (binary count)

Let A = {i : Z(v_i) ≠ {0}}. Some Q-monomial has a binary factor from every block in A.
In particular |A| ≤ r, and the sum over A of the least binary tag is at most d.

*Proof.* Choose y_i ∈ Z(v_i) \ {0} for each i ∈ A. For z ∈ {0,1}^A let x(z) put
z_i·y_i in block i and zeros elsewhere. Every v_i vanishes at x(z), so b(x(z)) = B(0) = 0.
Hence q(x(z)) = OR(z), whose F_2 multilinear form contains ∏_{i∈A} z_i.

Next, u_ij(x(z)) = z_i·u_ij(y_i). So each Q-monomial restricts to a constant times
∏ z_i, the product running over the blocks it touches. Only a monomial touching every
block of A can produce the full product. ∎

## Lemma 3 (ternary count)

Let C = {i : Z(u_i) ≠ {0}}. Some two B-monomials together touch every block in C.
In particular |C| ≤ 2r, and the sum over C of the least ternary tag is at most 2d.

*Proof.* Use the same cube with y_i ∈ Z(u_i) \ {0}. Now q(x(z)) = Q(0) = 0, so
f(z) = b(x(z)) is nonzero for z ≠ 0 and zero at 0. Thus 1 − f² = ∏(1 − z_i), which
contains the full monomial. Each B-monomial restricts to a constant times ∏ z_i over
the blocks it touches. So f² can contain the full monomial only through a pair of
monomials that together touch all of C. ∎

**Refinement.** Fix Y_i = Z(u_i). Let τ_i be the least t such that the delta at 0 on Y_i
lies in the span of the restrictions of the products of at most t coordinates of v_i.
Then Σ_{i∈C} τ_i ≤ 2r. Take the tensor product over the blocks of functionals that
vanish on such products with fewer than τ_i factors and take the value 1 at the delta.
Apply it to 1 − b² restricted to ∏ Y_i, which is the delta at 0. Every product of two
B-monomials with fewer than τ_i factors in some block is killed. The binary analogue
is Σ_{i∈A} σ_i ≤ r.

τ_i = 1 says exactly this: some ternary linear form c_i satisfies c_i·γ = 2 for every
γ in v_i(Z(u_i) \ {0}). In words, all those image vectors lie in one affine hyperplane
that misses the origin.

## Lemma 4 (self-separation caps)

If Z(v_i) = {0} then n_i ≤ 2·(sum of ternary tags). If Z(u_i) = {0} then
n_i ≤ (sum of binary tags).

*Proof.* The product ∏_k (1 − v_ik²) is the F_3 indicator of Z(v_i) on the block's
cube. If Z(v_i) = {0}, it equals ∏_l (1 − x_l), which has degree n_i. The product has
degree at most twice the sum of the tags. The binary case uses ∏_j (1 + u_ij). ∎

## Sharpness of Lemma 3 for single cubes

There is a ternary polynomial of degree r, zero at the origin and nonzero at every other
point of {0,1}^{2r}, for r = 1, 2, 3, 4. [`weak_or_f3.py`](weak_or_f3.py) finds each one by
SAT. So the bound |C| ≤ 2r cannot be improved using one cube.

## Consequences at d = 7

Each block touched by a monomial contributes at least its least tag. If every tag is 2,
one Q-monomial touches at most ⌊7/2⌋ = 3 blocks, and two B-monomials touch at most 6.
This holds even when r = 4.

| Coordinates (all tags 2) | Block sizes | Lemma bound on N |
|---|---|---|
| a = b = 2 | 5–10 | **54** |
| a = 2, b ≥ 3 | 5–10 | **60** |
| a ≤ 3, b ≤ 4 | 8–10 | **≤ 60** |
| a ≥ 4 (8-site blocks) or a = 5, b ≥ 3 (9–10-site blocks) | | not bounded by the lemma ("open") |

| One linear and the rest quadratic, r = 4 | Block sizes | Lemma bound on N |
|---|---|---|
| a ≤ 5, b ≤ 2 | 8–10 | **40** |
| a ≤ 4, b ≥ 3 | 8–10 | **80**; requires 8 blocks, every Z(u_i) ≠ {0}, and all Lemma 3 refinements tight |
| r = 3, any a, b ≤ 4 except a = 5, b ≥ 3 | 8–10 | **≤ 60** |

The full grid is in `results/lemma_table.json`.

The configurations named in the target fail as follows. 8 × 10, 78 as eight blocks of
9–10 sites, and 10 × 8, all with a = b = 2, are impossible for every outer degree
r ≤ 4 and every tag pattern with tags ≤ 2. Two counts decide this.

* **8 × 10 or 78:** every block has n_i ≥ 9 > 4b, so all 8 blocks lie in A, but |A| ≤ r ≤ 4.
* **10 × 8:** every block has n_i = 8 > 2a, so all 10 blocks lie in C, but |C| ≤ 2r ≤ 8.

No solver is needed for these.
