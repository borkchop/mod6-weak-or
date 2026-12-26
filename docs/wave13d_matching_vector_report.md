# Wave 13D: Z/6Z matching vectors and the A∘B = I_M rank problem

## Verdict

**KILL** on beating Grolmusz's asymptotic matching-vector record over `(Z/6Z)^m`.

The best verified finite-`m` family in this run is a symmetric family of size **M = 68** in dimension **m = 6**. Its off-diagonal inner products are `{1,2,3,4,5}`, so the Kronecker product is not a matching-vector family: a sample of 20,592 off-diagonal Kronecker pairs had 4,624 products equal to `0 mod 6`. No verified gadget has both `M > M_BBR(m)` and a tensor amplification ratio that beats Grolmusz.

Finite-`m` sizes do beat the compact BBR table. Those gains are recorded below. They do not change the exponent.

Literature asymptotics used for the comparison:

- Grolmusz 2000, via a degree-`O(√n)` weak-OR polynomial modulo 6, gives families of size `exp(Ω((log m)^2 / log log m))` in dimension `m`. The prompt's `exp(Ω(√(m log m)))` is not the Grolmusz bound; the verified comparison below uses the exact finite-`m` constructions and the published upper bounds.
- Dvir–Gopalan–Yekhanin Theorem 30: for a prime `p | 6`, `MV(6,m) ≤ 5 · 6^m / p^{(m-1)/2}`.
- Dvir–Hu 2013 Theorem 1.1: `MV(6,m) ≤ 100 · 6^{m/2 + 8.47}`.

## Exact finite-`m` table

`M_BBR(m)` is the largest compact matching-vector family obtained from the classical BBR symmetric polynomial, with construction dimension at most `m`. The compact map sends a degree-`d` weak-OR polynomial on `n` bits to a family of size `2^n` in dimension `∑_{k≤d} binom(n,k)`. That dimension is strictly smaller than Grolmusz's binary equality encoding `∑_{k≤d} binom(n,k) 2^k`.

`M_poly(m)` is the largest compact family from any weak-OR polynomial certified in this run: the linear weight polynomial for `n ≤ 5`, the BBR polynomial, or a degree-2 polynomial found by CP-SAT.

| m | M_BBR | BBR (n,d,dim) | M_poly | poly source | best verified M | trivial 6^m | DGY | DH13 | min upper |
|---:|---:|---|---:|---|---:|---:|---:|---:|---:|
| 4 | 4 | (2,2,4) | 8 | linear n=3 | 12 | 1296 | 1247 | 1296 | 1247 |
| 6 | 4 | (2,2,4) | 32 | linear n=5 | 68 | 46656 | 14964 | 46656 | 14964 |
| 8 | 8 | (3,2,7) | 32 | linear n=5 | 45 | 1679616 | 179579 | 1679616 | 179579 |
| 9 | 8 | (3,2,7) | 32 | linear n=5 | 44 | 10077696 | 622080 | 10077696 | 622080 |
| 10 | 8 | (3,2,7) | 32 | linear n=5 | 43 | 60466176 | 2154948 | 60466176 | 2154948 |
| 12 | 16 | (4,2,11) | 32 | linear n=5 | 41 | 2176782336 | 25859379 | 2176782336 | 25859379 |
| 15 | 16 | (4,2,11) | 32 | linear n=5 | 32 | 470184984576 | 1074954240 | 470184984576 | 1074954240 |
| 16 | 32 | (5,2,16) | 32 | linear n=5 | 32 | 2821109907456 | 3723750718 | 2821109907456 | 3723750718 |
| 18 | 32 | (5,2,16) | 32 | linear n=5 | 32 | 101559956668416 | 44685008627 | 101559956668416 | 44685008627 |
| 20 | 32 | (5,2,16) | 32 | linear n=5 | 32 | 3656158440062976 | 536220103533 | 3656158440062976 | 536220103533 |
| 24 | 32 | (5,2,16) | 64 | degree 2, n=6, dim 22 | 64 | 4738381338321616896 | 77215694908835 | 4738381338321616896 | 77215694908835 |
| 30 | 32 | (5,2,16) | 128 | degree 2, n=7, dim 29 | 128 | 221073919720733357899776 | 133428720802467184 | 221073919720733357899776 | 133428720802467184 |

The "best verified M" column is a search lower bound, not a proof of optimality. For `m ∈ {15,16,18,20}` the run did not produce a family larger than the compact polynomial family of size 32. For `m ∈ {24,30}` the degree-2 compact families are the best verified families in this run.

## Hunt results

Verified symmetric families, each checked on all `M^2` inner products:

| m | M | method | rank_F2(B) | rank_F3(A) | beats M_poly |
|---:|---:|---|---:|---:|---|
| 4 | 12 | isotropic clique search | 3 | 9 | yes, 12 > 8 |
| 5 | 50 | isotropic clique search | 5 | 15 | yes, 50 > 16 |
| 6 | 68 | isotropic clique search | 5 | 20 | yes, 68 > 32 |
| 8 | 45 | sampled isotropic greedy | 7 | 36 | yes, 45 > 32 |
| 9 | 44 | sampled isotropic greedy | 9 | 44 | yes, 44 > 32 |
| 10 | 43 | sampled isotropic greedy | 9 | 43 | yes, 43 > 32 |
| 12 | 41 | sampled isotropic greedy | 11 | 41 | yes, 41 > 32 |
| 14 | 32 | padded linear compact family | 2 | 16 | no |
| 16 | 32 | linear compact family | 2 | 16 | no |

The `m = 6` family is the record of this run. Its factorization ranks are `rank_F2(B) = 5 ≤ 6` and `rank_F3(A) = 20 ≤ binom(7,2) = 21`, consistent with the mixed-characteristic envelope of a dimension-6 matching-vector family.

CP-SAT over asymmetric pairs was implemented, but the first hunt pass crashed on an unsupported CP-SAT product. After that fix the remaining budget was spent on the clique families already verified above. No asymmetric family larger than the symmetric records is claimed.

## Tensor amplification

For vectors over `Z/6Z`,

`<u_i ⊗ u_j, v_k ⊗ v_l> = <u_i, v_k> <u_j, v_l> mod 6`.

This is `0 mod 6` whenever one factor is `0 mod 2` and the other is `0 mod 3`, even if neither factor is `0 mod 6`. Every family found here has off-diagonal residues covering `{1,2,3,4,5}`, so naive Kronecker amplification fails. The `m = 6` sample is the explicit check: 4624 zeros among 20592 sampled off-diagonal products.

The polynomial lift is the construction that does amplify. A weak-OR polynomial of degree `d` on `n` bits yields `M = 2^n` matching vectors in compact dimension `∑_{k≤d} binom(n,k)`. Certified polynomials in this run:

- degree 1, `P(x) = wt(x)`, for every `n ≤ 5`. The case `n = 5` gives `M = 32` in dimension 6.
- classical BBR, with the degree and dimension listed in the table.
- degree 2, found by CP-SAT and rechecked, for `n = 6,7,8,9,10`. The largest of these is `n = 10`, `M = 1024`, compact dimension 56.

CP-SAT returned `UNKNOWN`, not `UNSAT`, for `(n,d) ∈ {(11,2),(11,3),(12,3),(12,4)}`. Those cases are undecided. Degree 2 through `n = 10` beats the textbook BBR parameter choice at those arities, and it does not improve the `O(√n)` degree exponent.

## Factorization convention

The stored matrices are the co-diagonal pair

- `B_{ij} = 1` iff `<u_i, v_j> ≡ 0 (mod 2)`,
- `A_{ij} = 1` iff `<u_i, v_j> ≡ 0 (mod 3)`.

Then `A ∘ B = I_M`, because an inner product is `0 mod 6` exactly when it is `0 mod 2` and `0 mod 3`. The prompt's complementary indicators `[<u_i,v_j> ≠ 0 mod 2]` and `[1 - <u_i,v_j>^2 mod 3]` have zero diagonal product, so they are not the pair with product `I_M`. Ranks are exact Gaussian-elimination ranks over `F_2` and `F_3`.

## w = 2 witnesses

The repo's `w = 2` records `M = 6, N = 7` and `M = 24, N = 25` are column-code witnesses, not stored matching-vector families. This checkout does not contain vector lists for those witnesses, and an incidence lift of a weight-2 column code is not automatically a matching-vector family. No lift is claimed.

## Verification

`scripts/verify_wave13d.py` loads every witness listed in `experiments/wave13d/artifacts/index.json`, recomputes all `M^2` inner products, rebuilds `A` and `B` from the Gram matrix, checks `A ∘ B = I_M`, recomputes both ranks by Gaussian elimination, and applies three tamper checks per witness.

Result: `VERIFIED 40/40`, `TAMPER_REJECTED 40/40`.

## Files

- `experiments/wave13d/mvlib.py` — algebra, compact construction, ranks
- `experiments/wave13d/search_mv.cpp` — isotropic clique search and asymmetric local search
- `experiments/wave13d/finish_wave13d.py` — table and polynomial certification
- `experiments/wave13d/artifacts/` — JSON witnesses and tables
- `scripts/verify_wave13d.py` — standalone verifier
