import Mod6WeakOR.EntropyStep

open Finset

namespace Mod6Statements

/-! ## 13. General entropy step

The same counting input with arbitrary parameters: a power of two below
the partial binomial sum `∑ j ≤ k, C(N, j)` bounds the exponent by
`k * (log₂ N + 2)`. The proof is the crude termwise bound
`C(N, j) ≤ (N + 1) ^ k` for `j ≤ k`, the count `k + 1 ≤ 2 ^ k` of
terms, and `2 * (N + 1) ≤ 2 ^ (Nat.log 2 N + 2)`. -/

/-- **General entropy step.** If `2 ^ m ≤ ∑ j ≤ k, C(N, j)` then
`m ≤ k * (Nat.log 2 N + 2)`. -/
theorem le_of_pow_two_le_sum_choose {m k N : ℕ}
    (h : 2 ^ m ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose N j) :
    m ≤ k * (Nat.log 2 N + 2) := by
  have hbase : 2 * (N + 1) ≤ 2 ^ (Nat.log 2 N + 2) := by
    have hNlt : N < 2 ^ (Nat.log 2 N + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) N
    have heq : 2 ^ (Nat.log 2 N + 2) = 2 * 2 ^ (Nat.log 2 N + 1) := by
      rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 from by omega,
        pow_succ']
    omega
  apply (pow_le_pow_iff_right₀ (show 1 < 2 by norm_num)).mp
  calc 2 ^ m
      ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose N j := h
    _ ≤ ∑ _j ∈ Finset.range (k + 1), (N + 1) ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        calc Nat.choose N j
            ≤ N ^ j := Nat.choose_le_pow N j
          _ ≤ (N + 1) ^ j :=
              pow_le_pow_left₀ (Nat.zero_le N) (Nat.le_succ N) j
          _ ≤ (N + 1) ^ k :=
              pow_le_pow_right₀ (Nat.le_add_left 1 N) (by omega)
    _ = (k + 1) * (N + 1) ^ k := by
        simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ 2 ^ k * (N + 1) ^ k :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = (2 * (N + 1)) ^ k := (mul_pow 2 (N + 1) k).symm
    _ ≤ (2 ^ (Nat.log 2 N + 2)) ^ k :=
        pow_le_pow_left₀ (Nat.zero_le _) hbase k
    _ = 2 ^ (k * (Nat.log 2 N + 2)) := by
        rw [← pow_mul]
        congr 1
        exact mul_comm _ _




/-! ### Corollary (added locally, not from Muse): counting + general entropy step

Combining `quadratic_q_subspace_card_le` (which gives
`2 ^ k ≤ ∑ j ≤ 2d, C(N, j)` whenever quadratic `q` vanishes on a
`k`-dimensional subspace and `(q, F)` is a weak-OR pair) with the general
entropy step above, applied with `m := k` and summation limit `2 * d`. -/

/-- **Zero-subspace dimension vs. degree, quadratic `q`.** If `q` is
quadratic over `ZMod 2`, `(q, F)` is a weak-OR pair with `deg F ≤ d`, and
`q` vanishes on a linear subspace of dimension `k`, then
`k ≤ 2 * d * (Nat.log 2 N + 2)`. -/
theorem quadratic_q_subspace_dim_le_of_weakORPair {N d k : ℕ}
    (q : Poly (ZMod 2) (Fin N) 2) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hk : Module.finrank (ZMod 2) V = k)
    (hqV : ∀ v ∈ V,
      eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0) :
    k ≤ 2 * d * (Nat.log 2 N + 2) :=
  le_of_pow_two_le_sum_choose
    (quadratic_q_subspace_card_le q F hpair V hk hqV)

end Mod6Statements
