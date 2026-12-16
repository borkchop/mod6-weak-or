import Mod6WeakOR.QuadraticBound

open Finset

namespace Mod6Statements

/-! ## 12. Entropy step with explicit constants

From `2 ^ (N / 2 - 1) ≤ ∑ j ≤ 2d, C(N, j)` to a linear bound
`N ≤ 20 * d + 9`. The proof uses the weighted binomial bound
`8 ^ (N - 2 * d) * ∑ j ≤ 2d, C(N, j) ≤ 9 ^ N`
(the terms `j ≤ 2d` of `(1 + 8) ^ N`, each weighted by at least
`8 ^ (N - 2 * d)`), squares it, and blocks `N` in fives using
`81 ^ 5 * 8 ≤ 128 ^ 5`. -/

/-- **Entropy step, explicit constants.** If
`2 ^ (N / 2 - 1) ≤ ∑ j ≤ 2d, C(N, j)` then `N ≤ 20 * d + 9`. -/
theorem card_le_of_pow_two_le_sum_choose {N d : ℕ}
    (h : 2 ^ (N / 2 - 1)
      ≤ ∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j) :
    N ≤ 20 * d + 9 := by
  by_contra hcon
  push_neg at hcon
  -- Weighted binomial bound: `8 ^ (N - 2 * d) * ∑ j ≤ 2d, C(N, j) ≤ 9 ^ N`.
  have hsum : 8 ^ (N - 2 * d)
        * (∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j) ≤ 9 ^ N := by
    have h9 : (9 : ℕ) ^ N
        = ∑ j ∈ Finset.range (N + 1), Nat.choose N j * 8 ^ (N - j) := by
      have hbin := add_pow (1 : ℕ) 8 N
      rw [show (9 : ℕ) = 1 + 8 from rfl, hbin]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [mul_comm]
    rw [h9, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => Nat.zero_le _)
    · rw [Finset.mem_range] at hj
      have hpow : 8 ^ (N - 2 * d) ≤ 8 ^ (N - j) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      calc 8 ^ (N - 2 * d) * Nat.choose N j
          ≤ 8 ^ (N - j) * Nat.choose N j := Nat.mul_le_mul_right _ hpow
        _ = Nat.choose N j * 8 ^ (N - j) := mul_comm _ _
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
  have hA : 8 ^ (N - 2 * d) * 2 ^ (N / 2 - 1) ≤ 9 ^ N :=
    le_trans (Nat.mul_le_mul_left _ h) hsum
  -- Square both sides to clear the `N / 2`.
  have hB : 2 ^ (7 * N - 12 * d - 3) ≤ 81 ^ N := by
    have hsq := pow_le_pow_left₀ (Nat.zero_le _) hA 2
    have e1 : (8 ^ (N - 2 * d)) ^ 2 = 2 ^ (6 * (N - 2 * d)) := by
      rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have e2 : (2 ^ (N / 2 - 1)) ^ 2 = 2 ^ (2 * (N / 2 - 1)) := by
      rw [← pow_mul]
      congr 1
      ring
    have hL : (8 ^ (N - 2 * d) * 2 ^ (N / 2 - 1)) ^ 2
        = 2 ^ (6 * (N - 2 * d) + 2 * (N / 2 - 1)) := by
      rw [mul_pow, e1, e2, ← pow_add]
    have hR : ((9 : ℕ) ^ N) ^ 2 = 81 ^ N := by
      rw [← pow_mul, mul_comm N 2, pow_mul]
      norm_num
    calc 2 ^ (7 * N - 12 * d - 3)
        ≤ 2 ^ (6 * (N - 2 * d) + 2 * (N / 2 - 1)) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = (8 ^ (N - 2 * d) * 2 ^ (N / 2 - 1)) ^ 2 := hL.symm
      _ ≤ ((9 : ℕ) ^ N) ^ 2 := hsq
      _ = 81 ^ N := hR
  -- Hence `128 ^ N ≤ 81 ^ N * 2 ^ (12 * d + 3)`.
  have hC : 128 ^ N ≤ 81 ^ N * 2 ^ (12 * d + 3) := by
    have hmul := Nat.mul_le_mul hB (le_refl (2 ^ (12 * d + 3)))
    have hexp : 2 ^ (7 * N - 12 * d - 3) * 2 ^ (12 * d + 3) = 128 ^ N := by
      rw [← pow_add, show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_mul]
      congr 1
      omega
    rwa [hexp] at hmul
  -- But blocking `N` in fives, using `81 ^ 5 * 8 ≤ 128 ^ 5`, reverses it.
  set q := N / 5 with hq
  set r := N % 5 with hr
  have hN : N = 5 * q + r := by omega
  have hqge : 4 * d + 2 ≤ q := by omega
  have hblock : 81 ^ 5 * 8 ≤ 128 ^ 5 := by norm_num
  have hge : 81 ^ N * 2 ^ (12 * d + 3) < 128 ^ N := by
    have step : (81 ^ 5 * 8) ^ q * 81 ^ r ≤ 128 ^ (5 * q + r) := by
      rw [pow_add]
      refine Nat.mul_le_mul ?_ (pow_le_pow_left₀ (Nat.zero_le _) (by norm_num) r)
      rw [pow_mul]
      exact pow_le_pow_left₀ (Nat.zero_le _) hblock q
    have heq : (81 ^ 5 * 8) ^ q * 81 ^ r = 81 ^ (5 * q + r) * 2 ^ (3 * q) := by
      rw [mul_pow, ← pow_mul, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, pow_add]
      ring
    calc 81 ^ N * 2 ^ (12 * d + 3)
        < 81 ^ N * 2 ^ (3 * q) :=
          mul_lt_mul_of_pos_left
            (pow_lt_pow_right₀ (by norm_num) (by omega))
            (pow_pos (by norm_num) N)
      _ = (81 ^ 5 * 8) ^ q * 81 ^ r := by rw [hN]; exact heq.symm
      _ ≤ 128 ^ (5 * q + r) := step
      _ = 128 ^ N := by rw [← hN]
  exact absurd hC (not_le_of_gt hge)

/-- **Quadratic-`q` linear bound.** A weak-OR pair with `deg q ≤ 2` and
`deg F ≤ d` on `N` points satisfies `N ≤ 20 * d + 9`. -/
theorem quadratic_weakORPair_card_le_linear {N a d : ℕ} (ha : a ≤ 2)
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) :
    N ≤ 20 * d + 9 :=
  card_le_of_pow_two_le_sum_choose (quadratic_weakORPair_card_le ha q F hpair)

end Mod6Statements
