import Mod6WeakOR.CohenTalGeneral

/-!
# Degree bounds from linear zero subspaces

The strict real inequalities use the existing counting bound on the binary
zero-subspace dimension. The eventual bounds use the natural logarithm.
-/

namespace Mod6Statements

variable {N r d m : ℕ}

/-- Quartic zero subspace with the exact integer stopping inequality. -/
theorem quartic_zero_subspace_exact (q : Poly (ZMod 2) (Fin N) 4) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ v ∈ V, polyEval q v = 0) ∧
      let m := Module.finrank (ZMod 2) V
      6*N ≤ m^3 + 3*m^2 + 20*m + 24 := by
  obtain ⟨V,hV,hm,_⟩ := cohen_tal_general q
  exact ⟨V,hV,(quartic_stop_iff _ _).mp hm⟩

private theorem root_lt_of_pow_lt {x y k : ℕ} (hk : 0 < k) (h : x < y^k) :
    (x : ℝ) ^ (1 / (k : ℝ)) < y := by
  have he : (x : ℝ) < (y : ℝ)^k := by exact_mod_cast h
  rw [one_div]
  exact (Real.rpow_lt_rpow (by positivity) he (show 0 < (k : ℝ)⁻¹ by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast (by positivity) hk.ne')

private theorem quartic_root_lt (h : N ≤ m + cwSum 4 m) :
    (6 * (N : ℝ)) ^ (1 / 3 : ℝ) - 3 < m := by
  have he := root_lt_of_pow_lt (by decide : 0 < 3) (quartic_cube_lt h)
  push_cast at he
  exact sub_lt_iff_lt_add.mpr he

/-- Every quartic has a linear zero subspace of dimension greater than ∛(6N) − 3. -/
theorem quartic_zero_subspace (q : Poly (ZMod 2) (Fin N) 4) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ v ∈ V, polyEval q v = 0) ∧
      (6 * (N : ℝ)) ^ (1 / 3 : ℝ) - 3 < Module.finrank (ZMod 2) V := by
  obtain ⟨V,hV,hm,_⟩ := cohen_tal_general q
  exact ⟨V,hV,quartic_root_lt hm⟩

private theorem degree_of_dim {x : ℝ} (hx : x < m)
    (hm : m ≤ 2*d*(Nat.log 2 N + 2)) :
    x / (2 * ((Nat.log 2 N : ℝ) + 2)) < d := by
  apply (div_lt_iff₀ (by positivity)).mpr
  have hu : (m : ℝ) ≤ 2*d*((Nat.log 2 N : ℝ)+2) := by exact_mod_cast hm
  exact (hx.trans_le hu).trans_eq (by ring)

/-- Strict degree lower bound. The numerator is positive starting at N = 5. -/
theorem quartic_weakORPair_degree_lower (q : Poly (ZMod 2) (Fin N) 4)
    (F : Poly (ZMod 3) (Fin N) d) (hp : WeakORPair q F) :
    ((6 * (N : ℝ)) ^ (1 / 3 : ℝ) - 3) / (2 * ((Nat.log 2 N : ℝ) + 2)) < d := by
  obtain ⟨m,hm,hu⟩ := weakORPair_cwSum q F hp
  exact degree_of_dim (quartic_root_lt hm) hu

/-- The factorial scale for fixed binary degree r. -/
noncomputable def cwRoot (r N : ℕ) : ℝ :=
  (((r-1).factorial : ℝ) * N) ^ (1 / ((r-1 : ℕ) : ℝ))

theorem cwRoot_sub_lt (hr : 3 ≤ r) (h : N ≤ m + cwSum r m) :
    cwRoot r N - r < m := by
  have he := root_lt_of_pow_lt (by omega : 0 < r-1) (cw_factorial_lt hr h)
  rw [Nat.cast_mul, Nat.cast_add] at he
  exact sub_lt_iff_lt_add.mpr he

/-- The additive loss is at most r, uniformly in N. -/
theorem fixed_degree_zero_subspace (hr : 3 ≤ r) (q : Poly (ZMod 2) (Fin N) r) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ v ∈ V, polyEval q v = 0) ∧
      cwRoot r N - r < Module.finrank (ZMod 2) V := by
  obtain ⟨V,hV,hm,_⟩ := cohen_tal_general q
  exact ⟨V,hV,cwRoot_sub_lt hr hm⟩

theorem fixed_degree_weakORPair_degree_lower (hr : 3 ≤ r) (q : Poly (ZMod 2) (Fin N) r)
    (F : Poly (ZMod 3) (Fin N) d) (hp : WeakORPair q F) :
    (cwRoot r N - r) / (2 * ((Nat.log 2 N : ℝ) + 2)) < d := by
  obtain ⟨m,hm,hu⟩ := weakORPair_cwSum q F hp
  exact degree_of_dim (cwRoot_sub_lt hr hm) hu


private theorem twice_degree_le_root (hr : 3 ≤ r) (hN : (2*r)^(r-1) ≤ N) :
    2 * (r : ℝ) ≤ cwRoot r N := by
  have h : (2*r)^(r-1) ≤ (r-1).factorial * N :=
    hN.trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  have he : (2 * (r : ℝ))^(r-1) ≤ ((r-1).factorial : ℝ) * N := by exact_mod_cast h
  unfold cwRoot
  rw [one_div]
  have hu := Real.rpow_le_rpow (by positivity) he
    (show 0 ≤ (((r-1 : ℕ) : ℝ))⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast (by positivity) (by omega : r-1 ≠ 0)] at hu

private theorem log_compare (hN : 2 ≤ N) :
    ((Nat.log 2 N : ℝ) + 2) * Real.log 2 ≤ 3 * Real.log N := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h
  have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have he := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at he
  linarith

/-- Explicit Ω bound with constant 1/2, uniform in the polynomial. -/
theorem fixed_degree_zero_subspace_omega (hr : 3 ≤ r) (hN : (2*r)^(r-1) ≤ N)
    (q : Poly (ZMod 2) (Fin N) r) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ v ∈ V, polyEval q v = 0) ∧
      cwRoot r N / 2 < Module.finrank (ZMod 2) V := by
  obtain ⟨V,hV,hm⟩ := fixed_degree_zero_subspace hr q
  exact ⟨V,hV,by linarith [twice_degree_le_root hr hN]⟩

/-- Explicit Ω bound for the ternary degree with constant log(2)/12. -/
theorem fixed_degree_weakORPair_omega (hr : 3 ≤ r) (hN : (2*r)^(r-1) ≤ N)
    (q : Poly (ZMod 2) (Fin N) r) (F : Poly (ZMod 3) (Fin N) d) (hp : WeakORPair q F) :
    Real.log 2 / 12 * (cwRoot r N / Real.log N) < d := by
  have hn : 2 ≤ N := calc
    2 ≤ 2*r := by omega
    _ ≤ (2*r)^(r-1) := Nat.le_self_pow (by omega) _
    _ ≤ N := hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨V,hV,hm⟩ := fixed_degree_zero_subspace_omega hr hN q
  have hu := poly_q_subspace_dim_le_of_weakORPair q F hp V rfl hV
  have he := degree_of_dim hm hu
  rw [div_lt_iff₀ (by positivity)] at he
  have h₁ := mul_lt_mul_of_pos_right he (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have h₂ := mul_le_mul_of_nonneg_left (log_compare hn) (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  rw [← mul_div_assoc, div_lt_iff₀ hlog]
  linarith

/-- Substitute the counting bound directly into the binomial stopping inequality. -/
theorem weakORPair_cwSum_bound (q : Poly (ZMod 2) (Fin N) r)
    (F : Poly (ZMod 3) (Fin N) d) (hp : WeakORPair q F) :
    let k := 2 * d * (Nat.log 2 N + 2)
    N ≤ k + cwSum r k := by
  obtain ⟨m,hm,hu⟩ := weakORPair_cwSum q F hp
  exact hm.trans (Nat.add_le_add hu (Finset.sum_le_sum fun j _ =>
    Nat.mul_le_mul_right _ (Nat.choose_le_choose j hu)))

theorem quartic_weakORPair_exact (q : Poly (ZMod 2) (Fin N) 4)
    (F : Poly (ZMod 3) (Fin N) d) (hp : WeakORPair q F) :
    let k := 2 * d * (Nat.log 2 N + 2)
    6*N ≤ k^3 + 3*k^2 + 20*k + 24 :=
  (quartic_stop_iff _ _).mp (weakORPair_cwSum_bound q F hp)

open Filter Asymptotics

/-- For every family of binary polynomials, choose zero subspaces whose
dimensions dominate the factorial scale as N tends to infinity. -/
theorem fixed_degree_zero_subspace_asymptotic (hr : 3 ≤ r)
    (q : ∀ N : ℕ, Poly (ZMod 2) (Fin N) r) :
    ∃ V : ∀ N : ℕ, Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ N, ∀ v ∈ V N, polyEval (q N) v = 0) ∧
      cwRoot r =O[atTop] (fun N => (Module.finrank (ZMod 2) (V N) : ℝ)) := by
  choose V hV hm using fun N => fixed_degree_zero_subspace hr (q N)
  refine ⟨V,hV,IsBigO.of_bound 2 ?_⟩
  filter_upwards [eventually_ge_atTop ((2*r)^(r-1))] with N hN
  have hroot := twice_degree_le_root hr hN
  have hn : 0 ≤ cwRoot r N := (by positivity : (0 : ℝ) ≤ 2 * r).trans hroot
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (by positivity)]
  linarith [hm N]

/-- The lower bound on d in asymptotic notation, for any eventual family of pairs. -/
theorem fixed_degree_weakORPair_asymptotic (hr : 3 ≤ r) (D : ℕ → ℕ)
    (hp : ∀ᶠ N : ℕ in atTop, ∃ (q : Poly (ZMod 2) (Fin N) r)
      (F : Poly (ZMod 3) (Fin N) (D N)), WeakORPair q F) :
    (fun N : ℕ => cwRoot r N / Real.log N) =O[atTop] (fun N => (D N : ℝ)) := by
  have hc : 0 < Real.log 2 / 12 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine IsBigO.of_bound (Real.log 2 / 12)⁻¹ ?_
  filter_upwards [hp, eventually_ge_atTop ((2*r)^(r-1)), eventually_ge_atTop 2]
    with N hx hN hn
  obtain ⟨q,F,hpair⟩ := hx
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hroot : 0 ≤ cwRoot r N := by unfold cwRoot; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hroot hl.le),
    abs_of_nonneg (by positivity)]
  exact (le_inv_mul_iff₀ hc).mpr (fixed_degree_weakORPair_omega hr hN q F hpair).le

end Mod6Statements
