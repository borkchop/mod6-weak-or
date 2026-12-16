import Mod6WeakOR.CohenTalSharp

open Finset

namespace Mod6Statements

/-! ## 14. Cubic q: zero subspaces and the degree of F

Part A (primary). Proved (no sorry): cubic_weakORPair_degree_lower,
Nat.sqrt N / 2 - 1 ≤ 2 * d * (log2 N + 2), from cubic_zero_subspace_sqrt in
CohenTalCubic.lean (Cohen–Tal Appendix B.1 linear-algebra route + Witt).
Also proved (CohenTalSharp.lean): the sharp Cohen–Tal constant below. Every cubic q over F2 with q(0) = 0 vanishes on a linear
subspace of dimension k with N ≤ k + 3 + 2k + C(k,2), i.e. k ≥ √(2N) - 2.
The counting engine then gives
  √(2N) - 2 ≤ 2 * d * (log2 N + 2)
for every cubic weak-OR pair, i.e. deg F = Ω(√N / log N).

Source: Gil Cohen and Avishay Tal, "Two Structural Results for Low Degree
Polynomials and Applications", APPROX/RANDOM 2015, LIPIcs 40, pp. 680–709,
doi:10.4230/LIPIcs.APPROX-RANDOM.2015.680, arXiv:1404.0654.
Theorem 37 (Appendix B, binary field): let k be the smallest integer with
n ≤ k + ∑_{j=0}^{d-1} (d-j)·C(k,j); for every degree-d f : F2^n → F2 and
every u0 there is a subspace U of dimension k with f constant on u0 + U.
With d = 3 and u0 = 0 (and q(0) = 0, built into Poly) this is
cohen_tal_cubic_zero_subspace below.

Part B (secondary): the Haramaty–Shpilka biased route, giving dimension
N / 2 - 1 - r with r = O(log²(1/τ)). -/

/-! ### Step 5: counting engine for q of any degree -/

/-- The counting corollary quadratic_q_subspace_card_le, for q of any
degree a (the proof never uses the degree of q). -/
theorem poly_q_subspace_card_le {N a d k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hk : Module.finrank (ZMod 2) V = k)
    (hqV : ∀ v ∈ V,
      eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0) :
    2 ^ k ≤ ∑ j ∈ Finset.range (2 * d + 1), Nat.choose N j := by
  classical
  set S : Finset (Fin N → Bool) :=
    Finset.univ.image (fun v : V => zmod2ToBool v.1) with hS
  have hinj : Function.Injective (fun v : V => zmod2ToBool v.1) := by
    intro v w hvw
    apply Subtype.ext
    funext i
    have hi := congrFun hvw i
    simp only [zmod2ToBool, decide_eq_decide] at hi
    have h : ∀ a b : ZMod 2, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    exact h _ _ hi
  have hcardS : S.card = 2 ^ k := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have b := Module.finBasisOfFinrankEq (ZMod 2) V hk
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp [Fintype.card_fun]
  have h0 : (fun _ => false) ∈ S := by
    rw [hS]
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, ?_⟩
    funext i
    simp [zmod2ToBool]
  have hF : ∀ s ∈ S, ∀ t ∈ S,
      eval F (boolSupport (boolXor s t)) = 0 ↔ s = t := by
    intro s hs t ht
    rw [hS] at hs ht
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp ht
    have hsupp : boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1)) =
        Finset.univ.filter (fun i => (v.1 - w.1) i ≠ 0) := by
      ext i
      simp only [mem_boolSupport, boolXor, zmod2ToBool, Finset.mem_filter,
        Finset.mem_univ, true_and, Pi.sub_apply]
      have h : ∀ a b : ZMod 2,
          (xor (decide (a ≠ 0)) (decide (b ≠ 0)) = true) ↔ a - b ≠ 0 := by
        decide
      exact h _ _
    constructor
    · intro hzero
      by_contra hne
      have hnonempty :
          (boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1))).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hne
        funext i
        by_contra hi
        have : i ∈ boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1)) := by
          rw [mem_boolSupport]
          simp only [boolXor]
          cases h1 : zmod2ToBool v.1 i <;> cases h2 : zmod2ToBool w.1 i <;>
            simp [h1, h2] at hi ⊢
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have hqzero : eval q
          (boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1))) = 0 := by
        rw [hsupp]
        exact hqV (v.1 - w.1) (V.sub_mem v.2 w.2)
      exact hpair _ hnonempty ⟨hqzero, hzero⟩
    · intro hst
      have hempty :
          boolSupport (boolXor (zmod2ToBool v.1) (zmod2ToBool w.1)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        rw [mem_boolSupport] at hi
        have hi' := congrFun hst i
        simp only [boolXor] at hi
        cases h1 : zmod2ToBool v.1 i <;> cases h2 : zmod2ToBool w.1 i <;>
          simp [h1, h2] at hi hi'
      rw [hempty]
      simp [eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
  rw [← hcardS]
  exact counting_engine S h0 F hF

/-- Zero-subspace dimension vs. degree of F, for q of any degree. -/
theorem poly_q_subspace_dim_le_of_weakORPair {N a d k : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hk : Module.finrank (ZMod 2) V = k)
    (hqV : ∀ v ∈ V,
      eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0) :
    k ≤ 2 * d * (Nat.log 2 N + 2) :=
  le_of_pow_two_le_sum_choose (poly_q_subspace_card_le q F hpair V hk hqV)

/-- **Cubic weak-OR dimension bound (unconditional).** If cubic q and
F of degree ≤ d form a weak-OR pair and q vanishes on a linear
subspace of dimension ≥ N - R, then N - R ≤ 2 * d * (log2 N + 2). -/
theorem cubic_weakORPair_dim_bound {N d R : ℕ}
    (q : Cubic N) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F)
    (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hdim : N - R ≤ Module.finrank (ZMod 2) V)
    (hqV : ∀ v ∈ V,
      eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0) :
    N - R ≤ 2 * d * (Nat.log 2 N + 2) :=
  le_trans hdim (poly_q_subspace_dim_le_of_weakORPair q F hpair V rfl hqV)

/-! ### Part A: Cohen–Tal (primary) -/

/-- Cohen–Tal, Theorem 37 with d = 3, u0 = 0: a cubic q vanishes on a
linear subspace V of dimension k with N ≤ k + (3 + 2k + C(k,2)). -/
def CohenTalCubicStatement : Prop :=
  ∀ (N : ℕ) (q : Cubic N), ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
    N ≤ Module.finrank (ZMod 2) V
        + (3 + 2 * Module.finrank (ZMod 2) V
            + Nat.choose (Module.finrank (ZMod 2) V) 2)
    ∧ ∀ v ∈ V, eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0

/-- **Cohen–Tal for cubics (proved).** Cohen–Tal 2015, Theorem 37
(binary field), d = 3, u0 = 0. Proof in CohenTalSharp.lean: greedy
extension, each step via Chevalley–Warning. -/
theorem cohen_tal_cubic_zero_subspace : CohenTalCubicStatement :=
  fun _ q => cohen_tal_sharp q

/-- Arithmetic: N ≤ k + (3 + 2k + C(k,2)) implies √(2N) - 2 ≤ k. -/
theorem sqrt_two_mul_sub_two_le {N k : ℕ}
    (h : N ≤ k + (3 + 2 * k + Nat.choose k 2)) :
    Nat.sqrt (2 * N) - 2 ≤ k := by
  have h2 : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  have hN : 2 * N < (k + 3) * (k + 3) := by
    rcases k with _ | k
    · simp at h; omega
    · simp only [Nat.add_sub_cancel] at h2
      nlinarith
  have hs : Nat.sqrt (2 * N) < k + 3 := Nat.sqrt_lt.mpr hN
  omega

/-- **Cubic weak-OR degree lower bound, conditional on Cohen–Tal**
(fully proved given the hypothesis). -/
theorem cubic_weakORPair_degree_lower_of_ct (hCT : CohenTalCubicStatement)
    {N d : ℕ} (q : Cubic N) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) :
    Nat.sqrt (2 * N) - 2 ≤ 2 * d * (Nat.log 2 N + 2) := by
  obtain ⟨V, hdim, hzero⟩ := hCT N q
  exact le_trans (sqrt_two_mul_sub_two_le hdim)
    (poly_q_subspace_dim_le_of_weakORPair q F hpair V rfl hzero)

/-- **Cubic weak-OR degree lower bound, sharp Cohen–Tal constant.**
√(2N) - 2 ≤ 2 * d * (log2 N + 2). Fully proved: cohen_tal_cubic_zero_subspace
is proved in CohenTalSharp.lean (greedy extension via Chevalley–Warning). -/
theorem cubic_weakORPair_degree_lower_sharp {N d : ℕ}
    (q : Cubic N) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) :
    Nat.sqrt (2 * N) - 2 ≤ 2 * d * (Nat.log 2 N + 2) :=
  cubic_weakORPair_degree_lower_of_ct cohen_tal_cubic_zero_subspace q F hpair

/-- **Cubic weak-OR degree lower bound (proved, no sorry).** Every cubic
weak-OR pair (q of degree ≤ 3 over F2, F of degree ≤ d over F3) on N points
satisfies Nat.sqrt N / 2 - 1 ≤ 2 * d * (log2 N + 2), i.e.
d = Ω(√N / log N). Uses cubic_zero_subspace_sqrt (CohenTalCubic.lean). -/
theorem cubic_weakORPair_degree_lower {N d : ℕ}
    (q : Cubic N) (F : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q F) :
    Nat.sqrt N / 2 - 1 ≤ 2 * d * (Nat.log 2 N + 2) := by
  obtain ⟨V, hdim, hzero⟩ := cubic_zero_subspace_sqrt q
  have h := cubic_weakORPair_dim_bound (R := N - (Nat.sqrt N / 2 - 1)) q F hpair V
    (by
      have : Nat.sqrt N / 2 - 1 ≤ N := le_trans (Nat.sub_le _ _)
        (le_trans (Nat.div_le_self _ _) (Nat.sqrt_le_self N))
      omega) hzero
  have : Nat.sqrt N / 2 - 1 ≤ N := le_trans (Nat.sub_le _ _)
    (le_trans (Nat.div_le_self _ _) (Nat.sqrt_le_self N))
  omega

/-! ### Part B: Haramaty–Shpilka biased route (secondary)

Source: E. Haramaty, A. Shpilka, "On the structure of cubic and quartic
polynomials", STOC 2010, doi:10.1145/1806689.1806736, arXiv:0908.2853.
Theorem 2: a cubic f with U³ norm δ is f = ∑_{j≤c} ℓ_j q_j + q_0 with
c + 1 = O(log²(1/δ)), ℓ_j degree-1 (affine) and q_j quadratic. Since
bias(f) = ‖(-1)^f‖_{U¹} ≤ ‖(-1)^f‖_{U³}, the same holds with δ = bias.
(Their Theorem 1, f = ∑_{j≤O(log 1/δ)} ℓ_j q_j + g(ℓ'_1..ℓ'_{O(log⁴ 1/δ)}),
only gives an affine, not linear, constant subspace.)

Correction to the Muse form N - O(log²(1/τ)): false for linear zero
subspaces. q = (1 + x0) · ∑ x_{2i-1} x_{2i} on odd N has bias ≥ 1/2 and
no linear zero subspace of dimension > (N + 1)/2 (checked by brute force
at N = 3, 5, 7). The correct dependence is N/2 - O(log²(1/τ)). -/

/-- Bias of a polynomial over F2: |E_v (-1)^{q(v)}|. -/
noncomputable def bias {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a) : ℝ :=
  |∑ v : Fin N → ZMod 2, ((-1 : ℝ) ^ (polyEval q v).val)| / 2 ^ N

/-- q = ∑_{i<r} (c_i + ℓ_i) · Q_i + Q_0 as functions, with ℓ_i linear
(so c_i + ℓ_i affine) and Q_i, Q_0 quadratic. -/
def LinQuadDecomp {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a) (r : ℕ) : Prop :=
  ∃ (ℓ : Fin r → (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (c : Fin r → ZMod 2) (Qs : Fin r → Poly (ZMod 2) (Fin N) 2)
    (Q0 : Poly (ZMod 2) (Fin N) 2),
    ∀ v, polyEval q v = ∑ i, (c i + ℓ i v) * quadEval (Qs i) v + quadEval Q0 v

/-- Haramaty–Shpilka for biased cubics, constant C existential. -/
def HSBiasedCubicStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (q : Cubic N) (τ : ℝ), 0 < τ → τ ≤ bias q →
    ∃ r : ℕ, (r : ℝ) ≤ C * (Real.log (1 / τ)) ^ 2 + C ∧ LinQuadDecomp q r

/-- **Step 1 (not yet formalized; Haramaty–Shpilka 2010, Thm 2).** -/
theorem hs_biased_cubic_structure : HSBiasedCubicStatement := by
  sorry

/-- The quadratic ∑ c_i Q_i + Q_0. -/
def linCombQuad {N r : ℕ} (c : Fin r → ZMod 2)
    (Qs : Fin r → Poly (ZMod 2) (Fin N) 2) (Q0 : Poly (ZMod 2) (Fin N) 2) :
    Poly (ZMod 2) (Fin N) 2 where
  coeff s := ∑ i, c i * (Qs i).coeff s + Q0.coeff s
  coeff_eq_zero := by
    intro s hs
    simp [(Qs _).coeff_eq_zero s hs, Q0.coeff_eq_zero s hs]

lemma quadEval_linCombQuad {N r : ℕ} (c : Fin r → ZMod 2)
    (Qs : Fin r → Poly (ZMod 2) (Fin N) 2) (Q0 : Poly (ZMod 2) (Fin N) 2)
    (v : Fin N → ZMod 2) :
    quadEval (linCombQuad c Qs Q0) v
      = ∑ i, c i * quadEval (Qs i) v + quadEval Q0 v := by
  unfold quadEval eval linCombQuad
  simp only
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- **Steps 2–4.** A linear–quadratic decomposition with r affine factors
gives a linear zero subspace of dimension ≥ N / 2 - 1 - r. -/
theorem zero_subspace_of_linQuadDecomp {N a r : ℕ}
    (q : Poly (ZMod 2) (Fin N) a) (h : LinQuadDecomp q r) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      N / 2 - 1 - r ≤ Module.finrank (ZMod 2) V
      ∧ ∀ v ∈ V, eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨ℓ, c, Qs, Q0, hq⟩ := h
  obtain ⟨W, hWdim, hW⟩ :=
    quadratic_exists_vanishing_submodule (linCombQuad c Qs Q0)
  have hE : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hKdim : N - r ≤ Module.finrank (ZMod 2) (LinearMap.ker (LinearMap.pi ℓ)) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (LinearMap.pi ℓ)
    have hrange : Module.finrank (ZMod 2) (LinearMap.range (LinearMap.pi ℓ))
        ≤ r := by
      calc Module.finrank (ZMod 2) (LinearMap.range (LinearMap.pi ℓ))
          ≤ Module.finrank (ZMod 2) (Fin r → ZMod 2) :=
            (LinearMap.range (LinearMap.pi ℓ)).finrank_le
        _ = r := by
            rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    rw [hE] at hrank
    omega
  set K : Submodule (ZMod 2) (Fin N → ZMod 2) :=
    LinearMap.ker (LinearMap.pi ℓ) with hK
  refine ⟨W ⊓ K, ?_, ?_⟩
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq W K
    have hsup : Module.finrank (ZMod 2) ↥(W ⊔ K) ≤ N := by
      exact le_trans (Submodule.finrank_le _) hE.le
    omega
  · intro v hv
    have hvW : v ∈ W := (Submodule.mem_inf.mp hv).1
    have hvK : v ∈ K := (Submodule.mem_inf.mp hv).2
    have hℓ0 : ∀ i, ℓ i v = 0 := by
      intro i
      have h0 : LinearMap.pi ℓ v = 0 := LinearMap.mem_ker.mp hvK
      have := congrFun h0 i
      simpa [LinearMap.pi_apply] using this
    have hval := hq v
    simp only [hℓ0, add_zero] at hval
    rw [← quadEval_linCombQuad] at hval
    have hz : quadEval (linCombQuad c Qs Q0) v = 0 := hW v hvW
    show polyEval q v = 0
    rw [hval, hz]

/-- **Biased cubic weak-OR bound, conditional on Haramaty–Shpilka**
(fully proved given the hypothesis). -/
theorem cubic_weakORPair_biased_bound_of_hs (hHS : HSBiasedCubicStatement) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ) (q : Cubic N) (F : Poly (ZMod 3) (Fin N) d)
      (τ : ℝ), WeakORPair q F → 0 < τ → τ ≤ bias q →
      ∃ r : ℕ, (r : ℝ) ≤ C * (Real.log (1 / τ)) ^ 2 + C ∧
        N / 2 - 1 - r ≤ 2 * d * (Nat.log 2 N + 2) := by
  obtain ⟨C, hC, hHS⟩ := hHS
  refine ⟨C, hC, ?_⟩
  intro N d q F τ hpair hτ hbias
  obtain ⟨r, hr, hdec⟩ := hHS N q τ hτ hbias
  obtain ⟨V, hVdim, hVzero⟩ := zero_subspace_of_linQuadDecomp q hdec
  exact ⟨r, hr, le_trans hVdim
    (poly_q_subspace_dim_le_of_weakORPair q F hpair V rfl hVzero)⟩

/-- **Biased cubic weak-OR bound.** Only unproved input:
hs_biased_cubic_structure. -/
theorem cubic_weakORPair_biased_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (N d : ℕ) (q : Cubic N) (F : Poly (ZMod 3) (Fin N) d)
      (τ : ℝ), WeakORPair q F → 0 < τ → τ ≤ bias q →
      ∃ r : ℕ, (r : ℝ) ≤ C * (Real.log (1 / τ)) ^ 2 + C ∧
        N / 2 - 1 - r ≤ 2 * d * (Nat.log 2 N + 2) :=
  cubic_weakORPair_biased_bound_of_hs hs_biased_cubic_structure

end Mod6Statements
