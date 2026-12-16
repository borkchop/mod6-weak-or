import Mod6WeakOR.EntropyGeneral

open Finset

namespace Mod6Statements

/-! ## 14a. Cohen–Tal for cubics, linear-algebra route

Every cubic q over F2 on N points (q(0) = 0) vanishes on a linear subspace
of dimension at least Nat.sqrt N / 2 - 1.

This is Cohen–Tal (APPROX/RANDOM 2015, arXiv:1404.0654), Appendix B.1
(Theorem 22, degree reduction by linear algebra) followed by a Witt-type
isotropic subspace for the resulting quadratic:

* Phase 1 (phase1): greedily build U with the third derivative
  T(a,b,c) = D_c D_b D_a q (0) vanishing on U³. Each new direction must
  satisfy dim U ^ 2 linear conditions, so dim U = Nat.sqrt N is reachable.
  On U, q is quadratic (its polar form is biadditive).
* Phase 2 (witt_zero_subspace): greedily build a totally isotropic
  subspace of the polar form inside U (dimension dim U / 2); q is additive
  there, so its kernel (codim ≤ 1) is a zero subspace.

The sharper Cohen–Tal constant (N ≤ k + 3 + 2k + C(k,2)) uses
Schwartz–Zippel and stays as the target sorry in CubicSkeleton. -/

/-- Evaluation of a polynomial over ZMod 2 at a vector (on its support). -/
def polyEval {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (v : Fin N → ZMod 2) : ZMod 2 :=
  eval q (quadSupport v)

/-- Cubic polynomials over F2 on N points (degree ≤ 3, zero constant
term, multilinear). -/
abbrev Cubic (N : ℕ) := Poly (ZMod 2) (Fin N) 3

/-! ### A. Discrete derivatives and degree -/

section Deriv

variable {M : Type} [AddCommGroup M]

/-- Discrete derivative in direction a. -/
def dd (a : M) (f : M → ZMod 2) : M → ZMod 2 := fun x => f (x + a) - f x

/-- Degree ≤ d, defined by derivatives: degree ≤ 0 means constant. -/
def DegLE : ℕ → (M → ZMod 2) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ a, DegLE d (dd a f)

theorem degLE_succ_iff {d : ℕ} {f : M → ZMod 2} :
    DegLE (d + 1) f ↔ ∀ a, DegLE d (dd a f) := Iff.rfl

theorem degLE_const (d : ℕ) (c : ZMod 2) : DegLE d (fun _ : M => c) := by
  induction d generalizing c with
  | zero => exact fun _ _ => rfl
  | succ d ih =>
    intro a
    have h : dd a (fun _ : M => c) = fun _ => 0 := by funext x; simp [dd]
    rw [h]; exact ih 0

theorem degLE_add : ∀ (d : ℕ) (f g : M → ZMod 2), DegLE d f → DegLE d g →
    DegLE d (fun x => f x + g x)
  | 0, f, g, hf, hg => fun x y => by
      show f x + g x = f y + g y
      rw [hf x y, hg x y]
  | d + 1, f, g, hf, hg => fun a => by
      have h : dd a (fun x => f x + g x) = fun x => dd a f x + dd a g x := by
        funext x; simp only [dd]; ring
      rw [h]; exact degLE_add d _ _ (hf a) (hg a)

theorem degLE_const_mul : ∀ (d : ℕ) (c : ZMod 2) (f : M → ZMod 2), DegLE d f →
    DegLE d (fun x => c * f x)
  | 0, c, f, hf => fun x y => by
      show c * f x = c * f y
      rw [hf x y]
  | d + 1, c, f, hf => fun a => by
      have h : dd a (fun x => c * f x) = fun x => c * dd a f x := by
        funext x; simp only [dd]; ring
      rw [h]; exact degLE_const_mul d c _ (hf a)

theorem degLE_sum {ι : Type} [DecidableEq ι] (d : ℕ) (t : Finset ι)
    (g : ι → M → ZMod 2) (hg : ∀ i ∈ t, DegLE d (g i)) :
    DegLE d (fun x => ∑ i ∈ t, g i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using degLE_const (M := M) d (0 : ZMod 2)
  | @insert i t hi ih =>
    have h : (fun x => ∑ j ∈ insert i t, g j x)
        = fun x => g i x + ∑ j ∈ t, g j x := by
      funext x; rw [Finset.sum_insert hi]
    rw [h]
    exact degLE_add d _ _ (hg i (Finset.mem_insert_self i t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem dd_comm (a b : M) (f : M → ZMod 2) :
    dd a (dd b f) = dd b (dd a f) := by
  funext x; simp only [dd]; rw [add_right_comm x a b]; ring

end Deriv

/-! ### B. Monomials; a polynomial of degree ≤ a has DegLE a -/

/-- The monomial ∏_{i ∈ s} v_i. -/
def mono {N : ℕ} (s : Finset (Fin N)) (v : Fin N → ZMod 2) : ZMod 2 :=
  ∏ i ∈ s, v i

theorem dd_mono {N : ℕ} (s : Finset (Fin N)) (a : Fin N → ZMod 2) :
    dd a (mono s) = fun v => ∑ t ∈ s.powerset.erase s,
      (∏ i ∈ s \ t, a i) * mono t v := by
  funext v
  simp only [dd, mono, Pi.add_apply]
  rw [Finset.prod_add, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self s),
    Finset.sdiff_self, Finset.prod_empty, mul_one, add_sub_cancel_left]
  exact Finset.sum_congr rfl (fun t _ => mul_comm _ _)

theorem degLE_mono : ∀ (n : ℕ) {N : ℕ} (s : Finset (Fin N)), s.card ≤ n →
    DegLE n (mono s)
  | 0, N, s, hs => by
      have : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst this
      show DegLE 0 (fun v : Fin N → ZMod 2 => ∏ i ∈ (∅ : Finset (Fin N)), v i)
      simp only [Finset.prod_empty]
      exact degLE_const 0 1
  | n + 1, N, s, hs => fun a => by
      rw [dd_mono]
      refine degLE_sum n (s.powerset.erase s)
        (fun t v => (∏ i ∈ s \ t, a i) * mono t v) (fun t ht => ?_)
      have hts : t ⊂ s := by
        rw [Finset.mem_erase, Finset.mem_powerset] at ht
        exact Finset.ssubset_iff_subset_ne.mpr ⟨ht.2, ht.1⟩
      have := Finset.card_lt_card hts
      exact degLE_const_mul n _ _ (degLE_mono n t (by omega))

theorem mono_eq_ite {N : ℕ} (s : Finset (Fin N)) (v : Fin N → ZMod 2) :
    mono s v = if s ⊆ quadSupport v then 1 else 0 := by
  have h01 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  split_ifs with h
  · apply Finset.prod_eq_one
    intro i hi
    have := h hi
    simp only [quadSupport, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact h01 _ this
  · rw [Finset.not_subset] at h
    obtain ⟨i, hi, hni⟩ := h
    apply Finset.prod_eq_zero hi
    simpa [quadSupport] using hni

theorem polyEval_eq_sum {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a)
    (v : Fin N → ZMod 2) :
    polyEval q v = ∑ s : Finset (Fin N), q.coeff s * mono s v := by
  simp only [mono_eq_ite, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold polyEval eval
  congr 1
  ext s
  simp [Finset.mem_powerset]

theorem degLE_polyEval {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a) :
    DegLE a (polyEval q) := by
  have h : polyEval q = fun v => ∑ s : Finset (Fin N), q.coeff s * mono s v :=
    funext (polyEval_eq_sum q)
  rw [h]
  refine degLE_sum a Finset.univ (fun s v => q.coeff s * mono s v)
    (fun s _ => ?_)
  show DegLE a (fun v => q.coeff s * mono s v)
  by_cases hs : s.card ≤ a
  · exact degLE_const_mul a _ _ (degLE_mono a s hs)
  · have hc : q.coeff s = 0 := q.coeff_eq_zero s (Or.inr (by omega))
    simp only [hc, zero_mul]
    exact degLE_const a 0

theorem polyEval_zero {N a : ℕ} (q : Poly (ZMod 2) (Fin N) a) :
    polyEval q 0 = 0 := by
  simp [polyEval, eval, quadSupport, q.coeff_eq_zero ∅ (Or.inl rfl)]

/-! ### C. The third-derivative form T -/

section Trilinear

variable {N : ℕ}

/-- T(a,b,c) = D_c D_b D_a f (0). -/
def T3 (f : (Fin N → ZMod 2) → ZMod 2) (a b c : Fin N → ZMod 2) : ZMod 2 :=
  dd c (dd b (dd a f)) 0

variable (f : (Fin N → ZMod 2) → ZMod 2)

theorem T3_symm12 (a b c : Fin N → ZMod 2) : T3 f a b c = T3 f b a c := by
  unfold T3; rw [dd_comm b a]

theorem T3_symm23 (a b c : Fin N → ZMod 2) : T3 f a b c = T3 f a c b := by
  unfold T3; rw [dd_comm c b]

theorem T3_cycle (a b c : Fin N → ZMod 2) : T3 f a b c = T3 f b c a := by
  rw [T3_symm12, T3_symm23]

theorem T3_zero3 (a b : Fin N → ZMod 2) : T3 f a b 0 = 0 := by
  unfold T3; simp [dd]

theorem T3_zero1 (b c : Fin N → ZMod 2) : T3 f 0 b c = 0 := by
  rw [T3_cycle, T3_zero3]

theorem T3_zero2 (a c : Fin N → ZMod 2) : T3 f a 0 c = 0 := by
  rw [T3_symm12, T3_zero1]

theorem T3_self12 (a c : Fin N → ZMod 2) : T3 f a a c = 0 := by
  have h2 : ∀ x : Fin N → ZMod 2, x + a + a = x := by
    intro x; funext i; simp only [Pi.add_apply]
    generalize x i = p; generalize a i = r; revert p r; decide
  have h : dd a (dd a f) = fun _ => 0 := by
    funext x; simp only [dd]; rw [h2]
    generalize f x = p; generalize f (x + a) = r; revert p r; decide
  unfold T3; rw [h]; simp [dd]

variable {f}

theorem T3_add3 (hf : DegLE 3 f) (a b c c' : Fin N → ZMod 2) :
    T3 f a b (c + c') = T3 f a b c + T3 f a b c' := by
  have h : dd c' (dd b (dd a f)) c = dd c' (dd b (dd a f)) 0 := hf a b c' c 0
  unfold T3
  simp only [dd, zero_add] at h ⊢
  linear_combination h

theorem T3_add1 (hf : DegLE 3 f) (a a' b c : Fin N → ZMod 2) :
    T3 f (a + a') b c = T3 f a b c + T3 f a' b c := by
  rw [T3_cycle f (a + a') b c, T3_add3 hf, T3_cycle f a b c, T3_cycle f a' b c]

theorem T3_add2 (hf : DegLE 3 f) (a b b' c : Fin N → ZMod 2) :
    T3 f a (b + b') c = T3 f a b c + T3 f a b' c := by
  rw [T3_cycle f a (b + b') c, T3_cycle f (b + b') c a, T3_add3 hf,
    ← T3_cycle f b c a, ← T3_cycle f a b c, ← T3_cycle f b' c a,
    ← T3_cycle f a b' c]

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

theorem T3_smul1 (c : ZMod 2) (a b d : Fin N → ZMod 2) :
    T3 f (c • a) b d = c * T3 f a b d := by
  rcases zmod2_cases c with rfl | rfl <;> simp [T3_zero1]

theorem T3_smul2 (c : ZMod 2) (a b d : Fin N → ZMod 2) :
    T3 f a (c • b) d = c * T3 f a b d := by
  rcases zmod2_cases c with rfl | rfl <;> simp [T3_zero2]

theorem T3_smul3 (c : ZMod 2) (a b d : Fin N → ZMod 2) :
    T3 f a b (c • d) = c * T3 f a b d := by
  rcases zmod2_cases c with rfl | rfl <;> simp [T3_zero3]

end Trilinear

/-! ### D. Greedy extension and dimension helpers -/

section Greedy

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M] [Module.Finite (ZMod 2) M]

theorem exists_mem_notMem_of_finrank_lt (A V : Submodule (ZMod 2) M)
    (h : Module.finrank (ZMod 2) V < Module.finrank (ZMod 2) A) :
    ∃ x ∈ A, x ∉ V := by
  by_contra hc
  have hle : A ≤ V := by
    intro x hx
    by_contra hxV
    exact hc ⟨x, hx, hxV⟩
  have := Submodule.finrank_mono hle
  omega

theorem finrank_ker_ge {P : Type} [AddCommGroup P] [Module (ZMod 2) P]
    [Module.Finite (ZMod 2) P] (φ : M →ₗ[ZMod 2] P) :
    Module.finrank (ZMod 2) M - Module.finrank (ZMod 2) P
      ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank (ZMod 2) (LinearMap.range φ)
      ≤ Module.finrank (ZMod 2) P := Submodule.finrank_le _
  omega

theorem mem_sup_span_singleton_cases {V : Submodule (ZMod 2) M} {x y : M}
    (hy : y ∈ V ⊔ Submodule.span (ZMod 2) {x}) :
    ∃ v ∈ V, ∃ z, (z = 0 ∨ z = x) ∧ y = v + z := by
  obtain ⟨v, hv, z, hz, hvz⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨v, hv, z, ?_, hvz.symm⟩
  rw [← hc]
  rcases zmod2_cases c with h | h <;> rw [h] <;> simp

/-- **Greedy chain.** If every good subspace V with
dim V + g(dim V) < dim M extends by one dimension, then good subspaces
of every dimension j exist as long as i + g i < dim M for all i < j. -/
theorem greedy_chain (Good : Submodule (ZMod 2) M → Prop) (g : ℕ → ℕ)
    (h0 : Good ⊥)
    (hstep : ∀ V, Good V → Module.finrank (ZMod 2) V
        + g (Module.finrank (ZMod 2) V) < Module.finrank (ZMod 2) M →
      ∃ x, x ∉ V ∧ Good (V ⊔ Submodule.span (ZMod 2) {x})) :
    ∀ j, (∀ i < j, i + g i < Module.finrank (ZMod 2) M) →
      ∃ V, Good V ∧ Module.finrank (ZMod 2) V = j := by
  intro j
  induction j with
  | zero => intro _; exact ⟨⊥, h0, by simp⟩
  | succ j ih =>
    intro hj
    obtain ⟨V, hV, hdim⟩ := ih (fun i hi => hj i (by omega))
    obtain ⟨x, hx, hgood⟩ := hstep V hV (by rw [hdim]; exact hj j (by omega))
    exact ⟨_, hgood, by rw [Submodule.finrank_sup_span_singleton hx, hdim]⟩

end Greedy

/-! ### E. Phase 1: a subspace on which T vanishes -/

/-- **Phase 1 (Cohen–Tal Thm 22, d = 3).** For f of degree ≤ 3 there is a
subspace of every dimension j with i + i² < N for i < j on which the
third-derivative form vanishes identically. -/
theorem phase1 {N : ℕ} (f : (Fin N → ZMod 2) → ZMod 2) (hf : DegLE 3 f) :
    ∀ j, (∀ i < j, i + i * i < N) → ∃ U : Submodule (ZMod 2) (Fin N → ZMod 2),
      (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, T3 f a b c = 0)
      ∧ Module.finrank (ZMod 2) U = j := by
  have hE : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro j hj
  refine greedy_chain (fun U => ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, T3 f a b c = 0)
    (fun k => k * k) ?_ ?_ j (by rw [hE]; exact hj)
  · intro a _ b _ c hc
    rw [Submodule.mem_bot] at hc
    rw [hc]; exact T3_zero3 f a b
  · intro V hV hlt
    try simp only at hlt
    rw [hE] at hlt
    let B : (Fin N → ZMod 2) → (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) := fun x =>
      LinearMap.mk₂ (ZMod 2) (fun (u u' : V) => T3 f u u' x)
        (fun u₁ u₂ u' => by simp [T3_add1 hf])
        (fun c u u' => by simp [T3_smul1])
        (fun u u₁ u₂ => by simp [T3_add2 hf])
        (fun c u u' => by simp [T3_smul2])
    let Φ : (Fin N → ZMod 2) →ₗ[ZMod 2] (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
      { toFun := B
        map_add' := fun x y => by
          ext u u'; simp [B, T3_add3 hf]
        map_smul' := fun c x => by
          ext u u'; simp [B, T3_smul3] }
    have hdimT : Module.finrank (ZMod 2) (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
        = Module.finrank (ZMod 2) V * Module.finrank (ZMod 2) V := by
      simp [Module.finrank_linearMap]
    have hker1 := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2)
      (V := Fin N → ZMod 2) (V₂ := V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) Φ
    have hker2 : Module.finrank (ZMod 2) (LinearMap.range Φ)
        ≤ Module.finrank (ZMod 2) (V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2) :=
      Submodule.finrank_le _
    rw [hE] at hker1
    rw [hdimT] at hker2
    obtain ⟨x, hxK, hxV⟩ :=
      exists_mem_notMem_of_finrank_lt (LinearMap.ker Φ) V (by omega)
    have hx0 : ∀ u ∈ V, ∀ u' ∈ V, T3 f u u' x = 0 := by
      intro u hu u' hu'
      have h1 : Φ x = 0 := LinearMap.mem_ker.mp hxK
      have h2 := congrArg
        (fun F : V →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 => F ⟨u, hu⟩ ⟨u', hu'⟩) h1
      simpa [Φ, B] using h2
    refine ⟨x, hxV, ?_⟩
    have hatom : ∀ a b c, (a ∈ V ∨ a = x) → (b ∈ V ∨ b = x) → (c ∈ V ∨ c = x) →
        T3 f a b c = 0 := by
      intro a b c ha hb hc
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
      · exact hV a ha b hb c hc
      · rw [hc]; exact hx0 a ha b hb
      · rw [hb, T3_symm23]; exact hx0 a ha c hc
      · rw [hb, hc, T3_cycle]; exact T3_self12 f x a
      · rw [ha, T3_cycle]; exact hx0 b hb c hc
      · rw [ha, hc, T3_cycle, T3_cycle]; exact T3_self12 f x b
      · rw [ha, hb]; exact T3_self12 f x c
      · rw [ha, hb, hc]; exact T3_self12 f x x
    have hs : ∀ z, (z = 0 ∨ z = x) → (z ∈ V ∨ z = x) := by
      intro z hz
      rcases hz with h | h
      · rw [h]; exact Or.inl V.zero_mem
      · exact Or.inr h
    intro a ha b hb c hc
    obtain ⟨v1, hv1, z1, hz1, rfl⟩ := mem_sup_span_singleton_cases ha
    obtain ⟨v2, hv2, z2, hz2, rfl⟩ := mem_sup_span_singleton_cases hb
    obtain ⟨v3, hv3, z3, hz3, rfl⟩ := mem_sup_span_singleton_cases hc
    have s1 : v1 ∈ V ∨ v1 = x := Or.inl hv1
    have s2 : v2 ∈ V ∨ v2 = x := Or.inl hv2
    have s3 : v3 ∈ V ∨ v3 = x := Or.inl hv3
    have t1 := hs z1 hz1
    have t2 := hs z2 hz2
    have t3 := hs z3 hz3
    simp only [T3_add1 hf, T3_add2 hf, T3_add3 hf]
    simp only [hatom _ _ _ s1 s2 s3, hatom _ _ _ s1 s2 t3, hatom _ _ _ s1 t2 s3,
      hatom _ _ _ s1 t2 t3, hatom _ _ _ t1 s2 s3, hatom _ _ _ t1 s2 t3,
      hatom _ _ _ t1 t2 s3, hatom _ _ _ t1 t2 t3, add_zero]

/-! ### F. Phase 2: Witt-type zero subspace for a quadratic function -/

/-- **Phase 2.** A function Q on a finite F2-space with Q 0 = 0 and
biadditive polar form vanishes on a subspace of dimension
≥ dim M / 2 - 1. -/
theorem witt_zero_subspace {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M]
    (Q : M → ZMod 2) (hQ0 : Q 0 = 0)
    (hadd : ∀ x x' y, Q (x + x' + y) - Q (x + x') - Q y
        = (Q (x + y) - Q x - Q y) + (Q (x' + y) - Q x' - Q y)) :
    ∃ W : Submodule (ZMod 2) M,
      Module.finrank (ZMod 2) M / 2 - 1 ≤ Module.finrank (ZMod 2) W
      ∧ ∀ w ∈ W, Q w = 0 := by
  have hxx : ∀ x : M, x + x = 0 := by
    intro x
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [← two_smul (ZMod 2) x, h2, zero_smul]
  let P : M → M → ZMod 2 := fun x y => Q (x + y) - Q x - Q y
  have hPadd1 : ∀ x x' y, P (x + x') y = P x y + P x' y :=
    fun x x' y => hadd x x' y
  have hPsymm : ∀ x y, P x y = P y x := by
    intro x y; show Q (x + y) - Q x - Q y = Q (y + x) - Q y - Q x
    rw [add_comm x y]; ring
  have hPadd2 : ∀ x y y', P x (y + y') = P x y + P x y' := by
    intro x y y'; rw [hPsymm, hPadd1, hPsymm y, hPsymm y']
  have hPself : ∀ x, P x x = 0 := by
    intro x; show Q (x + x) - Q x - Q x = 0
    rw [hxx, hQ0]; generalize Q x = p; revert p; decide
  have hPzero1 : ∀ y, P 0 y = 0 := by
    intro y; show Q (0 + y) - Q 0 - Q y = 0
    simp [hQ0]
  have hPzero2 : ∀ y, P y 0 = 0 := by
    intro y; rw [hPsymm]; exact hPzero1 y
  have hPsmul1 : ∀ (c : ZMod 2) x y, P (c • x) y = c * P x y := by
    intro c x y; rcases zmod2_cases c with rfl | rfl <;> simp [hPzero1]
  have hPsmul2 : ∀ (c : ZMod 2) x y, P x (c • y) = c * P x y := by
    intro c x y; rw [hPsymm, hPsmul1, hPsymm]
  obtain ⟨V, hV, hVdim⟩ := greedy_chain
    (fun V : Submodule (ZMod 2) M => ∀ a ∈ V, ∀ b ∈ V, P a b = 0)
    (fun k => k)
    (by
      intro a ha b _
      rw [Submodule.mem_bot] at ha
      rw [ha]; exact hPzero1 b)
    (by
      intro V hV hlt
      try simp only at hlt
      let Φ : M →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) :=
        LinearMap.mk₂ (ZMod 2) (fun (y : M) (u : V) => P u y)
          (fun y₁ y₂ u => hPadd2 _ _ _)
          (fun c y u => by simp [hPsmul2])
          (fun y u₁ u₂ => by simp [hPadd1])
          (fun c y u => by simp [hPsmul1])
      have hdimT : Module.finrank (ZMod 2) (V →ₗ[ZMod 2] ZMod 2)
          = Module.finrank (ZMod 2) V := by
        simp [Module.finrank_linearMap]
      have hker1 := LinearMap.finrank_range_add_finrank_ker Φ
      have hker2 : Module.finrank (ZMod 2) (LinearMap.range Φ)
          ≤ Module.finrank (ZMod 2) (V →ₗ[ZMod 2] ZMod 2) :=
        Submodule.finrank_le _
      rw [hdimT] at hker2
      obtain ⟨x, hxK, hxV⟩ :=
        exists_mem_notMem_of_finrank_lt (LinearMap.ker Φ) V (by omega)
      have hx0 : ∀ u ∈ V, P u x = 0 := by
        intro u hu
        have h1 : Φ x = 0 := LinearMap.mem_ker.mp hxK
        have h2 := congrArg (fun F : V →ₗ[ZMod 2] ZMod 2 => F ⟨u, hu⟩) h1
        simpa [Φ] using h2
      refine ⟨x, hxV, ?_⟩
      intro a ha b hb
      obtain ⟨v1, hv1, z1, hz1, rfl⟩ := mem_sup_span_singleton_cases ha
      obtain ⟨v2, hv2, z2, hz2, rfl⟩ := mem_sup_span_singleton_cases hb
      rw [hPadd1, hPadd2, hPadd2]
      have e1 : P v1 v2 = 0 := hV v1 hv1 v2 hv2
      have e2 : P v1 x = 0 := hx0 v1 hv1
      have e3 : P x v2 = 0 := by rw [hPsymm]; exact hx0 v2 hv2
      have e4 : P x x = 0 := hPself x
      rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> rw [h1, h2] <;>
        simp only [e1, e2, e3, e4, hPzero1, hPzero2, add_zero])
    (Module.finrank (ZMod 2) M / 2)
    (fun i hi => by show i + i < _; omega)
  let φ : V →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => Q v
      map_add' := fun v w => by
        have h := hV v v.2 w w.2
        show Q (↑v + ↑w) = Q ↑v + Q ↑w
        have h' : Q (↑v + ↑w) - Q ↑v - Q ↑w = 0 := h
        linear_combination h'
      map_smul' := fun c v => by
        rcases zmod2_cases c with rfl | rfl <;> simp [hQ0] }
  have hker := finrank_ker_ge φ
  have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self _
  refine ⟨(LinearMap.ker φ).map V.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    omega
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    exact LinearMap.mem_ker.mp hv

/-! ### G. Assembly -/

/-- **Cubic zero subspace, √N form (proved).** Every cubic q over F2 on N
points vanishes on a linear subspace of dimension ≥ Nat.sqrt N / 2 - 1. -/
theorem cubic_zero_subspace_sqrt {N : ℕ} (q : Cubic N) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      Nat.sqrt N / 2 - 1 ≤ Module.finrank (ZMod 2) V
      ∧ ∀ v ∈ V, eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0 := by
  have hf : DegLE 3 (polyEval q) := degLE_polyEval q
  have hf0 : polyEval q 0 = 0 := polyEval_zero q
  obtain ⟨U, hU, hUdim⟩ := phase1 (polyEval q) hf (Nat.sqrt N) (by
    intro i hi
    have h1 : (i + 1) * (i + 1) ≤ N :=
      le_trans (Nat.mul_le_mul (Nat.succ_le_of_lt hi) (Nat.succ_le_of_lt hi))
        (Nat.sqrt_le N)
    nlinarith)
  obtain ⟨W, hWdim, hW⟩ := witt_zero_subspace (M := U)
    (fun u => polyEval q u) (by simpa using hf0) (by
      intro x x' y
      have hT := hU x x.2 x' x'.2 y y.2
      simp only [Submodule.coe_add]
      unfold T3 at hT
      simp only [dd, zero_add, hf0] at hT
      have e1 : (y : Fin N → ZMod 2) + x' + x = x + x' + y := by abel
      have e2 : (y : Fin N → ZMod 2) + x' = x' + y := add_comm _ _
      have e3 : (y : Fin N → ZMod 2) + x = x + y := add_comm _ _
      have e4 : (x' : Fin N → ZMod 2) + x = x + x' := add_comm _ _
      rw [e1, e2, e3, e4] at hT
      linear_combination hT)
  refine ⟨W.map U.subtype, ?_, ?_⟩
  · rw [Submodule.finrank_map_subtype_eq, ← hUdim]; exact hWdim
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact hW w hw

end Mod6Statements
