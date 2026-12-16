import Mod6WeakOR.CohenTalCubic

open Finset

namespace Mod6Statements

section Rep

variable {N : ℕ}

/-- f is given by a multivariate polynomial of total degree ≤ d. -/
def Rep (d : ℕ) (f : (Fin N → ZMod 2) → ZMod 2) : Prop :=
  ∃ P : MvPolynomial (Fin N) (ZMod 2), P.totalDegree ≤ d ∧
    ∀ x, MvPolynomial.eval x P = f x

theorem rep_zero (d : ℕ) : Rep (N := N) d (fun _ => 0) :=
  ⟨0, by simp, fun x => by simp⟩

theorem rep_add {d : ℕ} {f g : (Fin N → ZMod 2) → ZMod 2} (hf : Rep d f) (hg : Rep d g) :
    Rep d (fun x => f x + g x) := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨Q, hQ, hQg⟩ := hg
  refine ⟨P + Q, le_trans (MvPolynomial.totalDegree_add _ _) (max_le hP hQ), fun x => ?_⟩
  simp [hPf, hQg]

theorem rep_const_mul {d : ℕ} (c : ZMod 2) {f : (Fin N → ZMod 2) → ZMod 2} (hf : Rep d f) :
    Rep d (fun x => c * f x) := by
  obtain ⟨P, hP, hPf⟩ := hf
  refine ⟨MvPolynomial.C c * P, ?_, fun x => by simp [hPf]⟩
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  simpa [MvPolynomial.totalDegree_C] using hP

theorem rep_sum {ι : Type} [DecidableEq ι] (d : ℕ) (t : Finset ι)
    (g : ι → (Fin N → ZMod 2) → ZMod 2) (hg : ∀ i ∈ t, Rep d (g i)) :
    Rep d (fun x => ∑ i ∈ t, g i x) := by
  induction t using Finset.induction_on with
  | empty => simpa using rep_zero (N := N) d
  | @insert i t hi ih =>
    have h : (fun x => ∑ j ∈ insert i t, g j x)
        = fun x => g i x + ∑ j ∈ t, g j x := by
      funext x; rw [Finset.sum_insert hi]
    rw [h]
    exact rep_add (hg i (Finset.mem_insert_self i t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem rep_mono {d : ℕ} (s : Finset (Fin N)) (hs : s.card ≤ d) : Rep d (mono s) := by
  refine ⟨∏ i ∈ s, MvPolynomial.X i, ?_, fun x => by simp [mono]⟩
  refine le_trans (MvPolynomial.totalDegree_finsetProd _ _) ?_
  simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
  exact hs

theorem rep_dd_mono {d : ℕ} (a : Fin N → ZMod 2) (s : Finset (Fin N)) (hs : s.card ≤ d + 1) :
    Rep d (dd a (mono s)) := by
  rw [dd_mono]
  refine rep_sum d (s.powerset.erase s) _ (fun t ht => ?_)
  have hts : t ⊂ s := by
    rw [Finset.mem_erase, Finset.mem_powerset] at ht
    exact Finset.ssubset_iff_subset_ne.mpr ⟨ht.2, ht.1⟩
  have := Finset.card_lt_card hts
  exact rep_const_mul _ (rep_mono t (by omega))

theorem dd_sum_fun {M : Type} [AddCommGroup M] {ι : Type} (t : Finset ι) (a : M)
    (g : ι → M → ZMod 2) :
    dd a (fun x => ∑ i ∈ t, g i x) = fun x => ∑ i ∈ t, dd a (g i) x := by
  funext x; simp [dd, Finset.sum_sub_distrib]

theorem dd_const_mul_fun {M : Type} [AddCommGroup M] (c : ZMod 2) (a : M) (g : M → ZMod 2) :
    dd a (fun x => c * g x) = fun x => c * dd a g x := by
  funext x; simp only [dd]; ring

theorem rep_dd2_mono {d : ℕ} (a b : Fin N → ZMod 2) (s : Finset (Fin N))
    (hs : s.card ≤ d + 2) : Rep d (dd b (dd a (mono s))) := by
  rw [dd_mono, dd_sum_fun]
  refine rep_sum d (s.powerset.erase s) _ (fun t ht => ?_)
  have hts : t ⊂ s := by
    rw [Finset.mem_erase, Finset.mem_powerset] at ht
    exact Finset.ssubset_iff_subset_ne.mpr ⟨ht.2, ht.1⟩
  have := Finset.card_lt_card hts
  rw [dd_const_mul_fun]
  exact rep_const_mul _ (rep_dd_mono b t (by omega))

theorem rep_polyEval (q : Cubic N) : Rep 3 (polyEval q) := by
  rw [show polyEval q = fun v => ∑ s : Finset (Fin N), q.coeff s * mono s v from
    funext (polyEval_eq_sum q)]
  refine rep_sum 3 univ _ (fun s _ => ?_)
  by_cases hs : s.card ≤ 3
  · exact rep_const_mul _ (rep_mono s hs)
  · simp only [q.coeff_eq_zero s (Or.inr (by omega)), zero_mul]
    exact rep_zero 3

theorem rep_dd_polyEval (q : Cubic N) (a : Fin N → ZMod 2) : Rep 2 (dd a (polyEval q)) := by
  rw [show polyEval q = fun v => ∑ s : Finset (Fin N), q.coeff s * mono s v from
    funext (polyEval_eq_sum q), dd_sum_fun]
  refine rep_sum 2 univ _ (fun s _ => ?_)
  rw [dd_const_mul_fun]
  by_cases hs : s.card ≤ 3
  · exact rep_const_mul _ (rep_dd_mono a s hs)
  · simp only [q.coeff_eq_zero s (Or.inr (by omega)), zero_mul]
    exact rep_zero 2

theorem rep_dd2_polyEval (q : Cubic N) (a b : Fin N → ZMod 2) :
    Rep 1 (dd b (dd a (polyEval q))) := by
  rw [show polyEval q = fun v => ∑ s : Finset (Fin N), q.coeff s * mono s v from
    funext (polyEval_eq_sum q), dd_sum_fun, dd_sum_fun]
  refine rep_sum 1 univ _ (fun s _ => ?_)
  rw [dd_const_mul_fun, dd_const_mul_fun]
  by_cases hs : s.card ≤ 3
  · exact rep_const_mul _ (rep_dd2_mono a b s hs)
  · simp only [q.coeff_eq_zero s (Or.inr (by omega)), zero_mul]
    exact rep_zero 1

theorem rep_linear (ℓ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) : Rep 1 (fun x => ℓ x) := by
  refine ⟨∑ i, MvPolynomial.C (ℓ fun j => if i = j then 1 else 0) * MvPolynomial.X i, ?_,
    fun x => ?_⟩
  · refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun i _ => ?_)
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  · show _ = ℓ x
    rw [LinearMap.pi_apply_eq_sum_univ ℓ x]
    simp [mul_comm]

end Rep

/-! ### Extension step: vanishing on a coset from low-order derivatives -/

section Shift

variable {M : Type} [AddCommGroup M] [Module (ZMod 2) M]

omit [Module (ZMod 2) M] in
theorem dd_add_dir (a a' : M) (g : M → ZMod 2) (y : M) :
    dd (a + a') g y = dd a g y + dd a' g y + dd a' (dd a g) y := by
  simp only [dd]
  rw [show y + a' + a = y + (a + a') by abel]
  ring

theorem dd_self_zero (a : M) (g : M → ZMod 2) (y : M) : dd a (dd a g) y = 0 := by
  have haa : a + a = 0 := by
    rw [← two_smul (ZMod 2) a]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_smul]
  simp only [dd]
  rw [add_assoc, haa, add_zero]
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination (g y - g (y + a)) * h2

theorem zero_of_additive (V : Submodule (ZMod 2) M) {k : ℕ} (w : Fin k → M)
    (hwV : ∀ i, w i ∈ V) (L : M → ZMod 2) (hL0 : L 0 = 0)
    (hadd : ∀ a ∈ V, ∀ b ∈ V, L (a + b) = L a + L b) (hw : ∀ i, L (w i) = 0)
    (c : Fin k → ZMod 2) (t : Finset (Fin k)) : L (∑ i ∈ t, c i • w i) = 0 := by
  induction t using Finset.induction_on with
  | empty => simpa using hL0
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, hadd _ (V.smul_mem _ (hwV i)) _
      (V.sum_mem fun j _ => V.smul_mem _ (hwV j)), ih]
    rcases zmod2_cases (c i) with h | h <;> simp [h, hL0, hw]

/-- If f has degree ≤ 3, vanishes on V = span w, and at x the value, the
first derivatives along w i, and the second derivatives along pairs w i, w j
(i < j) all vanish, then f vanishes on x + V. -/
theorem vanish_shift (f : M → ZMod 2) (hf : DegLE 3 f) (V : Submodule (ZMod 2) M)
    {k : ℕ} (w : Fin k → M) (hwV : ∀ i, w i ∈ V)
    (hspan : ∀ v ∈ V, ∃ c : Fin k → ZMod 2, v = ∑ i, c i • w i)
    (hfV : ∀ v ∈ V, f v = 0) (x : M) (h0 : f x = 0)
    (h1 : ∀ i, dd (w i) f x = 0)
    (h2 : ∀ i j, i < j → dd (w j) (dd (w i) f) x = 0) :
    ∀ v ∈ V, f (x + v) = 0 := by
  have hT0 : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, dd c (dd b (dd a f)) 0 = 0 := by
    intro a ha b hb c hc
    simp only [dd, zero_add]
    rw [hfV _ (V.add_mem (V.add_mem hc hb) ha), hfV _ (V.add_mem hc hb),
      hfV _ (V.add_mem hc ha), hfV _ hc, hfV _ (V.add_mem hb ha), hfV _ hb,
      hfV _ ha, hfV _ V.zero_mem]
    ring
  have hT : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, dd c (dd b (dd a f)) x = 0 := by
    intro a ha b hb c hc
    rw [hf a b c x 0]
    exact hT0 a ha b hb c hc
  have hQb : ∀ i j, dd (w j) (dd (w i) f) x = 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · exact h2 i j h
    · subst h; exact dd_self_zero _ _ _
    · rw [dd_comm]; exact h2 j i h
  have hQ1 : ∀ i, ∀ b ∈ V, dd b (dd (w i) f) x = 0 := by
    intro i b hb
    obtain ⟨c, rfl⟩ := hspan b hb
    refine zero_of_additive V w hwV (fun b => dd b (dd (w i) f) x) (by simp [dd])
      (fun a ha a' ha' => ?_) (fun j => hQb i j) c univ
    rw [dd_add_dir, hT _ (hwV i) _ ha _ ha', add_zero]
  have hQ : ∀ a ∈ V, ∀ b ∈ V, dd b (dd a f) x = 0 := by
    intro a ha b hb
    obtain ⟨c, rfl⟩ := hspan a ha
    refine zero_of_additive V w hwV (fun a => dd b (dd a f) x) (by simp [dd])
      (fun a ha a' ha' => ?_) (fun j => hQ1 j b hb) c univ
    have e0 := congrFun (dd_comm b (a + a') f) x
    have e1 := congrFun (dd_comm a b f) x
    have e2 := congrFun (dd_comm a' b f) x
    have e3 := dd_add_dir a a' (dd b f) x
    have e4 := hT b hb a ha a' ha'
    rw [e0, e3, e4, ← e1, ← e2, add_zero]
  have hR : ∀ a ∈ V, dd a f x = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := hspan a ha
    refine zero_of_additive V w hwV (fun a => dd a f x) (by simp [dd])
      (fun a ha a' ha' => ?_) h1 c univ
    rw [dd_add_dir, hQ a ha a' ha', add_zero]
  intro v hv
  have := hR v hv
  simp only [dd, h0, sub_zero] at this
  exact this

end Shift

/-! ### Counting pairs -/

theorem card_pairs_lt_le (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 < p.2} ≤ k.choose 2 := by
  have h := Fintype.card_le_of_injective
    (fun p : {p : Fin k × Fin k // p.1 < p.2} =>
      (⟨s(p.1.1, p.1.2), by rw [Sym2.mk_isDiag_iff]; exact ne_of_lt p.2⟩ :
        {a : Sym2 (Fin k) // ¬ a.IsDiag})) (by
      rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      have h' := congrArg Subtype.val h
      simp only [Sym2.eq_iff] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (lt_asymm hcd))
  rw [Sym2.card_subtype_not_diag, Fintype.card_fin] at h
  exact h

/-! ### The Chevalley–Warning extension step -/

theorem ct_step {N : ℕ} (q : Cubic N) (V : Submodule (ZMod 2) (Fin N → ZMod 2))
    (hV : ∀ v ∈ V, polyEval q v = 0)
    (hlt : Module.finrank (ZMod 2) V + (3 + 2 * Module.finrank (ZMod 2) V
      + (Module.finrank (ZMod 2) V).choose 2) < N) :
    ∃ x, x ∉ V ∧ ∀ y ∈ V ⊔ Submodule.span (ZMod 2) {x}, polyEval q y = 0 := by
  classical
  set k := Module.finrank (ZMod 2) V with hk
  let b := Module.finBasis (ZMod 2) V
  let w : Fin k → (Fin N → ZMod 2) := fun i => (b i : Fin N → ZMod 2)
  have hwV : ∀ i, w i ∈ V := fun i => (b i).2
  have hspan : ∀ v ∈ V, ∃ c : Fin k → ZMod 2, v = ∑ i, c i • w i := by
    intro v hv
    refine ⟨fun i => b.repr ⟨v, hv⟩ i, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at this
    simpa [w] using this.symm
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  let ℓ : Fin k → ((Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2) := fun i => (b.coord i).comp π
  have hℓ : ∀ v ∈ V, (∀ i, ℓ i v = 0) → v = 0 := by
    intro v hv hl
    have hπv : π v = ⟨v, hv⟩ := by
      have := LinearMap.congr_fun hπ ⟨v, hv⟩
      simpa using this
    have hr : b.repr ⟨v, hv⟩ = 0 := by
      ext i
      have := hl i
      simp only [ℓ, LinearMap.comp_apply, hπv, Module.Basis.coord_apply] at this
      simpa using this
    have : (⟨v, hv⟩ : V) = 0 := b.repr.map_eq_zero_iff.mp hr
    exact congrArg Subtype.val this
  set f := polyEval q with hfdef
  have r0 := rep_polyEval q
  have r1 := fun i => rep_dd_polyEval q (w i)
  have r2 := fun p : {p : Fin k × Fin k // p.1 < p.2} => rep_dd2_polyEval q (w p.1.1) (w p.1.2)
  have r3 := fun i => rep_linear (ℓ i)
  let F0 : Unit → MvPolynomial (Fin N) (ZMod 2) := fun _ => Classical.choose r0
  let F1 : Fin k → MvPolynomial (Fin N) (ZMod 2) := fun i => Classical.choose (r1 i)
  let F2 : {p : Fin k × Fin k // p.1 < p.2} → MvPolynomial (Fin N) (ZMod 2) :=
    fun p => Classical.choose (r2 p)
  let F3 : Fin k → MvPolynomial (Fin N) (ZMod 2) := fun i => Classical.choose (r3 i)
  let F : (Unit ⊕ Fin k) ⊕ ({p : Fin k × Fin k // p.1 < p.2} ⊕ Fin k) →
      MvPolynomial (Fin N) (ZMod 2) := Sum.elim (Sum.elim F0 F1) (Sum.elim F2 F3)
  have hdeg : (∑ i, (F i).totalDegree) < Fintype.card (Fin N) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.card_fin]
    have e0 : ∑ u : Unit, (F (Sum.inl (Sum.inl u))).totalDegree ≤ 3 := by
      simpa [F, F0] using (Classical.choose_spec r0).1
    have e1 : ∑ i : Fin k, (F (Sum.inl (Sum.inr i))).totalDegree ≤ k * 2 := by
      calc _ ≤ ∑ i : Fin k, 2 :=
            Finset.sum_le_sum fun i _ => (Classical.choose_spec (r1 i)).1
        _ = k * 2 := by simp
    have e2 : ∑ p : {p : Fin k × Fin k // p.1 < p.2}, (F (Sum.inr (Sum.inl p))).totalDegree
        ≤ k.choose 2 := by
      calc _ ≤ ∑ p : {p : Fin k × Fin k // p.1 < p.2}, 1 :=
            Finset.sum_le_sum fun p _ => (Classical.choose_spec (r2 p)).1
        _ = Fintype.card {p : Fin k × Fin k // p.1 < p.2} := by simp
        _ ≤ k.choose 2 := card_pairs_lt_le k
    have e3 : ∑ i : Fin k, (F (Sum.inr (Sum.inr i))).totalDegree ≤ k * 1 := by
      calc _ ≤ ∑ i : Fin k, 1 :=
            Finset.sum_le_sum fun i _ => (Classical.choose_spec (r3 i)).1
        _ = k * 1 := by simp
    omega
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt 2 hdeg
  have hev : ∀ x, (∀ i, MvPolynomial.eval x (F i) = 0) ↔
      (f x = 0 ∧ (∀ i, dd (w i) f x = 0) ∧
        (∀ p : {p : Fin k × Fin k // p.1 < p.2}, dd (w p.1.2) (dd (w p.1.1) f) x = 0) ∧
        (∀ i, ℓ i x = 0)) := by
    intro x
    simp only [Sum.forall, F, Sum.elim_inl, Sum.elim_inr, F0, F1, F2, F3,
      (Classical.choose_spec r0).2, fun i => (Classical.choose_spec (r1 i)).2,
      fun p => (Classical.choose_spec (r2 p)).2, fun i => (Classical.choose_spec (r3 i)).2]
    simp
    exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩
  have hz : ∀ i, MvPolynomial.eval 0 (F i) = 0 := by
    rw [hev]
    refine ⟨polyEval_zero q, fun i => ?_, fun p => ?_, fun i => map_zero _⟩
    · simp only [dd, zero_add]
      rw [hV _ (hwV i)]
      simp [hV _ V.zero_mem]
    · simp only [dd, zero_add]
      rw [hV _ (V.add_mem (hwV _) (hwV _)), hV _ (hwV _), hV _ (hwV _)]
      simp [hV _ V.zero_mem]
  have hcard : 1 < Fintype.card {x : Fin N → ZMod 2 // ∀ i, MvPolynomial.eval x (F i) = 0} := by
    have hpos : 0 < Fintype.card {x : Fin N → ZMod 2 // ∀ i, MvPolynomial.eval x (F i) = 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨0, hz⟩⟩
    obtain ⟨m, hm⟩ := hdvd
    omega
  obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hcard ⟨0, hz⟩
  have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨h0, h1, h2, hl⟩ := (hev x).mp hx
  have hxV : x ∉ V := fun hxV => hx0 (hℓ x hxV hl)
  refine ⟨x, hxV, fun y hy => ?_⟩
  obtain ⟨v, hv, z, hz', rfl⟩ := mem_sup_span_singleton_cases hy
  rcases hz' with h | h
  · rw [h, add_zero]; exact hV v hv
  · rw [h, add_comm]
    exact vanish_shift f (degLE_polyEval q) V w hwV hspan hV x h0 h1
      (fun i j hij => h2 ⟨(i, j), hij⟩) v hv

/-- **Cohen–Tal, Theorem 37 (d = 3, u0 = 0), proved.** Every cubic q over F2
on N points vanishes on a linear subspace V of dimension k with
N ≤ k + (3 + 2k + C(k,2)). -/
theorem cohen_tal_sharp {N : ℕ} (q : Cubic N) :
    ∃ V : Submodule (ZMod 2) (Fin N → ZMod 2),
      N ≤ Module.finrank (ZMod 2) V
          + (3 + 2 * Module.finrank (ZMod 2) V
              + Nat.choose (Module.finrank (ZMod 2) V) 2)
      ∧ ∀ v ∈ V, eval q (Finset.univ.filter (fun i => v i ≠ 0)) = 0 := by
  classical
  have hE : Module.finrank (ZMod 2) (Fin N → ZMod 2) = N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let g : ℕ → ℕ := fun k => 3 + 2 * k + k.choose 2
  have hex : ∃ j, N ≤ j + g j := ⟨N, by omega⟩
  obtain ⟨V, hV, hdim⟩ := greedy_chain (fun V => ∀ v ∈ V, polyEval q v = 0) g
    (fun v hv => by rw [Submodule.mem_bot] at hv; subst hv; exact polyEval_zero q)
    (fun V hV hlt => ct_step q V hV (by rw [hE] at hlt; exact hlt))
    (Nat.find hex) (fun i hi => by
      have := Nat.find_min hex hi
      rw [hE]; omega)
  refine ⟨V, ?_, hV⟩
  rw [hdim]
  exact Nat.find_spec hex

end Mod6Statements
