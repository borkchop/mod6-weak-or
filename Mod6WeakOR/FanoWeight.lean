import Mod6WeakOR.CubicGate

open Finset

namespace Mod6Statements.Design

/-! An unconditional cubic bound from the seven lines of an active plane.
No hypothesis on the set of expensive directions is used. -/

variable {N k : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

def contraction (q : Point N → ZMod 2) (a b : Point N) : Idx N :=
  univ.filter fun i => T3 q a b (Pi.single i 1) ≠ 0

lemma contraction_sum (h : DegLE 3 q) (a b x : Point N) :
    T3 q a b x = ∑ i ∈ contraction q a b, x i := by
  have hsplit (s : Idx N) :
      T3 q a b (∑ i ∈ s, x i • (Pi.single i 1 : Point N)) =
      ∑ i ∈ s, x i * T3 q a b (Pi.single i 1) := by
    induction s using Finset.induction_on with
    | empty => simp [T3_zero3]
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,T3_add3 h,ih]
      rcases zmod2_cases (x i) with he | he <;> simp [he,T3_zero3]
  have he : ∑ i, x i • (Pi.single i 1 : Point N) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have e := hsplit univ
  rw [he] at e
  rw [e]
  unfold contraction
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ u v : ZMod 2, u * v = if v ≠ 0 then u else 0) _ _

lemma line_face (a b : Point N) (ha : a ≠ 0) (hb : b ≠ 0) (hc : b+a ≠ 0) :
    ∃ U : Idx N, N ≤ U.card + 2 ∧ ¬OnFace U a ∧ ¬OnFace U b ∧ ¬OnFace U (b+a) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  have aux (j : Fin N) : N ≤ ((univ.erase i).erase j).card + 2 := by
    by_cases h : j ∈ (univ.erase i : Idx N)
    · rw [card_erase_of_mem h]
      simp
      omega
    rw [erase_eq_of_notMem h]
    simp
    omega
  by_cases h : b i = 0
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
    refine ⟨_,aux j,fun e => hi (e i (by simp)),fun e => hj (e j (by simp)),?_⟩
    intro e
    apply hi
    simpa [h] using e i (by simp)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  exact ⟨_,aux j,fun e => hi (e i (by simp)),fun e => h (e i (by simp)),
    fun e => hj (e j (by simp))⟩

lemma active_one (h : Isolates univ q f) {a : Point N} (ha : active f a) : q a = 1 :=
  (zmod2_cases (q a)).resolve_left
    (fun e => ha.2 (h.vanishes _ (by simp [OnFace]) ha.1 e))

lemma contraction_forced (h : Isolates univ q f) {a b x : Point N}
    (ha : active f a) (hb : active f b) (hab : active f (b+a))
    (hx : active f x) (hxa : active f (x+a)) (hxb : active f (x+b))
    (hxab : active f (x+b+a)) : T3 q a b x = 1 := by
  simp only [T3,dd,zero_add,h.origin,active_one h ha,active_one h hb,active_one h hab,
    active_one h hx,active_one h hxa,active_one h hxb,active_one h hxab]
  decide

lemma line_weight (hq : DegLE 3 q) (hf : f ∈ low N k) (h : Isolates univ q f)
    {a b : Point N} (ha : active f a) (hb : active f b) (hab : active f (b+a)) :
    2*N ≤ 8*k + 5 + (contraction q a b).card := by
  obtain ⟨U,hu,hu1,hu2,hu3⟩ := line_face a b ha.1 hb.1 hab.1
  let p := f * fun x => f (x+a)
  have hp : p ∈ low N (k+k) := product hf (translate a hf)
  have hp0 : p 0 ≠ 0 := by simpa [p] using mul_ne_zero h.value ha.2
  have hpb : p b ≠ 0 := mul_ne_zero hb.2 hab.2
  have hv : (p * fun x => p (x+b)) 0 ≠ 0 := by simpa using mul_ne_zero hp0 hpb
  obtain ⟨g,hg,hg0,hgz⟩ := parity_gate (contraction q a b)
  have hc : U.card ≤ k+k+(k+k)+((contraction q a b).card+1)/2 := by
    apply delta_bound (mixed_product (product hp (translate b hp)) hg) (mul_ne_zero hv hg0)
    intro x hx hn
    rw [Pi.mul_apply]
    by_cases hz : (p * fun y => p (y+b)) x = 0
    · rw [hz,zero_mul]
    have hs (v : Point N) (he : ¬ OnFace U v) : x+v ≠ 0 := by
      intro ht
      have hxv : x=v := by
        have hh := congrArg (· + v) ht
        simpa [add_assoc,bit_cancel] using hh
      exact he (hxv ▸ hx)
    simp only [p,Pi.mul_apply,mul_eq_zero,not_or] at hz
    apply mul_eq_zero_of_right
    apply hgz
    rw [← contraction_sum hq,contraction_forced h ha hb hab ⟨hn,hz.1.1⟩
      ⟨hs _ hu1,hz.1.2⟩ ⟨hs _ hu2,hz.2.1⟩ ⟨by rw [add_assoc]; exact hs _ hu3,hz.2.2⟩]
    exact one_ne_zero
  omega

lemma seven_weights (hq : DegLE 3 q) (a b c : Point N) :
    (contraction q a b).card + (contraction q a c).card +
    (contraction q b c).card + (contraction q a (c+b)).card +
    (contraction q b (c+a)).card + (contraction q c (b+a)).card +
    (contraction q (b+a) (c+a)).card ≤ 4*N := by
  simp only [contraction,card_filter,← sum_add_distrib]
  rw [show 4*N = ∑ _ : Fin N, (4 : ℕ) by simp [mul_comm]]
  apply sum_le_sum
  intro i _
  let e : Point N := Pi.single i 1
  simp only [T3_add2 hq,T3_add1 hq,T3_self12,T3_symm12 q c a,T3_symm12 q c b,
    T3_symm12 q b a,add_zero]
  exact (by decide : ∀ x y z : ZMod 2,
    (if x ≠ 0 then 1 else 0 : ℕ) + (if y ≠ 0 then 1 else 0) +
    (if z ≠ 0 then 1 else 0) + (if y+x ≠ 0 then 1 else 0) +
    (if z+x ≠ 0 then 1 else 0) + (if z+y ≠ 0 then 1 else 0) +
    (if z+y+x ≠ 0 then 1 else 0) ≤ 4) (T3 q a b e) (T3 q a c e) (T3 q b c e)

theorem cubic_fano_weight (hq : DegLE 3 q) (hf : f ∈ low N k) (h : Isolates univ q f) :
    5*N ≤ 28*k + 17 := by
  by_cases hs : 4*k+2 < N
  · obtain ⟨a,b,c,ha,hb,hba,hc,hca,hcb,hcba⟩ := active_plane hf h.value hs
    have h1 := line_weight hq hf h ha hb hba
    have h2 := line_weight hq hf h ha hc hca
    have h3 := line_weight hq hf h hb hc hcb
    have h4 := line_weight hq hf h ha hcb hcba
    have h5 := line_weight hq hf h hb hca (by rwa [add_right_comm c a b])
    have h6 := line_weight hq hf h hc hba (by rwa [add_comm (b+a),← add_assoc])
    have h7 := line_weight hq hf h hba hca
      (by rw [add_add_add_comm c a b a,bit_cancel,add_zero];exact hcb)
    have hw := seven_weights hq a b c
    omega
  omega

theorem cubic_fano_origin (q : Cubic N) (h : Embedding.OriginLE (Embedding.zeros q) k) :
    5*N ≤ 28*k+17 := by
  obtain ⟨f,hf,he⟩ := Embedding.lift_origin_columns h
  apply cubic_fano_weight (degLE_polyEval q) hf
  refine ⟨polyEval_zero q,?_,?_⟩
  · rw [he 0 (mem_filter.mpr ⟨mem_univ _,polyEval_zero q⟩)]
    simp [quadSupport]
  intro x _ hx hq
  have hn : quadSupport x ≠ ∅ := fun e => hx (by simpa using congrArg vec e)
  rw [he x (mem_filter.mpr ⟨mem_univ _,hq⟩)]
  simp [hn]

theorem cubic_fano_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : 5*N ≤ 56*k+17 := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hg : g ∈ low N k := eval_low F
  have hc : (1 : Point N → ZMod 3) ∈ low N (k + k) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  have hp := (low N (k + k)).sub_mem hc (product hg hg)
  have hi : Isolates univ (polyEval Q) (1 - g * g) := by
    refine ⟨polyEval_zero Q, ?_, ?_⟩
    · simp [g, quadSupport, eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
    intro x _ hx hq
    obtain ⟨i, i0⟩ := Function.ne_iff.mp hx
    have hn : (quadSupport x).Nonempty := ⟨i, by simpa [quadSupport] using i0⟩
    have hfx : g x ≠ 0 := fun he => h _ hn ⟨hq, he⟩
    exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1 - c*c = 0) _ hfx
  have := cubic_fano_weight (degLE_polyEval Q) hp hi
  omega

end Mod6Statements.Design
