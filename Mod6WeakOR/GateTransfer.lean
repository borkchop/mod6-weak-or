import Mod6WeakOR.FanoWeight

open Finset

namespace Mod6Statements.Design

/-! A degree-independent transfer criterion and its weak-OR consequence. -/

variable {N k t d : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

/-- A direction with an unusually easy ternary separator for its derivative. -/
def shortLink (q : Point N → ZMod 2) (t : ℕ) (a : Point N) : Prop :=
  a ≠ 0 ∧ PointSep (polarD q a) (2*t-1)

/-- A lift of the overlap certificate, with the erased bit restored
at degree cost one. This does not use any binary degree bound. -/
lemma active_short (hf : f ∈ low N k) (h : Isolates univ q f) (hk : k < t)
    (a : Point N) (ha : active f a) : shortLink q t a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha.1
  have hd := h.descend (a := a) (by simp [OnFace]) ha.1 ha.2 hi
  let u := fun x : Point N => if x i = 0 then (1 : ZMod 3) else 0
  have hu : u ∈ low N (2*t-1-(k+k)) := by
    refine Submodule.subset_span ⟨{i},by rw [card_singleton]; omega,?_⟩
    intro x y he
    simp [u,he i (mem_singleton_self _)]
  have hp := mixed_product (product hf (translate a hf)) hu
  rw [show k+k+(2*t-1-(k+k)) = 2*t-1 by omega] at hp
  refine ⟨ha.1,_,hp,polarD_origin h.origin a,?_,?_⟩
  · exact mul_ne_zero hd.value (show u 0 ≠ 0 by simp [u])
  intro x _ hn hx
  rw [Pi.mul_apply]
  by_cases hi0 : x i = 0
  · apply mul_eq_zero_of_left
    apply hd.vanishes x (by simpa [OnFace] using hi0) hn
    rwa [polarD_formula,active_one h ha] at hx
  simp [u,hi0]

/-- Only planes on which the binary function is one away from zero matter. -/
def activeLink (q : Point N → ZMod 2) (t : ℕ) (a : Point N) : Prop :=
  q a = 1 ∧ shortLink q t a

/-- The weaker condition is sufficient at any target scale up to N/4. -/
theorem plane_transfer (ht : 4*t ≤ N) (hf : f ∈ low N k)
    (h : Isolates univ q f) (avoid : ∀ a b c, ¬ Plane (activeLink q t) a b c) : t ≤ k := by
  by_contra! hk
  obtain ⟨a,b,c,hp⟩ := active_plane hf h.value (by omega)
  exact avoid a b c (plane_mono hp (fun x hx => ⟨active_one h hx,active_short hf h hk x hx⟩))

theorem short_iff_costly (h0 : q 0 = 0) (hn : 4 ≤ N) (a : Point N) :
    shortLink q (N/4) a ↔ Costly q a := by
  unfold shortLink Costly
  rw [gate_duality (polarD_origin h0 a) (r := 2*(N/4)-1) (by unfold gateBudget; omega)]

/-- Conditional statement for growing degree. The sole open hypothesis
concerns simultaneous short separators for the seven derivatives. -/
theorem plane_weakOR {Q : Poly (ZMod 2) (Fin N) d} {F : Poly (ZMod 3) (Fin N) k}
    (hd : 3 ≤ d) (h : WeakORPair Q F)
    (avoid : ∀ a b c, ¬ Plane (activeLink (polyEval Q) (N/(d+1))) a b c) :
    N ≤ (d+1)*(2*k) + d := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hg : g ∈ low N k := eval_low F
  have hc : (1 : Point N → ZMod 3) ∈ low N (k+k) :=
    Submodule.subset_span ⟨∅, by simp,fun _ _ _ => rfl⟩
  have hp := (low N (k+k)).sub_mem hc (product hg hg)
  have hi : Isolates univ (polyEval Q) (1 - g*g) := by
    refine ⟨polyEval_zero Q,?_,?_⟩
    · simp [g,quadSupport,eval,F.coeff_eq_zero ∅ (Or.inl rfl)]
    intro x _ hx hq
    obtain ⟨i, i0⟩ := Function.ne_iff.mp hx
    have hn : (quadSupport x).Nonempty := ⟨i,by simpa [quadSupport] using i0⟩
    have hfx : g x ≠ 0 := fun he => h _ hn ⟨hq, he⟩
    exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1 - c*c = 0) _ hfx
  have ht : 4*(N/(d+1)) ≤ N := (Nat.mul_le_mul_right _ (show 4 ≤ d+1 by omega)).trans
    (Nat.mul_div_le N _)
  have hl := plane_transfer ht hp hi avoid
  have hm := Nat.mul_le_mul_left (d+1) hl
  rw [two_mul]
  have := Nat.mod_add_div N (d+1)
  have := Nat.mod_lt N (show 0 < d+1 by omega)
  omega

theorem weighted_cubic_design (Q : Cubic N) (h : 28*k+17 < 5*N) :
    HasDesign (zeros Q univ) (origin Q univ) k := by
  apply weights
  intro he
  obtain ⟨f,hf,hx⟩ := lift_column he
  apply h.not_ge
  apply cubic_fano_weight (degLE_polyEval Q) hf
  refine ⟨polyEval_zero Q,?_,?_⟩
  · have e := hx (origin Q univ)
    rw [Pi.single_eq_same] at e
    exact ne_zero_of_eq_one e
  intro x hU hn hz
  let z : ↥(zeros Q univ) := ⟨x,mem_zeros.mpr ⟨hU,hz⟩⟩
  have hne : z ≠ origin Q univ := fun e => hn (congrArg Subtype.val e)
  exact (hx z).trans (Pi.single_eq_of_ne hne _)

/-- Keep a face and use bit i to switch on the exterior part of a. -/
def switchFace (U : Idx N) (i : Fin N) (a x : Point N) : Point N :=
  fun j => if j ∈ U then x j else a j * x i

lemma switch_low (U : Idx N) (i : Fin N) (a : Point N) (hf : f ∈ low N k) :
    (fun x => f (switchFace U i a x)) ∈ low N k := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T,ht,h⟩ := h
    let p := fun j => if j ∈ U then j else i
    refine Submodule.subset_span ⟨T.image p,card_image_le.trans ht,fun x y hxy => ?_⟩
    apply h
    intro j hj
    have he := hxy _ (mem_image_of_mem p hj)
    by_cases hu : j ∈ U <;> simp [p,hu,switchFace] at he ⊢ <;> simp [he]
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-- A transverse period gives one more dimension than the zero face alone.
This is a restriction on the support of any dual-design certificate. -/
theorem transverse_period {a : Point N} {U : Idx N}
    (hper : ∀ x, q (x+a) = q x) (hout : ¬ OnFace U a)
    (hz : ∀ x, OnFace U x → q x = 0) (hs : PointSep q k) : U.card+1 ≤ k := by
  unfold OnFace at hout
  push Not at hout
  obtain ⟨i,hi,ha⟩ := hout
  obtain ⟨f,hf,h⟩ := hs
  have h0 : switchFace U i a 0 = 0 := by ext; simp [switchFace]
  rw [← card_insert_of_notMem hi]
  apply delta_bound (switch_low U i a hf) (by simpa [h0] using h.value)
  intro x hx hn
  apply h.vanishes _ (by simp [OnFace])
  · intro he
    apply hn
    funext j
    by_cases hu : j ∈ U
    · simpa [switchFace,hu] using congrFun he j
    by_cases hj : j = i
    · subst j
      simpa [switchFace,hi,ha] using congrFun he i
    exact hx j (by simp [hj,hu])
  · rcases zmod2_cases (x i) with hxi | hxi
    · exact hz _ (by intro j hj; simp [switchFace,hj,hxi])
    rw [← hper]
    apply hz
    intro j hj
    simp [switchFace,hj,hxi]
    exact (by decide : ∀ v : ZMod 2, v+v=0) _

theorem costly_face {a : Point N} {U : Idx N} (h0 : q 0 = 0) (hn : 4 ≤ N)
    (ha : Costly q a) (hout : ¬ OnFace U a)
    (hz : ∀ x, OnFace U x → q (x+a) = q x + q a) :
    U.card+2 ≤ 2*(N/4) := by
  have hp (x : Point N) : polarD q a (x+a) = polarD q a x := by
    unfold polarD
    rw [add_assoc x a a,bit_cancel,add_zero,add_comm (q x)]
  have he (x : Point N) (hx : OnFace U x) : polarD q a x = 0 := by
    rw [polarD,hz x hx]
    exact (by decide : ∀ v w : ZMod 2, v+w+v+w=0) _ _
  have := transverse_period hp hout he ((short_iff_costly h0 hn a).mpr ha).2
  omega

end Mod6Statements.Design
