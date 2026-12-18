import Mod6WeakOR.FlatWeightSharp
import Mod6WeakOR.QuadBlocks

open Finset
namespace Mod6Statements.Design.Slice

/-! An XOR difference loses one degree after freezing the entire support
of the shift. This need not hold on the original cube. -/

variable {N k m : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

def proj (U : Idx N) (x : Point N) : Point N := fun i => if i ∈ U then x i else 0

lemma proj_eq {U : Idx N} {x : Point N} (h : OnFace U x) : proj U x = x := by
  funext i
  by_cases hi : i ∈ U
  · simp [proj,hi]
  simp [proj,hi,h i hi]

theorem difference_low {U : Idx N} {a : Point N} (ha : ∀ i ∈ U, a i = 0)
    (hf : f ∈ low N (k+1)) :
    (fun x => f (proj U x + a) - f (proj U x)) ∈ low N k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T,hT,hdep⟩ := hg
    by_cases hs : T ⊆ U
    · have he (x) : g (proj U x + a) = g (proj U x) :=
        hdep _ _ fun i hi => by simp [ha i (hs hi)]
      simp [he]
      exact (low N k).zero_mem
    obtain ⟨j,hj,hn⟩ := not_subset.mp hs
    refine Submodule.subset_span ⟨T.erase j,by rw [card_erase_of_mem hj]; omega,?_⟩
    intro x y h
    have hh (i) (hi : i ∈ T) : proj U x i = proj U y i := by
      by_cases he : i = j
      · simp [he,proj,hn]
      simp [proj,h i (mem_erase.mpr ⟨he,hi⟩)]
    exact congrArg₂ (· - ·) (hdep _ _ (fun i hi => by simp [hh i hi])) (hdep _ _ hh)
  | zero => simp; exact (low N k).zero_mem
  | add g h _ _ hg hh =>
    convert (low N k).add_mem hg hh using 1
    ext x
    simp only [Pi.add_apply]
    abel
  | smul c g _ hg =>
    convert (low N k).smul_mem c hg using 1
    ext x
    simp [mul_sub]

/-- For a Boolean-valued separator the product on the face can be
rewritten using just the square of the lower-degree difference. -/
theorem overlap {U : Idx N} {a : Point N} (ha : ∀ i ∈ U, a i = 0)
    (hf : f ∈ low N (k+1)) (hb : ∀ x, f x * f x = f x) (hk : 1 ≤ k) :
    ∃ g ∈ low N (2*k), ∀ x, OnFace U x → g x = f x * f (x+a) := by
  have hd := difference_low ha hf
  have h1 := low_mono (show k+1 ≤ 2*k by omega) hf
  have h2 := translate a h1
  have h3 := product hd hd
  rw [← two_mul] at h3
  refine ⟨_,(low N (2*k)).sub_mem ((low N (2*k)).sub_mem h3 h1) h2,?_⟩
  intro x hx
  simp only [Pi.sub_apply,Pi.mul_apply,proj_eq hx]
  exact (by decide : ∀ u v : ZMod 3, u*u = u → v*v = v →
    (v-u)*(v-u)-u-v = u*v) _ _ (hb x) (hb _)

theorem active_descent {U : Idx N} {a : Point N} (ha : ∀ i ∈ U, a i = 0)
    (hf : f ∈ low N (k+1)) (hb : ∀ x, f x * f x = f x) (hk : 1 ≤ k)
    (hi : Isolates univ q f) (hne : a ≠ 0) (hfa : f a ≠ 0) :
    ∃ g ∈ low N (2*k), Isolates U (fun x => dd a q x + 1) g := by
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hne
  obtain ⟨g,hg,he⟩ := overlap ha hf hb hk
  have h := hi.descend (a := a) (by simp [OnFace]) hne hfa hi'
  refine ⟨_,hg,h.origin,?_,?_⟩
  · rw [he _ (by intro j _; rfl)]
    exact h.value
  intro x hx hn hxq
  rw [he _ hx]
  apply h.vanishes _ _ hn hxq
  intro j hj
  apply hx
  intro hju
  exact hj (mem_erase.mpr ⟨fun e => hi' (ha i (e ▸ hju)),mem_univ _⟩)

/-- Opposite faces force a strict degree increase if the first face
requires a delta and the parallel face is identically zero. -/
theorem parallel_lower {U : Idx N} {a : Point N} (ha : ∀ i ∈ U, a i = 0)
    (hf : f ∈ low N (k+1)) (h0 : f 0 ≠ 0)
    (hz : ∀ x, OnFace U x → x ≠ 0 → f x = 0)
    (hp : ∀ x, OnFace U x → f (x+a) = 0) : U.card ≤ k := by
  apply delta_bound (difference_low ha hf)
  · have he : OnFace U (0 : Point N) := by intro j _; rfl
    simp only [proj_eq he,hp _ he,zero_sub,neg_ne_zero]
    exact h0
  intro x hx hn
  rw [proj_eq hx,hp x hx,hz x hx hn,sub_self]

/-- A selector i and two disjoint blocks of equal size. -/
structure Blocks (N m : ℕ) where
  i : Fin N
  A : Idx N
  B : Idx N
  b : Fin N
  c : Fin N
  ha : A.card = m
  hb : B.card = m
  dis : Disjoint A B
  cover : A ∪ B = univ.erase i
  bB : b ∈ B
  cB : c ∈ B
  bc : b ≠ c

lemma blocks_exist (hm : 2 ≤ m) : Nonempty (Blocks (2*m+1) m) := by
  let i : Fin (2*m+1) := 0
  let U := univ.erase i
  have hu : U.card = 2*m := by simp [U]
  obtain ⟨A,hs,ha⟩ := exists_subset_card_eq (show m ≤ U.card by omega)
  let B := U \ A
  have hb : B.card = m := by rw [show B = U \ A from rfl,card_sdiff_of_subset hs]; omega
  obtain ⟨b,hb',c,hc,hbc⟩ := one_lt_card.mp (show 1 < B.card by omega)
  exact ⟨⟨i,A,B,b,c,ha,hb,disjoint_sdiff_self_right,union_sdiff_of_subset hs,hb',hc,hbc⟩⟩

namespace Blocks
variable (D : Blocks N m)

lemma iA : D.i ∉ D.A := fun h => notMem_erase _ _
  (D.cover ▸ (mem_union_left D.B h : D.i ∈ D.A ∪ D.B))

lemma iB : D.i ∉ D.B := fun h => notMem_erase _ _
  (D.cover ▸ (mem_union_right D.A h : D.i ∈ D.A ∪ D.B))

def clear (S : Idx N) (x : Point N) : Prop := ∀ j ∈ S, x j = 0

instance (S : Idx N) (x : Point N) : Decidable (clear S x) := by unfold clear; infer_instance

/-- q = i + OR(B) + b·AND(A) in binary arithmetic. -/
def binary : Poly (ZMod 2) (Fin N) (m+1) where
  coeff T := (if T = {D.i} then 1 else 0) +
    ((if T ⊆ D.B then 1 else 0) - (if T = ∅ then 1 else 0)) +
    (if T = insert D.b D.A then 1 else 0)
  coeff_eq_zero T h := by
    rcases h with h|h
    · simp [card_eq_zero.mp h,eq_comm (a := (∅ : Idx N))]
    have h1 : T ≠ {D.i} := by rintro rfl; simp at h
    have h2 : ¬ T ⊆ D.B := fun e => by have := card_le_card e; rw [D.hb] at this; omega
    have h3 : T ≠ insert D.b D.A := by
      rintro rfl
      have := card_insert_le D.b D.A
      rw [D.ha] at this
      omega
    have h4 : T ≠ ∅ := by rintro rfl; simp at h
    simp [h1,h2,h3,h4]

lemma binary_eval (x : Point N) : polyEval D.binary x =
    x D.i + (if clear D.B x then 0 else 1) +
      (if insert D.b D.A ⊆ quadSupport x then 1 else 0) := by
  let S := quadSupport x
  have hv : S.powerset.filter (fun T => T ⊆ D.B) = (S ∩ D.B).powerset := by
    ext T
    simp
  have ha : (S ∩ D.B) = ∅ ↔ clear D.B x := by
    rw [← disjoint_iff_inter_eq_empty,disjoint_left]
    simp only [S,quadSupport,mem_filter,mem_univ,true_and,clear]
    exact ⟨fun h j hj => Classical.byContradiction fun e => h e hj,fun h j e hj => e (h j hj)⟩
  have hz : (∑ T ∈ S.powerset, if T ⊆ D.B then (1:ZMod 2) else 0) -
      (∑ T ∈ S.powerset, if T = ∅ then (1:ZMod 2) else 0) =
      if clear D.B x then 0 else 1 := by
    rw [← sum_filter,hv,sum_const,card_powerset,nsmul_one,Nat.cast_pow]
    rw [sum_ite_eq' _ ∅ (fun _ => (1:ZMod 2))]
    by_cases h : S ∩ D.B = ∅
    · simp [h,ha.mp h]
    have hn : (S ∩ D.B).card ≠ 0 := by simpa using h
    simp [show (2:ZMod 2) = 0 by decide,zero_pow hn,mt ha.mpr h]
  unfold polyEval eval binary
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [hz,sum_ite_eq' (quadSupport x).powerset ({D.i} : Idx N) (fun _ => (1:ZMod 2)),
    sum_ite_eq' (quadSupport x).powerset (insert D.b D.A) (fun _ => (1:ZMod 2))]
  have hh : (if D.i ∈ quadSupport x then (1 : ZMod 2) else 0) = x D.i := by
    simp only [quadSupport,mem_filter,mem_univ,true_and]
    exact (by decide : ∀ c : ZMod 2, (if c ≠ 0 then 1 else 0) = c) _
  simp only [mem_powerset,singleton_subset_iff,hh]

def pick (x : Point N) : ZMod 3 :=
  (if x D.i = 0 ∧ clear D.A x then 1 else 0) +
  (if x D.i ≠ 0 ∧ clear D.B x then 1 else 0)

lemma pick_low : D.pick ∈ low N (m+1) := by
  have h (S : Idx N) (hs : S.card = m) (p : ZMod 2 → Prop) [DecidablePred p] :
      (fun x : Point N => if p (x D.i) ∧ clear S x then (1:ZMod 3) else 0) ∈ low N (m+1) := by
    refine Submodule.subset_span ⟨insert D.i S,(card_insert_le D.i S).trans (by omega),?_⟩
    intro x y hxy
    have he : clear S x ↔ clear S y := by
      unfold clear
      exact forall_congr' fun j => forall_congr' fun hj => by rw [hxy j (mem_insert_of_mem hj)]
    simp only [he,hxy D.i (mem_insert_self _ _)]
  exact (low N (m+1)).add_mem (h _ D.ha (· = 0)) (h _ D.hb (· ≠ 0))

lemma pick_bool (x : Point N) : D.pick x * D.pick x = D.pick x := by
  by_cases hi : x D.i = 0 <;> simp [pick,hi]

lemma pick_zero : D.pick 0 = 1 := by simp [pick,clear]

lemma pick_sep (hm : 2 ≤ m) : Isolates univ (polyEval D.binary) D.pick := by
  refine ⟨polyEval_zero _,by rw [pick_zero]; decide,?_⟩
  intro x _ hn hq
  rw [binary_eval] at hq
  by_cases hi : x D.i = 0
  · by_cases ha : clear D.A x
    · have hb : ¬ clear D.B x := by
        intro hb
        apply hn
        funext j
        by_cases hji : j = D.i
        · exact hji.symm ▸ hi
        have hj : j ∈ D.A ∪ D.B := D.cover.symm ▸ mem_erase.mpr ⟨hji,mem_univ j⟩
        exact (mem_union.mp hj).elim (ha j) (hb j)
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.A.card by rw [D.ha]; omega)
      have ht : ¬ insert D.b D.A ⊆ quadSupport x := fun h =>
        (mem_filter.mp (h (mem_insert_of_mem hj))).2 (ha j hj)
      simp [hi,hb,ht] at hq
    simp [pick,hi,ha]
  by_cases hb : clear D.B x
  · have ht : ¬ insert D.b D.A ⊆ quadSupport x := fun h =>
      (mem_filter.mp (h (mem_insert_self _ _))).2 (hb D.b D.bB)
    simp [hi,hb,ht] at hq
  simp [pick,hi,hb]

lemma off_A {j : Fin N} (hj : j ∈ D.B) : j ∉ D.A :=
  fun h => disjoint_left.mp D.dis h hj

lemma off_i {j : Fin N} (hj : j ∈ D.B) : j ≠ D.i :=
  fun e => D.iB (e ▸ hj)

lemma axis_zero {x : Point N} (hx : OnFace D.A x) : polyEval D.binary x = 0 := by
  have hB : clear D.B x := fun _ h => hx _ (D.off_A h)
  have ht : ¬ insert D.b D.A ⊆ quadSupport x := fun h =>
    (mem_filter.mp (h (mem_insert_self _ _))).2 (hB D.b D.bB)
  simp [binary_eval,hx _ D.iA,ht,hB]

def opposite : Point N := Pi.single D.i 1 + Pi.single D.c 1

lemma opposite_out : ∀ j ∈ D.A, D.opposite j = 0 := by
  intro j hj
  have hi : j ≠ D.i := fun e => D.iA (e ▸ hj)
  have hc : j ≠ D.c := fun e => D.off_A D.cB (e ▸ hj)
  simp [opposite,hi,hc]

lemma opposite_zero {x : Point N} (hx : OnFace D.A x) :
    x + D.opposite ≠ 0 ∧ polyEval D.binary (x+D.opposite) = 0 := by
  have hi : (x+D.opposite) D.i = 1 := by
    simp [opposite,hx _ D.iA,(D.off_i D.cB).symm]
  have hc : (x+D.opposite) D.c = 1 := by
    simp [opposite,hx _ (D.off_A D.cB),D.off_i D.cB]
  have hb : (x+D.opposite) D.b = 0 := by
    simp [opposite,hx _ (D.off_A D.bB),D.off_i D.bB,D.bc]
  have hB : ¬ clear D.B (x+D.opposite) := fun h => one_ne_zero (hc.symm.trans (h _ D.cB))
  have ht : ¬ insert D.b D.A ⊆ quadSupport (x+D.opposite) := fun h =>
    (mem_filter.mp (h (mem_insert_self _ _))).2 hb
  refine ⟨fun h => one_ne_zero (hi.symm.trans (congrFun h D.i)),?_⟩
  rw [binary_eval,hi,ite_eq_right hB,ite_eq_right ht]
  decide

theorem minimum (hm : 2 ≤ m) : ¬ PointSep (polyEval D.binary) m := by
  rintro ⟨g,hg,hi⟩
  have h := parallel_lower (k := m-1) D.opposite_out
    (show g ∈ low N (m-1+1) by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]) hi.value
    (fun x hx hn => hi.vanishes x (by simp [OnFace]) hn (D.axis_zero hx))
    (fun x hx => hi.vanishes _ (by simp [OnFace]) (D.opposite_zero hx).1 (D.opposite_zero hx).2)
  rw [D.ha] at h
  omega

lemma pivot_active : D.pick (Pi.single D.i 1) = 1 := by
  have hb : clear D.B (Pi.single D.i 1) := by
    intro j hj
    simp [D.off_i hj]
  simp [pick,hb]

lemma pivot_derivative (x : Point N) : dd (Pi.single D.i 1) (polyEval D.binary) x + 1 = 0 := by
  let a : Point N := Pi.single D.i 1
  have ha {j : Fin N} (hj : j ≠ D.i) : (x+a) j = x j := by simp [a,hj]
  have he : clear D.B (x+a) ↔ clear D.B x :=
    forall_congr' fun _ => forall_congr' fun hj => by rw [ha (D.off_i hj)]
  have ht : insert D.b D.A ⊆ quadSupport (x+a) ↔ insert D.b D.A ⊆ quadSupport x := by
    have hni : D.i ∉ insert D.b D.A := by simp [D.iA,(D.off_i D.bB).symm]
    simp only [subset_iff,quadSupport,mem_filter,mem_univ,true_and]
    exact forall_congr' fun j => forall_congr' fun hj => by
      rw [ha (show j ≠ D.i from fun e => hni (e ▸ hj))]
  change polyEval D.binary (x+a) - polyEval D.binary x + 1 = 0
  simp only [binary_eval,he,ht,
    show (x+a) D.i = x D.i+1 by simp [a]]
  exact (by decide : ∀ u v w : ZMod 2, u+1+v+w-(u+v+w)+1=0) _ _ _

lemma partner (hm : 2 ≤ m) :
    ∃ F : Poly (ZMod 3) (Fin N) (m+1), WeakORPair D.binary F ∧
      ∀ x, eval F (quadSupport x) = 1 - D.pick x := by
  obtain ⟨P,hP⟩ := low_representation D.pick_low
  have h : OriginSep P D.binary := by
    refine ⟨by rw [hP,pick_zero],fun x hn hx => ?_⟩
    rw [hP]
    exact (D.pick_sep hm).vanishes x (by simp [OnFace]) hn hx
  obtain ⟨hp,he⟩ := CoupledEquiv.origin_sep_to_weakOR D.binary P h
  refine ⟨_,hp,fun x => ?_⟩
  rw [(he _).1,hP,show indicator (quadSupport x) = x from vec_supp x]

lemma binary_top (hm : 2 ≤ m) :
    ∃ T : Idx N, T.card = m+1 ∧ D.binary.coeff T ≠ 0 := by
  let T := insert D.b D.A
  have ht : T.card = m+1 := by unfold T; rw [card_insert_of_notMem (D.off_A D.bB),D.ha]
  have h1 : T ≠ {D.i} := by intro h; rw [h,card_singleton] at ht; omega
  have h2 : ¬ T ⊆ D.B := fun h => by have := card_le_card h; rw [D.hb] at this; omega
  have h3 : T ≠ ∅ := by intro h; rw [h,card_empty] at ht; omega
  refine ⟨T,ht,?_⟩
  change (if T = {D.i} then (1 : ZMod 2) else 0) +
    ((if T ⊆ D.B then 1 else 0) - (if T = ∅ then 1 else 0)) +
    (if T = T then 1 else 0) ≠ 0
  simp [h1,h2,h3]

lemma partner_top (hm : 2 ≤ m) {F : Poly (ZMod 3) (Fin N) (m+1)}
    (hv : ∀ x, eval F (quadSupport x) = 1 - D.pick x) :
    ∃ T : Idx N, T.card = m+1 ∧ F.coeff T ≠ 0 := by
  by_contra! hn
  let G : Poly (ZMod 3) (Fin N) m := ⟨F.coeff,fun T h => by
    by_cases he : T.card = m+1
    · exact hn T he
    exact F.coeff_eq_zero T (by omega)⟩
  have h1 : (fun _ : Point N => (1:ZMod 3)) ∈ low N m :=
    Submodule.subset_span ⟨∅,by simp,fun _ _ _ => rfl⟩
  have he : D.pick = (fun _ : Point N => (1:ZMod 3)) - (fun x => eval G (quadSupport x)) := by
    funext x
    change D.pick x = 1 - eval F (quadSupport x)
    rw [hv,sub_sub_cancel]
  apply D.minimum hm
  exact ⟨D.pick,he.symm ▸ (low N m).sub_mem h1 (eval_low G),D.pick_sep hm⟩

end Blocks

/-- In arity 2m+1 the separator degree is exactly m+1. At an active unit
shift even an unrestricted refit on the remaining face needs 2m. -/
theorem sharp_unit (hm : 2 ≤ m) :
    ∃ (Q : Poly (ZMod 2) (Fin (2*m+1)) (m+1)) (F : Poly (ZMod 3) (Fin (2*m+1)) (m+1))
      (i : Fin (2*m+1)) (P : Point (2*m+1) → ZMod 3),
      WeakORPair Q F ∧ (∃ T : Idx (2*m+1), T.card = m+1 ∧ Q.coeff T ≠ 0) ∧
      (∃ T : Idx (2*m+1), T.card = m+1 ∧ F.coeff T ≠ 0) ∧ P ∈ low (2*m+1) (m+1) ∧ Isolates univ (polyEval Q) P ∧
      (∀ x, P x = 1 - (eval F (quadSupport x))^2) ∧ P (Pi.single i 1) = 1 ∧
      (¬ PointSep (polyEval Q) m) ∧
      ∀ k (g : Point (2*m+1) → ZMod 3), g ∈ low (2*m+1) k →
        Isolates (univ.erase i) (fun x => dd (Pi.single i 1) (polyEval Q) x + 1) g → 2*m ≤ k := by
  obtain ⟨D⟩ := blocks_exist hm
  obtain ⟨F,hF,hv⟩ := D.partner hm
  refine ⟨D.binary,F,D.i,D.pick,hF,D.binary_top hm,D.partner_top hm hv,
    D.pick_low,D.pick_sep hm,?_,D.pivot_active,D.minimum hm,?_⟩
  · intro x
    rw [hv]
    exact (by decide : ∀ v : ZMod 3, v*v = v → v = 1-(1-v)^2) _ (D.pick_bool x)
  intro k g hg hi
  have h := delta_bound (U := univ.erase D.i) hg hi.value
    (fun x hx hn => hi.vanishes x hx hn (D.pivot_derivative x))
  simpa using h

end Mod6Statements.Design.Slice
