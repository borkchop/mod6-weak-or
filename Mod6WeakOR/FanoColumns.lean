import Mod6WeakOR.FlatWeight
import Mod6WeakOR.GateTransfer

open Finset

namespace Mod6Statements.Design

/-! A necessary condition for seven simultaneous short derivative
separators. Columns are considered equal when their difference is a
period of the derivative. The equivalence can differ at every shift. -/

variable {N k : ℕ} {q : Point N → ZMod 2}

/-- Periods of a binary function form a linear subspace. -/
def periods (q : Point N → ZMod 2) : Submodule (ZMod 2) (Point N) where
  carrier := {a | ∀ x, q (x+a) = q x}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc,hb,ha]
  smul_mem' := by
    intro c a ha x
    rcases zmod2_cases c with h | h
    · simp [h]
    simpa [h] using ha x

lemma period_eval {x y : Point N} (h : (periods q).mkQ x = (periods q).mkQ y) :
    q x = q y := by
  have hp : x-y ∈ periods q := (Submodule.Quotient.eq _).mp h
  simpa using hp y

noncomputable section
open scoped Classical

def shiftCol (q : Point N → ZMod 2) (i : Fin N) :=
  (periods q).mkQ (Pi.single i 1)

def shiftCols (q : Point N → ZMod 2) := univ.image (shiftCol q)

def colBits (q : Point N → ZMod 2) (u : Point N ⧸ periods q) :=
  univ.filter fun i => shiftCol q i = u

lemma partition_eval (q : Point N → ZMod 2) (x : Point N) :
    (periods q).mkQ x = ∑ u ∈ shiftCols q, (∑ i ∈ colBits q u, x i) • u := by
  have he := congrArg (periods q).mkQ (pi_eq_sum_single x)
  rw [map_sum] at he
  rw [he,← sum_fiberwise_of_maps_to (g := shiftCol q)
    (t := shiftCols q) (fun i hi => mem_image_of_mem _ hi)]
  apply sum_congr rfl
  intro u _
  rw [Finset.sum_smul]
  apply sum_congr rfl
  intro i hi
  rw [map_smul]
  exact congrArg (x i • ·) (mem_filter.mp hi).2

lemma free_column {i : Fin N} (h0 : q 0 = 0) (hi : q (Pi.single i 1) = 0)
    {x : Point N} (hx : ∀ u ∈ (shiftCols q).erase (shiftCol q i),
      ∑ j ∈ colBits q u, x j = 0) : q x = 0 := by
  have hc : shiftCol q i ∈ shiftCols q := mem_image_of_mem _ (mem_univ i)
  have he := partition_eval q x
  rw [sum_eq_single_of_mem _ hc (fun u hu hn => by
    rw [hx u (mem_erase.mpr ⟨hn,hu⟩),zero_smul])] at he
  rcases zmod2_cases (∑ j ∈ colBits q (shiftCol q i), x j) with ht | ht
  · rw [ht,zero_smul,← map_zero (periods q).mkQ] at he
    exact (period_eval he).trans h0
  rw [ht,one_smul] at he
  exact (period_eval (y := Pi.single i 1) he).trans hi

lemma block_gates {ι : Type} (s : Finset ι) (B : ι → Idx N) :
    ∃ g ∈ low N (∑ u ∈ s, ((B u).card+1)/2), g 0 ≠ 0 ∧
      ∀ x, g x ≠ 0 → ∀ u ∈ s, ∑ i ∈ B u, x i = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1,Submodule.subset_span ⟨∅,by simp,fun _ _ _ => rfl⟩,one_ne_zero,by simp⟩
  | @insert u s hu ih =>
    obtain ⟨f,hf,h0,he⟩ := ih
    obtain ⟨g,hg,hg0,hz⟩ := parity_gate (B u)
    rw [sum_insert hu]
    refine ⟨g*f,mixed_product hg hf,mul_ne_zero hg0 h0,?_⟩
    intro x hx v hv
    rw [Pi.mul_apply,mul_ne_zero_iff] at hx
    rcases mem_insert.mp hv with rfl | h
    · exact Classical.byContradiction fun hn => hx.1 (hz x hn)
    exact he x hx.2 v h

/-- All columns except a single zero column can be charged separately.
The exact cost is the sum of the half-sizes rounded up. -/
theorem free_column_bound {i : Fin N} (hi : q (Pi.single i 1) = 0)
    (hs : PointSep q k) :
    N ≤ k + ∑ u ∈ (shiftCols q).erase (shiftCol q i), ((colBits q u).card+1)/2 := by
  obtain ⟨f,hf,h⟩ := hs
  obtain ⟨g,hg,hg0,hp⟩ := block_gates ((shiftCols q).erase (shiftCol q i)) (colBits q)
  conv_lhs => rw [← Fintype.card_fin N,← card_univ]
  apply delta_bound (mixed_product hf hg) (mul_ne_zero h.value hg0)
  intro x hx hn
  rw [Pi.mul_apply]
  by_cases hz : g x = 0
  · simp [hz]
  rw [h.vanishes x hx hn (free_column h.origin hi (hp x hz)),zero_mul]


lemma colBits_total (q : Point N → ZMod 2) : ∑ u ∈ shiftCols q, (colBits q u).card = N := by
  have ht : Set.MapsTo (shiftCol q) (↑(univ : Finset (Fin N))) ↑(shiftCols q) :=
    fun i hi => mem_image_of_mem _ hi
  simpa [colBits] using (card_eq_sum_card_fiberwise ht).symm

lemma short_column_size (hn : 4 ≤ N) {i : Fin N} (hi : q (Pi.single i 1) = 0)
    (hs : PointSep q (2*(N/4)-1)) :
    (colBits q (shiftCol q i)).card + 3 ≤ (shiftCols q).card := by
  have hc : shiftCol q i ∈ shiftCols q := mem_image_of_mem _ (mem_univ i)
  let S := (shiftCols q).erase (shiftCol q i)
  have hh := free_column_bound hi hs
  have hu : 2*(∑ u ∈ S, ((colBits q u).card+1)/2) ≤
      (∑ u ∈ S, (colBits q u).card) + S.card := by
    rw [mul_sum,show S.card = ∑ _ ∈ S, (1:ℕ) by simp,← sum_add_distrib]
    exact sum_le_sum fun u _ => by omega
  have ht : (∑ u ∈ S, (colBits q u).card) + (colBits q (shiftCol q i)).card = N :=
    (sum_erase_add _ _ hc).trans (colBits_total q)
  have hS : S.card = (shiftCols q).card-1 := card_erase_of_mem hc
  have := card_pos.mpr ⟨_,hc⟩
  unfold S at *
  omega

def zeroBits (q : Point N → ZMod 2) : Idx N :=
  univ.filter fun i => q (Pi.single i 1) = 0

theorem short_zero_bits (hn : 4 ≤ N) (hs : PointSep q (2*(N/4)-1)) :
    (zeroBits q).card ≤ (shiftCols q).card * ((shiftCols q).card-3) := by
  have hm : Set.MapsTo (shiftCol q) ↑(zeroBits q) ↑(shiftCols q) :=
    fun i _ => mem_image_of_mem _ (mem_univ _)
  rw [card_eq_sum_card_fiberwise hm]
  apply le_trans (sum_le_card_nsmul _ _ ((shiftCols q).card-3) ?_) (by simp)
  intro u _
  by_cases he : ((zeroBits q).filter fun i => shiftCol q i = u).Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨hz,heq⟩ := mem_filter.mp hi
    subst u
    have hb := short_column_size (q := q) (i := i) hn (mem_filter.mp hz).2 hs
    apply le_trans _ (Nat.le_sub_of_add_le hb)
    apply card_le_card
    exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _


/-- The seven zero sets of the normalized derivatives cover the entire
ambient cube. In the shift variable the normalized derivative is quadratic. -/
theorem fano_cover (h0 : q 0 = 0) (hq : DegLE 3 q) (a b c x : Point N) :
    ¬ Plane (fun v => polarD q v x ≠ 0) a b c := by
  rintro ⟨ha,hb,hba,hc,hca,hcb,hcba⟩
  have he (v : Point N) (h : polarD q v x ≠ 0) : polarD q x v = 1 := by
    have hs : polarD q x v = polarD q v x := by
      unfold polarD
      rw [add_comm v x,add_right_comm]
    rw [hs]
    exact (zmod2_cases _).resolve_left h
  have ht := polarD_degree hq x a b c 0
  simp only [dd,zero_add,polarD_origin h0,he _ ha,he _ hb,he _ hba,he _ hc,he _ hca,
    he _ hcb,he _ hcba] at ht
  exact (by decide : ¬ ((1:ZMod 2)-1-(1-1) = 1-1-(1-0))) ht

lemma fano_cover_count (h0 : q 0 = 0) (hq : DegLE 3 q) (a b c : Point N) :
    N ≤ (zeroBits (polarD q a)).card + (zeroBits (polarD q b)).card +
      (zeroBits (polarD q (b+a))).card + (zeroBits (polarD q c)).card +
      (zeroBits (polarD q (c+a))).card + (zeroBits (polarD q (c+b))).card +
      (zeroBits (polarD q (c+b+a))).card := by
  simp only [zeroBits,card_filter,← sum_add_distrib]
  conv_lhs => rw [show N = ∑ _ : Fin N, (1:ℕ) by simp]
  apply sum_le_sum
  intro i _
  have h := fano_cover h0 hq a b c (Pi.single i 1)
  unfold Plane at h
  by_contra! ht
  apply h
  repeat' first | constructor | (intro he; rw [ite_eq_left he] at ht; omega)

/-- The seven class counts need not use a common equivalence relation.
If each is at most m, seven short links force N ≤ 7m(m−3). -/
theorem fano_column_bound (hn : 4 ≤ N) (h0 : q 0 = 0) (hq : DegLE 3 q)
    {m : ℕ} {a b c : Point N}
    (hp : Plane (fun v => shortLink q (N/4) v ∧ (shiftCols (polarD q v)).card ≤ m) a b c) :
    N ≤ 7*(m*(m-3)) := by
  have ht : Plane (fun v => (zeroBits (polarD q v)).card ≤ m*(m-3)) a b c := by
    apply plane_mono hp
    intro v hv
    exact (short_zero_bits hn hv.1.2).trans
      (Nat.mul_le_mul hv.2 (Nat.sub_le_sub_right hv.2 3))
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := ht
  have := fano_cover_count h0 hq a b c
  omega


/-- A derivative may use its own set of r linear forms. -/
def readsForms (r : ℕ) (q : Point N → ZMod 2) :=
  ∃ A : Point N →ₗ[ZMod 2] Point r, ∀ x y, A x = A y → q x = q y

lemma shiftCols_le_of_forms {r : ℕ} (h : readsForms r q) :
    (shiftCols q).card ≤ 2^r := by
  obtain ⟨A,hA⟩ := h
  let v := fun i : Fin N => A (Pi.single i 1)
  let p := fun y : Point r => if h : ∃ i, v i = y then shiftCol q h.choose else 0
  have he (i : Fin N) : p (v i) = shiftCol q i := by
    have ht : ∃ j, v j = v i := ⟨i,rfl⟩
    dsimp only [p]
    rw [dite_eq_left ht]
    apply (Submodule.Quotient.eq _).mpr
    intro x
    apply hA
    rw [map_add,map_sub,show A (Pi.single ht.choose 1) = A (Pi.single i 1)
      from ht.choose_spec,sub_self,add_zero]
  have hs : shiftCols q ⊆ univ.image p := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨_,mem_univ _,he i⟩
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_univ,card_bool]))

theorem fano_forms_bound (hn : 4 ≤ N) (h0 : q 0 = 0) (hq : DegLE 3 q)
    {r : ℕ} {a b c : Point N}
    (hp : Plane (fun v => shortLink q (N/4) v ∧ readsForms r (polarD q v)) a b c) :
    N ≤ 7*(2^r*(2^r-3)) :=
  fano_column_bound hn h0 hq (plane_mono hp fun _ hv =>
    ⟨hv.1,shiftCols_le_of_forms hv.2⟩)

/-- It is enough to control the derivative columns on shifts where q is one. -/
theorem few_columns_separator {m : ℕ} (hq : DegLE 3 q)
    (hm : 7*(m*(m-3)) < N)
    (hc : ∀ a, q a = 1 → (shiftCols (polarD q a)).card ≤ m)
    {f : Point N → ZMod 3} (hf : f ∈ low N k) (h : Isolates univ q f) :
    N/4 ≤ k := by
  by_cases hn : 4 ≤ N
  · apply plane_transfer (Nat.mul_div_le N 4) hf h
    intro a b c hp
    exact hm.not_ge (fano_column_bound hn h.origin hq
      (plane_mono hp fun v hv => ⟨hv.2,hc v hv.1⟩))
  omega

theorem few_columns_weakOR {m : ℕ} {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) (hm : 7*(m*(m-3)) < N)
    (hc : ∀ a, polyEval Q a = 1 → (shiftCols (polarD (polyEval Q) a)).card ≤ m) :
    N ≤ 8*k+3 := by
  obtain ⟨f,hf,hi⟩ := weakOR_pointSep h
  have := few_columns_separator (degLE_polyEval Q) hm hc hf hi
  omega

end
end Mod6Statements.Design
