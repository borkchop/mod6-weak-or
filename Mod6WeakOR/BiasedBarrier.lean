import Mod6WeakOR.EmbeddingBarrier

open Finset
open scoped symmDiff

namespace Mod6Statements.Embedding

/-! # Obstruction for biased and proper zero sets at the same degree

A binary word of degree at most d is determined by its values on any
translated radius-d Hamming ball. A sparse word has a translate with
a sparse list of ones there. Count these lists before applying avoid_disjoint.
-/

variable {N M d : ℕ} {A B : Family M}

def bit (A : Family M) (x : Face M) : ZMod 2 := if x ∈ A then 1 else 0

def mass (A : Family M) (U V : Face M) : ZMod 2 :=
  ∑ W ∈ V.powerset, bit A (U ∆ W)

/-- Vanishing parity on every translated coordinate cube above degree d. -/
def LowWord (d : ℕ) (A : Family M) : Prop :=
  ∀ U V : Face M, d < V.card → mass A U V = 0

lemma even_sum {V : Face M} (hV : d < V.card) :
    ∑ _W ∈ V.powerset, (1 : ZMod 2) = 0 := by
  rw [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (2 : ZMod 2) = 0 by decide, zero_pow (by omega), zero_mul]

lemma LowWord.compl (h : LowWord d A) : LowWord d Aᶜ := by
  intro U V hV
  have he (x : Face M) : bit Aᶜ x = 1 - bit A x := by
    by_cases hx : x ∈ A <;> simp [bit,hx]
  unfold mass
  simp_rw [he]
  rw [sum_sub_distrib, even_sum hV, show ∑ W ∈ V.powerset, bit A (U ∆ W) = 0 from h U V hV,
    sub_zero]

lemma LowWord.union (h : LowWord d A) (hb : LowWord d B) (hd : Disjoint A B) :
    LowWord d (A ∪ B) := by
  intro U V hV
  have he (x : Face M) : bit (A ∪ B) x = bit A x + bit B x := by
    by_cases hx : x ∈ A
    · simp [bit,hx,disjoint_left.mp hd hx]
    · simp [bit,hx]
  unfold mass
  simp_rw [he]
  rw [sum_add_distrib]
  exact (congrArg₂ (· + ·) (h U V hV) (hb U V hV)).trans (zero_add _)

def restricted (q : Poly (ZMod 2) (Fin N) d) (f : Labels N M) : Family M :=
  univ.filter fun x => eval q (liftPoint f x) ≠ 0

lemma simp_bit (q : Poly (ZMod 2) (Fin N) d) (f : Labels N M) (x : Face M) :
    bit (restricted q f) x = eval q (liftPoint f x) := by
  simp only [bit,restricted,mem_filter,mem_univ,true_and]
  exact (by decide : ∀ b : ZMod 2, (if b ≠ 0 then 1 else 0) = b) _

lemma lift_independent {C : Face N} (f : Labels N M) {i : Fin M}
    (hi : some i ∉ C.image f) (U W : Face M) :
    C ⊆ liftPoint f (U ∆ insert i W) ↔ C ⊆ liftPoint f (U ∆ W) := by
  have he (j) (hj : j ∈ C) :
      j ∈ liftPoint f (U ∆ insert i W) ↔ j ∈ liftPoint f (U ∆ W) := by
    have hn : f j ≠ some i := fun h => hi (mem_image.mpr ⟨j,hj,h⟩)
    cases h : f j with
    | none => simp [liftPoint,h]
    | some k =>
      have hk : k ≠ i := fun e => hn (h.trans (congrArg some e))
      simp [liftPoint,h,mem_symmDiff,hk]
  exact ⟨fun hc j hj => (he j hj).mp (hc hj), fun hc j hj => (he j hj).mpr (hc hj)⟩

theorem low_restricted (q : Poly (ZMod 2) (Fin N) d) (f : Labels N M) :
    LowWord d (restricted q f) := by
  intro U V hV
  have he (x : Face M) : bit (restricted q f) x =
      ∑ C : Face N, if C ⊆ liftPoint f x then q.coeff C else 0 := by
    rw [simp_bit, ← sum_filter]
    unfold eval
    congr 1
    ext
    simp only [mem_filter,mem_univ,mem_powerset,true_and]
  unfold mass
  simp_rw [he]
  rw [sum_comm]
  apply sum_eq_zero
  intro C _
  by_cases hc : C.card ≤ d
  · have hn : ¬ V.image some ⊆ C.image f := by
      intro h
      have hh := (card_le_card h).trans (card_image_le (f := f))
      rw [card_image_of_injective _ (Option.some_injective _)] at hh
      omega
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [← insert_erase hi, Finset.sum_powerset_insert (notMem_erase i V), ← sum_add_distrib]
    apply sum_eq_zero
    intro W _
    simp only [lift_independent f hj']
    exact (by decide : ∀ b : ZMod 2, b + b = 0) _
  · simp [q.coeff_eq_zero C (Or.inr (by omega))]

theorem low_zeros (p : Poly (ZMod 2) (Fin M) d) : LowWord d (zeros p) := by
  have he : zeros p = (restricted p some)ᶜ := by
    ext x
    have hx : liftPoint (some : Labels M M) x = x := by ext; simp [liftPoint]
    simp [zeros,restricted,hx]
  rw [he]
  exact (low_restricted p some).compl


lemma mass_insert (A : Family M) (U V : Face M) {i : Fin M} (hi : i ∉ V) :
    mass A U (insert i V) = mass A U V + mass A (U ∆ {i}) V := by
  unfold mass
  rw [Finset.sum_powerset_insert hi]
  congr 1
  apply sum_congr rfl
  intro W hw
  have hin : i ∉ W := fun h => hi (mem_powerset.mp hw h)
  have he : insert i W = ({i} : Face M) ∆ W := by
    ext j
    by_cases hj : j = i <;> simp [hj,mem_symmDiff,hin]
  rw [he, symmDiff_assoc]

/-- The complement of the directions of a largest odd cube is shattered. -/
theorem LowWord.shatters (h : LowWord d A) (hne : A.Nonempty) :
    ∃ T : Face M, T.card = M-d ∧ A.Shatters T := by
  classical
  let R := univ.filter fun V : Face M => ∃ U, mass A U V ≠ 0
  obtain ⟨u,hu⟩ := hne
  have he (a : Face M) : a ∆ ∅ = a := by ext; simp [mem_symmDiff]
  have hr : ∅ ∈ R := by
    refine mem_filter.mpr ⟨mem_univ _,u,?_⟩
    rw [mass, powerset_empty, sum_singleton, he]
    simp [bit,hu]
  obtain ⟨V,hv,hm⟩ := exists_max_image R Finset.card ⟨∅,hr⟩
  obtain ⟨U,ho⟩ := (mem_filter.mp hv).2
  have hd : V.card ≤ d := le_of_not_gt fun he => ho (h _ _ he)
  have hi : ∀ X : Face M, X ⊆ Vᶜ → mass A (U ∆ X) V ≠ 0 := by
    intro X hx
    induction X using Finset.induction_on with
    | empty => simpa [he] using ho
    | @insert i X hn ih =>
      have hnV := mem_compl.mp (hx (mem_insert_self i X))
      have hz : mass A (U ∆ X) (insert i V) = 0 := by
        by_contra he
        have hl := hm (insert i V) (mem_filter.mpr ⟨mem_univ _,_,he⟩)
        rw [card_insert_of_notMem hnV] at hl
        omega
      have he : insert i X = X ∆ ({i} : Face M) := by
        ext j
        by_cases hj : j = i <;> simp [hj,mem_symmDiff,hn]
      rw [mass_insert _ _ _ hnV] at hz
      rw [he, ← symmDiff_assoc]
      intro heq
      rw [heq,add_zero] at hz
      exact ih ((subset_insert _ _).trans hx) hz
  have hs : A.Shatters Vᶜ := by
    intro Y hy
    let X := (U ∩ Vᶜ) ∆ Y
    have hx : X ⊆ Vᶜ := by
      intro i hix
      rcases mem_symmDiff.mp hix with h | h
      · exact (mem_inter.mp h.1).2
      · exact hy h.1
    obtain ⟨W,hw,ha⟩ := exists_ne_zero_of_sum_ne_zero (hi X hx)
    refine ⟨(U ∆ X) ∆ W, ?_, ?_⟩
    · by_contra hn
      exact ha (by simp [bit,hn])
    ext i
    have hw' : i ∈ W → i ∈ V := fun a => mem_powerset.mp hw a
    have hy' : i ∈ Y → i ∉ V := fun a => mem_compl.mp (hy a)
    simp only [X,mem_inter,mem_compl,mem_symmDiff]
    tauto
  obtain ⟨T,hT,he⟩ := exists_subset_card_eq
    (show M-d ≤ Vᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  exact ⟨T,he,hs.mono_right hT⟩

def ball (M d : ℕ) : Family M := univ.filter fun x => x.card ≤ d

def traceOn (d : ℕ) (U : Face M) (A : Family M) : Family M :=
  (ball M d).filter fun V => U ∆ V ∈ A

theorem trace_injective (ha : LowWord d A) (hb : LowWord d B)
    {U : Face M} (he : traceOn d U A = traceOn d U B) : A = B := by
  have hh : ∀ V : Face M, bit A (U ∆ V) = bit B (U ∆ V) := by
    intro V
    induction V using Finset.strongInductionOn with
    | _ V ih =>
      by_cases hs : V.card ≤ d
      · have ht : V ∈ traceOn d U A ↔ V ∈ traceOn d U B := by rw [he]
        simp [traceOn,ball,hs] at ht
        simp [bit,ht]
      have hx := (ha U V (by omega)).trans (hb U V (by omega)).symm
      unfold mass at hx
      rw [← sum_erase_add _ _ (mem_powerset_self V),
          ← sum_erase_add _ (fun W => bit B (U ∆ W)) (mem_powerset_self V)] at hx
      have hsum : ∑ W ∈ V.powerset.erase V, bit A (U ∆ W) =
          ∑ W ∈ V.powerset.erase V, bit B (U ∆ W) := by
        apply sum_congr rfl
        intro W hw
        obtain ⟨hne,hs⟩ := mem_erase.mp hw
        exact ih W (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,hne⟩)
      rw [hsum] at hx
      exact add_left_cancel hx
  ext X
  have h := hh (U ∆ X)
  rw [symmDiff_symmDiff_cancel_left] at h
  by_cases hA : X ∈ A <;> by_cases hB : X ∈ B <;> simp [bit,hA,hB] at *


/-- A word of density at most one third has a trace of density at most
one third on some translated ball. -/
lemma small_trace (A : Family M) (h : 3*A.card ≤ Fintype.card (Face M)) (d : ℕ) :
    ∃ U, 3*(traceOn d U A).card ≤ (ball M d).card := by
  have he : ∑ U : Face M, (traceOn d U A).card = (ball M d).card * A.card := by
    simp only [traceOn,card_filter]
    rw [sum_comm]
    have hin (V : Face M) : ∑ U : Face M, (if U ∆ V ∈ A then 1 else 0 : ℕ) = A.card := by
      let e : Face M ≃ Face M := ⟨(· ∆ V),(· ∆ V),
        fun _ => symmDiff_symmDiff_cancel_right _ _, fun _ => symmDiff_symmDiff_cancel_right _ _⟩
      have hx := e.sum_comp (fun U : Face M => if U ∈ A then (1 : ℕ) else 0)
      refine hx.trans ?_
      rw [← card_filter, show univ.filter (fun U => U ∈ A) = A by ext; simp]
    simp_rw [hin]
    simp
  by_contra! hn
  have ht : (∑ _U : Face M, (ball M d).card) < ∑ U : Face M, 3*(traceOn d U A).card :=
    sum_lt_sum_of_nonempty univ_nonempty (fun U _ => hn U)
  rw [← mul_sum,he,sum_const,card_univ,smul_eq_mul,mul_left_comm 3,mul_comm] at ht
  exact (Nat.mul_le_mul_left _ h).not_gt ht

/-- The number of bit strings on the Hamming ball of relative weight ≤ 1/3. -/
def volume (M d : ℕ) : ℕ :=
  ((ball M d).powerset.filter fun T => 3*T.card ≤ (ball M d).card).card

noncomputable def smallWords (M d : ℕ) : Finset (Family M) := by
  classical
  exact univ.filter fun A => LowWord d A ∧ 3*A.card ≤ Fintype.card (Face M)

lemma mem_smallWords : A ∈ smallWords M d ↔ LowWord d A ∧
    3*A.card ≤ Fintype.card (Face M) := by
  classical
  simp [smallWords]

lemma smallWords_count (M d : ℕ) :
    (smallWords M d).card ≤ 2^M * volume M d := by
  classical
  let R := (ball M d).powerset.filter fun T => 3*T.card ≤ (ball M d).card
  let code := (univ : Family M) ×ˢ R
  have h : ∀ a : ↥(smallWords M d), ∃ U,
      3*(traceOn d U a.val).card ≤ (ball M d).card :=
    fun a => small_trace _ (mem_smallWords.mp a.property).2 _
  choose u hu using h
  let f : ↥(smallWords M d) → ↥code := fun a =>
    ⟨(u a, traceOn d (u a) a.val), mem_product.mpr ⟨mem_univ _, mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), hu a⟩⟩⟩
  have hi : Function.Injective f := by
    intro a b he
    have hh : (u a,traceOn d (u a) a.val) = (u b,traceOn d (u b) b.val) :=
      congrArg Subtype.val he
    obtain ⟨h1,h2⟩ := Prod.mk.inj hh
    rw [h1] at h2
    exact Subtype.ext (trace_injective (mem_smallWords.mp a.property).1
      (mem_smallWords.mp b.property).1 h2)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe,show code = univ ×ˢ R from rfl, card_product,
    card_univ] at hc
  simpa [Face,Fintype.card_finset,R,volume] using hc


noncomputable def candidates (M d : ℕ) : Finset (Family M) :=
  (smallWords M d ∪ (smallWords M d).image (·ᶜ)).erase ∅

lemma candidates_count (M d : ℕ) :
    (candidates M d).card ≤ 2 * (2^M * volume M d) := by
  rw [two_mul]
  exact (card_le_card (erase_subset _ _)).trans
    ((card_union_le _ _).trans (add_le_add (smallWords_count M d)
      (card_image_le.trans (smallWords_count M d))))

lemma candidates_shatter (h : A ∈ candidates M d) :
    ∃ T : Face M, T.card = M-d ∧ A.Shatters T := by
  obtain ⟨hne,ha⟩ := mem_erase.mp h
  have hl : LowWord d A := by
    rcases mem_union.mp ha with h|h
    · exact (mem_smallWords.mp h).1
    · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
      exact (mem_smallWords.mp hb).1.compl
  exact hl.shatters (ne_empty_iff_nonempty.mp hne)

/-- Any binary word of degree at most d inside these zeros, if nonempty,
has density strictly between 1/3 and 2/3 on the block cube. -/
theorem density_barrier
    (hc : 2 * (2^M * volume M d) * (M+1)^N < 2 ^ budget (M-d) d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ f : Labels N M, UsesAll f →
      ∀ A : Family M, LowWord d A → A.Nonempty → A ⊆ (restricted q f)ᶜ →
        Fintype.card (Face M) < 3*A.card ∧ 3*A.card < 2*Fintype.card (Face M) := by
  have hh := (Nat.mul_le_mul_right _ (candidates_count M d)).trans_lt hc
  obtain ⟨q,hq⟩ := avoid_disjoint (candidates M d) (fun _ h => candidates_shatter h) hh
  refine ⟨q, ?_⟩
  intro f hf A ha hn hs
  have hx : A ∉ candidates M d := by
    intro h
    obtain ⟨x,hx,he⟩ := hq A h f hf
    exact mem_compl.mp (hs hx) (mem_filter.mpr ⟨mem_univ _,he⟩)
  constructor
  · by_contra! hl
    exact hx (mem_erase.mpr ⟨hn.ne_empty, mem_union_left _ (mem_smallWords.mpr ⟨ha,hl⟩)⟩)
  · by_contra! hu
    have hsc : Aᶜ ∈ smallWords M d := by
      apply mem_smallWords.mpr
      refine ⟨ha.compl, ?_⟩
      rw [card_compl]
      omega
    exact hx (mem_erase.mpr ⟨hn.ne_empty, mem_union_right _
      (mem_image.mpr ⟨Aᶜ,hsc,compl_compl _⟩)⟩)

/-- A proper contained zero set and the discarded part would partition the
host zeros into two disjoint, nonempty low-degree words, each too large. -/
theorem no_proper_word
    (hc : 2 * (2^M * volume M d) * (M+1)^N < 2 ^ budget (M-d) d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ f : Labels N M, UsesAll f →
      ∀ A : Family M, LowWord d A → A.Nonempty → A ⊆ (restricted q f)ᶜ →
        A = (restricted q f)ᶜ ∧
        Fintype.card (Face M) < 3*A.card ∧ 3*A.card < 2*Fintype.card (Face M) := by
  obtain ⟨q,hq⟩ := density_barrier hc
  refine ⟨q, ?_⟩
  intro f hf A ha hn hs
  have h1 := hq f hf A ha hn hs
  refine ⟨?_,h1⟩
  let Z := (restricted q f)ᶜ
  have hz := hq f hf Z (low_restricted q f).compl (hn.mono hs) (Subset.refl _)
  by_contra hne
  have hnot : ¬ Z ⊆ A := fun h => hne (Subset.antisymm hs h)
  have hdis : Disjoint (restricted q f) A :=
    disjoint_left.mpr fun i hi hi' => mem_compl.mp (hs hi') hi
  have hl : LowWord d (Z \ A) := by
    have he : Z \ A = (restricted q f ∪ A)ᶜ := by ext; simp [Z]
    rw [he]
    exact ((low_restricted q f).union ha hdis).compl
  have h2 := hq f hf (Z \ A) hl (sdiff_nonempty.mpr hnot) sdiff_subset
  have h3 : (Z \ A).card + A.card = Z.card := card_sdiff_add_card_eq_card hs
  omega

theorem same_degree_barrier
    (hc : 2 * (2^M * volume M d) * (M+1)^N < 2 ^ budget (M-d) d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ f : Labels N M, UsesAll f →
      ∀ p : Poly (ZMod 2) (Fin M) d, zeros p ⊆ (restricted q f)ᶜ →
        zeros p = (restricted q f)ᶜ ∧
        2^M < 3*(zeros p).card ∧ 3*(zeros p).card < 2*2^M := by
  obtain ⟨q,hq⟩ := no_proper_word hc
  refine ⟨q, fun f hf p hs => ?_⟩
  have hn : (zeros p).Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_univ _,by simp [eval,p.coeff_eq_zero ∅ (Or.inl rfl)]⟩⟩
  simpa [Face,Fintype.card_finset] using hq f hf _ (low_zeros p) hn hs


/-- A bound in integer powers, avoiding logarithms and rounding. -/
lemma weighted_volume (M d : ℕ) :
    volume M d * 2 ^ ((ball M d).card - (ball M d).card / 3) ≤ 3 ^ (ball M d).card := by
  let B := ball M d
  let L := B.powerset.filter fun T => 3*T.card ≤ B.card
  let w := fun T : Family M => 2 ^ (B.card - T.card)
  calc
    _ = ∑ _T ∈ L, 2 ^ (B.card - B.card/3) := by rw [sum_const,smul_eq_mul]; rfl
    _ ≤ ∑ T ∈ L, w T := by
      apply sum_le_sum
      intro T ht
      have hh : 3*T.card ≤ B.card := (mem_filter.mp ht).2
      exact Nat.pow_le_pow_right (by decide) (show B.card-B.card/3 ≤ B.card-T.card by omega)
    _ ≤ ∑ T ∈ B.powerset, w T := sum_le_sum_of_subset (filter_subset _ _)
    _ = 3 ^ B.card := by
      change ∑ T ∈ B.powerset, 2 ^ (B.card - T.card) = _
      rw [Finset.sum_powerset_apply_card (fun i => 2^(B.card-i)), show 3 = 1 + 2 from rfl,
        add_pow]
      apply sum_congr rfl
      intro i _
      simp [mul_comm]

set_option exponentiation.threshold 650 in
lemma volume_bound (M d : ℕ) :
    volume M d ^ 600 ≤ 2 ^ (551 * (ball M d).card) := by
  let b := (ball M d).card
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(400*b) by positivity)
  calc
    _ ≤ volume M d ^ 600 * (2 ^ (b - b/3)) ^ 600 := by
        rw [← pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ (3 ^ b) ^ 600 := by
        rw [← mul_pow]
        exact Nat.pow_le_pow_left (weighted_volume M d) _
    _ = (3 ^ 200) ^ (3*b) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ (2 ^ 317) ^ (3*b) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; unfold b; ring

set_option exponentiation.threshold 650 in
/-- An easily computed sufficient condition for the same-degree theorem. -/
theorem numeric_test {l : ℕ} (hl : M+1 ≤ 2^l)
    (h : 600*(1+M+l*N) + 551*(ball M d).card < 600*budget (M-d) d) :
    2 * (2^M * volume M d) * (M+1)^N < 2 ^ budget (M-d) d := by
  have hc : 2 * (2^M * volume M d) * (M+1)^N ≤ 2^(1+M+l*N)*volume M d := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl N)).trans
    rw [pow_add,pow_add,pow_one,pow_mul]
    exact le_of_eq (by ring)
  apply hc.trans_lt
  have he : (2^(1+M+l*N)*volume M d)^600 < (2 ^ budget (M-d) d)^600 := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
    apply (Nat.mul_le_mul_left _ (volume_bound M d)).trans_lt
    rw [← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    omega
  exact lt_of_not_ge fun h' => he.not_ge (Nat.pow_le_pow_left h' 600)

lemma ball_count (M d : ℕ) : (ball M d).card = budget M d + 1 := by
  have he := slots_card d (univ : Face M)
  have hx : (univ : Face M).powerset = univ := by ext; simp
  have hz : (ball M d).card > 0 := card_pos.mpr ⟨∅, mem_filter.mpr ⟨mem_univ _,by simp⟩⟩
  have hM : (univ : Face M).card = M := by simp
  unfold slots at he
  rw [card_erase_of_mem (by simp),hx,hM] at he
  change (ball M d).card - 1 = budget M d at he
  omega

/-- One finite binomial inequality suffices to forbid every proper binary
zero set of degree at most d on every M-block placement. -/
theorem explicit_barrier {l : ℕ} (hl : M+1 ≤ 2^l)
    (h : 600*(1+M+l*N) + 551*(budget M d + 1) < 600*budget (M-d) d) :
    ∃ q : Poly (ZMod 2) (Fin N) d, ∀ f : Labels N M, UsesAll f →
      ∀ p : Poly (ZMod 2) (Fin M) d, zeros p ⊆ (restricted q f)ᶜ →
        zeros p = (restricted q f)ᶜ ∧
        2^M < 3*(zeros p).card ∧ 3*(zeros p).card < 2*2^M := by
  apply same_degree_barrier
  apply numeric_test hl
  rw [ball_count]
  exact h

end Mod6Statements.Embedding
