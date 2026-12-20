import Mod6WeakOR.NormFormCap
import Mod6WeakOR.CubeLemmas

/-!
# Quadratic-inner norm forms and the sharp `d = 2` linear cap

A degree-`≤ 2` polynomial is additive on disjoint unions up to the bilinear
cross term `eval Q (A ∪ B) - eval Q A - eval Q B`. Pairwise isotropic blocks
therefore make every union a common zero of two quadrics `Q₁, Q₂`, hence a
zero of any partner that vanishes on `{Q₁ = Q₂ = 0}`. Five such blocks kill
the quadratic-inner form `N₂(Q₁, Q₂) = Q₁² + Q₂²` against every binary
polynomial of degree `≤ 4`.

The same block-cube obstruction, combined with `D₃((ZMod 3)²) = 11`, sharpens
the linear `d = 2` cap from `N ≤ 14` to `N ≤ 10`. The two-block witness of
`NormFormCap` shows that `10` is attained.
-/

open Finset

namespace Mod6Statements
namespace QuadraticNormCap

/-! ## Evaluation helpers -/

lemma eval_eq_zero_empty {R : Type} [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    {d : ℕ} (p : Poly R ι d) : eval p ∅ = 0 := by
  unfold eval
  simp [p.coeff_eq_zero ∅ (Or.inl rfl)]

lemma eval_eq_sum_small {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (V : Finset ι) :
    eval Q V =
      ∑ s ∈ V.powerset.filter (fun s => s.card = 1 ∨ s.card = 2), Q.coeff s := by
  unfold eval
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro s hsV hsnot
  have hcard : ¬ (s.card = 1 ∨ s.card = 2) := by
    intro h
    exact hsnot (mem_filter.mpr ⟨hsV, h⟩)
  apply Q.coeff_eq_zero
  have hs0 : s.card = 0 ∨ 2 < s.card := by omega
  exact hs0

lemma powerset_card_one_eq_image {ι : Type} [DecidableEq ι] (V : Finset ι) :
    V.powerset.filter (fun s => s.card = 1) = V.image (fun i => {i}) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsV, hcard⟩ := mem_filter.mp hs
    obtain ⟨i, hi⟩ := card_eq_one.mp hcard
    refine mem_image.mpr ⟨i, ?_, hi.symm⟩
    have : i ∈ s := by simp [hi]
    exact (mem_powerset.mp hsV) this
  · intro hs
    obtain ⟨i, hiV, rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (by simpa using hiV), card_singleton i⟩

lemma sum_card_one {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (V : Finset ι) :
    ∑ s ∈ V.powerset.filter (fun s => s.card = 1), Q.coeff s =
      ∑ x ∈ V, Q.coeff {x} := by
  rw [powerset_card_one_eq_image, sum_image]
  intro i _ j _ hij
  simpa using hij

lemma eval_eq_singletons_add_pairs {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (V : Finset ι) :
    eval Q V =
      (∑ x ∈ V, Q.coeff {x}) +
        ∑ s ∈ V.powerset.filter (fun s => s.card = 2), Q.coeff s := by
  rw [eval_eq_sum_small]
  have hsplit :
      V.powerset.filter (fun s => s.card = 1 ∨ s.card = 2) =
        V.powerset.filter (fun s => s.card = 1) ∪
          V.powerset.filter (fun s => s.card = 2) := by
    ext s
    simp only [mem_filter, mem_union]
    constructor
    · intro ⟨hs, h12⟩
      rcases h12 with h1 | h2
      · exact Or.inl ⟨hs, h1⟩
      · exact Or.inr ⟨hs, h2⟩
    · intro h
      rcases h with ⟨hs, h1⟩ | ⟨hs, h2⟩
      · exact ⟨hs, Or.inl h1⟩
      · exact ⟨hs, Or.inr h2⟩
  have hdisj :
      Disjoint (V.powerset.filter (fun s => s.card = 1))
        (V.powerset.filter (fun s => s.card = 2)) := by
    refine disjoint_left.mpr ?_
    intro s hs1 hs2
    have h1 := (mem_filter.mp hs1).2
    have h2 := (mem_filter.mp hs2).2
    omega
  rw [hsplit, sum_union hdisj, sum_card_one]

/-! ## Cross terms of quadratic polynomials -/

/-- Bilinear cross term of a set function: the failure of additivity on a
union. For disjoint arguments this is the polar interaction of `Q`. -/
def crossTerm {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (A B : Finset ι) : ZMod 3 :=
  eval Q (A ∪ B) - eval Q A - eval Q B

lemma crossTerm_comm {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (A B : Finset ι) :
    crossTerm Q A B = crossTerm Q B A := by
  simp [crossTerm, union_comm, sub_sub, add_comm]

lemma eval_union_eq {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (A B : Finset ι) :
    eval Q (A ∪ B) = eval Q A + eval Q B + crossTerm Q A B := by
  simp [crossTerm]

lemma crossTerm_empty_left {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) (B : Finset ι) :
    crossTerm Q ∅ B = 0 := by
  simp [crossTerm, eval_eq_zero_empty]

/-- Cross pairs of two blocks. -/
def crossPairs {ι : Type} [DecidableEq ι] (A B : Finset ι) : Finset (Finset ι) :=
  (A ×ˢ B).image (fun p : ι × ι => ({p.1, p.2} : Finset ι))

lemma mem_crossPairs {ι : Type} [DecidableEq ι] {A B s : Finset ι} :
    s ∈ crossPairs A B ↔ ∃ x ∈ A, ∃ y ∈ B, s = {x, y} := by
  constructor
  · intro hs
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hs
    exact ⟨x, (mem_product.mp hp).1, y, (mem_product.mp hp).2, rfl⟩
  · rintro ⟨x, hx, y, hy, hs⟩
    subst hs
    exact mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩

lemma crossPairs_subset_powersetCard {ι : Type} [DecidableEq ι]
    {A B : Finset ι} (hdisj : Disjoint A B) :
    crossPairs A B ⊆ (A ∪ B).powersetCard 2 := by
  intro s hs
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_crossPairs.mp hs
  have hne : x ≠ y := fun h => disjoint_left.mp hdisj hx (h ▸ hy)
  refine mem_powersetCard.mpr ⟨?_, card_pair hne⟩
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact mem_union_left _ hx
  · exact mem_union_right _ hy

lemma pair_inj_of_disjoint {ι : Type} [DecidableEq ι]
    {A B : Finset ι} (hdisj : Disjoint A B)
    {x x' : ι} {y y' : ι} (hx : x ∈ A) (hy : y ∈ B) (hx' : x' ∈ A) (hy' : y' ∈ B)
    (heq : ({x, y} : Finset ι) = {x', y'}) : x = x' ∧ y = y' := by
  have hxmem : x ∈ ({x', y'} : Finset ι) := by
    rw [← heq]; simp
  have hymem : y ∈ ({x', y'} : Finset ι) := by
    rw [← heq]; simp
  have hxeq : x = x' := by
    simp only [mem_insert, mem_singleton] at hxmem
    rcases hxmem with h | h
    · exact h
    · exact (disjoint_left.mp hdisj hx (h ▸ hy')).elim
  have hyeq : y = y' := by
    simp only [mem_insert, mem_singleton] at hymem
    rcases hymem with h | h
    · exact (disjoint_left.mp hdisj (h ▸ hx') hy).elim
    · exact h
  exact ⟨hxeq, hyeq⟩

lemma sum_crossPairs {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) {A B : Finset ι} (hdisj : Disjoint A B) :
    ∑ s ∈ crossPairs A B, Q.coeff s = ∑ x ∈ A, ∑ y ∈ B, Q.coeff {x, y} := by
  have hinj : ∀ p ∈ A ×ˢ B, ∀ q ∈ A ×ˢ B,
      ({p.1, p.2} : Finset ι) = {q.1, q.2} → p = q := by
    intro p hp q hq heq
    obtain ⟨hx, hy⟩ := pair_inj_of_disjoint hdisj
      (mem_product.mp hp).1 (mem_product.mp hp).2
      (mem_product.mp hq).1 (mem_product.mp hq).2 heq
    exact Prod.ext hx hy
  unfold crossPairs
  rw [sum_image hinj, sum_product]

lemma powersetCard_two_union {ι : Type} [DecidableEq ι]
    {A B : Finset ι} (hdisj : Disjoint A B) :
    (A ∪ B).powersetCard 2 =
      A.powersetCard 2 ∪ B.powersetCard 2 ∪ crossPairs A B := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
    have hx : x ∈ A ∪ B := hsub (by simp)
    have hy : y ∈ A ∪ B := hsub (by simp)
    rcases mem_union.mp hx with hxA | hxB
    · rcases mem_union.mp hy with hyA | hyB
      · exact mem_union_left _ (mem_union_left _
          (mem_powersetCard.mpr ⟨by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hxA
            · exact hyA, hcard⟩))
      · exact mem_union_right _ (mem_crossPairs.mpr ⟨x, hxA, y, hyB, rfl⟩)
    · rcases mem_union.mp hy with hyA | hyB
      · refine mem_union_right _ (mem_crossPairs.mpr ⟨y, hyA, x, hxB, ?_⟩)
        ext z; simp [or_comm]
      · exact mem_union_left _ (mem_union_right _
          (mem_powersetCard.mpr ⟨by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hxB
            · exact hyB, hcard⟩))
  · intro hs
    rcases mem_union.mp hs with hsAB | hcross
    · rcases mem_union.mp hsAB with hsA | hsB
      · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hsA
        exact mem_powersetCard.mpr ⟨hsub.trans subset_union_left, hcard⟩
      · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hsB
        exact mem_powersetCard.mpr ⟨hsub.trans subset_union_right, hcard⟩
    · exact crossPairs_subset_powersetCard hdisj hcross

lemma disjoint_pairs_cross {ι : Type} [DecidableEq ι]
    {A B : Finset ι} (hdisj : Disjoint A B) :
    Disjoint (A.powersetCard 2 ∪ B.powersetCard 2) (crossPairs A B) := by
  refine disjoint_left.mpr ?_
  intro s hsAB hcross
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_crossPairs.mp hcross
  rcases mem_union.mp hsAB with hsA | hsB
  · have : y ∈ A := (mem_powersetCard.mp hsA).1 (by simp)
    exact disjoint_left.mp hdisj this hy
  · have : x ∈ B := (mem_powersetCard.mp hsB).1 (by simp)
    exact disjoint_left.mp hdisj hx this

lemma disjoint_pairs_left_right {ι : Type} [DecidableEq ι]
    {A B : Finset ι} (hdisj : Disjoint A B) :
    Disjoint (A.powersetCard 2) (B.powersetCard 2) := by
  refine disjoint_left.mpr ?_
  intro s hsA hsB
  obtain ⟨hsubA, hcard⟩ := mem_powersetCard.mp hsA
  obtain ⟨hsubB, _⟩ := mem_powersetCard.mp hsB
  have hpos : 0 < s.card := by omega
  obtain ⟨x, hx⟩ := card_pos.mp hpos
  exact disjoint_left.mp hdisj (hsubA hx) (hsubB hx)

lemma sum_pairs_union {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) {A B : Finset ι} (hdisj : Disjoint A B) :
    ∑ s ∈ (A ∪ B).powerset.filter (fun s => s.card = 2), Q.coeff s =
      (∑ s ∈ A.powerset.filter (fun s => s.card = 2), Q.coeff s) +
        (∑ s ∈ B.powerset.filter (fun s => s.card = 2), Q.coeff s) +
          ∑ x ∈ A, ∑ y ∈ B, Q.coeff {x, y} := by
  have hA : A.powerset.filter (fun s => s.card = 2) = A.powersetCard 2 :=
    (powersetCard_eq_filter (s := A) (n := 2)).symm
  have hB : B.powerset.filter (fun s => s.card = 2) = B.powersetCard 2 :=
    (powersetCard_eq_filter (s := B) (n := 2)).symm
  have hU : (A ∪ B).powerset.filter (fun s => s.card = 2) =
      (A ∪ B).powersetCard 2 :=
    (powersetCard_eq_filter (s := A ∪ B) (n := 2)).symm
  rw [hU, hA, hB, powersetCard_two_union hdisj,
    sum_union (disjoint_pairs_cross hdisj),
    sum_union (disjoint_pairs_left_right hdisj),
    sum_crossPairs Q hdisj]

lemma sum_singletons_union {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) {A B : Finset ι} (hdisj : Disjoint A B) :
    ∑ x ∈ A ∪ B, Q.coeff {x} =
      (∑ x ∈ A, Q.coeff {x}) + ∑ x ∈ B, Q.coeff {x} :=
  sum_union hdisj

lemma crossTerm_eq_pair_sum {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) {A B : Finset ι} (hdisj : Disjoint A B) :
    crossTerm Q A B = ∑ x ∈ A, ∑ y ∈ B, Q.coeff {x, y} := by
  have hU := eval_eq_singletons_add_pairs Q (A ∪ B)
  have hA := eval_eq_singletons_add_pairs Q A
  have hB := eval_eq_singletons_add_pairs Q B
  rw [crossTerm, hU, hA, hB, sum_singletons_union Q hdisj, sum_pairs_union Q hdisj]
  ring

lemma crossTerm_union_left {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) {A B C : Finset ι}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    crossTerm Q (A ∪ B) C = crossTerm Q A C + crossTerm Q B C := by
  have hUC : Disjoint (A ∪ B) C := disjoint_union_left.mpr ⟨hAC, hBC⟩
  rw [crossTerm_eq_pair_sum Q hUC, crossTerm_eq_pair_sum Q hAC,
    crossTerm_eq_pair_sum Q hBC, sum_union hAB]

/-! ## Additivity on isotropic block unions -/

lemma biUnion_disjoint_of_not_mem {ι : Type} [DecidableEq ι] {k : ℕ}
    {S : Fin k → Finset ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {T : Finset (Fin k)} {i : Fin k} (hi : i ∉ T) :
    Disjoint (T.biUnion S) (S i) := by
  refine disjoint_left.mpr ?_
  intro x hxU hxS
  obtain ⟨j, hjT, hxj⟩ := mem_biUnion.mp hxU
  have hne : j ≠ i := fun h => hi (h ▸ hjT)
  exact disjoint_left.mp (hdisj j i hne) hxj hxS

lemma biUnion_insert_eq {ι : Type} [DecidableEq ι] {k : ℕ}
    (S : Fin k → Finset ι) {T : Finset (Fin k)} {i : Fin k} :
    (insert i T).biUnion S = S i ∪ T.biUnion S :=
  biUnion_insert

/-- Cross term of a block union against a fresh block is the sum of the
pairwise cross terms. -/
lemma crossTerm_biUnion {ι : Type} [DecidableEq ι] {k : ℕ}
    (Q : Poly (ZMod 3) ι 2) {S : Fin k → Finset ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (i : Fin k) :
    ∀ T : Finset (Fin k), i ∉ T →
      crossTerm Q (T.biUnion S) (S i) =
        ∑ j ∈ T, crossTerm Q (S j) (S i) := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    simp [crossTerm_empty_left]
  | insert j T hj ih =>
    intro hi
    have hji : j ≠ i := fun h => hi (h ▸ mem_insert_self j T)
    have hiT : i ∉ T := fun h => hi (mem_insert_of_mem h)
    have hjU : Disjoint (S j) (T.biUnion S) :=
      (biUnion_disjoint_of_not_mem hdisj hj).symm
    have hjSi : Disjoint (S j) (S i) := hdisj j i hji
    have hUSi : Disjoint (T.biUnion S) (S i) :=
      biUnion_disjoint_of_not_mem hdisj hiT
    rw [biUnion_insert_eq, crossTerm_union_left Q hjU hjSi hUSi, ih hiT,
      sum_insert hj]

/-- **Additivity identity.** If pairwise disjoint blocks are isotropic for a
quadratic `Q` and pairwise cross terms vanish, then every union of those
blocks is a zero of `Q`. Degree `≤ 2` is essential: every monomial of size
at most `2` lies in a single block or straddles one pair of blocks. -/
theorem eval_biUnion_eq_zero_of_isotropic {ι : Type} [DecidableEq ι] {k : ℕ}
    (Q : Poly (ZMod 3) ι 2) (S : Fin k → Finset ι)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hiso : ∀ i, eval Q (S i) = 0)
    (hcross : ∀ i j, i ≠ j → crossTerm Q (S i) (S j) = 0) :
    ∀ T : Finset (Fin k), eval Q (T.biUnion S) = 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    simp [eval_eq_zero_empty]
  | insert i T hi ih =>
    have hUSi : Disjoint (T.biUnion S) (S i) :=
      biUnion_disjoint_of_not_mem hdisj hi
    have hcrossU : crossTerm Q (T.biUnion S) (S i) = 0 := by
      rw [crossTerm_biUnion Q hdisj i T hi]
      exact sum_eq_zero fun j hj =>
        hcross j i (fun h => hi (h ▸ hj))
    rw [biUnion_insert_eq, union_comm, eval_union_eq, ih, hiso i, hcrossU]
    simp

/-! ## Block-cube obstruction on a general ground set -/

/-- Blocks hit by a monomial. -/
def blockSupp {ι : Type} [DecidableEq ι] {m : ℕ}
    (S : Fin m → Finset ι) (s : Finset ι) : Finset (Fin m) :=
  univ.filter (fun i => (s ∩ S i).Nonempty)

lemma mem_blockSupp {ι : Type} [DecidableEq ι] {m : ℕ}
    {S : Fin m → Finset ι} {s : Finset ι} {i : Fin m} :
    i ∈ blockSupp S s ↔ (s ∩ S i).Nonempty := by
  simp [blockSupp]

lemma blockSupp_card_le {ι : Type} [DecidableEq ι] {m : ℕ}
    {S : Fin m → Finset ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (s : Finset ι) :
    (blockSupp S s).card ≤ s.card := by
  have h2 : ∑ _i ∈ blockSupp S s, 1 ≤
      ∑ i ∈ blockSupp S s, (s ∩ S i).card := by
    apply sum_le_sum
    intro i hi
    exact card_pos.mpr ((mem_blockSupp).mp hi)
  have hunion : s ∩ (blockSupp S s).biUnion S =
      (blockSupp S s).biUnion (fun i => s ∩ S i) := by
    ext x
    simp only [mem_inter, mem_biUnion]
    constructor
    · rintro ⟨hx, i, hi, hxi⟩
      exact ⟨i, hi, hx, hxi⟩
    · rintro ⟨i, hi, hx, hxi⟩
      exact ⟨hx, i, hi, hxi⟩
  have h3 : ∑ i ∈ blockSupp S s, (s ∩ S i).card =
      (s ∩ (blockSupp S s).biUnion S).card := by
    rw [hunion, card_biUnion]
    intro i _ j _ hij
    exact Disjoint.mono inter_subset_right inter_subset_right (hdisj i j hij)
  have h4 : (s ∩ (blockSupp S s).biUnion S).card ≤ s.card :=
    card_le_card inter_subset_left
  simp only [sum_const, smul_eq_mul, mul_one] at h2
  omega

lemma subset_biUnion_iff_blockSupp {ι : Type} [DecidableEq ι] {m : ℕ}
    {S : Fin m → Finset ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {s : Finset ι} (hsU : s ⊆ (univ : Finset (Fin m)).biUnion S)
    {T : Finset (Fin m)} :
    s ⊆ T.biUnion S ↔ blockSupp S s ⊆ T := by
  constructor
  · intro hsT i hi
    obtain ⟨x, hx⟩ := (mem_blockSupp).mp hi
    have hxT := hsT (mem_inter.mp hx).1
    obtain ⟨j, hjT, hxj⟩ := mem_biUnion.mp hxT
    have hij : i = j := by
      by_contra hne
      exact disjoint_left.mp (hdisj i j hne) (mem_inter.mp hx).2 hxj
    exact hij ▸ hjT
  · intro hσ x hx
    have hxU := hsU hx
    obtain ⟨i, -, hxi⟩ := mem_biUnion.mp hxU
    have hi : i ∈ blockSupp S s :=
      (mem_blockSupp).mpr ⟨x, mem_inter.mpr ⟨hx, hxi⟩⟩
    exact mem_biUnion.mpr ⟨i, hσ hi, hxi⟩

lemma biUnion_subset_univ {ι : Type} [DecidableEq ι] {m : ℕ}
    (S : Fin m → Finset ι) (T : Finset (Fin m)) :
    T.biUnion S ⊆ (univ : Finset (Fin m)).biUnion S :=
  biUnion_subset_biUnion_of_subset_left S (subset_univ T)

lemma card_supersets {m : ℕ} (σ : Finset (Fin m)) :
    ((univ : Finset (Fin m)).powerset.filter (fun T => σ ⊆ T)).card =
      2 ^ (m - σ.card) := by
  have hbij :
      ((univ : Finset (Fin m)).powerset.filter (fun T => σ ⊆ T)).card =
        ((univ : Finset (Fin m)) \ σ).powerset.card := by
    refine card_bij (fun T _ => T \ σ) ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTpow, hσT⟩ := mem_filter.mp hT
      refine mem_powerset.mpr ?_
      intro x hx
      have hxT : x ∈ T := (mem_sdiff.mp hx).1
      have hxU : x ∈ (univ : Finset (Fin m)) :=
        (mem_powerset.mp hTpow) hxT
      exact mem_sdiff.mpr ⟨hxU, (mem_sdiff.mp hx).2⟩
    · intro T hT T' hT' heq
      obtain ⟨_, hσT⟩ := mem_filter.mp hT
      obtain ⟨_, hσT'⟩ := mem_filter.mp hT'
      calc T = σ ∪ (T \ σ) := (union_sdiff_of_subset hσT).symm
        _ = σ ∪ (T' \ σ) := by rw [heq]
        _ = T' := union_sdiff_of_subset hσT'
    · intro U hU
      refine ⟨σ ∪ U, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_left⟩
        intro x hx
        rcases mem_union.mp hx with hxσ | hxU
        · exact mem_univ x
        · exact (mem_sdiff.mp ((mem_powerset.mp hU) hxU)).1
      · have hdisj : Disjoint σ U :=
          disjoint_sdiff_self_right.mono_right (mem_powerset.mp hU)
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · intro ⟨hxσU, hxσ⟩
          rcases hxσU with hxσ' | hxU
          · exact (hxσ hxσ').elim
          · exact hxU
        · intro hxU
          exact ⟨Or.inr hxU, fun hxσ => disjoint_left.mp hdisj hxσ hxU⟩
  rw [hbij, card_powerset, card_sdiff_of_subset (subset_univ σ), card_univ,
    Fintype.card_fin]

lemma two_pow_pos_eq_zero_zmod2 {k : ℕ} (hk : 1 ≤ k) :
    ((2 ^ k : ℕ) : ZMod 2) = 0 := by
  have : 2 ∣ 2 ^ k := dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp hk)
  exact (ZMod.natCast_eq_zero_iff _ 2).2 this

/-- A degree-`≤ a` binary polynomial sums to `0` on an `(a + 1)`-block cube. -/
lemma blockCube_sum_zero {ι : Type} [DecidableEq ι] {a : ℕ}
    (q : Poly (ZMod 2) ι a) (S : Fin (a + 1) → Finset ι)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset, eval q (T.biUnion S) = 0 := by
  classical
  let U := (univ : Finset (Fin (a + 1))).biUnion S
  have hswap :
      ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset, eval q (T.biUnion S) =
        ∑ s ∈ U.powerset, q.coeff s *
          ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset,
            (if s ⊆ T.biUnion S then (1 : ZMod 2) else 0) := by
    simp_rw [eval]
    have hinner : ∀ T ∈ (univ : Finset (Fin (a + 1))).powerset,
        ∑ s ∈ (T.biUnion S).powerset, q.coeff s =
          ∑ s ∈ U.powerset,
            (if s ⊆ T.biUnion S then q.coeff s else 0) := by
      intro T _
      have hsub : T.biUnion S ⊆ U := biUnion_subset_univ S T
      rw [← sum_filter]
      congr 1
      ext s
      simp only [mem_filter, mem_powerset]
      constructor
      · intro hs
        exact ⟨hs.trans hsub, hs⟩
      · intro hs
        exact hs.2
    rw [sum_congr rfl hinner, sum_comm]
    refine sum_congr rfl ?_
    intro s _
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro T _
    by_cases h : s ⊆ T.biUnion S <;> simp [h]
  rw [hswap]
  apply sum_eq_zero
  intro s hsU
  by_cases hcoeff : s.card = 0 ∨ a < s.card
  · simp [q.coeff_eq_zero s hcoeff]
  · have hscard : 1 ≤ s.card ∧ s.card ≤ a := by
      push Not at hcoeff
      omega
    have hsubU : s ⊆ U := mem_powerset.mp hsU
    have hcount :
        ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset,
            (if s ⊆ T.biUnion S then (1 : ZMod 2) else 0) =
          (((univ : Finset (Fin (a + 1))).powerset.filter
            (fun T => blockSupp S s ⊆ T)).card : ZMod 2) := by
      have hiff : ∀ T, s ⊆ T.biUnion S ↔ blockSupp S s ⊆ T :=
        fun T => subset_biUnion_iff_blockSupp hdisj hsubU
      simp_rw [hiff]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcount, card_supersets]
    have hσle : (blockSupp S s).card ≤ a :=
      (blockSupp_card_le hdisj s).trans hscard.2
    have hpos : 1 ≤ a + 1 - (blockSupp S s).card := by omega
    rw [two_pow_pos_eq_zero_zmod2 hpos, mul_zero]

lemma biUnion_nonempty {ι : Type} [DecidableEq ι] {m : ℕ}
    {S : Fin m → Finset ι} (hne : ∀ i, (S i).Nonempty)
    {T : Finset (Fin m)} (hT : T.Nonempty) :
    (T.biUnion S).Nonempty := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨x, hx⟩ := hne i
  exact ⟨x, mem_biUnion.mpr ⟨i, hi, hx⟩⟩

/-- If every nonempty union of `a + 1` pairwise disjoint nonempty blocks is a
zero of `F`, then no degree-`≤ a` binary `q` forms a weak-OR pair with `F`. -/
theorem no_weakORPair_of_zero_blockCube {ι : Type} [DecidableEq ι] {a b : ℕ}
    (S : Fin (a + 1) → Finset ι)
    (hne : ∀ i, (S i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (F : Poly (ZMod 3) ι b)
    (hF : ∀ T : Finset (Fin (a + 1)), T.Nonempty → eval F (T.biUnion S) = 0)
    (q : Poly (ZMod 2) ι a) :
    ¬ WeakORPair q F := by
  intro hpair
  have hsum0 := blockCube_sum_zero q S hdisj
  have hone : ∀ T : Finset (Fin (a + 1)),
      eval q (T.biUnion S) = if T = ∅ then 0 else 1 := by
    intro T
    by_cases hT : T = ∅
    · subst hT
      simp [eval_eq_zero_empty]
    · have hUne : (T.biUnion S).Nonempty :=
        biUnion_nonempty hne (ne_empty_iff_nonempty.mp hT)
      have hF0 : eval F (T.biUnion S) = 0 :=
        hF T (ne_empty_iff_nonempty.mp hT)
      have hqne : eval q (T.biUnion S) ≠ 0 := fun hq0 =>
        hpair _ hUne ⟨hq0, hF0⟩
      have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have hq1 : eval q (T.biUnion S) = 1 := (h01 _).resolve_left hqne
      rw [hq1, ite_eq_right hT]
  have hsplit : ∀ T : Finset (Fin (a + 1)),
      (if T = ∅ then (0 : ZMod 2) else 1) =
        1 - if T = ∅ then 1 else 0 := by
    intro T
    by_cases hT : T = ∅ <;> simp [hT]
  have hcard : ((univ : Finset (Fin (a + 1))).powerset.card : ZMod 2) = 0 := by
    rw [card_powerset, card_univ, Fintype.card_fin]
    exact two_pow_pos_eq_zero_zmod2 (Nat.succ_le_succ (Nat.zero_le a))
  have hdelta :
      ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset,
        (if T = ∅ then (1 : ZMod 2) else 0) = 1 := by
    rw [sum_ite_eq' _ ∅ (fun _ => (1 : ZMod 2))]
    simp
  have hsum1 :
      ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset,
        eval q (T.biUnion S) = 1 := by
    have hrew :
        ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset, eval q (T.biUnion S) =
          ∑ T ∈ (univ : Finset (Fin (a + 1))).powerset,
            (1 - if T = ∅ then (1 : ZMod 2) else 0) := by
      refine sum_congr rfl ?_
      intro T _
      rw [hone T, hsplit T]
    rw [hrew, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hcard, hdelta]
    decide
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

/-! ## Quadratic-inner form `Q₁² + Q₂²` -/

/-- Coefficients of the square of a coefficient function, by Cauchy product
on monomials. -/
def sqCoeff {R : Type} [Mul R] [AddCommMonoid R] {ι : Type} [DecidableEq ι]
    (c : Finset ι → R) (s : Finset ι) : R :=
  ∑ u ∈ s.powerset, ∑ v ∈ s.powerset, if u ∪ v = s then c u * c v else 0

lemma eval_sqCoeff {R : Type} [CommRing R] {ι : Type} [DecidableEq ι]
    (c : Finset ι → R) (V : Finset ι) :
    ∑ s ∈ V.powerset, sqCoeff c s =
      (∑ u ∈ V.powerset, c u) * (∑ v ∈ V.powerset, c v) := by
  classical
  unfold sqCoeff
  have hmain :
      ∑ s ∈ V.powerset, ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
          (if u ∪ v = s then c u * c v else 0) =
        ∑ u ∈ V.powerset, ∑ v ∈ V.powerset, c u * c v := by
    rw [← sum_product',
      ← sum_fiberwise_of_maps_to
        (g := fun p : Finset ι × Finset ι => p.1 ∪ p.2)
        (s := V.powerset ×ˢ V.powerset) (t := V.powerset)
        (f := fun p => c p.1 * c p.2) ?_]
    · apply sum_congr rfl
      intro s hs
      rw [mem_powerset] at hs
      rw [sum_filter]
      trans ∑ u ∈ V.powerset, ∑ v ∈ s.powerset,
          (if u ∪ v = s then c u * c v else 0)
      · apply sum_subset (powerset_mono.mpr hs)
        intro u _ hu
        have hu' : ¬ u ⊆ s := fun h => hu (mem_powerset.mpr h)
        apply sum_eq_zero
        intro v _
        by_cases huv : u ∪ v = s
        · exact absurd (huv ▸ subset_union_left) hu'
        · simp [huv]
      · trans ∑ u ∈ V.powerset, ∑ v ∈ V.powerset,
            (if u ∪ v = s then c u * c v else 0)
        · apply sum_congr rfl
          intro u _
          apply sum_subset (powerset_mono.mpr hs)
          intro v _ hv
          have hv' : ¬ v ⊆ s := fun h => hv (mem_powerset.mpr h)
          by_cases huv : u ∪ v = s
          · exact absurd (huv ▸ subset_union_right) hv'
          · simp [huv]
        · exact (sum_product' (s := V.powerset) (t := V.powerset)
            (f := fun u v => if u ∪ v = s then c u * c v else 0)).symm
    · intro p hp
      rw [mem_product, mem_powerset, mem_powerset] at hp
      rw [mem_powerset]
      exact union_subset hp.1 hp.2
  rw [hmain, sum_mul_sum]

lemma sqCoeff_eq_zero_of_card {ι : Type} [DecidableEq ι]
    (Q : Poly (ZMod 3) ι 2) {s : Finset ι} (hs : s.card = 0 ∨ 4 < s.card) :
    sqCoeff Q.coeff s = 0 := by
  unfold sqCoeff
  apply sum_eq_zero
  intro u _
  apply sum_eq_zero
  intro v _
  by_cases huv : u ∪ v = s
  · rcases hs with h0 | h4
    · have hs0 : s = ∅ := card_eq_zero.mp h0
      have hu : u = ∅ := by
        have : u ⊆ s := huv ▸ subset_union_left
        simpa [hs0] using this
      have hv : v = ∅ := by
        have : v ⊆ s := huv ▸ subset_union_right
        simpa [hs0] using this
      simp [hu, hv, Q.coeff_eq_zero ∅ (Or.inl rfl)]
    · by_cases hud : 2 < u.card
      · simp [huv, Q.coeff_eq_zero u (Or.inr hud)]
      · have hvd : 2 < v.card := by
          by_contra hvd
          have hle : s.card ≤ u.card + v.card := by
            rw [← huv]
            exact card_union_le u v
          omega
        simp [huv, Q.coeff_eq_zero v (Or.inr hvd)]
  · simp [huv]

/-- The degree-`4` multilinear polynomial evaluating to
`(eval Q₁ V)² + (eval Q₂ V)²`. -/
def quadNormPoly {ι : Type} [DecidableEq ι]
    (Q1 Q2 : Poly (ZMod 3) ι 2) : Poly (ZMod 3) ι 4 where
  coeff s := sqCoeff Q1.coeff s + sqCoeff Q2.coeff s
  coeff_eq_zero := by
    intro s hs
    have h1 := sqCoeff_eq_zero_of_card Q1 hs
    have h2 := sqCoeff_eq_zero_of_card Q2 hs
    simp [h1, h2]

lemma eval_quadNormPoly {ι : Type} [DecidableEq ι]
    (Q1 Q2 : Poly (ZMod 3) ι 2) (V : Finset ι) :
    eval (quadNormPoly Q1 Q2) V = (eval Q1 V) ^ 2 + (eval Q2 V) ^ 2 := by
  unfold eval quadNormPoly
  rw [sum_add_distrib, eval_sqCoeff, eval_sqCoeff]
  ring

lemma quadNormPoly_eq_zero_of_zeros {ι : Type} [DecidableEq ι]
    (Q1 Q2 : Poly (ZMod 3) ι 2) {V : Finset ι}
    (h1 : eval Q1 V = 0) (h2 : eval Q2 V = 0) :
    eval (quadNormPoly Q1 Q2) V = 0 := by
  simp [eval_quadNormPoly, h1, h2]

/-! ## Isotropic block-cube obstruction -/

/-- Simultaneous isotropy of a block family for two quadrics. -/
def SimultaneouslyIsotropic {ι : Type} [DecidableEq ι] {k : ℕ}
    (Q1 Q2 : Poly (ZMod 3) ι 2) (S : Fin k → Finset ι) : Prop :=
  (∀ i, eval Q1 (S i) = 0 ∧ eval Q2 (S i) = 0) ∧
    ∀ i j, i ≠ j →
      crossTerm Q1 (S i) (S j) = 0 ∧ crossTerm Q2 (S i) (S j) = 0

/-- **Isotropic block-cube obstruction.** If `F` vanishes whenever `Q₁` and
`Q₂` vanish, and `a + 1` pairwise disjoint nonempty blocks are simultaneously
isotropic for `Q₁` and `Q₂`, then no degree-`≤ a` binary polynomial forms a
weak-OR pair with `F`. -/
theorem quadNorm_no_weakORPair_of_isotropic_blocks
    {ι : Type} [DecidableEq ι] {a b : ℕ}
    (Q1 Q2 : Poly (ZMod 3) ι 2) (F : Poly (ZMod 3) ι b)
    (hF : ∀ V, eval Q1 V = 0 → eval Q2 V = 0 → eval F V = 0)
    (S : Fin (a + 1) → Finset ι)
    (hne : ∀ i, (S i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hiso : SimultaneouslyIsotropic Q1 Q2 S)
    (q : Poly (ZMod 2) ι a) :
    ¬ WeakORPair q F := by
  have hQ1 : ∀ T : Finset (Fin (a + 1)), eval Q1 (T.biUnion S) = 0 :=
    eval_biUnion_eq_zero_of_isotropic Q1 S hdisj
      (fun i => (hiso.1 i).1) (fun i j hij => (hiso.2 i j hij).1)
  have hQ2 : ∀ T : Finset (Fin (a + 1)), eval Q2 (T.biUnion S) = 0 :=
    eval_biUnion_eq_zero_of_isotropic Q2 S hdisj
      (fun i => (hiso.1 i).2) (fun i j hij => (hiso.2 i j hij).2)
  refine no_weakORPair_of_zero_blockCube S hne hdisj F ?_ q
  intro T _
  exact hF _ (hQ1 T) (hQ2 T)

/-- Five simultaneously isotropic blocks kill `N₂(Q₁, Q₂)` against every
binary polynomial of degree `≤ 4`. -/
theorem quadNorm_no_weakORPair_of_five_isotropic_blocks
    {ι : Type} [DecidableEq ι]
    (Q1 Q2 : Poly (ZMod 3) ι 2)
    (S : Fin 5 → Finset ι)
    (hne : ∀ i, (S i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hiso : SimultaneouslyIsotropic Q1 Q2 S)
    (q : Poly (ZMod 2) ι 4) :
    ¬ WeakORPair q (quadNormPoly Q1 Q2) :=
  quadNorm_no_weakORPair_of_isotropic_blocks Q1 Q2 (quadNormPoly Q1 Q2)
    (fun _ h1 h2 => quadNormPoly_eq_zero_of_zeros Q1 Q2 h1 h2)
    S hne hdisj hiso q

/-! ## Geometry of `(ZMod 3)²` -/

abbrev Vec2 := Fin 2 → ZMod 3

set_option maxRecDepth 10000

lemma five_nonzero_has_opposite :
    ∀ s : Finset Vec2, 5 ≤ s.card → (∀ v ∈ s, v ≠ 0) →
      ∃ v ∈ s, ∃ w ∈ s, v ≠ w ∧ v + w = 0 := by
  decide

/-- Boolean form of the four-point zero-sum check, so `decide` can run over
the finite type `Vec2`. -/
def fourSumOK (a b c d : Vec2) : Bool :=
  decide ¬ (a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    a + b ≠ 0 ∧ a + c ≠ 0 ∧ a + d ≠ 0 ∧
    b + c ≠ 0 ∧ b + d ≠ 0 ∧ c + d ≠ 0) ||
  decide (a + b + c = 0 ∨ a + b + d = 0 ∨ a + c + d = 0 ∨ b + c + d = 0)

lemma fourSumOK_true : ∀ a b c d : Vec2, fourSumOK a b c d = true := by
  decide

lemma four_opposite_free_has_three_sum
    (a b c d : Vec2)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hab0 : a + b ≠ 0) (hac0 : a + c ≠ 0) (had0 : a + d ≠ 0)
    (hbc0 : b + c ≠ 0) (hbd0 : b + d ≠ 0) (hcd0 : c + d ≠ 0) :
    a + b + c = 0 ∨ a + b + d = 0 ∨ a + c + d = 0 ∨ b + c + d = 0 := by
  have hok := fourSumOK_true a b c d
  simp only [fourSumOK, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with hbad | hsum
  · exact (hbad ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      hab0, hac0, had0, hbc0, hbd0, hcd0⟩).elim
  · exact hsum

/-! ## Zero-sum extraction in `(ZMod 3)²` -/

def IsZeroSum {N : ℕ} (H : Fin N → Vec2) (S : Finset (Fin N)) : Prop :=
  S.Nonempty ∧ ∑ i ∈ S, H i = 0

lemma exists_zerosum_in {N : ℕ} (H : Fin N → Vec2) {T : Finset (Fin N)}
    (hT : 5 ≤ T.card) :
    ∃ S ⊆ T, IsZeroSum H S ∧ S.card ≤ 5 := by
  obtain ⟨S, hS, hne, hcard, hsum⟩ :=
    NormFormCap.exists_zerosum_subset (d := 2) H (by simpa using hT)
  exact ⟨S, hS, ⟨hne, hsum⟩, hcard⟩

lemma exists_two_zerosums_in {N : ℕ} (H : Fin N → Vec2) {T : Finset (Fin N)}
    (hT : 10 ≤ T.card) :
    ∃ A B : Finset (Fin N),
      A ⊆ T ∧ B ⊆ T ∧ IsZeroSum H A ∧ IsZeroSum H B ∧ Disjoint A B := by
  obtain ⟨A, hAT, hA, hAcard⟩ := exists_zerosum_in H (by omega : 5 ≤ T.card)
  let T' := T \ A
  have hT'card : T'.card = T.card - A.card := card_sdiff_of_subset hAT
  have hT' : 5 ≤ T'.card := by omega
  obtain ⟨B, hBT', hB, _⟩ := exists_zerosum_in H hT'
  refine ⟨A, B, hAT, hBT'.trans sdiff_subset, hA, hB, ?_⟩
  exact disjoint_sdiff_self_right.mono_right hBT'

lemma image_card_le_four_of_opposite_free {N : ℕ} (H : Fin N → Vec2)
    {T : Finset (Fin N)}
    (hnz : ∀ i ∈ T, H i ≠ 0)
    (hopp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → H i + H j ≠ 0) :
    (T.image H).card ≤ 4 := by
  by_contra hlt
  have h5 : 5 ≤ (T.image H).card := by omega
  have hnz' : ∀ v ∈ T.image H, v ≠ 0 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact hnz i hi
  obtain ⟨v, hv, w, hw, hvw, hsum⟩ := five_nonzero_has_opposite _ h5 hnz'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
  have hij : i ≠ j := fun h => hvw (h ▸ rfl)
  exact hopp i hi j hj hij hsum

lemma card_eq_sum_fiber {N : ℕ} (H : Fin N → Vec2) (T : Finset (Fin N)) :
    T.card = ∑ v ∈ T.image H, (T.filter (fun i => H i = v)).card :=
  card_eq_sum_card_fiberwise (s := T) (t := T.image H) (f := H)
    fun _ hi => mem_image_of_mem H hi

lemma exists_fiber_card_ge_three {N : ℕ} (H : Fin N → Vec2)
    {T : Finset (Fin N)} (hgt : 2 * (T.image H).card < T.card) :
    ∃ v : Vec2, 3 ≤ (T.filter (fun i => H i = v)).card := by
  by_contra h
  push Not at h
  have hle : T.card ≤ 2 * (T.image H).card := by
    rw [card_eq_sum_fiber H T]
    have : ∑ v ∈ T.image H, (T.filter (fun i => H i = v)).card ≤
        ∑ _v ∈ T.image H, 2 :=
      sum_le_sum fun v _ => Nat.lt_succ_iff.mp (h v)
    simpa [sum_const, mul_comm] using this
  omega

lemma sum_eq_card_nsmul {N : ℕ} {H : Fin N → Vec2} {S : Finset (Fin N)}
    {v : Vec2} (hv : ∀ i ∈ S, H i = v) :
    ∑ i ∈ S, H i = S.card • v := by
  rw [sum_congr rfl hv, sum_const]

lemma three_nsmul_eq_zero (v : Vec2) : (3 : ℕ) • v = 0 := by
  ext i
  have h3 : (3 : ZMod 3) = 0 := by decide
  simp [Pi.smul_apply, nsmul_eq_mul, h3]

lemma exists_triple_same {N : ℕ} (H : Fin N → Vec2) {T : Finset (Fin N)}
    (h3 : ∃ v : Vec2, 3 ≤ (T.filter (fun i => H i = v)).card) :
    ∃ S ⊆ T, IsZeroSum H S ∧ S.card = 3 := by
  obtain ⟨v, hv⟩ := h3
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hv
  have hST : S ⊆ T := hSsub.trans (filter_subset _ _)
  have hval : ∀ i ∈ S, H i = v := fun i hi => (mem_filter.mp (hSsub hi)).2
  refine ⟨S, hST, ⟨?_, ?_⟩, hScard⟩
  · exact card_pos.mp (by omega)
  · rw [sum_eq_card_nsmul hval, hScard, three_nsmul_eq_zero]

lemma exists_four_distinct_mem {α : Type} [DecidableEq α] {s : Finset α}
    (h : s.card = 4) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have hbcard : 0 < (s.erase a).card := by
    rw [card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := card_pos.mp hbcard
  have hccard : 0 < ((s.erase a).erase b).card := by
    rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := card_pos.mp hccard
  have hdcard : 0 < (((s.erase a).erase b).erase c).card := by
    rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha]; omega
  obtain ⟨d, hd⟩ := card_pos.mp hdcard
  refine ⟨a, ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase (mem_of_mem_erase hc),
    d, mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd)), ?_⟩
  refine ⟨(ne_of_mem_erase hb).symm, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ne_of_mem_erase (mem_of_mem_erase hc)).symm
  · exact (ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hd))).symm
  · exact (ne_of_mem_erase hc).symm
  · exact (ne_of_mem_erase (mem_of_mem_erase hd)).symm
  · exact (ne_of_mem_erase hd).symm

lemma exists_three_sum_zero_of_four_values {N : ℕ} (H : Fin N → Vec2)
    {T : Finset (Fin N)}
    (hnz : ∀ i ∈ T, H i ≠ 0)
    (hopp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → H i + H j ≠ 0)
    (himg : (T.image H).card = 4) :
    ∃ S ⊆ T, IsZeroSum H S ∧ S.card = 3 := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_four_distinct_mem himg
  have hnz' : ∀ v ∈ T.image H, v ≠ 0 := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact hnz i hi
  have hopp' : ∀ x ∈ T.image H, ∀ y ∈ T.image H, x ≠ y → x + y ≠ 0 := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact hopp i hi j hj (fun h => hxy (h ▸ rfl))
  have hsum := four_opposite_free_has_three_sum a b c d
    (hnz' a ha) (hnz' b hb) (hnz' c hc) (hnz' d hd)
    hab hac had hbc hbd hcd
    (hopp' a ha b hb hab) (hopp' a ha c hc hac) (hopp' a ha d hd had)
    (hopp' b hb c hc hbc) (hopp' b hb d hd hbd) (hopp' c hc d hd hcd)
  have pick3 (x y z : Vec2) (hx : x ∈ T.image H) (hy : y ∈ T.image H)
      (hz : z ∈ T.image H) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hxyz : x + y + z = 0) :
      ∃ S ⊆ T, IsZeroSum H S ∧ S.card = 3 := by
    obtain ⟨i, hiT, hi⟩ := mem_image.mp hx
    obtain ⟨j, hjT, hj⟩ := mem_image.mp hy
    obtain ⟨k, hkT, hk⟩ := mem_image.mp hz
    have hij : i ≠ j := fun h => hxy (hi ▸ hj ▸ congrArg H h)
    have hik : i ≠ k := fun h => hxz (hi ▸ hk ▸ congrArg H h)
    have hjk : j ≠ k := fun h => hyz (hj ▸ hk ▸ congrArg H h)
    have hi_jk : i ∉ ({j, k} : Finset (Fin N)) := by simp [hij, hik]
    have hj_k : j ∉ ({k} : Finset (Fin N)) := by simp [hjk]
    refine ⟨{i, j, k}, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hiT
      · exact hjT
      · exact hkT
    · exact ⟨i, by simp⟩
    · have hsumS : ∑ t ∈ ({i, j, k} : Finset (Fin N)), H t = H i + H j + H k := by
        rw [sum_insert hi_jk, sum_insert hj_k, sum_singleton]
        ring
      rw [hsumS, hi, hj, hk, hxyz]
    · rw [card_insert_of_notMem hi_jk, card_insert_of_notMem hj_k, card_singleton]
  rcases hsum with h | h | h | h
  · exact pick3 a b c ha hb hc hab hac hbc h
  · exact pick3 a b d ha hb hd hab had hbd h
  · exact pick3 a c d ha hc hd hac had hcd h
  · exact pick3 b c d hb hc hd hbc hbd hcd h

lemma exists_small_zerosum_of_opposite_free {N : ℕ} (H : Fin N → Vec2)
    {T : Finset (Fin N)} (hcard : 8 ≤ T.card)
    (hnz : ∀ i ∈ T, H i ≠ 0)
    (hopp : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → H i + H j ≠ 0) :
    ∃ S ⊆ T, IsZeroSum H S ∧ S.card = 3 := by
  have himg := image_card_le_four_of_opposite_free H hnz hopp
  by_cases h3 : ∃ v : Vec2, 3 ≤ (T.filter (fun i => H i = v)).card
  · exact exists_triple_same H h3
  · have hle : T.card ≤ 2 * (T.image H).card := by
      rw [card_eq_sum_fiber H T]
      have hfib : ∀ v ∈ T.image H, (T.filter (fun i => H i = v)).card ≤ 2 := by
        intro v _
        exact Nat.lt_succ_iff.mp (Nat.not_le.mp (fun hv => h3 ⟨v, hv⟩))
      have : ∑ v ∈ T.image H, (T.filter (fun i => H i = v)).card ≤
          ∑ _v ∈ T.image H, 2 :=
        sum_le_sum hfib
      simpa [sum_const, mul_comm] using this
    have himg4 : (T.image H).card = 4 := by omega
    exact exists_three_sum_zero_of_four_values H hnz hopp himg4

lemma exists_zerosum_singleton_of_zero {N : ℕ} {H : Fin N → Vec2}
    {T : Finset (Fin N)} {i : Fin N} (hi : i ∈ T) (h0 : H i = 0) :
    ∃ S ⊆ T, IsZeroSum H S ∧ S.card = 1 := by
  refine ⟨{i}, by simpa using hi, ⟨singleton_nonempty i, ?_⟩, card_singleton i⟩
  simp [h0]

lemma exists_zerosum_pair_of_opposite {N : ℕ} {H : Fin N → Vec2}
    {T : Finset (Fin N)} {i j : Fin N}
    (hi : i ∈ T) (hj : j ∈ T) (hij : i ≠ j) (hsum : H i + H j = 0) :
    ∃ S ⊆ T, IsZeroSum H S ∧ S.card = 2 := by
  refine ⟨{i, j}, ?_, ⟨?_, ?_⟩, card_pair hij⟩
  · intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hi
    · exact hj
  · exact ⟨i, by simp⟩
  · simp [sum_pair hij, hsum]

lemma three_blocks {N : ℕ} {H : Fin N → Vec2}
    (A B C : Finset (Fin N))
    (hA : IsZeroSum H A) (hB : IsZeroSum H B) (hC : IsZeroSum H C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∃ S : Fin 3 → Finset (Fin N),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, ∑ t ∈ S i, H t = 0) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  refine ⟨fun i => if i.1 = 0 then A else if i.1 = 1 then B else C, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hA.1, hB.1, hC.1]
  · intro i
    fin_cases i <;> simp [hA.2, hB.2, hC.2]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]

/-- Every sequence of `11` vectors in `(ZMod 3)²` contains three pairwise
disjoint nonempty zero-sum subsequences. This is `D₃((ZMod 3)²) = 11`. -/
theorem exists_three_disjoint_zerosums_zmod3_sq (H : Fin 11 → Vec2) :
    ∃ S : Fin 3 → Finset (Fin 11),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, ∑ t ∈ S i, H t = 0) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  classical
  let U : Finset (Fin 11) := univ
  have hU : U.card = 11 := by simp [U]
  by_cases h0 : ∃ i, H i = 0
  · obtain ⟨i, hi0⟩ := h0
    obtain ⟨A, hAU, hA, hAcard⟩ :=
      exists_zerosum_singleton_of_zero (mem_univ i) hi0
    let R := U \ A
    have hRcard : R.card = 10 := by
      rw [card_sdiff_of_subset hAU, hU, hAcard]
    obtain ⟨B, C, hBR, hCR, hB, hC, hBC⟩ :=
      exists_two_zerosums_in H (by omega : 10 ≤ R.card)
    have hAB : Disjoint A B := disjoint_sdiff_self_right.mono_right hBR
    have hAC : Disjoint A C := disjoint_sdiff_self_right.mono_right hCR
    exact three_blocks A B C hA hB hC hAB hAC hBC
  · have hnz : ∀ i, H i ≠ 0 := fun i hi => h0 ⟨i, hi⟩
    by_cases hopp : ∃ i j, i ≠ j ∧ H i + H j = 0
    · obtain ⟨i, j, hij, hsum⟩ := hopp
      obtain ⟨A, hAU, hA, hAcard⟩ :=
        exists_zerosum_pair_of_opposite (mem_univ i) (mem_univ j) hij hsum
      let R := U \ A
      have hRcard : R.card = 9 := by
        rw [card_sdiff_of_subset hAU, hU, hAcard]
      have hRnz : ∀ t ∈ R, H t ≠ 0 := fun t _ => hnz t
      by_cases hoppR : ∃ x ∈ R, ∃ y ∈ R, x ≠ y ∧ H x + H y = 0
      · obtain ⟨x, hx, y, hy, hxy, hxy0⟩ := hoppR
        obtain ⟨B, hBR, hB, hBcard⟩ :=
          exists_zerosum_pair_of_opposite hx hy hxy hxy0
        let R' := R \ B
        have hR'card : R'.card = 7 := by
          rw [card_sdiff_of_subset hBR, hRcard, hBcard]
        obtain ⟨C, hCR', hC, _⟩ := exists_zerosum_in H (by omega : 5 ≤ R'.card)
        have hAB : Disjoint A B := disjoint_sdiff_self_right.mono_right hBR
        have hAC : Disjoint A C :=
          disjoint_sdiff_self_right.mono_right (hCR'.trans sdiff_subset)
        have hBC : Disjoint B C := disjoint_sdiff_self_right.mono_right hCR'
        exact three_blocks A B C hA hB hC hAB hAC hBC
      · have hoppR' : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → H x + H y ≠ 0 := by
          intro x hx y hy hxy hxy0
          exact hoppR ⟨x, hx, y, hy, hxy, hxy0⟩
        obtain ⟨B, hBR, hB, hBcard⟩ :=
          exists_small_zerosum_of_opposite_free H (by omega : 8 ≤ R.card)
            hRnz hoppR'
        let R' := R \ B
        have hR'card : R'.card = 6 := by
          rw [card_sdiff_of_subset hBR, hRcard, hBcard]
        obtain ⟨C, hCR', hC, _⟩ := exists_zerosum_in H (by omega : 5 ≤ R'.card)
        have hAB : Disjoint A B := disjoint_sdiff_self_right.mono_right hBR
        have hAC : Disjoint A C :=
          disjoint_sdiff_self_right.mono_right (hCR'.trans sdiff_subset)
        have hBC : Disjoint B C := disjoint_sdiff_self_right.mono_right hCR'
        exact three_blocks A B C hA hB hC hAB hAC hBC
    · have hoppU : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → H i + H j ≠ 0 := by
        intro i _ j _ hij hsum
        exact hopp ⟨i, j, hij, hsum⟩
      have hnzU : ∀ i ∈ U, H i ≠ 0 := fun i _ => hnz i
      obtain ⟨A, hAU, hA, hAcard⟩ :=
        exists_small_zerosum_of_opposite_free H (by omega : 8 ≤ U.card) hnzU hoppU
      let R := U \ A
      have hRcard : R.card = 8 := by
        rw [card_sdiff_of_subset hAU, hU, hAcard]
      have hRnz : ∀ t ∈ R, H t ≠ 0 := fun t _ => hnz t
      have hoppR : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → H x + H y ≠ 0 :=
        fun x hx y hy hxy => hoppU x (sdiff_subset hx) y (sdiff_subset hy) hxy
      obtain ⟨B, hBR, hB, hBcard⟩ :=
        exists_small_zerosum_of_opposite_free H (by omega : 8 ≤ R.card) hRnz hoppR
      let R' := R \ B
      have hR'card : R'.card = 5 := by
        rw [card_sdiff_of_subset hBR, hRcard, hBcard]
      obtain ⟨C, hCR', hC, _⟩ := exists_zerosum_in H (by omega : 5 ≤ R'.card)
      have hAB : Disjoint A B := disjoint_sdiff_self_right.mono_right hBR
      have hAC : Disjoint A C :=
        disjoint_sdiff_self_right.mono_right (hCR'.trans sdiff_subset)
      have hBC : Disjoint B C := disjoint_sdiff_self_right.mono_right hCR'
      exact three_blocks A B C hA hB hC hAB hAC hBC

lemma isZeroSum_image {N M : ℕ} {e : Fin M ↪ Fin N} {H : Fin N → Vec2}
    {S : Finset (Fin M)}
    (hS : IsZeroSum (fun i => H (e i)) S) :
    IsZeroSum H (S.image e) := by
  refine ⟨hS.1.image _, ?_⟩
  have hinj : Set.InjOn e S := fun i _ j _ hij => e.injective hij
  rw [sum_image hinj]
  exact hS.2

lemma disjoint_image_emb {α β : Type} [DecidableEq α] [DecidableEq β]
    {e : α ↪ β} {A B : Finset α} (h : Disjoint A B) :
    Disjoint (A.image e) (B.image e) := by
  refine disjoint_left.mpr ?_
  intro x hxA hxB
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hxA
  obtain ⟨j, hj, hij⟩ := mem_image.mp hxB
  have : i = j := e.injective hij.symm
  exact disjoint_left.mp h hi (this ▸ hj)

/-- If `N ≥ 11`, the columns of a `2 × N` ternary matrix contain three
pairwise disjoint nonempty zero-sum subsets. -/
theorem exists_three_disjoint_zerosums_of_eleven_le {N : ℕ} (hN : 11 ≤ N)
    (H : Fin N → Vec2) :
    ∃ S : Fin 3 → Finset (Fin N),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, ∑ t ∈ S i, H t = 0) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  let e : Fin 11 ↪ Fin N := Fin.castLEEmb hN
  obtain ⟨S, hne, hsum, hdisj⟩ :=
    exists_three_disjoint_zerosums_zmod3_sq (fun i => H (e i))
  refine ⟨fun i => (S i).image e, ?_, ?_, ?_⟩
  · intro i
    exact (hne i).image _
  · intro i
    exact (isZeroSum_image ⟨hne i, hsum i⟩).2
  · intro i j hij
    exact disjoint_image_emb (hdisj i j hij)

lemma sum_biUnion_eq_zero_d2 {N : ℕ} {H : Fin N → Vec2}
    {S : Fin 3 → Finset (Fin N)}
    (hsum : ∀ j, ∑ t ∈ S j, H t = 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (J : Finset (Fin 3)) :
    ∑ t ∈ J.biUnion S, H t = 0 :=
  NormFormCap.sum_biUnion_eq_zero (d := 2) hsum hdisj J

lemma sum_image_equiv {ι : Type} [DecidableEq ι] {N : ℕ}
    (e : ι ≃ Fin N) (H : ι → Fin 2 → ZMod 3) (V : Finset (Fin N)) :
    ∑ i ∈ V, H (e.symm i) = ∑ x ∈ V.image e.symm, H x := by
  have hinj : Set.InjOn e.symm V := fun i _ j _ hij => e.symm.injective hij
  rw [sum_image hinj]

/-- **Sharp `d = 2` linear norm-form cap on `Fin N`.** Any degree-`2` weak-OR
pair whose ternary partner vanishes exactly on the zero-sum subsets of a
`2 × N` matrix over `ZMod 3` has `N ≤ 10`. -/
theorem normForm_weakOR_fin_card_le_d2_sharp {N : ℕ}
    (H : Fin N → Fin 2 → ZMod 3)
    (q : Poly (ZMod 2) (Fin N) 2) (F : Poly (ZMod 3) (Fin N) 2)
    (hpair : WeakORPair q F)
    (hnorm : NormFormCap.IsNormFormPartner H F) :
    N ≤ 10 := by
  by_contra hle
  have hN : 11 ≤ N := by omega
  obtain ⟨S, hne, hsum, hdisj⟩ := exists_three_disjoint_zerosums_of_eleven_le hN H
  have hb : ∀ J : Finset (Fin 3), J.Nonempty → eval F (J.biUnion S) = 0 := by
    intro J _
    exact (hnorm _).mpr (sum_biUnion_eq_zero_d2 hsum hdisj J)
  exact NormFormCap.no_weakORPair_of_disjoint_zerosums S hne hdisj q F hb hpair

/-- **Sharp `d = 2` linear norm-form cap.** Any linear norm-form weak-OR pair
on a finite ground set `ι` has `Fintype.card ι ≤ 10`. Combined with
`twoBlock_witness_ten`, the exact ceiling is `10`. -/
theorem normForm_weakOR_card_le_d2_sharp
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ι → Fin 2 → ZMod 3)
    (q : Poly (ZMod 2) ι 2) (F : Poly (ZMod 3) ι 2)
    (hpair : WeakORPair q F)
    (hnorm : ∀ V : Finset ι, eval F V = 0 ↔ ∑ i ∈ V, H i = 0) :
    Fintype.card ι ≤ 10 := by
  by_contra hle
  have hcard : 11 ≤ Fintype.card ι := by omega
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let H' : Fin (Fintype.card ι) → Fin 2 → ZMod 3 := fun i => H (e.symm i)
  obtain ⟨S, hne, hsum, hdisj⟩ :=
    exists_three_disjoint_zerosums_of_eleven_le hcard H'
  let Sι : Fin 3 → Finset ι := fun i => (S i).image e.symm
  have hneι : ∀ i, (Sι i).Nonempty := fun i => (hne i).image _
  have hdisjι : ∀ i j, i ≠ j → Disjoint (Sι i) (Sι j) := by
    intro i j hij
    exact disjoint_image_emb (e := e.symm.toEmbedding) (hdisj i j hij)
  have hsumι : ∀ i, ∑ x ∈ Sι i, H x = 0 := by
    intro i
    rw [← sum_image_equiv e H (S i)]
    exact hsum i
  have hb : ∀ J : Finset (Fin 3), J.Nonempty → eval F (J.biUnion Sι) = 0 := by
    intro J _
    refine (hnorm _).mpr ?_
    have hpairJ : (J : Set (Fin 3)).PairwiseDisjoint Sι := by
      intro i _ j _ hij
      exact hdisjι i j hij
    rw [sum_biUnion hpairJ]
    exact sum_eq_zero fun j _ => hsumι j
  exact no_weakORPair_of_zero_blockCube Sι hneι hdisjι F hb q hpair

/-- **`N = 11` is impossible** for every `2 × 11` ternary matrix. -/
theorem no_normForm_weakOR_d2_N11
    (H : Fin 11 → Fin 2 → ZMod 3)
    (q : Poly (ZMod 2) (Fin 11) 2) (F : Poly (ZMod 3) (Fin 11) 2)
    (hnorm : NormFormCap.IsNormFormPartner H F) :
    ¬ WeakORPair q F := by
  intro hpair
  have h := normForm_weakOR_fin_card_le_d2_sharp H q F hpair hnorm
  omega

end QuadraticNormCap
end Mod6Statements

