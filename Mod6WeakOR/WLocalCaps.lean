import Mod6WeakOR.CutWeakOR
import Mod6WeakOR.CodeWeightLower

/-!
# Greedy-block caps for `w`-local column codes mod `2^k·3^r`

A `w`-local column code on `Fin N` has columns `T c` with `|T c| ≤ w`. Its
weight at `V` is the number of columns meeting `V` in an odd number of points
(`colWeight`). Suppose no nonempty `V` has weight `≡ 0 (mod M)`, where
`M = 2^k·3^r`.

**Block lemma.** On unions of disjoint blocks `B_s`, the weight is again a
`w`-local column code in the block indicator: the column `c` becomes
`{s : |T c ∩ B_s| odd}` (`colWeight_blockCols`, `blockCols_card_le`).

**Step identity** (`weight_step`). If `U = ⋃_{s∈Z} B_s` and `V` is disjoint
from it, then over the integers
`wt(U ∪ V) = wt(U) + ∑_{Σ ⊆ Z} (-2)^{|Σ|}·W_Σ(V)`.
Here `W_Σ(V)` counts the columns that meet every block of `Σ` oddly and also
meet `V` oddly. On `V ⊆ R` it is a `(w - |Σ|)`-local code (`subCols_card_le`).

**Greedy blocks** (`greedy_blocks`). A new block `V` keeps `M' ∣ wt` on the
whole block cube if `M' ∣ 2^{|Σ|}·W_Σ(V)` for every `Σ` among the earlier
blocks. Each such condition is the zero set of a low-degree polynomial
(Lucas digits), so a suitable block exists inside any set of
`deg t + 1` fresh points.

* **Method B** (`colCode_card_lt_B`): build `2^k` blocks killing `3^r`; the
  `2`-power cap on the block cube then fails. Gives
  `N < ∑_{t<2^k} (degB w r t + 1)`.
* **Method A** (`colCode_card_lt_A`): build `w(3^r - 1) + 1` blocks killing
  `2^k`; the `3`-power cap on the block cube then fails.

**Consequences.**
* `colCode_poly_cap`: `N² < w^{2w}·M^{w+1}`, i.e. `N < w^w·M^{(w+1)/2}`. So
  for constant `w` every `w`-local code (in particular every graph cut) has
  `N ≤ poly(M)`.
* `colCode_two_sqrt_cap` and `cut_sqrt_cap` (`w = 2`, `k ≥ 1`):
  `N < M·s + 2M` for some `s` with `2s² ≤ M`, i.e. `N < M·√(M/2) + 2M`.
-/

open Finset

namespace Mod6Statements
namespace CutWeakOR

open CoupledEquiv

section WLocal

variable {N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ## Blocks -/

/-- The blocks `B 0, …, B (t-1)` are pairwise disjoint. -/
def PD (B : ℕ → Finset (Fin N)) (t : ℕ) : Prop :=
  ∀ s < t, ∀ s' < t, s ≠ s' → Disjoint (B s) (B s')

lemma PD.pairwise {B : ℕ → Finset (Fin N)} {t : ℕ} (h : PD B t) {Z : Finset ℕ}
    (hZ : Z ⊆ range t) (T : Finset (Fin N)) :
    (Z : Set ℕ).PairwiseDisjoint (fun s => T ∩ B s) := by
  intro s hs s' hs' hne
  exact Disjoint.mono inter_subset_right inter_subset_right
    (h s (mem_range.mp (hZ hs)) s' (mem_range.mp (hZ hs')) hne)

/-- `W_Σ(V)`: columns meeting every block of `Sg` oddly and `V` oddly. -/
def subW (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) (Sg : Finset ℕ)
    (V : Finset (Fin N)) : ℕ :=
  (univ.filter (fun c => (∀ s ∈ Sg, Odd (T c ∩ B s).card) ∧ Odd (T c ∩ V).card)).card

/-- The columns of `W_Σ`, cut down to the region `R`. -/
def subCols (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) (Sg : Finset ℕ)
    (R : Finset (Fin N)) (c : κ) : Finset (Fin N) :=
  if ∀ s ∈ Sg, Odd (T c ∩ B s).card then T c ∩ R else ∅

lemma subW_eq_colWeight (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N))
    (Sg : Finset ℕ) {R V : Finset (Fin N)} (hV : V ⊆ R) :
    subW T B Sg V = colWeight (subCols T B Sg R) V := by
  unfold subW colWeight
  congr 1
  apply filter_congr
  intro c _
  unfold subCols
  by_cases h : ∀ s ∈ Sg, Odd (T c ∩ B s).card
  · rw [if_pos h, inter_assoc, inter_eq_right.mpr hV]
    exact ⟨fun hc => hc.2, fun hc => ⟨h, hc⟩⟩
  · rw [if_neg h]
    simp [h]

lemma subCols_card_le (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) {t w : ℕ}
    (hPD : PD B t) {Sg : Finset ℕ} (hSg : Sg ⊆ range t) {R : Finset (Fin N)}
    (hR : ∀ s < t, Disjoint R (B s)) (c : κ) (hw : (T c).card ≤ w) :
    (subCols T B Sg R c).card ≤ w - Sg.card := by
  unfold subCols
  by_cases h : ∀ s ∈ Sg, Odd (T c ∩ B s).card
  · rw [if_pos h]
    have hdisj : Disjoint (T c ∩ R) (Sg.biUnion (fun s => T c ∩ B s)) := by
      rw [disjoint_biUnion_right]
      intro s hs
      exact Disjoint.mono inter_subset_right inter_subset_right
        (hR s (mem_range.mp (hSg hs)))
    have hcardU : (Sg.biUnion (fun s => T c ∩ B s)).card = ∑ s ∈ Sg, (T c ∩ B s).card :=
      card_biUnion (hPD.pairwise hSg (T c))
    have hge : Sg.card ≤ ∑ s ∈ Sg, (T c ∩ B s).card := by
      rw [card_eq_sum_ones]
      exact sum_le_sum (fun s hs => (h s hs).pos)
    have hsub : (T c ∩ R) ∪ Sg.biUnion (fun s => T c ∩ B s) ⊆ T c :=
      union_subset inter_subset_left (biUnion_subset.mpr (fun _ _ => inter_subset_left))
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hcardU] at hle
    omega
  · rw [if_neg h]
    simp

/-! ## The step identity -/

lemma bit_union (T U V : Finset (Fin N)) (h : Disjoint U V) :
    ((if Odd (T ∩ (U ∪ V)).card then 1 else 0 : ℤ))
      = (if Odd (T ∩ U).card then 1 else 0)
        + (-1) ^ (T ∩ U).card * (if Odd (T ∩ V).card then 1 else 0) := by
  have hc : (T ∩ (U ∪ V)).card = (T ∩ U).card + (T ∩ V).card := by
    rw [inter_union_distrib_left,
      card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right h)]
  rw [hc]
  rcases Nat.even_or_odd (T ∩ U).card with ha | ha <;>
    rcases Nat.even_or_odd (T ∩ V).card with hb | hb
  · rw [if_neg (Nat.not_odd_iff_even.mpr (ha.add hb)), if_neg (Nat.not_odd_iff_even.mpr ha),
      if_neg (Nat.not_odd_iff_even.mpr hb)]
    ring
  · rw [if_pos (ha.add_odd hb), if_neg (Nat.not_odd_iff_even.mpr ha), if_pos hb,
      ha.neg_one_pow]
    ring
  · rw [if_pos (ha.add_even hb), if_pos ha, if_neg (Nat.not_odd_iff_even.mpr hb)]
    ring
  · rw [if_neg (Nat.not_odd_iff_even.mpr (ha.add_odd hb)), if_pos ha, if_pos hb,
      ha.neg_one_pow]
    ring

lemma neg_one_pow_inter_biUnion (T : Finset (Fin N)) (B : ℕ → Finset (Fin N))
    (Z : Finset ℕ) (hZ : (Z : Set ℕ).PairwiseDisjoint (fun s => T ∩ B s)) :
    ((-1 : ℤ)) ^ (T ∩ Z.biUnion B).card
      = ∑ Sg ∈ Z.powerset,
          (-2 : ℤ) ^ Sg.card * (if ∀ s ∈ Sg, Odd (T ∩ B s).card then 1 else 0) := by
  rw [inter_biUnion, card_biUnion hZ, ← prod_pow_eq_pow_sum]
  have hfac : ∀ s ∈ Z, ((-1 : ℤ)) ^ (T ∩ B s).card
      = 1 + (-2) * (if Odd (T ∩ B s).card then 1 else 0) := by
    intro s _
    rcases Nat.even_or_odd (T ∩ B s).card with h | h
    · rw [h.neg_one_pow, if_neg (Nat.not_odd_iff_even.mpr h)]
      ring
    · rw [h.neg_one_pow, if_pos h]
      ring
  rw [prod_congr rfl hfac, prod_one_add]
  apply sum_congr rfl
  intro Sg _
  rw [prod_mul_distrib, prod_const, prod_boole]

/-- **Step identity.** Adding a block `V` disjoint from the earlier blocks
changes the weight of a union of earlier blocks by
`∑_{Σ ⊆ Z} (-2)^{|Σ|}·W_Σ(V)`. -/
lemma weight_step (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) {t : ℕ}
    (hPD : PD B t) {Z : Finset ℕ} (hZ : Z ⊆ range t) {V : Finset (Fin N)}
    (hV : ∀ s < t, Disjoint (B s) V) :
    (colWeight T (Z.biUnion B ∪ V) : ℤ)
      = colWeight T (Z.biUnion B)
        + ∑ Sg ∈ Z.powerset, (-2 : ℤ) ^ Sg.card * subW T B Sg V := by
  have hUV : Disjoint (Z.biUnion B) V := by
    rw [disjoint_biUnion_left]
    intro s hs
    exact hV s (mem_range.mp (hZ hs))
  unfold colWeight subW
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_congr rfl (fun c _ => bit_union (T c) _ _ hUV), sum_add_distrib]
  congr 1
  rw [sum_congr rfl (fun c _ => by
    rw [neg_one_pow_inter_biUnion (T c) B Z (hPD.pairwise hZ (T c)), sum_mul])]
  rw [sum_comm]
  apply sum_congr rfl
  intro Sg _
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases h1 : ∀ s ∈ Sg, Odd (T c ∩ B s).card <;>
    by_cases h2 : Odd (T c ∩ V).card <;> simp [h1, h2]

lemma dvd_weight_step (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) {t : ℕ}
    (hPD : PD B t) {Z : Finset ℕ} (hZ : Z ⊆ range t) {V : Finset (Fin N)}
    (hV : ∀ s < t, Disjoint (B s) V) {M' : ℕ}
    (h0 : M' ∣ colWeight T (Z.biUnion B))
    (hS : ∀ Sg ⊆ Z, M' ∣ 2 ^ Sg.card * subW T B Sg V) :
    M' ∣ colWeight T (Z.biUnion B ∪ V) := by
  rw [← Int.natCast_dvd_natCast, weight_step T B hPD hZ hV]
  apply dvd_add (Int.natCast_dvd_natCast.mpr h0)
  apply Finset.dvd_sum
  intro Sg hSg
  have h1 := Int.natCast_dvd_natCast.mpr (hS Sg (mem_powerset.mp hSg))
  push_cast at h1
  have heq : (-2 : ℤ) ^ Sg.card * (subW T B Sg V : ℤ)
      = (-1) ^ Sg.card * (2 ^ Sg.card * (subW T B Sg V : ℤ)) := by
    rw [show (-2 : ℤ) = -1 * 2 by norm_num, mul_pow]
    ring
  rw [heq]
  exact Dvd.dvd.mul_left h1 _

/-! ## Greedy construction of blocks -/

/-- **Greedy blocks.** If a good new block can always be found inside any
`deg t + 1` fresh points, then `∑_{t<m} (deg t + 1) ≤ N` points carry `m`
disjoint nonempty blocks on whose whole block cube `M' ∣ wt`. -/
theorem greedy_blocks (T : κ → Finset (Fin N)) (M' : ℕ) (deg : ℕ → ℕ)
    (step : ∀ (t : ℕ) (B : ℕ → Finset (Fin N)), PD B t → ∀ R' : Finset (Fin N),
      (∀ s < t, Disjoint (B s) R') → R'.card = deg t + 1 →
      ∃ V ⊆ R', V.Nonempty ∧ ∀ Sg ⊆ range t, M' ∣ 2 ^ Sg.card * subW T B Sg V) :
    ∀ m, ∑ t ∈ range m, (deg t + 1) ≤ N →
      ∃ B : ℕ → Finset (Fin N), PD B m ∧ (∀ s < m, (B s).Nonempty) ∧
        ((range m).biUnion B).card ≤ ∑ t ∈ range m, (deg t + 1) ∧
        ∀ Z ⊆ range m, M' ∣ colWeight T (Z.biUnion B) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => ∅, fun s hs => absurd hs (Nat.not_lt_zero s),
      fun s hs => absurd hs (Nat.not_lt_zero s), by simp, ?_⟩
    intro Z hZ
    have hZe : Z = ∅ := by simpa using hZ
    subst hZe
    simp [colWeight_empty]
  | succ m ih =>
    intro hN
    rw [sum_range_succ] at hN
    obtain ⟨B, hPD, hne, hcard, hkill⟩ := ih (by omega)
    set Used := (range m).biUnion B with hUsed
    have hRcard : deg m + 1 ≤ (univ \ Used).card := by
      rw [card_univ_diff, Fintype.card_fin]
      omega
    obtain ⟨R', hR'sub, hR'card⟩ := exists_subset_card_eq hRcard
    have hR'disj : ∀ s < m, Disjoint (B s) R' := by
      intro s hs
      apply Disjoint.mono_right hR'sub
      exact (disjoint_sdiff (s := Used) (t := univ)).mono_left
        (subset_biUnion_of_mem B (mem_range.mpr hs))
    obtain ⟨V, hVsub, hVne, hVdiv⟩ := step m B hPD R' hR'disj hR'card
    have hVdisj : ∀ s < m, Disjoint (B s) V := fun s hs => (hR'disj s hs).mono_right hVsub
    refine ⟨fun s => if s = m then V else B s, ?_, ?_, ?_, ?_⟩
    · intro s hs s' hs' hss'
      by_cases h1 : s = m
      · subst h1
        have h2 : s' ≠ s := fun h => hss' h.symm
        simp only [if_pos rfl, if_neg h2]
        exact (hVdisj s' (by omega)).symm
      · by_cases h2 : s' = m
        · subst h2
          simp only [if_neg h1, if_pos rfl]
          exact hVdisj s (by omega)
        · simp only [if_neg h1, if_neg h2]
          exact hPD s (by omega) s' (by omega) hss'
    · intro s hs
      by_cases h1 : s = m
      · simp only [if_pos h1]
        exact hVne
      · simp only [if_neg h1]
        exact hne s (by omega)
    · have hB' : (range (m + 1)).biUnion (fun s => if s = m then V else B s) = V ∪ Used := by
        rw [range_add_one, biUnion_insert, if_pos rfl]
        congr 1
        apply biUnion_congr rfl
        intro s hs
        rw [if_neg (ne_of_lt (mem_range.mp hs))]
      rw [hB', sum_range_succ]
      have hV := card_le_card hVsub
      have hU := card_union_le V Used
      omega
    · intro Z hZ
      by_cases hmZ : m ∈ Z
      · have hZ' : Z.erase m ⊆ range m := by
          intro s hs
          have hsm := ne_of_mem_erase hs
          have := mem_range.mp (hZ (mem_of_mem_erase hs))
          exact mem_range.mpr (by omega)
        have hU : Z.biUnion (fun s => if s = m then V else B s) = (Z.erase m).biUnion B ∪ V := by
          conv_lhs => rw [← insert_erase hmZ]
          rw [biUnion_insert, if_pos rfl, union_comm]
          congr 1
          apply biUnion_congr rfl
          intro s hs
          rw [if_neg (ne_of_mem_erase hs)]
        rw [hU]
        exact dvd_weight_step T B hPD hZ' hVdisj (hkill _ hZ')
          (fun Sg hSg => hVdiv Sg (hSg.trans hZ'))
      · have hZm : Z ⊆ range m := by
          intro s hs
          have := mem_range.mp (hZ hs)
          have hsm : s ≠ m := fun h => hmZ (h ▸ hs)
          exact mem_range.mpr (by omega)
        have hU : Z.biUnion (fun s => if s = m then V else B s) = Z.biUnion B := by
          apply biUnion_congr rfl
          intro s hs
          rw [if_neg (fun (h : s = m) => hmZ (h ▸ hs))]
        rw [hU]
        exact hkill Z hZm

/-! ## The block code -/

/-- Column `c` of the block code: the blocks it meets oddly. -/
def blockCols (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) (m : ℕ) (c : κ) :
    Finset (Fin m) :=
  univ.filter (fun s : Fin m => Odd (T c ∩ B s).card)

lemma odd_sum_iff {ι : Type} (Z : Finset ι) (f : ι → ℕ) :
    Odd (∑ s ∈ Z, f s) ↔ Odd (Z.filter (fun s => Odd (f s))).card := by
  rw [← ZMod.natCast_eq_one_iff_odd, ← ZMod.natCast_eq_one_iff_odd, Nat.cast_sum,
    sum_congr rfl (fun s _ => natCast_zmod2_odd (f s)), sum_boole]

lemma map_val_subset_range (m : ℕ) (Z : Finset (Fin m)) :
    Z.map Fin.valEmbedding ⊆ range m := by
  intro s hs
  rw [mem_map] at hs
  obtain ⟨x, _, rfl⟩ := hs
  exact mem_range.mpr x.isLt

/-- **Block lemma.** The weight of a union of blocks is the weight of the
block code. -/
lemma colWeight_blockCols (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) {m : ℕ}
    (hPD : PD B m) (Z : Finset (Fin m)) :
    colWeight (blockCols T B m) Z = colWeight T ((Z.map Fin.valEmbedding).biUnion B) := by
  unfold colWeight
  congr 1
  apply filter_congr
  intro c _
  rw [inter_biUnion, card_biUnion (hPD.pairwise (map_val_subset_range m Z) (T c)), sum_map,
    odd_sum_iff]
  have hset : blockCols T B m c ∩ Z
      = Z.filter (fun s => Odd (T c ∩ B (Fin.valEmbedding s)).card) := by
    ext s
    simp [blockCols, and_comm]
  rw [hset]

lemma blockCols_card_le (T : κ → Finset (Fin N)) (B : ℕ → Finset (Fin N)) {m w : ℕ}
    (hPD : PD B m) (c : κ) (hw : (T c).card ≤ w) : (blockCols T B m c).card ≤ w := by
  set S := blockCols T B m c with hS
  have h1 : S.card ≤ ∑ s ∈ S, (T c ∩ B s).card := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro s hs
    exact (mem_filter.mp hs).2.pos
  have h2 : ∑ s ∈ S, (T c ∩ B s).card
      = ((S.map Fin.valEmbedding).biUnion (fun s => T c ∩ B s)).card := by
    rw [card_biUnion (hPD.pairwise (map_val_subset_range m S) (T c)), sum_map]
    rfl
  have h3 : ((S.map Fin.valEmbedding).biUnion (fun s => T c ∩ B s)).card ≤ (T c).card :=
    card_le_card (biUnion_subset.mpr (fun _ _ => inter_subset_left))
  omega

lemma blocks_union_nonempty {B : ℕ → Finset (Fin N)} {m : ℕ}
    (hne : ∀ s < m, (B s).Nonempty) {Z : Finset (Fin m)} (hZ : Z.Nonempty) :
    ((Z.map Fin.valEmbedding).biUnion B).Nonempty := by
  obtain ⟨x, hx⟩ := hZ
  obtain ⟨y, hy⟩ := hne x x.isLt
  exact ⟨y, mem_biUnion.mpr ⟨Fin.valEmbedding x, mem_map_of_mem _ hx, hy⟩⟩

/-! ## Finding one block: the polynomial step -/

lemma card_le_of_hasDeg_delta_on {R : Type} [CommRing R] [Nontrivial R] {d : ℕ}
    {f : Finset (Fin N) → R} (hf : HasDeg R N d f) (A : Finset (Fin N))
    (hδ : ∀ V ⊆ A, f V = if V = ∅ then 1 else 0) : A.card ≤ d := by
  obtain ⟨P, hP⟩ := hf
  exact card_le_of_indicator_gen A.card A d P.coeff rfl P.deg_le
    (fun V hV => by rw [← hδ V hV, ← hP V]; rfl)

/-- Degree budget of a `3^r`-killing block after `t` blocks. -/
def degB (w r t : ℕ) : ℕ := ∑ Sg ∈ (range t).powerset, (w - Sg.card) * (3 ^ r - 1)

/-- Degree budget of a `2^k`-killing block after `t` blocks. -/
def degA (w k t : ℕ) : ℕ :=
  ∑ Sg ∈ (range t).powerset, if w ≤ Sg.card then 0 else 2 ^ (k - Sg.card) - 1

lemma stepB (T : κ → Finset (Fin N)) (w r : ℕ) (hw : ∀ c, (T c).card ≤ w) (t : ℕ)
    (B : ℕ → Finset (Fin N)) (hPD : PD B t) (R' : Finset (Fin N))
    (hR' : ∀ s < t, Disjoint (B s) R') (hcard : R'.card = degB w r t + 1) :
    ∃ V ⊆ R', V.Nonempty ∧ ∀ Sg ⊆ range t, 3 ^ r ∣ 2 ^ Sg.card * subW T B Sg V := by
  by_contra hcon
  push_neg at hcon
  have hdeg : HasDeg (ZMod 3) N (degB w r t)
      (fun V => ∏ Sg ∈ (range t).powerset, (1 - FFun (subCols T B Sg R') r V)) := by
    apply HasDeg.prod
    intro Sg hSg
    exact HasDeg.sub (HasDeg.const' 1) (hasDeg_FFun _ (w - Sg.card) r
      (fun c => subCols_card_le T B hPD (mem_powerset.mp hSg)
        (fun s hs => (hR' s hs).symm) c (hw c)))
  have hle := card_le_of_hasDeg_delta_on hdeg R' (by
    intro V hV
    by_cases hVe : V = ∅
    · subst hVe
      rw [if_pos rfl]
      apply prod_eq_one
      intro Sg _
      rw [FFun_eq, colWeight_empty, if_pos (dvd_zero _), sub_zero]
    · rw [if_neg hVe]
      obtain ⟨Sg, hSg, hnd⟩ := hcon V hV (nonempty_iff_ne_empty.mpr hVe)
      apply prod_eq_zero (mem_powerset.mpr hSg)
      have hnd' : ¬ 3 ^ r ∣ colWeight (subCols T B Sg R') V := by
        rw [← subW_eq_colWeight T B Sg hV]
        exact fun h => hnd (dvd_mul_of_dvd_right h _)
      rw [FFun_eq, if_neg hnd', sub_self])
  omega

lemma colWeight_eq_zero_of_empty_cols (T' : κ → Finset (Fin N))
    (h : ∀ c, T' c = ∅) (V : Finset (Fin N)) : colWeight T' V = 0 := by
  unfold colWeight
  rw [card_eq_zero, filter_eq_empty_iff]
  intro c _
  simp [h c]

lemma stepA (T : κ → Finset (Fin N)) (w k : ℕ) (hw : ∀ c, (T c).card ≤ w) (t : ℕ)
    (B : ℕ → Finset (Fin N)) (hPD : PD B t) (R' : Finset (Fin N))
    (hR' : ∀ s < t, Disjoint (B s) R') (hcard : R'.card = degA w k t + 1) :
    ∃ V ⊆ R', V.Nonempty ∧ ∀ Sg ⊆ range t, 2 ^ k ∣ 2 ^ Sg.card * subW T B Sg V := by
  by_contra hcon
  push_neg at hcon
  have hdeg : HasDeg (ZMod 2) N (degA w k t)
      (fun V => ∏ Sg ∈ (range t).powerset,
        (1 - qFun (subCols T B Sg R') (k - Sg.card) V)) := by
    apply HasDeg.prod
    intro Sg hSg
    by_cases hwS : w ≤ Sg.card
    · rw [if_pos hwS]
      have hempty : ∀ c, subCols T B Sg R' c = ∅ := by
        intro c
        have := subCols_card_le T B hPD (mem_powerset.mp hSg)
          (fun s hs => (hR' s hs).symm) c (hw c)
        exact card_eq_zero.mp (by omega)
      have hfun : (fun V => 1 - qFun (subCols T B Sg R') (k - Sg.card) V)
          = (fun _ => (1 : ZMod 2)) := by
        funext V
        rw [qFun_eq, colWeight_eq_zero_of_empty_cols _ hempty V, if_pos (dvd_zero _), sub_zero]
      rw [hfun]
      exact HasDeg.const 1
    · rw [if_neg hwS]
      exact HasDeg.sub (HasDeg.const' 1) (hasDeg_qFun _ _)
  have hle := card_le_of_hasDeg_delta_on hdeg R' (by
    intro V hV
    by_cases hVe : V = ∅
    · subst hVe
      rw [if_pos rfl]
      apply prod_eq_one
      intro Sg _
      rw [qFun_eq, colWeight_empty, if_pos (dvd_zero _), sub_zero]
    · rw [if_neg hVe]
      obtain ⟨Sg, hSg, hnd⟩ := hcon V hV (nonempty_iff_ne_empty.mpr hVe)
      apply prod_eq_zero (mem_powerset.mpr hSg)
      have hnd' : ¬ 2 ^ (k - Sg.card) ∣ colWeight (subCols T B Sg R') V := by
        rw [← subW_eq_colWeight T B Sg hV]
        intro h
        apply hnd
        have hk : 2 ^ k ∣ 2 ^ Sg.card * 2 ^ (k - Sg.card) := by
          rw [← pow_add]
          exact pow_dvd_pow 2 (by omega)
        exact hk.trans (mul_dvd_mul_left _ h)
      rw [qFun_eq, if_neg hnd', sub_self])
  omega

/-! ## The two greedy caps -/

/-- **Method B.** Build `2^k` blocks killing `3^r`. -/
theorem colCode_card_lt_B (T : κ → Finset (Fin N)) (w k r : ℕ) (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N < ∑ t ∈ range (2 ^ k), (degB w r t + 1) := by
  by_contra hN
  push_neg at hN
  obtain ⟨B, hPD, hne, -, hkill⟩ := greedy_blocks T (3 ^ r) (degB w r)
    (fun t B hPD R' hR' hc => stepB T w r hw t B hPD R' hR' hc) (2 ^ k) hN
  have hcap := colCode_card_le_two_pow (blockCols T B (2 ^ k)) k (by
    intro Z hZ h2
    rw [colWeight_blockCols T B hPD] at h2
    have h3 := hkill _ (map_val_subset_range _ Z)
    exact hcode _ (blocks_union_nonempty hne hZ)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow k r (by norm_num)) h2 h3))
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- **Method A.** Build `w(3^r - 1) + 1` blocks killing `2^k`. -/
theorem colCode_card_lt_A (T : κ → Finset (Fin N)) (w k r : ℕ) (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N < ∑ t ∈ range (w * (3 ^ r - 1) + 1), (degA w k t + 1) := by
  by_contra hN
  push_neg at hN
  obtain ⟨B, hPD, hne, -, hkill⟩ := greedy_blocks T (2 ^ k) (degA w k)
    (fun t B hPD R' hR' hc => stepA T w k hw t B hPD R' hR' hc) _ hN
  have hcap := colCode_card_le_three_pow (blockCols T B (w * (3 ^ r - 1) + 1)) w r
    (fun c => blockCols_card_le T B hPD c (hw c)) (by
    intro Z hZ h3
    rw [colWeight_blockCols T B hPD] at h3
    have h2 := hkill _ (map_val_subset_range _ Z)
    exact hcode _ (blocks_union_nonempty hne hZ)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow k r (by norm_num)) h2 h3))
  omega

/-! ## Explicit bounds -/

/-- Number of subsets of `range t` of size `< w`. -/
lemma card_small_le (w t : ℕ) (hw : 1 ≤ w) :
    ((range t).powerset.filter (fun Sg => Sg.card < w)).card ≤ (t + 1) ^ (w - 1) := by
  rw [card_filter]
  have h := sum_powerset_apply_card (fun j => if j < w then 1 else 0) (x := range t)
  rw [card_range] at h
  rw [h]
  calc ∑ j ∈ range (t + 1), t.choose j • (if j < w then 1 else 0)
      = ∑ j ∈ (range (t + 1)).filter (· < w), t.choose j := by
        rw [sum_filter]
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp
    _ ≤ ∑ j ∈ range (w - 1 + 1), t.choose j := by
        apply sum_le_sum_of_subset
        intro j hj
        rw [mem_filter] at hj
        exact mem_range.mpr (by omega)
    _ ≤ (t + 1) ^ (w - 1) := CodeWeight.sum_choose_le_pow t (w - 1)

lemma one_le_card_small (w t : ℕ) (hw : 1 ≤ w) :
    1 ≤ ((range t).powerset.filter (fun Sg => Sg.card < w)).card :=
  card_pos.mpr ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp; omega⟩⟩

lemma degB_succ_le (w r t : ℕ) (hw : 1 ≤ w) :
    degB w r t + 1 ≤ w * 3 ^ r * (t + 1) ^ (w - 1) := by
  set cnt := ((range t).powerset.filter (fun Sg => Sg.card < w)).card with hcnt
  have h1 : degB w r t ≤ cnt * (w * (3 ^ r - 1)) := by
    unfold degB
    calc ∑ Sg ∈ (range t).powerset, (w - Sg.card) * (3 ^ r - 1)
        ≤ ∑ Sg ∈ (range t).powerset, if Sg.card < w then w * (3 ^ r - 1) else 0 := by
          apply sum_le_sum
          intro Sg _
          split_ifs with h
          · exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          · rw [Nat.sub_eq_zero_of_le (not_lt.mp h), zero_mul]
      _ = cnt * (w * (3 ^ r - 1)) := by
          rw [← sum_filter, sum_const, smul_eq_mul]
  have h2 := card_small_le w t hw
  have h3 := one_le_card_small w t hw
  have h4 : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have h5 : cnt * (w * (3 ^ r - 1)) + 1 ≤ cnt * (w * 3 ^ r) := by
    have : w * 3 ^ r = w * (3 ^ r - 1) + w := by
      rw [Nat.mul_sub, mul_one]
      have : w ≤ w * 3 ^ r := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [this, mul_add]
    have : 1 ≤ cnt * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  calc degB w r t + 1 ≤ cnt * (w * 3 ^ r) := by omega
    _ ≤ (t + 1) ^ (w - 1) * (w * 3 ^ r) := Nat.mul_le_mul_right _ h2
    _ = w * 3 ^ r * (t + 1) ^ (w - 1) := by ring

lemma degA_succ_le (w k t : ℕ) (hw : 1 ≤ w) :
    degA w k t + 1 ≤ 2 ^ k * (t + 1) ^ (w - 1) := by
  set cnt := ((range t).powerset.filter (fun Sg => Sg.card < w)).card with hcnt
  have h1 : degA w k t ≤ cnt * (2 ^ k - 1) := by
    unfold degA
    calc ∑ Sg ∈ (range t).powerset, (if w ≤ Sg.card then 0 else 2 ^ (k - Sg.card) - 1)
        ≤ ∑ Sg ∈ (range t).powerset, if Sg.card < w then 2 ^ k - 1 else 0 := by
          apply sum_le_sum
          intro Sg _
          by_cases h : w ≤ Sg.card
          · rw [if_pos h]
            exact Nat.zero_le _
          · rw [if_neg h, if_pos (by omega)]
            exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)) _
      _ = cnt * (2 ^ k - 1) := by
          rw [← sum_filter, sum_const, smul_eq_mul]
  have h2 := card_small_le w t hw
  have h3 := one_le_card_small w t hw
  have h4 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h5 : cnt * (2 ^ k - 1) + 1 ≤ cnt * 2 ^ k := by
    have : cnt * 2 ^ k = cnt * (2 ^ k - 1) + cnt := by
      rw [Nat.mul_sub, mul_one]
      have : cnt ≤ cnt * 2 ^ k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  calc degA w k t + 1 ≤ cnt * 2 ^ k := by omega
    _ ≤ (t + 1) ^ (w - 1) * 2 ^ k := Nat.mul_le_mul_right _ h2
    _ = 2 ^ k * (t + 1) ^ (w - 1) := by ring

lemma sum_pow_le (c m v : ℕ) : ∑ t ∈ range m, c * (t + 1) ^ v ≤ c * m ^ (v + 1) := by
  calc ∑ t ∈ range m, c * (t + 1) ^ v ≤ ∑ _t ∈ range m, c * m ^ v := by
        apply sum_le_sum
        intro t ht
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp at ht; omega) _)
    _ = c * m ^ (v + 1) := by rw [sum_const, card_range, smul_eq_mul, pow_succ]; ring

/-- Method B, explicit: `N < w·3^r·(2^k)^w`. -/
theorem colCode_card_lt_B' (T : κ → Finset (Fin N)) (w k r : ℕ) (hw1 : 1 ≤ w)
    (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N < w * 3 ^ r * (2 ^ k) ^ w := by
  have h := colCode_card_lt_B T w k r hw hcode
  have h2 : ∑ t ∈ range (2 ^ k), (degB w r t + 1)
      ≤ ∑ t ∈ range (2 ^ k), w * 3 ^ r * (t + 1) ^ (w - 1) :=
    sum_le_sum (fun t _ => degB_succ_le w r t hw1)
  have h3 := sum_pow_le (w * 3 ^ r) (2 ^ k) (w - 1)
  rw [Nat.sub_add_cancel hw1] at h3
  omega

/-- Method A, explicit: `N < 2^k·(w·3^r)^w`. -/
theorem colCode_card_lt_A' (T : κ → Finset (Fin N)) (w k r : ℕ) (hw1 : 1 ≤ w)
    (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N < 2 ^ k * (w * 3 ^ r) ^ w := by
  have h := colCode_card_lt_A T w k r hw hcode
  have h2 : ∑ t ∈ range (w * (3 ^ r - 1) + 1), (degA w k t + 1)
      ≤ ∑ t ∈ range (w * (3 ^ r - 1) + 1), 2 ^ k * (t + 1) ^ (w - 1) :=
    sum_le_sum (fun t _ => degA_succ_le w k t hw1)
  have h3 := sum_pow_le (2 ^ k) (w * (3 ^ r - 1) + 1) (w - 1)
  rw [Nat.sub_add_cancel hw1] at h3
  have h4 : w * (3 ^ r - 1) + 1 ≤ w * 3 ^ r := by
    have : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.mul_sub, mul_one]
    have : w ≤ w * 3 ^ r := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h5 : 2 ^ k * (w * (3 ^ r - 1) + 1) ^ w ≤ 2 ^ k * (w * 3 ^ r) ^ w :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 _)
  omega

/-- **Polynomial cap for `w`-local codes.** `N² < w^{2w}·M^{w+1}` with
`M = 2^k·3^r`, i.e. `N < w^w·M^{(w+1)/2}`. -/
theorem colCode_poly_cap (T : κ → Finset (Fin N)) (w k r : ℕ) (hw1 : 1 ≤ w)
    (hw : ∀ c, (T c).card ≤ w)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N ^ 2 < w ^ (2 * w) * (2 ^ k * 3 ^ r) ^ (w + 1) := by
  have hB := colCode_card_lt_B' T w k r hw1 hw hcode
  have hA := colCode_card_lt_A' T w k r hw1 hw hcode
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  set a := 2 ^ k with ha
  set b := 3 ^ r with hb
  have hww : v + 1 ≤ (v + 1) ^ (v + 1) := by
    calc v + 1 = (v + 1) ^ 1 := (pow_one _).symm
      _ ≤ (v + 1) ^ (v + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  -- `X = w^w·a·b·m^v` with `m = min a b` bounds `N`.
  have key : ∀ m : ℕ, m * m ≤ a * b → N < (v + 1) ^ (v + 1) * (a * b) * m ^ v →
      N ^ 2 < (v + 1) ^ (2 * (v + 1)) * (a * b) ^ (v + 1 + 1) := by
    intro m hm hN
    calc N ^ 2 < ((v + 1) ^ (v + 1) * (a * b) * m ^ v) ^ 2 :=
          Nat.pow_lt_pow_left hN (by norm_num)
      _ = (v + 1) ^ (2 * (v + 1)) * (a * b) ^ 2 * (m * m) ^ v := by ring
      _ ≤ (v + 1) ^ (2 * (v + 1)) * (a * b) ^ 2 * (a * b) ^ v :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
      _ = (v + 1) ^ (2 * (v + 1)) * (a * b) ^ (v + 1 + 1) := by ring
  rcases le_total a b with hab | hab
  · apply key a (Nat.mul_le_mul_left _ hab)
    calc N < (v + 1) * b * a ^ (v + 1) := hB
      _ = (v + 1) * (a * b) * a ^ v := by ring
      _ ≤ (v + 1) ^ (v + 1) * (a * b) * a ^ v :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hww)
  · apply key b (Nat.mul_le_mul_right _ hab)
    calc N < a * ((v + 1) * b) ^ (v + 1) := hA
      _ = (v + 1) ^ (v + 1) * (a * b) * b ^ v := by rw [mul_pow, pow_succ b]; ring

/-! ## The sharp `w = 2` form -/

lemma sum_powerset_le_two (f : ℕ → ℕ) (hf : ∀ j, 2 ≤ j → f j = 0) (t : ℕ) :
    ∑ Sg ∈ (range t).powerset, f Sg.card = f 0 + t * f 1 := by
  induction t generalizing f with
  | zero => simp
  | succ t ih =>
    rw [range_add_one, Finset.sum_powerset_insert notMem_range_self]
    have hins : ∀ Sg ∈ (range t).powerset, f (insert t Sg).card = f (Sg.card + 1) := by
      intro Sg hSg
      rw [card_insert_of_notMem (fun h => notMem_range_self (mem_powerset.mp hSg h))]
    rw [sum_congr rfl hins, ih f hf, ih (fun j => f (j + 1)) (fun j hj => hf _ (by omega)),
      hf 2 le_rfl]
    ring

lemma degB_two (r t : ℕ) : degB 2 r t = (t + 2) * (3 ^ r - 1) := by
  unfold degB
  rw [sum_powerset_le_two (fun j => (2 - j) * (3 ^ r - 1))
    (fun j hj => by rw [Nat.sub_eq_zero_of_le hj, zero_mul])]
  ring_nf

lemma degA_two (k t : ℕ) : degA 2 k t = (2 ^ k - 1) + t * (2 ^ (k - 1) - 1) := by
  unfold degA
  rw [sum_powerset_le_two (fun j => if 2 ≤ j then 0 else 2 ^ (k - j) - 1)
    (fun j hj => by rw [if_pos hj])]
  simp

/-- Method B for `w = 2`: `N < M·2^{k-1} + 2M` (for `k ≥ 1`). -/
theorem colCode_two_lt_B (T : κ → Finset (Fin N)) (k r : ℕ) (hk : 1 ≤ k)
    (hw : ∀ c, (T c).card ≤ 2)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N < 2 ^ k * 3 ^ r * 2 ^ (k - 1) + 2 * (2 ^ k * 3 ^ r) := by
  have h := colCode_card_lt_B T 2 k r hw hcode
  set a := 2 ^ (k - 1) with ha
  set b := 3 ^ r with hb
  have h2k : 2 ^ k = 2 * a := by
    rw [ha, ← pow_succ']
    congr 1
    omega
  have hb1 : 1 ≤ b := Nat.one_le_pow _ _ (by norm_num)
  have hle : ∑ t ∈ range (2 ^ k), (degB 2 r t + 1) ≤ ∑ t ∈ range (2 ^ k), b * (t + 2) := by
    apply sum_le_sum
    intro t _
    rw [degB_two]
    have : (t + 2) * (b - 1) + 1 ≤ (t + 2) * b := by
      rw [Nat.mul_sub, mul_one]
      have : t + 2 ≤ (t + 2) * b := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc (t + 2) * (3 ^ r - 1) + 1 ≤ (t + 2) * b := this
      _ = b * (t + 2) := by ring
  have hsum : ∑ t ∈ range (2 ^ k), b * (t + 2) = b * (∑ t ∈ range (2 ^ k), t) + b * (2 * 2 ^ k) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, smul_eq_mul]
    ring
  have hgauss := sum_range_id_mul_two (2 ^ k)
  rw [h2k] at hgauss hsum
  -- `b·∑ t ≤ 2·a²·b`, since `(∑ t)·2 = 2a(2a-1) ≤ 4a²`.
  have hid : (∑ t ∈ range (2 * a), t) ≤ 2 * a * a := by
    have : 2 * a * (2 * a - 1) ≤ 2 * a * (2 * a) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith
  have hfin : b * (∑ t ∈ range (2 * a), t) + b * (2 * (2 * a))
      ≤ 2 * a * b * a + 2 * (2 * a * b) := by
    have := Nat.mul_le_mul_left b hid
    nlinarith
  rw [h2k]
  rw [h2k] at h hle
  omega

/-- Method A for `w = 2`: `N < M·3^r + 2M` (for `k ≥ 1`). -/
theorem colCode_two_lt_A (T : κ → Finset (Fin N)) (k r : ℕ) (hk : 1 ≤ k)
    (hw : ∀ c, (T c).card ≤ 2)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    N < 2 ^ k * 3 ^ r * 3 ^ r + 2 * (2 ^ k * 3 ^ r) := by
  have h := colCode_card_lt_A T 2 k r hw hcode
  set a := 2 ^ (k - 1) with ha
  set b := 3 ^ r with hb
  have h2k : 2 ^ k = 2 * a := by
    rw [ha, ← pow_succ']
    congr 1
    omega
  have hb1 : 1 ≤ b := Nat.one_le_pow _ _ (by norm_num)
  have ha1 : 1 ≤ a := by rw [ha]; exact Nat.one_le_two_pow
  set m := 2 * (b - 1) + 1 with hm
  have hm' : m + 1 = 2 * b := by omega
  have hle : ∑ t ∈ range m, (degA 2 k t + 1) ≤ ∑ t ∈ range m, (2 * a + a * t) := by
    apply sum_le_sum
    intro t _
    rw [degA_two, h2k, show k - 1 = k - 1 from rfl, ← ha]
    have h1 : t * (a - 1) ≤ a * t := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hsum : ∑ t ∈ range m, (2 * a + a * t) = 2 * a * m + a * ∑ t ∈ range m, t := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum]
    ring
  have hgauss := sum_range_id_mul_two m
  have hid : a * (∑ t ∈ range m, t) ≤ 2 * a * b * b := by
    have h1 : m * (m - 1) ≤ (2 * b) * (2 * b) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (∑ t ∈ range m, t) ≤ 2 * b * b := by nlinarith
    calc a * (∑ t ∈ range m, t) ≤ a * (2 * b * b) := Nat.mul_le_mul_left _ h2
      _ = 2 * a * b * b := by ring
  have hm2 : 2 * a * m ≤ 2 * (2 * a * b) := by
    have : m ≤ 2 * b := by omega
    nlinarith
  rw [h2k]
  omega

/-- **`w = 2` square-root cap.** For a column code with columns of at most `2`
points and `k ≥ 1`, `N < M·s + 2M` for some `s` with `2s² ≤ M`; that is,
`N < M·√(M/2) + 2M`. -/
theorem colCode_two_sqrt_cap (T : κ → Finset (Fin N)) (k r : ℕ) (hk : 1 ≤ k)
    (hw : ∀ c, (T c).card ≤ 2)
    (hcode : ∀ V : Finset (Fin N), V.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ colWeight T V) :
    ∃ s : ℕ, 2 * s ^ 2 ≤ 2 ^ k * 3 ^ r ∧ N < 2 ^ k * 3 ^ r * s + 2 * (2 ^ k * 3 ^ r) := by
  have hB := colCode_two_lt_B T k r hk hw hcode
  have hA := colCode_two_lt_A T k r hk hw hcode
  have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rcases le_total (2 ^ (k - 1)) (3 ^ r) with hab | hab
  · refine ⟨2 ^ (k - 1), ?_, hB⟩
    rw [h2k, sq]
    calc 2 * (2 ^ (k - 1) * 2 ^ (k - 1)) ≤ 2 * (2 ^ (k - 1) * 3 ^ r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hab)
      _ = 2 * 2 ^ (k - 1) * 3 ^ r := by ring
  · refine ⟨3 ^ r, ?_, hA⟩
    rw [h2k, sq]
    calc 2 * (3 ^ r * 3 ^ r) ≤ 2 * (2 ^ (k - 1) * 3 ^ r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hab)
      _ = 2 * 2 ^ (k - 1) * 3 ^ r := by ring

end WLocal

/-! ## Graph cuts -/

section CutSqrt

variable {N : ℕ}

/-- **Cut square-root cap.** A weighted graph cut with no nonempty `S` having
`C(S) ≡ 0 (mod 2^k·3^r)`, `k ≥ 1`, has `N < M·s + 2M` for some `s` with
`2s² ≤ M`: `N < M·√(M/2) + 2M`. -/
theorem cut_sqrt_cap (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (k r : ℕ) (hk : 1 ≤ k)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ cutVal a wt S) :
    ∃ s : ℕ, 2 * s ^ 2 ≤ 2 ^ k * 3 ^ r ∧ N < 2 ^ k * 3 ^ r * s + 2 * (2 ^ k * 3 ^ r) :=
  colCode_two_sqrt_cap (cutCols a wt) k r hk (cutCols_card_le a wt)
    (fun S hS => by rw [colWeight_cutCols a wt hsym]; exact hcut S hS)

/-- Cut polynomial cap: `N² < 16·M³`. -/
theorem cut_poly_cap (a : Fin N → ℕ) (wt : Fin N → Fin N → ℕ)
    (hsym : ∀ i j, wt i j = wt j i) (k r : ℕ)
    (hcut : ∀ S : Finset (Fin N), S.Nonempty → ¬ (2 ^ k * 3 ^ r) ∣ cutVal a wt S) :
    N ^ 2 < 2 ^ (2 * 2) * (2 ^ k * 3 ^ r) ^ (2 + 1) :=
  colCode_poly_cap (cutCols a wt) 2 k r (by norm_num) (cutCols_card_le a wt)
    (fun S hS => by rw [colWeight_cutCols a wt hsym]; exact hcut S hS)

end CutSqrt

end CutWeakOR
end Mod6Statements
