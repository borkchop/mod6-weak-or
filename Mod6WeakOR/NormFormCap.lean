import Mod6WeakOR.CoupledEquiv
import Mod6WeakOR.CubeLemmas
import Mod6WeakOR.EvenCube
import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Olson linear cap for mod-6 weak-OR pairs of norm-form type

Olson's theorem supplies a nonempty zero-sum subset among any `2d + 1`
vectors in `(ZMod 3)^d`. Peeling `d + 1` pairwise disjoint such subsets
produces a `(d + 1)`-dimensional block cube on which every nonempty union
is a zero of the partner `b`. A degree-`≤ d` binary polynomial `q` summing
to `0` on that cube cannot equal `1` on all `2^{d+1} - 1` nonempty unions.

The resulting cap is `N < (d + 1) * (2d + 1)`, i.e. `N ≤ 2d² + 3d`. For
`d = 3` this is `N ≤ 27`, so no `3 × 28` ternary matrix yields a weak-OR
pair of this form. An explicit non-symmetric witness at `d = 2`, `N = 10`
beats the symmetric ceiling `8`.
-/

open Finset

namespace Mod6Statements
open CoupledEquiv
namespace NormFormCap

/-! ## Olson zero-sums in `(ZMod 3)^d` -/

/-- In `ZMod 3`, `x²` is the characteristic function of `{x ≠ 0}`. -/
lemma zmod3_sq (x : ZMod 3) : x ^ 2 = if x ≠ 0 then 1 else 0 := by
  simpa using ZMod.pow_card_sub_one x

lemma zmod3_sq_eq_zero {x : ZMod 3} : x ^ 2 = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rw [zmod3_sq, ite_eq_left hx] at h
    exact one_ne_zero h
  · intro hx
    simp [hx]

/-- The Olson polynomial for coordinate `j`: `∑ i, v i j * X_i²`. -/
noncomputable def olsonForm {d : ℕ}
    (v : Fin (2 * d + 1) → Fin d → ZMod 3) (j : Fin d) :
    MvPolynomial (Fin (2 * d + 1)) (ZMod 3) :=
  ∑ i : Fin (2 * d + 1), MvPolynomial.C (v i j) * MvPolynomial.X i ^ 2

lemma totalDegree_olsonForm_le {d : ℕ}
    (v : Fin (2 * d + 1) → Fin d → ZMod 3) (j : Fin d) :
    (olsonForm v j).totalDegree ≤ 2 := by
  unfold olsonForm
  refine MvPolynomial.totalDegree_finsetSum_le ?_
  intro i _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hC : (MvPolynomial.C (v i j) :
      MvPolynomial (Fin (2 * d + 1)) (ZMod 3)).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  have hX : ((MvPolynomial.X i :
      MvPolynomial (Fin (2 * d + 1)) (ZMod 3)) ^ 2).totalDegree = 2 :=
    MvPolynomial.totalDegree_X_pow i 2
  omega

lemma eval_olsonForm {d : ℕ}
    (v : Fin (2 * d + 1) → Fin d → ZMod 3) (j : Fin d)
    (x : Fin (2 * d + 1) → ZMod 3) :
    MvPolynomial.eval x (olsonForm v j) = ∑ i, v i j * x i ^ 2 := by
  unfold olsonForm
  simp [MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X]

/-- Support of a ternary assignment, as the candidate zero-sum index set. -/
def zmod3Support {n : ℕ} (x : Fin n → ZMod 3) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

lemma mem_zmod3Support {n : ℕ} {x : Fin n → ZMod 3} {i : Fin n} :
    i ∈ zmod3Support x ↔ x i ≠ 0 := by
  simp [zmod3Support]

lemma zmod3Support_nonempty {n : ℕ} {x : Fin n → ZMod 3} (hx : x ≠ 0) :
    (zmod3Support x).Nonempty := by
  by_contra h
  apply hx
  funext i
  have : i ∉ zmod3Support x := fun hi => h ⟨i, hi⟩
  simpa [mem_zmod3Support] using this

lemma sum_support_eq_sq {d : ℕ}
    (v : Fin (2 * d + 1) → Fin d → ZMod 3)
    (x : Fin (2 * d + 1) → ZMod 3) (j : Fin d) :
    ∑ i ∈ zmod3Support x, v i j = ∑ i, v i j * x i ^ 2 := by
  have hfilter : ∑ i ∈ zmod3Support x, v i j =
      ∑ i, if x i ≠ 0 then v i j else 0 := by
    simp [zmod3Support, sum_filter]
  rw [hfilter]
  refine sum_congr rfl ?_
  intro i _
  by_cases hi : x i = 0
  · simp [hi]
  · simp [hi, zmod3_sq]

/-- **Olson's theorem over `(ZMod 3)^d`.** Any `2d + 1` vectors admit a
nonempty zero-sum subset. Proved by Chevalley–Warning: the `d` equations
`∑ i, v i j * X_i² = 0` have total degree `2d < 2d + 1`, the origin is a
solution, and a second solution selects a nonempty support. -/
theorem olson_zmod3 {d : ℕ} (v : Fin (2 * d + 1) → Fin d → ZMod 3) :
    ∃ S : Finset (Fin (2 * d + 1)), S.Nonempty ∧ ∑ i ∈ S, v i = 0 := by
  classical
  let f : Fin d → MvPolynomial (Fin (2 * d + 1)) (ZMod 3) := olsonForm v
  have hdeg : ∑ j, (f j).totalDegree < Fintype.card (Fin (2 * d + 1)) := by
    rw [Fintype.card_fin]
    have hle : ∑ j, (f j).totalDegree ≤ ∑ _j : Fin d, 2 :=
      sum_le_sum fun j _ => totalDegree_olsonForm_le v j
    have hsum : ∑ _j : Fin d, (2 : ℕ) = 2 * d := by
      simp [sum_const, card_univ, Fintype.card_fin, mul_comm]
    omega
  let Z := {x : Fin (2 * d + 1) → ZMod 3 // ∀ j, MvPolynomial.eval x (f j) = 0}
  have hdiv : 3 ∣ Fintype.card Z := by
    convert char_dvd_card_solutions_of_fintype_sum_lt (p := 3) (K := ZMod 3)
      (σ := Fin (2 * d + 1)) (f := f) hdeg
  have h0 : ∀ j, MvPolynomial.eval (0 : Fin (2 * d + 1) → ZMod 3) (f j) = 0 := by
    intro j
    rw [eval_olsonForm]
    simp
  let z : Z := ⟨0, h0⟩
  have hpos : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨z⟩
  have hcard : 1 < Fintype.card Z := by
    obtain ⟨k, hk⟩ := hdiv
    omega
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hcard z
  have hx0 : x.1 ≠ 0 := fun h => hx (Subtype.ext h)
  refine ⟨zmod3Support x.1, zmod3Support_nonempty hx0, ?_⟩
  ext j
  have heval : MvPolynomial.eval x.1 (f j) = 0 := x.2 j
  rw [eval_olsonForm] at heval
  have hsum : ∑ i ∈ zmod3Support x.1, v i j = 0 := by
    rw [sum_support_eq_sq, heval]
  simpa [Finset.sum_apply] using hsum

/-! ## Disjoint zero-sum peeling -/

/-- From any pool of at least `2d + 1` columns, extract a nonempty zero-sum
subset of size at most `2d + 1`. -/
lemma exists_zerosum_subset {d N : ℕ} (H : Fin N → Fin d → ZMod 3)
    {T : Finset (Fin N)} (hT : 2 * d + 1 ≤ T.card) :
    ∃ S ⊆ T, S.Nonempty ∧ S.card ≤ 2 * d + 1 ∧ ∑ i ∈ S, H i = 0 := by
  classical
  obtain ⟨U, hUsub, hUcard⟩ := exists_subset_card_eq hT
  let e : Fin (2 * d + 1) ↪ Fin N := (U.orderEmbOfFin hUcard).toEmbedding
  obtain ⟨S0, hS0ne, hS0sum⟩ := olson_zmod3 (fun i => H (e i))
  refine ⟨S0.image e, ?_, hS0ne.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hUsub (orderEmbOfFin_mem U hUcard i)
  · exact (card_image_le).trans (by simpa using S0.card_le_univ)
  · have hinj : Set.InjOn e S0 := fun i _ j _ hij => e.injective hij
    rw [sum_image hinj]
    exact hS0sum

/-- Inductive peeling from a remaining pool. -/
lemma exists_disjoint_zerosums_from {d N : ℕ} (H : Fin N → Fin d → ZMod 3) :
    ∀ (k : ℕ) (R : Finset (Fin N)), k * (2 * d + 1) ≤ R.card →
      ∃ S : Fin k → Finset (Fin N),
        (∀ i, S i ⊆ R) ∧
        (∀ i, (S i).Nonempty) ∧
        (∀ i, ∑ t ∈ S i, H t = 0) ∧
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  intro k
  induction k with
  | zero =>
    intro R _
    refine ⟨fun _ => ∅, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
    · intro i; exact isEmptyElim i
  | succ k ih =>
    intro R hR
    have hwidth : 2 * d + 1 ≤ R.card := by
      have : 2 * d + 1 ≤ (k + 1) * (2 * d + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
      exact this.trans hR
    obtain ⟨S0, hS0R, hS0ne, hS0card, hS0sum⟩ := exists_zerosum_subset H hwidth
    let R' := R \ S0
    have hR'card : R'.card = R.card - S0.card := card_sdiff_of_subset hS0R
    have hR' : k * (2 * d + 1) ≤ R'.card := by
      have hle : S0.card ≤ 2 * d + 1 := hS0card
      have hmul : (k + 1) * (2 * d + 1) = k * (2 * d + 1) + (2 * d + 1) :=
        Nat.succ_mul k _
      omega
    obtain ⟨S', hS'R, hS'ne, hS'sum, hS'disj⟩ := ih R' hR'
    refine ⟨Fin.snoc S' S0, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hS0R
      · intro j; rw [Fin.snoc_castSucc]; exact (hS'R j).trans sdiff_subset
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hS0ne
      · intro j; rw [Fin.snoc_castSucc]; exact hS'ne j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last]; exact hS0sum
      · intro j; rw [Fin.snoc_castSucc]; exact hS'sum j
    · intro i j hij
      revert hij
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro hij; exact (hij rfl).elim
        · intro t _
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact (disjoint_sdiff_self_left.mono_left (hS'R t)).symm
      · intro s
        refine Fin.lastCases ?_ ?_ j
        · intro _
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact disjoint_sdiff_self_left.mono_left (hS'R s)
        · intro t hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          refine hS'disj s t ?_
          intro hst
          apply hij
          simp [hst]

/-- **Disjoint zero-sum peeling.** If `N ≥ k * (2d + 1)`, the columns of `H`
contain `k` pairwise disjoint nonempty zero-sum subsets. -/
theorem exists_disjoint_zerosums {d N k : ℕ} (H : Fin N → Fin d → ZMod 3)
    (hN : k * (2 * d + 1) ≤ N) :
    ∃ S : Fin k → Finset (Fin N),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, ∑ t ∈ S i, H t = 0) ∧
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) := by
  have hcard : k * (2 * d + 1) ≤ (univ : Finset (Fin N)).card := by
    simpa using hN
  obtain ⟨S, _, hne, hsum, hdisj⟩ :=
    exists_disjoint_zerosums_from H k univ hcard
  exact ⟨S, hne, hsum, hdisj⟩

/-! ## Block cube of disjoint nonempty subsets -/

/-- Indicator of the union of the blocks selected by `ε`. -/
def blockVec {N m : ℕ} (S : Fin m → Finset (Fin N))
    (ε : Fin m → ZMod 2) : Fin N → ZMod 2 :=
  fun i => ∑ j, if i ∈ S j then ε j else 0

lemma blockVec_add {N m : ℕ} (S : Fin m → Finset (Fin N))
    (ε δ : Fin m → ZMod 2) :
    blockVec S (ε + δ) = blockVec S ε + blockVec S δ := by
  funext i
  simp only [blockVec, Pi.add_apply]
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j _
  split_ifs <;> simp

lemma blockVec_smul {N m : ℕ} (S : Fin m → Finset (Fin N))
    (c : ZMod 2) (ε : Fin m → ZMod 2) :
    blockVec S (c • ε) = c • blockVec S ε := by
  funext i
  simp only [blockVec, Pi.smul_apply, smul_eq_mul]
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  split_ifs <;> simp

/-- The block assignment as a linear map `(ZMod 2)^m → (ZMod 2)^N`. -/
def blockMap {N m : ℕ} (S : Fin m → Finset (Fin N)) :
    (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun := blockVec S
  map_add' := blockVec_add S
  map_smul' := blockVec_smul S

lemma blockMap_apply {N m : ℕ} (S : Fin m → Finset (Fin N))
    (ε : Fin m → ZMod 2) : blockMap S ε = blockVec S ε :=
  rfl

lemma exists_unique_block {N m : ℕ} {S : Fin m → Finset (Fin N)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {i : Fin N} (hi : ∃ j, i ∈ S j) : ∃! j, i ∈ S j := by
  obtain ⟨j, hj⟩ := hi
  refine ⟨j, hj, ?_⟩
  intro j' hj'
  by_contra hne
  exact disjoint_left.mp (hdisj j' j hne) hj' hj

lemma blockVec_apply_of_disjoint {N m : ℕ} {S : Fin m → Finset (Fin N)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (ε : Fin m → ZMod 2) {i : Fin N} {j : Fin m} (hij : i ∈ S j) :
    blockVec S ε i = ε j := by
  unfold blockVec
  rw [sum_eq_single j]
  · simp [hij]
  · intro j' _ hne
    have : i ∉ S j' := fun hi' =>
      disjoint_left.mp (hdisj j' j hne) hi' hij
    simp [this]
  · intro hj
    exact (hj (mem_univ j)).elim

lemma blockVec_apply_of_not_mem {N m : ℕ} {S : Fin m → Finset (Fin N)}
    (ε : Fin m → ZMod 2) {i : Fin N} (hi : ∀ j, i ∉ S j) :
    blockVec S ε i = 0 := by
  unfold blockVec
  refine sum_eq_zero ?_
  intro j _
  simp [hi j]

lemma mem_bSupp_blockVec {N m : ℕ} {S : Fin m → Finset (Fin N)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (ε : Fin m → ZMod 2) {i : Fin N} :
    i ∈ bSupp (blockVec S ε) ↔ ∃ j, ε j ≠ 0 ∧ i ∈ S j := by
  constructor
  · intro hi
    have hx : blockVec S ε i ≠ 0 := mem_bSupp.mp hi
    by_cases hmem : ∃ j, i ∈ S j
    · obtain ⟨j, hj, _⟩ := exists_unique_block hdisj hmem
      refine ⟨j, ?_, hj⟩
      have := blockVec_apply_of_disjoint hdisj ε hj
      rwa [this] at hx
    · push Not at hmem
      exact (hx (blockVec_apply_of_not_mem ε hmem)).elim
  · intro ⟨j, hε, hij⟩
    refine mem_bSupp.mpr ?_
    have := blockVec_apply_of_disjoint hdisj ε hij
    rwa [this]

lemma bSupp_blockVec_eq_biUnion {N m : ℕ} {S : Fin m → Finset (Fin N)}
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (ε : Fin m → ZMod 2) :
    bSupp (blockVec S ε) =
      (univ.filter (fun j => ε j ≠ 0)).biUnion S := by
  ext i
  constructor
  · intro hi
    obtain ⟨j, hε, hij⟩ := (mem_bSupp_blockVec hdisj ε).mp hi
    exact mem_biUnion.mpr ⟨j, by simp [hε], hij⟩
  · intro hi
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    have hε : ε j ≠ 0 := (mem_filter.mp hj).2
    exact (mem_bSupp_blockVec hdisj ε).mpr ⟨j, hε, hij⟩

lemma bSupp_blockVec_zero {N m : ℕ} (S : Fin m → Finset (Fin N))
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    bSupp (blockVec S (0 : Fin m → ZMod 2)) = ∅ := by
  rw [bSupp_blockVec_eq_biUnion hdisj]
  simp

lemma exists_coord_ne_zero {m : ℕ} {ε : Fin m → ZMod 2} (hε : ε ≠ 0) :
    ∃ j, ε j ≠ 0 := by
  by_contra h
  apply hε
  funext j
  have : ¬ ε j ≠ 0 := fun hj => h ⟨j, hj⟩
  simpa using this

lemma bSupp_blockVec_nonempty {N m : ℕ} {S : Fin m → Finset (Fin N)}
    (hne : ∀ j, (S j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    {ε : Fin m → ZMod 2} (hε : ε ≠ 0) :
    (bSupp (blockVec S ε)).Nonempty := by
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hε
  obtain ⟨i, hi⟩ := hne j
  exact ⟨i, (mem_bSupp_blockVec hdisj ε).mpr ⟨j, hj, hi⟩⟩

lemma selected_nonempty_iff {m : ℕ} (ε : Fin m → ZMod 2) :
    (univ.filter (fun j : Fin m => ε j ≠ 0)).Nonempty ↔ ε ≠ 0 := by
  constructor
  · intro hJ h0
    obtain ⟨j, hj⟩ := hJ
    have : ε j ≠ 0 := (mem_filter.mp hj).2
    simp [h0] at this
  · intro hε
    obtain ⟨j, hj⟩ := exists_coord_ne_zero hε
    exact ⟨j, by simp [hj]⟩

/-! ## Sum of a low-degree polynomial on the block cube -/

lemma two_pow_succ_mod_two (d : ℕ) : ((2 ^ (d + 1) : ℕ) : ZMod 2) = 0 := by
  have : 2 ∣ 2 ^ (d + 1) := dvd_pow_self 2 (Nat.succ_ne_zero d)
  exact (ZMod.natCast_eq_zero_iff _ 2).2 this

lemma sum_cube_one (d : ℕ) :
    ∑ _ε : Fin (d + 1) → ZMod 2, (1 : ZMod 2) = 0 := by
  have hcard : Fintype.card (Fin (d + 1) → ZMod 2) = 2 ^ (d + 1) := by
    simp [ZMod.card]
  rw [sum_const, card_univ, hcard, nsmul_eq_mul, mul_one]
  exact two_pow_succ_mod_two d

lemma sum_cube_delta (d : ℕ) :
    ∑ ε : Fin (d + 1) → ZMod 2, (if ε = 0 then (1 : ZMod 2) else 0) = 1 := by
  rw [sum_ite_eq' univ 0 (fun _ => (1 : ZMod 2))]
  simp

/-- A degree-`≤ d` binary polynomial sums to `0` on a `(d + 1)`-dimensional
block cube. This is `subspace_sum_low_degree` applied to `blockMap`. -/
lemma blockCube_sum_zero {N d : ℕ} (q : Poly (ZMod 2) (Fin N) d)
    (S : Fin (d + 1) → Finset (Fin N)) :
    ∑ ε : Fin (d + 1) → ZMod 2, eval q (bSupp (blockMap S ε)) = 0 :=
  subspace_sum_low_degree q (Nat.lt_succ_self d) (blockMap S)

/-! ## Weak-OR obstruction from a zero block cube -/

/-- If `d + 1` pairwise disjoint nonempty blocks have every nonempty union
a zero of `b`, then no degree-`≤ d` binary `q` can form a weak-OR pair
with `b`. The polynomial `q` sums to `0` on the `(d + 1)`-cube, but the
weak-OR condition would force `q = 1` on all `2^{d+1} - 1` nonempty
unions, whose sum in `ZMod 2` is `1`. -/
theorem no_weakORPair_of_disjoint_zerosums {N d : ℕ}
    (S : Fin (d + 1) → Finset (Fin N))
    (hne : ∀ j, (S j).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hb : ∀ J : Finset (Fin (d + 1)), J.Nonempty → eval b (J.biUnion S) = 0) :
    ¬ WeakORPair q b := by
  intro hpair
  have hsum0 := blockCube_sum_zero q S
  have hone : ∀ ε : Fin (d + 1) → ZMod 2,
      eval q (bSupp (blockMap S ε)) = if ε = 0 then 0 else 1 := by
    intro ε
    by_cases hε : ε = 0
    · subst hε
      simp [blockMap_apply, bSupp_blockVec_zero S hdisj, eval_empty]
    · have hU : bSupp (blockMap S ε) =
          (univ.filter (fun j => ε j ≠ 0)).biUnion S := by
        simpa [blockMap_apply] using bSupp_blockVec_eq_biUnion hdisj ε
      have hJne : (univ.filter (fun j => ε j ≠ 0)).Nonempty :=
        (selected_nonempty_iff ε).mpr hε
      have hb0 : eval b (bSupp (blockMap S ε)) = 0 := by
        rw [hU]
        exact hb _ hJne
      have hUne : (bSupp (blockMap S ε)).Nonempty := by
        simpa [blockMap_apply] using bSupp_blockVec_nonempty hne hdisj hε
      have hqne : eval q (bSupp (blockMap S ε)) ≠ 0 := by
        intro hq0
        exact hpair _ hUne ⟨hq0, hb0⟩
      have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
      have hq1 : eval q (bSupp (blockMap S ε)) = 1 :=
        (h01 _).resolve_left hqne
      simp [hε, hq1]
  have hsplit : ∀ ε : Fin (d + 1) → ZMod 2,
      (if ε = 0 then (0 : ZMod 2) else 1) =
        1 - if ε = 0 then 1 else 0 := by
    intro ε
    by_cases hε : ε = 0 <;> simp [hε]
  have hsum1 : ∑ ε : Fin (d + 1) → ZMod 2, eval q (bSupp (blockMap S ε)) = 1 := by
    have hrew :
        ∑ ε : Fin (d + 1) → ZMod 2, eval q (bSupp (blockMap S ε)) =
          ∑ ε : Fin (d + 1) → ZMod 2,
            (1 - if ε = 0 then (1 : ZMod 2) else 0) := by
      refine sum_congr rfl ?_
      intro ε _
      rw [hone ε, hsplit ε]
    rw [hrew, sum_sub_distrib, sum_cube_one, sum_cube_delta]
    decide
  rw [hsum0] at hsum1
  exact absurd hsum1 (by decide)

/-! ## Zero-sum unions of peeled blocks -/

lemma sum_biUnion_eq_zero {d N m : ℕ} {H : Fin N → Fin d → ZMod 3}
    {S : Fin m → Finset (Fin N)}
    (hsum : ∀ j, ∑ t ∈ S j, H t = 0)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (J : Finset (Fin m)) :
    ∑ t ∈ J.biUnion S, H t = 0 := by
  classical
  have hpair : (J : Set (Fin m)).PairwiseDisjoint S := by
    intro i _ j _ hij
    exact hdisj i j hij
  rw [sum_biUnion hpair]
  exact sum_eq_zero fun j _ => hsum j

/-! ## Main cap -/

/-- A weak-OR partner whose zeros are exactly the zero-sum subsets of `H`
is a degree-`d` norm form: `N_d(v) = 0 ↔ v = 0` for the field norm of
`F_{3^d}/F_3`. -/
def IsNormFormPartner {N d : ℕ} (H : Fin N → Fin d → ZMod 3)
    (b : Poly (ZMod 3) (Fin N) d) : Prop :=
  ∀ V : Finset (Fin N), eval b V = 0 ↔ ∑ i ∈ V, H i = 0

lemma arith_cap (d : ℕ) : (d + 1) * (2 * d + 1) = 2 * d ^ 2 + 3 * d + 1 := by
  ring

/-- **Olson linear norm-form cap.** If `(q, b)` is a degree-`d` weak-OR pair
and the zeros of `b` are exactly the zero-sum subsets of a ternary matrix
`H` with `d` rows, then `N < (d + 1) * (2d + 1)`. -/
theorem normForm_weakOR_card_le {N d : ℕ}
    (H : Fin N → Fin d → ZMod 3)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) (hnorm : IsNormFormPartner H b) :
    N < (d + 1) * (2 * d + 1) := by
  by_contra hle
  have hN : (d + 1) * (2 * d + 1) ≤ N := Nat.not_lt.mp hle
  obtain ⟨S, hne, hsum, hdisj⟩ := exists_disjoint_zerosums (k := d + 1) H hN
  have hb : ∀ J : Finset (Fin (d + 1)), J.Nonempty → eval b (J.biUnion S) = 0 := by
    intro J _
    exact (hnorm _).mpr (sum_biUnion_eq_zero hsum hdisj J)
  exact no_weakORPair_of_disjoint_zerosums S hne hdisj q b hb hpair

theorem normForm_weakOR_card_le_explicit {N d : ℕ}
    (H : Fin N → Fin d → ZMod 3)
    (q : Poly (ZMod 2) (Fin N) d) (b : Poly (ZMod 3) (Fin N) d)
    (hpair : WeakORPair q b) (hnorm : IsNormFormPartner H b) :
    N ≤ 2 * d ^ 2 + 3 * d := by
  have h := normForm_weakOR_card_le H q b hpair hnorm
  have heq := arith_cap d
  omega

/-- **Degree 3.** Every `3 × N` ternary matrix with a degree-`3` norm-form
weak-OR partner satisfies `N ≤ 27`. In particular `N = 28` is impossible. -/
theorem normForm_weakOR_card_le_d3 {N : ℕ}
    (H : Fin N → Fin 3 → ZMod 3)
    (q : Poly (ZMod 2) (Fin N) 3) (b : Poly (ZMod 3) (Fin N) 3)
    (hpair : WeakORPair q b) (hnorm : IsNormFormPartner H b) :
    N ≤ 27 := by
  have h := normForm_weakOR_card_le_explicit H q b hpair hnorm
  norm_num at h
  exact h

theorem no_normForm_weakOR_d3_N28
    (H : Fin 28 → Fin 3 → ZMod 3)
    (q : Poly (ZMod 2) (Fin 28) 3) (b : Poly (ZMod 3) (Fin 28) 3)
    (hnorm : IsNormFormPartner H b) :
    ¬ WeakORPair q b := by
  intro hpair
  have h := normForm_weakOR_card_le_d3 H q b hpair hnorm
  omega

/-! ## Non-symmetric witness at `d = 2`, `N = 10`

Two 5-bit blocks `A = {0,1,2,3,4}` and `B = {5,6,7,8,9}`. The binary
polynomial is `q = OR(par_A, par_B)`, of degree `2`. The ternary partner
is `b = w_A² + w_B²`, also of degree `2`. On a nonempty zero of `q` both
block weights are even, hence in `{0,2,4}`, so `w² ≡ 0 (mod 3)` only for
weight `0`. Thus `b` cannot vanish. This realises `N = 10`, strictly above
the symmetric `d = 2` ceiling `8`.
-/

/-- First 5-bit block. -/
def witA : Finset (Fin 10) := univ.filter (fun i => i.val < 5)

/-- Second 5-bit block. -/
def witB : Finset (Fin 10) := univ.filter (fun i => 5 ≤ i.val)

lemma mem_witA {i : Fin 10} : i ∈ witA ↔ i.val < 5 := by
  simp [witA]

lemma mem_witB {i : Fin 10} : i ∈ witB ↔ 5 ≤ i.val := by
  simp [witB]

lemma witA_union_witB : witA ∪ witB = univ := by
  ext i
  simp [mem_witA, mem_witB]
  omega

lemma witA_disjoint_witB : Disjoint witA witB := by
  refine disjoint_left.mpr ?_
  intro i hiA hiB
  have hiA' := mem_witA.mp hiA
  have hiB' := mem_witB.mp hiB
  omega

lemma card_inter_witA_le (V : Finset (Fin 10)) : (V ∩ witA).card ≤ 5 := by
  have hsub : V ∩ witA ⊆ witA := inter_subset_right
  have hcard : witA.card = 5 := by decide
  exact (card_le_card hsub).trans_eq hcard

lemma card_inter_witB_le (V : Finset (Fin 10)) : (V ∩ witB).card ≤ 5 := by
  have hsub : V ∩ witB ⊆ witB := inter_subset_right
  have hcard : witB.card = 5 := by decide
  exact (card_le_card hsub).trans_eq hcard

lemma card_split (V : Finset (Fin 10)) :
    V.card = (V ∩ witA).card + (V ∩ witB).card := by
  have hunion : V ∩ witA ∪ V ∩ witB = V := by
    ext i
    simp only [mem_union, mem_inter]
    constructor
    · intro h
      rcases h with h | h <;> exact h.1
    · intro hi
      by_cases hA : i.val < 5
      · exact Or.inl ⟨hi, mem_witA.mpr hA⟩
      · exact Or.inr ⟨hi, mem_witB.mpr (Nat.le_of_not_gt hA)⟩
  have hdisj : Disjoint (V ∩ witA) (V ∩ witB) :=
    witA_disjoint_witB.mono inter_subset_right inter_subset_right
  calc V.card
      = (V ∩ witA ∪ V ∩ witB).card := by rw [hunion]
    _ = (V ∩ witA).card + (V ∩ witB).card := card_union_of_disjoint hdisj

/-- Cross pair: one endpoint in `A` and one in `B`. -/
def isCross (s : Finset (Fin 10)) : Prop :=
  s.card = 2 ∧ ¬ s ⊆ witA ∧ ¬ s ⊆ witB

instance (s : Finset (Fin 10)) : Decidable (isCross s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Within-block pair. -/
def isBlockPair (s : Finset (Fin 10)) : Prop :=
  s.card = 2 ∧ (s ⊆ witA ∨ s ⊆ witB)

instance (s : Finset (Fin 10)) : Decidable (isBlockPair s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- `q = OR(par_A, par_B) = par_A + par_B + par_A · par_B`. -/
def twoBlockQ : CPoly (ZMod 2) 10 2 where
  coeff s :=
    if s.card = 1 then 1
    else if isCross s then 1
    else 0
  deg_le := by
    intro s hs
    have h1 : s.card ≠ 1 := by omega
    have h2 : ¬ isCross s := by
      intro h
      exact (ne_of_gt hs) h.1
    simp [h1, h2]

/-- `b = w_A² + w_B²` as a multilinear polynomial over `ZMod 3`. -/
def twoBlockB : CPoly (ZMod 3) 10 2 where
  coeff s :=
    if s.card = 1 then 1
    else if isBlockPair s then 2
    else 0
  deg_le := by
    intro s hs
    have h1 : s.card ≠ 1 := by omega
    have h2 : ¬ isBlockPair s := by
      intro h
      exact (ne_of_gt hs) h.1
    simp [h1, h2]

lemma twoBlockQ_const : twoBlockQ.coeff ∅ = 0 := by
  simp [twoBlockQ, isCross]

lemma twoBlockB_const : twoBlockB.coeff ∅ = 0 := by
  simp [twoBlockB, isBlockPair]

/-- Zero-constant binary polynomial of the witness. -/
def twoBlockPolyQ : Poly (ZMod 2) (Fin 10) 2 :=
  twoBlockQ.toPoly twoBlockQ_const

/-- Zero-constant ternary polynomial of the witness. -/
def twoBlockPolyB : Poly (ZMod 3) (Fin 10) 2 :=
  twoBlockB.toPoly twoBlockB_const

lemma eval_twoBlockQ (V : Finset (Fin 10)) :
    eval twoBlockPolyQ V = twoBlockQ.eval V :=
  CPoly.eval_toPoly _ _ _

lemma eval_twoBlockB (V : Finset (Fin 10)) :
    eval twoBlockPolyB V = twoBlockB.eval V :=
  CPoly.eval_toPoly _ _ _

lemma powerset_card_one (V : Finset (Fin 10)) :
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
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, card_singleton i⟩
    simpa using hiV

lemma sum_singletons_zmod2 (V : Finset (Fin 10)) :
    ∑ s ∈ V.powerset, (if s.card = 1 then (1 : ZMod 2) else 0) =
      (V.card : ZMod 2) := by
  rw [← sum_filter, powerset_card_one, sum_image]
  · simp
  · intro i _ j _ hij
    simpa using hij

lemma twoBlockQ_eval_eq (V : Finset (Fin 10)) :
    twoBlockQ.eval V =
      (V.card : ZMod 2) +
        ∑ s ∈ V.powerset, (if isCross s then (1 : ZMod 2) else 0) := by
  unfold CPoly.eval twoBlockQ
  have hsplit :
      ∑ s ∈ V.powerset,
          (if s.card = 1 then (1 : ZMod 2) else if isCross s then 1 else 0) =
        ∑ s ∈ V.powerset, (if s.card = 1 then (1 : ZMod 2) else 0) +
          ∑ s ∈ V.powerset, (if isCross s then (1 : ZMod 2) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro s _
    by_cases h1 : s.card = 1
    · have : ¬ isCross s := by
        intro hc
        exact (by decide : ¬ (1 = 2)) (h1.symm.trans hc.1)
      simp [h1, this]
    · simp [h1]
  rw [hsplit, sum_singletons_zmod2]

lemma mem_witA_or_witB (i : Fin 10) : i ∈ witA ∨ i ∈ witB := by
  by_cases h : i.val < 5
  · exact Or.inl (mem_witA.mpr h)
  · exact Or.inr (mem_witB.mpr (Nat.le_of_not_gt h))

lemma cross_pairs_card (V : Finset (Fin 10)) :
    (V.powerset.filter isCross).card =
      (V ∩ witA).card * (V ∩ witB).card := by
  classical
  let A := V ∩ witA
  let B := V ∩ witB
  have hAB : Disjoint A B :=
    witA_disjoint_witB.mono inter_subset_right inter_subset_right
  have himage :
      V.powerset.filter isCross =
        (A ×ˢ B).image (fun p : Fin 10 × Fin 10 => ({p.1, p.2} : Finset (Fin 10))) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsV, hcross⟩ := mem_filter.mp hs
      obtain ⟨hcard, hnA, hnB⟩ := hcross
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hcard
      have hxV : x ∈ V := (mem_powerset.mp hsV) (by simp)
      have hyV : y ∈ V := (mem_powerset.mp hsV) (by simp)
      have hcases : (x ∈ witA ∧ y ∈ witB) ∨ (x ∈ witB ∧ y ∈ witA) := by
        rcases mem_witA_or_witB x with hxA | hxB
        · rcases mem_witA_or_witB y with hyA | hyB
          · exact (hnA (by
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hxA
              · exact hyA)).elim
          · exact Or.inl ⟨hxA, hyB⟩
        · rcases mem_witA_or_witB y with hyA | hyB
          · exact Or.inr ⟨hxB, hyA⟩
          · exact (hnB (by
              intro z hz
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact hxB
              · exact hyB)).elim
      rcases hcases with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
      · refine mem_image.mpr ⟨(x, y), ?_, rfl⟩
        simp [A, B, hxV, hyV, hxA, hyB]
      · refine mem_image.mpr ⟨(y, x), ?_, ?_⟩
        · simp [A, B, hxV, hyV, hyA, hxB]
        · ext z; simp [or_comm]
    · intro hs
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hs
      have hx : x ∈ A := (mem_product.mp hxy).1
      have hy : y ∈ B := (mem_product.mp hxy).2
      have hxV : x ∈ V := (mem_inter.mp hx).1
      have hyV : y ∈ V := (mem_inter.mp hy).1
      have hxA : x ∈ witA := (mem_inter.mp hx).2
      have hyB : y ∈ witB := (mem_inter.mp hy).2
      have hne : x ≠ y := by
        intro hxyeq
        subst hxyeq
        exact disjoint_left.mp hAB hx hy
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hxV
        · exact hyV
      · refine ⟨card_pair hne, ?_, ?_⟩
        · intro hsub
          have : y ∈ witA := hsub (by simp)
          exact disjoint_left.mp witA_disjoint_witB this hyB
        · intro hsub
          have : x ∈ witB := hsub (by simp)
          exact disjoint_left.mp witA_disjoint_witB hxA this
  have hinj : ∀ p ∈ A ×ˢ B, ∀ q ∈ A ×ˢ B,
      ({p.1, p.2} : Finset (Fin 10)) = {q.1, q.2} → p = q := by
    intro p hp q hq heq
    have hpA : p.1 ∈ A := (mem_product.mp hp).1
    have hpB : p.2 ∈ B := (mem_product.mp hp).2
    have hqA : q.1 ∈ A := (mem_product.mp hq).1
    have hqB : q.2 ∈ B := (mem_product.mp hq).2
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin 10)) := by
      rw [← heq]; simp
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin 10)) := by
      rw [← heq]; simp
    have h1 : p.1 = q.1 := by
      simp only [mem_insert, mem_singleton] at hp1
      rcases hp1 with h | h
      · exact h
      · have : p.1 ∈ B := h ▸ hqB
        exact (disjoint_left.mp hAB hpA this).elim
    have h2 : p.2 = q.2 := by
      simp only [mem_insert, mem_singleton] at hp2
      rcases hp2 with h | h
      · have : p.2 ∈ A := h ▸ hqA
        exact (disjoint_left.mp hAB this hpB).elim
      · exact h
    exact Prod.ext h1 h2
  rw [himage, card_image_of_injOn hinj, card_product]

lemma sum_cross_zmod2 (V : Finset (Fin 10)) :
    ∑ s ∈ V.powerset, (if isCross s then (1 : ZMod 2) else 0) =
      (((V ∩ witA).card * (V ∩ witB).card : ℕ) : ZMod 2) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, cross_pairs_card]

lemma eval_twoBlockPolyQ (V : Finset (Fin 10)) :
    eval twoBlockPolyQ V =
      ((V ∩ witA).card : ZMod 2) + ((V ∩ witB).card : ZMod 2) +
        ((V ∩ witA).card : ZMod 2) * ((V ∩ witB).card : ZMod 2) := by
  rw [eval_twoBlockQ, twoBlockQ_eval_eq, sum_cross_zmod2, card_split V,
    Nat.cast_add, Nat.cast_mul]

lemma zmod2_eq_one_of_not_even {n : ℕ} (h : ¬ Even n) : (n : ZMod 2) = 1 := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact (h01 _).resolve_left (mt ZMod.natCast_eq_zero_iff_even.mp h)

/-- `q(V) = 0` iff both block weights are even. -/
lemma eval_twoBlockPolyQ_eq_zero_iff (V : Finset (Fin 10)) :
    eval twoBlockPolyQ V = 0 ↔
      Even (V ∩ witA).card ∧ Even (V ∩ witB).card := by
  rw [eval_twoBlockPolyQ]
  set a := (V ∩ witA).card
  set b := (V ∩ witB).card
  constructor
  · intro h
    by_cases ha : Even a
    · by_cases hb : Even b
      · exact ⟨ha, hb⟩
      · have ha0 : (a : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ha
        have hb1 : (b : ZMod 2) = 1 := zmod2_eq_one_of_not_even hb
        simp [ha0, hb1] at h
    · by_cases hb : Even b
      · have hb0 : (b : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hb
        have ha1 : (a : ZMod 2) = 1 := zmod2_eq_one_of_not_even ha
        simp [ha1, hb0] at h
      · have ha1 : (a : ZMod 2) = 1 := zmod2_eq_one_of_not_even ha
        have hb1 : (b : ZMod 2) = 1 := zmod2_eq_one_of_not_even hb
        simp [ha1, hb1] at h
        exact absurd h (by decide)
  · intro ⟨ha, hb⟩
    have ha0 : (a : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ha
    have hb0 : (b : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hb
    simp [ha0, hb0]

lemma powerset_card_one_zmod3 (V : Finset (Fin 10)) :
    ∑ s ∈ V.powerset, (if s.card = 1 then (1 : ZMod 3) else 0) =
      (V.card : ZMod 3) := by
  rw [← sum_filter, powerset_card_one, sum_image]
  · simp
  · intro i _ j _ hij
    simpa using hij

lemma twoBlockB_eval_eq (V : Finset (Fin 10)) :
    twoBlockB.eval V =
      (V.card : ZMod 3) +
        ∑ s ∈ V.powerset, (if isBlockPair s then (2 : ZMod 3) else 0) := by
  unfold CPoly.eval twoBlockB
  have hsplit :
      ∑ s ∈ V.powerset,
          (if s.card = 1 then (1 : ZMod 3) else if isBlockPair s then 2 else 0) =
        ∑ s ∈ V.powerset, (if s.card = 1 then (1 : ZMod 3) else 0) +
          ∑ s ∈ V.powerset, (if isBlockPair s then (2 : ZMod 3) else 0) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro s _
    by_cases h1 : s.card = 1
    · have : ¬ isBlockPair s := by
        intro hc
        exact (by decide : ¬ (1 = 2)) (h1.symm.trans hc.1)
      simp [h1, this]
    · simp [h1]
  rw [hsplit, powerset_card_one_zmod3]

lemma block_pairs_card (V : Finset (Fin 10)) :
    (V.powerset.filter isBlockPair).card =
      (V ∩ witA).card.choose 2 + (V ∩ witB).card.choose 2 := by
  classical
  have hsplit :
      V.powerset.filter isBlockPair =
        (V ∩ witA).powersetCard 2 ∪ (V ∩ witB).powersetCard 2 := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsV, hbp⟩ := mem_filter.mp hs
      obtain ⟨hcard, hsub⟩ := hbp
      have hsV' : s ⊆ V := mem_powerset.mp hsV
      rcases hsub with hA | hB
      · exact mem_union_left _ (mem_powersetCard.mpr ⟨subset_inter hsV' hA, hcard⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨subset_inter hsV' hB, hcard⟩)
    · intro hs
      rcases mem_union.mp hs with hA | hB
      · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
        refine mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans inter_subset_left), ?_⟩
        exact ⟨hcard, Or.inl (hsub.trans inter_subset_right)⟩
      · obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hB
        refine mem_filter.mpr ⟨mem_powerset.mpr (hsub.trans inter_subset_left), ?_⟩
        exact ⟨hcard, Or.inr (hsub.trans inter_subset_right)⟩
  have hdisj :
      Disjoint ((V ∩ witA).powersetCard 2) ((V ∩ witB).powersetCard 2) := by
    refine disjoint_left.mpr ?_
    intro s hsA hsB
    obtain ⟨hsubA, hcard⟩ := mem_powersetCard.mp hsA
    obtain ⟨hsubB, _⟩ := mem_powersetCard.mp hsB
    have hpos : 0 < s.card := by omega
    obtain ⟨x, hx⟩ := card_pos.mp hpos
    have hxA : x ∈ witA := (mem_inter.mp (hsubA hx)).2
    have hxB : x ∈ witB := (mem_inter.mp (hsubB hx)).2
    exact disjoint_left.mp witA_disjoint_witB hxA hxB
  rw [hsplit, card_union_of_disjoint hdisj, card_powersetCard, card_powersetCard]

lemma sum_blockPair_zmod3 (V : Finset (Fin 10)) :
    ∑ s ∈ V.powerset, (if isBlockPair s then (2 : ZMod 3) else 0) =
      (2 : ZMod 3) *
        (((V ∩ witA).card.choose 2 + (V ∩ witB).card.choose 2 : ℕ) : ZMod 3) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, block_pairs_card]
  ring

lemma choose_two_expand (n : ℕ) : n + 2 * n.choose 2 = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_two]
    have hsq : n ^ 2 = n * n := pow_two n
    nlinarith

lemma weight_sq_eq (n : ℕ) :
    (n : ZMod 3) + 2 * (n.choose 2 : ZMod 3) = (n : ZMod 3) ^ 2 := by
  have h := congrArg (fun m : ℕ => (m : ZMod 3)) (choose_two_expand n)
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h

lemma eval_twoBlockPolyB (V : Finset (Fin 10)) :
    eval twoBlockPolyB V =
      ((V ∩ witA).card : ZMod 3) ^ 2 + ((V ∩ witB).card : ZMod 3) ^ 2 := by
  rw [eval_twoBlockB, twoBlockB_eval_eq, sum_blockPair_zmod3, card_split V,
    Nat.cast_add, Nat.cast_add]
  have hA := weight_sq_eq (V ∩ witA).card
  have hB := weight_sq_eq (V ∩ witB).card
  rw [← hA, ← hB]
  ring

lemma even_le_five_cases {n : ℕ} (hn : n ≤ 5) (he : Even n) :
    n = 0 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨k, hk⟩ := he
  omega

lemma even_le_five_sq_eq_zero {n : ℕ} (hn : n ≤ 5) (he : Even n) :
    (n : ZMod 3) ^ 2 = 0 ↔ n = 0 := by
  rcases even_le_five_cases hn he with rfl | rfl | rfl
  · simp
  · decide
  · decide

lemma zmod3_sq_sum_eq_zero {x y : ZMod 3} (h : x ^ 2 + y ^ 2 = 0) :
    x ^ 2 = 0 ∧ y ^ 2 = 0 := by
  revert x y
  decide

/-- The witness is a weak-OR pair of degrees `(2, 2)` on `10` points. -/
theorem twoBlock_weakORPair : WeakORPair twoBlockPolyQ twoBlockPolyB := by
  intro V hV hboth
  have hq0 : eval twoBlockPolyQ V = 0 := hboth.1
  have hb0 : eval twoBlockPolyB V = 0 := hboth.2
  obtain ⟨heA, heB⟩ := (eval_twoBlockPolyQ_eq_zero_iff V).mp hq0
  have hb := eval_twoBlockPolyB V
  rw [hb] at hb0
  obtain ⟨hA0, hB0⟩ := zmod3_sq_sum_eq_zero hb0
  have hcardA : (V ∩ witA).card = 0 :=
    (even_le_five_sq_eq_zero (card_inter_witA_le V) heA).mp hA0
  have hcardB : (V ∩ witB).card = 0 :=
    (even_le_five_sq_eq_zero (card_inter_witB_le V) heB).mp hB0
  have hcard : V.card = 0 := by
    rw [card_split V, hcardA, hcardB]
  exact hV.ne_empty (card_eq_zero.mp hcard)

lemma twoBlockQ_not_symmetric :
    ¬ SwapInvariant twoBlockPolyQ (univ : Finset (Fin 10)) := by
  intro hswap
  let i0 : Fin 10 := ⟨0, by decide⟩
  let i1 : Fin 10 := ⟨1, by decide⟩
  let i5 : Fin 10 := ⟨5, by decide⟩
  have hcoeff : twoBlockPolyQ.coeff {i0, i1} =
      twoBlockPolyQ.coeff (({i0, i1} : Finset (Fin 10)).image (Equiv.swap i0 i5)) :=
    (hswap i0 (by simp) i5 (by simp) {i0, i1}).symm
  have himg : ({i0, i1} : Finset (Fin 10)).image (Equiv.swap i0 i5) = {i5, i1} := by
    decide
  have hnotcross : ¬ isCross ({i0, i1} : Finset (Fin 10)) := by
    intro hc
    exact hc.2.1 (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [mem_witA, i0]
      · simp [mem_witA, i1])
  have hcard01 : ({i0, i1} : Finset (Fin 10)).card ≠ 1 := by decide
  have hleft : twoBlockPolyQ.coeff {i0, i1} = 0 := by
    simp [twoBlockPolyQ, CPoly.toPoly, twoBlockQ, hcard01, hnotcross]
  have hcross : isCross ({i5, i1} : Finset (Fin 10)) := by
    refine ⟨by decide, ?_, ?_⟩
    · intro hsub
      have : i5 ∈ witA := hsub (by simp)
      simp [mem_witA, i5] at this
    · intro hsub
      have : i1 ∈ witB := hsub (by simp)
      simp [mem_witB, i1] at this
  have hcard51 : ({i5, i1} : Finset (Fin 10)).card ≠ 1 := by decide
  have hright : twoBlockPolyQ.coeff {i5, i1} = 1 := by
    simp [twoBlockPolyQ, CPoly.toPoly, twoBlockQ, hcard51, hcross]
  rw [himg] at hcoeff
  rw [hleft, hright] at hcoeff
  exact zero_ne_one hcoeff

/-- **Non-symmetric `d = 2`, `N = 10` witness.** The pair
`q = OR(par_A, par_B)`, `b = w_A² + w_B²` is a weak-OR pair of degree `2`
on `10` points, and `q` is not swap-invariant. This beats the symmetric
`d = 2` ceiling `8`. -/
theorem twoBlock_witness_ten :
    WeakORPair twoBlockPolyQ twoBlockPolyB ∧
      ¬ SwapInvariant twoBlockPolyQ (univ : Finset (Fin 10)) ∧
      8 < 10 :=
  ⟨twoBlock_weakORPair, twoBlockQ_not_symmetric, by decide⟩

end NormFormCap
end Mod6Statements
