import Mod6WeakOR.CubeLemmas

/-!
# Glued-flat and `Δ`-chain weak-OR obstructions

A degree-`≤ a` binary polynomial sums to `0` on every affine `k`-flat with
`a < k`, including the degenerate case of linearly dependent directions.
The dual Reed–Muller code therefore contains every such flat, and every
symmetric difference of such flats.

If the odd-multiplicity set `C` of a family of `(a+1)`-flats contains the
origin, and the ternary partner `F` vanishes on every nonempty point of `C`,
then `(q, F)` cannot be a weak-OR pair: weak-OR would force `q = 1` on the
odd number of nonempty points of `C`, so the `F₂`-sum of `q` on `C` would
be `1`, contradicting the dual vanishing.

The same parity argument applies to an arbitrary even dual codeword through
the origin. Two special cases are the glued flats `F₁ Δ F₂`: a line-glued
pair has weight `2^{a+2} - 4` (weight `12` at `a = 2`), and a point-glued
pair has weight `2^{a+2} - 2` (weight `14` at `a = 2`).
-/

open Finset
open scoped symmDiff

namespace Mod6Statements

/-! ## `F₂` bits, affine combinations, and flats -/

/-- The `F₂`-bit of membership of `x` in `V`. -/
def memBit {ι : Type} [DecidableEq ι] (x : ι) (V : Finset ι) : ZMod 2 :=
  if x ∈ V then 1 else 0

lemma memBit_eq_one_iff {ι : Type} [DecidableEq ι] {x : ι} {V : Finset ι} :
    memBit x V = 1 ↔ x ∈ V := by
  unfold memBit
  split_ifs with h <;> simp [h]

lemma memBit_eq_zero_iff {ι : Type} [DecidableEq ι] {x : ι} {V : Finset ι} :
    memBit x V = 0 ↔ x ∉ V := by
  unfold memBit
  split_ifs with h <;> simp [h]

lemma memBit_empty {ι : Type} [DecidableEq ι] (x : ι) :
    memBit x (∅ : Finset ι) = 0 := by
  simp [memBit]

lemma memBit_symmDiff {ι : Type} [DecidableEq ι] (x : ι) (A B : Finset ι) :
    memBit x (A ∆ B) = memBit x A + memBit x B := by
  unfold memBit
  by_cases hA : x ∈ A
  · by_cases hB : x ∈ B
    · simp [hA, hB, mem_symmDiff]
      decide
    · simp [hA, hB, mem_symmDiff]
  · by_cases hB : x ∈ B
    · simp [hA, hB, mem_symmDiff]
    · simp [hA, hB, mem_symmDiff]

lemma eq_of_memBit_eq {ι : Type} [DecidableEq ι] {A B : Finset ι}
    (h : ∀ x, memBit x A = memBit x B) : A = B := by
  ext x
  constructor
  · intro hx
    have : memBit x A = 1 := (memBit_eq_one_iff).2 hx
    exact (memBit_eq_one_iff).1 (h x ▸ this)
  · intro hx
    have : memBit x B = 1 := (memBit_eq_one_iff).2 hx
    exact (memBit_eq_one_iff).1 ((h x).symm ▸ this)

/-- Symmetric difference of the directions indexed by `S`. -/
def xorDirs {ι : Type} [DecidableEq ι] {k : ℕ}
    (v : Fin k → Finset ι) (S : Finset (Fin k)) : Finset ι :=
  S.fold (fun A B => A ∆ B) (∅ : Finset ι) v

/-- Affine flat point `p Δ (Δ_{i ∈ S} v i)`. -/
def flatVec {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) (S : Finset (Fin k)) : Finset ι :=
  p ∆ xorDirs v S

lemma xorDirs_empty {ι : Type} [DecidableEq ι] {k : ℕ} (v : Fin k → Finset ι) :
    xorDirs v ∅ = ∅ :=
  fold_empty

lemma xorDirs_insert {ι : Type} [DecidableEq ι] {k : ℕ}
    (v : Fin k → Finset ι) {i : Fin k} {S : Finset (Fin k)} (hi : i ∉ S) :
    xorDirs v (insert i S) = v i ∆ xorDirs v S :=
  fold_insert hi

lemma memBit_xorDirs {ι : Type} [DecidableEq ι] {k : ℕ}
    (v : Fin k → Finset ι) (S : Finset (Fin k)) (x : ι) :
    memBit x (xorDirs v S) = ∑ i ∈ S, memBit x (v i) := by
  induction S using Finset.induction_on with
  | empty =>
      simp [xorDirs_empty, memBit_empty]
  | insert i S hi ih =>
      rw [xorDirs_insert v hi, memBit_symmDiff, ih, sum_insert hi]

lemma memBit_flatVec {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) (S : Finset (Fin k)) (x : ι) :
    memBit x (flatVec p v S) = memBit x p + ∑ i ∈ S, memBit x (v i) := by
  rw [flatVec, memBit_symmDiff, memBit_xorDirs]

lemma xorDirs_symmDiff {ι : Type} [DecidableEq ι] {k : ℕ}
    (v : Fin k → Finset ι) (S T : Finset (Fin k)) :
    xorDirs v (S ∆ T) = xorDirs v S ∆ xorDirs v T := by
  refine eq_of_memBit_eq ?_
  intro x
  rw [memBit_xorDirs, memBit_symmDiff, memBit_xorDirs, memBit_xorDirs]
  -- Expand membership in `S ∆ T` as an `F₂` sum of bits.
  have hbit : ∀ i, memBit i (S ∆ T) = memBit i S + memBit i T :=
    fun i => memBit_symmDiff i S T
  have hsum :
      ∑ i ∈ (S ∆ T), memBit x (v i) =
        ∑ i : Fin k, memBit i (S ∆ T) * memBit x (v i) := by
    simp_rw [hbit]
    -- `∑ i ∈ S ∆ T, b i = ∑ i, bit(S ∆ T) i * b i`
    have hchar : ∀ U : Finset (Fin k),
        ∑ i ∈ U, memBit x (v i) = ∑ i : Fin k, memBit i U * memBit x (v i) := by
      intro U
      rw [← sum_subset (subset_univ U)]
      · refine sum_congr rfl ?_
        intro i hi
        simp [memBit, hi]
      · intro i _ hi
        simp [memBit, hi]
    rw [hchar (S ∆ T)]
    refine sum_congr rfl ?_
    intro i _
    rw [hbit i, add_mul]
  have hS :
      ∑ i ∈ S, memBit x (v i) = ∑ i : Fin k, memBit i S * memBit x (v i) := by
    rw [← sum_subset (subset_univ S)]
    · refine sum_congr rfl ?_
      intro i hi
      simp [memBit, hi]
    · intro i _ hi
      simp [memBit, hi]
  have hT :
      ∑ i ∈ T, memBit x (v i) = ∑ i : Fin k, memBit i T * memBit x (v i) := by
    rw [← sum_subset (subset_univ T)]
    · refine sum_congr rfl ?_
      intro i hi
      simp [memBit, hi]
    · intro i _ hi
      simp [memBit, hi]
  rw [hsum, hS, hT, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [hbit i, add_mul]

/-- `F₂`-linear independence of a family of directions in `Finset ι`. -/
def DirsIndependent {ι : Type} [DecidableEq ι] {k : ℕ}
    (v : Fin k → Finset ι) : Prop :=
  ∀ S : Finset (Fin k), xorDirs v S = ∅ → S = ∅

lemma xorDirs_injective {ι : Type} [DecidableEq ι] {k : ℕ}
    {v : Fin k → Finset ι} (hv : DirsIndependent v) :
    Function.Injective (xorDirs v) := by
  intro S T hST
  have h0 : xorDirs v (S ∆ T) = ∅ := by
    rw [xorDirs_symmDiff, hST]
    simp
  have : S ∆ T = ∅ := hv _ h0
  exact symmDiff_eq_empty.mp this

lemma flatVec_injective {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) {v : Fin k → Finset ι} (hv : DirsIndependent v) :
    Function.Injective (flatVec p v) := by
  intro S T hST
  apply xorDirs_injective hv
  have := congrArg (fun U => p ∆ U) hST
  simpa [flatVec, symmDiff_symmDiff_cancel_left] using this

/-- The affine `k`-flat through `p` with directions `v`. -/
def affineFlat {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) : Finset (Finset ι) :=
  (univ : Finset (Finset (Fin k))).image (flatVec p v)

lemma mem_affineFlat {ι : Type} [DecidableEq ι] {k : ℕ}
    {p : Finset ι} {v : Fin k → Finset ι} {V : Finset ι} :
    V ∈ affineFlat p v ↔ ∃ S : Finset (Fin k), flatVec p v S = V := by
  simp [affineFlat]

lemma affineFlat_card {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) {v : Fin k → Finset ι} (hv : DirsIndependent v) :
    (affineFlat p v).card = 2 ^ k := by
  rw [affineFlat, card_image_of_injective _ (flatVec_injective p hv), card_univ,
    Fintype.card_finset, Fintype.card_fin]

lemma even_affineFlat_card {ι : Type} [DecidableEq ι] {a : ℕ}
    (p : Finset ι) {v : Fin (a + 1) → Finset ι} (hv : DirsIndependent v) :
    Even (affineFlat p v).card := by
  rw [affineFlat_card p hv, pow_succ]
  exact Even.mul_left even_two _

/-- A set of points of the Boolean cube is an affine `k`-flat. -/
def IsAffineFlat {ι : Type} [DecidableEq ι] (k : ℕ)
    (F : Finset (Finset ι)) : Prop :=
  ∃ (p : Finset ι) (v : Fin k → Finset ι),
    DirsIndependent v ∧ F = affineFlat p v

/-- Odd-multiplicity set of a finite family, i.e. iterated symmetric difference. -/
def deltaChain {ι : Type} [DecidableEq ι] {m : ℕ}
    (Fl : Fin m → Finset (Finset ι)) : Finset (Finset ι) :=
  (univ : Finset (Fin m)).fold (fun A B => A ∆ B) (∅ : Finset (Finset ι)) Fl

/-! ## Cube coordinates and affine forms -/

/-- Characteristic vector of a subset of `Fin k`. -/
def charFun {k : ℕ} (S : Finset (Fin k)) : Fin k → ZMod 2 :=
  fun i => if i ∈ S then 1 else 0

/-- Support of a vector in `(ZMod 2)^k`. -/
def supportFun {k : ℕ} (ε : Fin k → ZMod 2) : Finset (Fin k) :=
  univ.filter fun i => ε i = 1

lemma charFun_apply_mem {k : ℕ} {S : Finset (Fin k)} {i : Fin k} (hi : i ∈ S) :
    charFun S i = 1 := by
  simp [charFun, hi]

lemma charFun_apply_notMem {k : ℕ} {S : Finset (Fin k)} {i : Fin k} (hi : i ∉ S) :
    charFun S i = 0 := by
  simp [charFun, hi]

lemma supportFun_charFun {k : ℕ} (S : Finset (Fin k)) :
    supportFun (charFun S) = S := by
  ext i
  simp [supportFun, charFun]

lemma charFun_supportFun {k : ℕ} (ε : Fin k → ZMod 2) :
    charFun (supportFun ε) = ε := by
  funext i
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 (ε i) with h | h
  · simp [charFun, supportFun, h]
  · simp [charFun, supportFun, h]

lemma sum_finset_eq_sum_fun {k : ℕ} (f : Finset (Fin k) → ZMod 2) :
    ∑ S : Finset (Fin k), f S = ∑ ε : Fin k → ZMod 2, f (supportFun ε) := by
  refine sum_nbij' charFun supportFun (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun S _ => supportFun_charFun S) (fun ε _ => charFun_supportFun ε) ?_
  intro S _
  rw [supportFun_charFun]

lemma sum_mul_charFun {k : ℕ} (S : Finset (Fin k)) (b : Fin k → ZMod 2) :
    ∑ i ∈ S, b i = ∑ i : Fin k, b i * charFun S i := by
  rw [← sum_subset (subset_univ S)]
  · refine sum_congr rfl ?_
    intro i hi
    simp [charFun, hi]
  · intro i _ hi
    simp [charFun, hi]

lemma memBit_flatVec_supportFun {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) (ε : Fin k → ZMod 2) (x : ι) :
    memBit x (flatVec p v (supportFun ε)) =
      memBit x p + ∑ t : Fin k, memBit x (v t) * ε t := by
  rw [memBit_flatVec, sum_mul_charFun, charFun_supportFun]

/-- Evaluation of an affine form on the `k`-cube. -/
def affineEval {k : ℕ} (c0 : ZMod 2) (c : Fin k → ZMod 2)
    (ε : Fin k → ZMod 2) : ZMod 2 :=
  c0 + ∑ t, c t * ε t

lemma affineEval_add {k : ℕ} (c0 : ZMod 2) (c : Fin k → ZMod 2)
    (ε δ : Fin k → ZMod 2) :
    affineEval c0 c (ε + δ) = affineEval c0 c ε + ∑ t, c t * δ t := by
  unfold affineEval
  have hsplit : ∑ t, c t * (ε + δ) t = ∑ t, c t * ε t + ∑ t, c t * δ t := by
    simp [Pi.add_apply, mul_add, sum_add_distrib]
  rw [hsplit, add_assoc]

lemma exists_common_kernel_subtype {ι : Type} [DecidableEq ι] {k : ℕ}
    {s : Finset ι} (hs : s.card < k) (c : {x // x ∈ s} → Fin k → ZMod 2) :
    ∃ δ : Fin k → ZMod 2, δ ≠ 0 ∧ ∀ x, ∑ t, c x t * δ t = 0 := by
  let φ : (Fin k → ZMod 2) →ₗ[ZMod 2] ({x // x ∈ s} → ZMod 2) :=
    { toFun := fun δ x => ∑ t, c x t * δ t
      map_add' := by
        intro δ δ'
        funext x
        simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro a δ
        funext x
        simp [mul_sum, mul_left_comm] }
  have hlt : Module.finrank (ZMod 2) ({x // x ∈ s} → ZMod 2) <
      Module.finrank (ZMod 2) (Fin k → ZMod 2) := by
    simp [Fintype.card_fin, Fintype.card_coe, hs]
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := φ) hlt
  obtain ⟨δ, hδmem, hδ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨δ, hδ, ?_⟩
  intro x
  have hf : φ δ = 0 := by
    simpa [LinearMap.mem_ker] using hδmem
  exact congrFun hf x

lemma sum_invariant_add_cube {k : ℕ} (f : (Fin k → ZMod 2) → ZMod 2)
    {δ : Fin k → ZMod 2} (hδ : δ ≠ 0) (hinv : ∀ ε, f (ε + δ) = f ε) :
    ∑ ε, f ε = 0 := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, δ t = 1 := by
    obtain ⟨t, ht0⟩ : ∃ t, δ t ≠ 0 := by
      contrapose! hδ
      funext t
      exact hδ t
    have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    exact ⟨t, (h01 (δ t)).resolve_left ht0⟩
  let S0 := univ.filter (fun ε : Fin k → ZMod 2 => ε t = 0)
  let S1 := univ.filter (fun ε : Fin k → ZMod 2 => ε t ≠ 0)
  have hU : S0 ∪ S1 = univ := by
    ext ε
    by_cases hε : ε t = 0
    · simp [S0, S1, hε]
    · simp [S0, S1, hε]
  have hD : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro ε h0 h1
    exact (mem_filter.mp h1).2 (mem_filter.mp h0).2
  have hadd2 : δ + δ = 0 := by
    funext j
    simp only [Pi.add_apply, Pi.zero_apply]
    have : ∀ c : ZMod 2, c + c = 0 := by decide
    exact this _
  have hS1 : S1 = S0.image (fun ε => ε + δ) := by
    ext ε
    constructor
    · intro hε
      have hε1 : ε t = 1 := by
        have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
        exact (h01 (ε t)).resolve_left (mem_filter.mp hε).2
      refine mem_image.mpr ⟨ε + δ, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simp only [Pi.add_apply, hε1, ht]
        decide
      · funext j
        simp only [Pi.add_apply]
        have h2 : δ j + δ j = 0 := by
          simpa [Pi.add_apply, Pi.zero_apply] using congrFun hadd2 j
        rw [add_assoc, h2, add_zero]
    · intro hε
      obtain ⟨η, hη, rfl⟩ := mem_image.mp hε
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [Pi.add_apply, (mem_filter.mp hη).2, ht]
      decide
  rw [← hU, sum_union hD]
  have hinj : Set.InjOn (fun ε => ε + δ) (↑S0) := by
    intro a _ b _ hab
    funext j
    have hcoord : ∀ u v w : ZMod 2, u + w = v + w → u = v := by decide
    exact hcoord _ _ _ (congrFun hab j)
  have hre : ∑ ε ∈ S1, f ε = ∑ ε ∈ S0, f (ε + δ) := by
    rw [hS1, sum_image hinj]
  rw [hre, ← sum_add_distrib]
  apply sum_eq_zero
  intro ε _
  rw [hinv]
  have : ∀ c : ZMod 2, c + c = 0 := by decide
  exact this _

lemma sum_prod_affine_eq_zero {ι : Type} [DecidableEq ι] {k : ℕ}
    {s : Finset ι} (hs : s.card < k)
    (c0 : {x // x ∈ s} → ZMod 2) (c : {x // x ∈ s} → Fin k → ZMod 2) :
    ∑ ε : Fin k → ZMod 2, ∏ x : {x // x ∈ s}, affineEval (c0 x) (c x) ε = 0 := by
  obtain ⟨δ, hδ, hann⟩ := exists_common_kernel_subtype hs c
  refine sum_invariant_add_cube _ hδ ?_
  intro ε
  refine prod_congr rfl ?_
  intro x _
  rw [affineEval_add, hann x, add_zero]

/-! ## Affine-flat sum vanishing -/

/-- Finite universe containing every point of the affine parametrization. -/
def flatHull {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) : Finset ι :=
  p ∪ univ.biUnion v

lemma xorDirs_subset_hull {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) (S : Finset (Fin k)) :
    xorDirs v S ⊆ flatHull p v := by
  intro x hx
  -- If `x` lies in the XOR of a subfamily, it lies in some direction.
  have : ∃ i ∈ S, x ∈ v i := by
    by_contra h
    push Not at h
    have hbits : memBit x (xorDirs v S) = 0 := by
      rw [memBit_xorDirs]
      apply sum_eq_zero
      intro i hi
      exact (memBit_eq_zero_iff).2 (h i hi)
    have hx1 : memBit x (xorDirs v S) = 1 := (memBit_eq_one_iff).2 hx
    rw [hbits] at hx1
    exact zero_ne_one hx1
  obtain ⟨i, _, hxi⟩ := this
  exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hxi⟩)

lemma flatVec_subset_hull {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) (S : Finset (Fin k)) :
    flatVec p v S ⊆ flatHull p v := by
  intro x hx
  have hx' : x ∈ p ∆ xorDirs v S := hx
  rw [mem_symmDiff] at hx'
  rcases hx' with ⟨hp, _⟩ | ⟨hv, _⟩
  · exact mem_union_left _ hp
  · exact xorDirs_subset_hull p v S hv

lemma eval_eq_sum_ite_subset {ι : Type} [DecidableEq ι] {d : ℕ}
    (q : Poly (ZMod 2) ι d) {U V : Finset ι} (hV : V ⊆ U) :
    eval q V = ∑ s ∈ U.powerset, if s ⊆ V then q.coeff s else 0 := by
  unfold eval
  have hfilter : U.powerset.filter (fun s => s ⊆ V) = V.powerset := by
    ext s
    simp only [mem_filter, mem_powerset]
    constructor
    · intro h
      exact h.2
    · intro hs
      exact ⟨hs.trans hV, hs⟩
  rw [← hfilter, sum_filter]

lemma ite_subset_eq_prod_memBit {ι : Type} [DecidableEq ι]
    (s V : Finset ι) :
    (if s ⊆ V then (1 : ZMod 2) else 0) = ∏ x ∈ s, memBit x V := by
  by_cases hs : s ⊆ V
  · simp only [hs, ite_true]
    exact (prod_eq_one (fun x hx => (memBit_eq_one_iff (x := x) (V := V)).2 (hs hx))).symm
  · simp only [hs, ite_false]
    obtain ⟨x, hx, hxV⟩ := not_subset.mp hs
    exact (prod_eq_zero (s := s) (f := fun y => memBit y V) hx
      ((memBit_eq_zero_iff (x := x) (V := V)).2 hxV)).symm

lemma prod_subtype_eq_prod {ι : Type} [DecidableEq ι]
    (s : Finset ι) (f : ι → ZMod 2) :
    ∏ x : {x // x ∈ s}, f x.1 = ∏ x ∈ s, f x :=
  prod_coe_sort s f

lemma sum_indicator_flat_eq_zero {ι : Type} [DecidableEq ι] {k : ℕ}
    (p : Finset ι) (v : Fin k → Finset ι) {s : Finset ι} (hs : s.card < k) :
    ∑ S : Finset (Fin k),
        (if s ⊆ flatVec p v S then (1 : ZMod 2) else 0) = 0 := by
  rw [sum_finset_eq_sum_fun]
  have hprod : ∀ ε : Fin k → ZMod 2,
      (if s ⊆ flatVec p v (supportFun ε) then (1 : ZMod 2) else 0) =
        ∏ x : {x // x ∈ s},
          affineEval (memBit x.1 p) (fun t => memBit x.1 (v t)) ε := by
    intro ε
    rw [ite_subset_eq_prod_memBit, ← prod_subtype_eq_prod]
    refine prod_congr rfl ?_
    intro x _
    rw [memBit_flatVec_supportFun]
    rfl
  simp_rw [hprod]
  exact sum_prod_affine_eq_zero hs _ _

/-- **Affine `(a+1)`-flat sum vanishing.** A degree-`≤ a` binary polynomial
sums to `0` over the `2^k` points of an affine `k`-flat parametrization,
for every `k > a`. The identity holds even when the directions are linearly
dependent. -/
theorem sum_eval_affineFlat_eq_zero {ι : Type} [DecidableEq ι] {a k : ℕ}
    (q : Poly (ZMod 2) ι a) (ha : a < k)
    (p : Finset ι) (v : Fin k → Finset ι) :
    ∑ S : Finset (Fin k), eval q (flatVec p v S) = 0 := by
  classical
  let U := flatHull p v
  have hU : ∀ S, flatVec p v S ⊆ U := flatVec_subset_hull p v
  have hrew : ∀ S,
      eval q (flatVec p v S) =
        ∑ s ∈ U.powerset,
          (if s ⊆ flatVec p v S then q.coeff s else 0) :=
    fun S => eval_eq_sum_ite_subset q (hU S)
  simp_rw [hrew]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  by_cases hzero : s.card = 0 ∨ a < s.card
  · have hc : q.coeff s = 0 := q.coeff_eq_zero s hzero
    simp [hc]
  · have hlt : s.card < k := by
      push Not at hzero
      omega
    have hfactor :
        ∑ S : Finset (Fin k),
            (if s ⊆ flatVec p v S then q.coeff s else 0) =
          q.coeff s *
            ∑ S : Finset (Fin k),
              (if s ⊆ flatVec p v S then (1 : ZMod 2) else 0) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro S _
      split_ifs <;> simp
    rw [hfactor, sum_indicator_flat_eq_zero p v hlt, mul_zero]

/-- When the directions are independent, the parametrized sum is the sum of
`eval q` over the `2^k`-element affine flat. -/
theorem sum_eval_affineFlat_image_eq_zero {ι : Type} [DecidableEq ι] {a k : ℕ}
    (q : Poly (ZMod 2) ι a) (ha : a < k)
    (p : Finset ι) {v : Fin k → Finset ι} (hv : DirsIndependent v) :
    ∑ V ∈ affineFlat p v, eval q V = 0 := by
  rw [affineFlat, sum_image (flatVec_injective p hv).injOn]
  exact sum_eval_affineFlat_eq_zero q ha p v

lemma sum_eval_of_isAffineFlat {ι : Type} [DecidableEq ι] {a k : ℕ}
    (q : Poly (ZMod 2) ι a) (ha : a < k) {F : Finset (Finset ι)}
    (hF : IsAffineFlat k F) :
    ∑ V ∈ F, eval q V = 0 := by
  obtain ⟨p, v, hv, rfl⟩ := hF
  exact sum_eval_affineFlat_image_eq_zero q ha p hv

lemma card_of_isAffineFlat {ι : Type} [DecidableEq ι] {k : ℕ}
    {F : Finset (Finset ι)} (hF : IsAffineFlat k F) :
    F.card = 2 ^ k := by
  obtain ⟨p, v, hv, rfl⟩ := hF
  exact affineFlat_card p hv

lemma even_card_of_isAffineFlat {ι : Type} [DecidableEq ι] {a : ℕ}
    {F : Finset (Finset ι)} (hF : IsAffineFlat (a + 1) F) :
    Even F.card := by
  rw [card_of_isAffineFlat hF, pow_succ]
  exact Even.mul_left even_two _

/-! ## Symmetric-difference calculus over `ZMod 2` -/

lemma card_symmDiff_add_two_inter {α : Type} [DecidableEq α]
    (A B : Finset α) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hΔ : (A ∆ B).card = (A \ B).card + (B \ A).card := by
    rw [symmDiff_def, card_union_of_disjoint]
    exact disjoint_sdiff_sdiff
  have hA : A.card = (A \ B).card + (A ∩ B).card :=
    (card_sdiff_add_card_inter A B).symm
  have hB : B.card = (B \ A).card + (A ∩ B).card := by
    rw [inter_comm, ← card_sdiff_add_card_inter B A]
  rw [hΔ, hA, hB]
  ring

lemma even_card_symmDiff {α : Type} [DecidableEq α] {A B : Finset α}
    (hA : Even A.card) (hB : Even B.card) : Even (A ∆ B).card := by
  have hsum : Even (A.card + B.card) := hA.add hB
  have htwo : Even (2 * (A ∩ B).card) := even_two_mul _
  have heq : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card :=
    card_symmDiff_add_two_inter A B
  have heven_lhs_add : Even ((A ∆ B).card + 2 * (A ∩ B).card) := by
    rwa [heq]
  exact (Nat.even_add.mp heven_lhs_add).2 htwo

lemma even_card_deltaChain {ι : Type} [DecidableEq ι] {m : ℕ}
    (Fl : Fin m → Finset (Finset ι))
    (hFl : ∀ i, Even (Fl i).card) :
    Even (deltaChain Fl).card := by
  unfold deltaChain
  refine Finset.induction_on (univ : Finset (Fin m)) ?_ ?_
  · simp [fold_empty]
  · intro i s hi ih
    rw [fold_insert hi]
    exact even_card_symmDiff (hFl i) ih

lemma sum_symmDiff_zmod2 {α : Type} [DecidableEq α]
    (A B : Finset α) (f : α → ZMod 2) :
    ∑ x ∈ A ∆ B, f x = (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hΔ : A ∆ B = (A \ B) ∪ (B \ A) := rfl
  have hA : ∑ x ∈ A, f x = (∑ x ∈ A \ B, f x) + ∑ x ∈ A ∩ B, f x := by
    rw [← sum_union]
    · congr 1
      exact (sdiff_union_inter A B).symm
    · exact disjoint_sdiff_inter A B
  have hB : ∑ x ∈ B, f x = (∑ x ∈ B \ A, f x) + ∑ x ∈ A ∩ B, f x := by
    rw [inter_comm A B, ← sum_union]
    · congr 1
      exact (sdiff_union_inter B A).symm
    · exact disjoint_sdiff_inter B A
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [hΔ, sum_union hdisj, hA, hB]
  -- `(sA + i) + (sB + i) = sA + sB`
  calc
    (∑ x ∈ A \ B, f x) + ∑ x ∈ B \ A, f x
        = (∑ x ∈ A \ B, f x) + ∑ x ∈ B \ A, f x +
            ((∑ x ∈ A ∩ B, f x) + ∑ x ∈ A ∩ B, f x) := by
          rw [htwo, add_zero]
    _ = ((∑ x ∈ A \ B, f x) + ∑ x ∈ A ∩ B, f x) +
          ((∑ x ∈ B \ A, f x) + ∑ x ∈ A ∩ B, f x) := by
          ac_rfl

lemma sum_deltaChain_zmod2 {ι : Type} [DecidableEq ι] {m : ℕ}
    (Fl : Fin m → Finset (Finset ι)) (f : Finset ι → ZMod 2) :
    ∑ V ∈ deltaChain Fl, f V = ∑ i, ∑ V ∈ Fl i, f V := by
  unfold deltaChain
  refine Finset.induction_on (univ : Finset (Fin m)) ?_ ?_
  · simp [fold_empty]
  · intro i s hi ih
    rw [fold_insert hi, sum_symmDiff_zmod2, ih, sum_insert hi]

/-! ## Dual-codeword and `Δ`-chain obstructions -/

lemma zmod2_ne_zero_eq_one {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  have h : x = 0 ∨ x = 1 := by revert x; decide
  exact h.resolve_left hx

lemma odd_card_erase_of_even_mem {α : Type} [DecidableEq α]
    {C : Finset α} {x : α} (hx : x ∈ C) (he : Even C.card) :
    Odd (C.erase x).card := by
  have hcard : (C.erase x).card + 1 = C.card := card_erase_add_one hx
  rw [← hcard] at he
  exact Nat.not_even_iff_odd.1 (Nat.even_add_one.1 he)

/-- Fixed-polynomial form of the dual-codeword criterion. -/
theorem no_weakORPair_of_even_circuit {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (C : Finset (Finset ι))
    (h0 : ∅ ∈ C) (heven : Even C.card)
    (hsum : ∑ V ∈ C, eval q V = 0)
    (hF : ∀ V ∈ C, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F := by
  intro hpair
  have hsplit : ∑ V ∈ C, eval q V = ∑ V ∈ C.erase ∅, eval q V := by
    rw [← sum_erase_add C (eval q) h0, eval_empty, add_zero]
  have hone : ∀ V ∈ C.erase ∅, eval q V = 1 := by
    intro V hV
    have hVC : V ∈ C := mem_of_mem_erase hV
    have hne : V.Nonempty := ne_empty_iff_nonempty.1 (ne_of_mem_erase hV)
    have hF0 : eval F V = 0 := hF V hVC hne
    have hqne : eval q V ≠ 0 := fun hq0 => hpair V hne ⟨hq0, hF0⟩
    exact zmod2_ne_zero_eq_one hqne
  have hsum1 : ∑ V ∈ C, eval q V = 1 := by
    rw [hsplit, sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one]
    exact Odd.natCast_zmod_two (odd_card_erase_of_even_mem h0 heven)
  rw [hsum] at hsum1
  exact zero_ne_one hsum1

/-- **General odd-circuit / dual-codeword criterion.** An even set `C` of
cube points that contains the origin, on which every degree-`≤ a` binary
polynomial sums to `0`, and on which `F` vanishes off the origin, obstructs
every weak-OR pair with partner `F`. -/
theorem no_weakORPair_of_dualCodeword {ι : Type} [DecidableEq ι] {a b : ℕ}
    (C : Finset (Finset ι)) (F : Poly (ZMod 3) ι b)
    (h0 : ∅ ∈ C) (heven : Even C.card)
    (hdual : ∀ q : Poly (ZMod 2) ι a, ∑ V ∈ C, eval q V = 0)
    (hF : ∀ V ∈ C, V.Nonempty → eval F V = 0)
    (q : Poly (ZMod 2) ι a) :
    ¬ WeakORPair q F :=
  no_weakORPair_of_even_circuit q F C h0 heven (hdual q) hF

/-- Family form of the `Δ`-chain obstruction: even sets on which `q` sums
to `0`. -/
theorem no_weakORPair_of_deltaChain {ι : Type} [DecidableEq ι] {a b m : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (Fl : Fin m → Finset (Finset ι))
    (heven : ∀ i, Even (Fl i).card)
    (hsum : ∀ i, ∑ V ∈ Fl i, eval q V = 0)
    (h0 : ∅ ∈ deltaChain Fl)
    (hF : ∀ V ∈ deltaChain Fl, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F := by
  refine no_weakORPair_of_even_circuit q F (deltaChain Fl) h0
    (even_card_deltaChain Fl heven) ?_ hF
  rw [sum_deltaChain_zmod2]
  exact sum_eq_zero fun i _ => hsum i

/-- **General `m`-flat `Δ`-chain obstruction.** If `F₁, …, Fₘ` are affine
`(a+1)`-flats, `C` is their symmetric difference, `∅ ∈ C`, and `F` vanishes
on every nonempty point of `C`, then `(q, F)` is not a weak-OR pair. -/
theorem no_weakORPair_of_flatDeltaChain {ι : Type} [DecidableEq ι] {a b m : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (Fl : Fin m → Finset (Finset ι))
    (hFl : ∀ i, IsAffineFlat (a + 1) (Fl i))
    (h0 : ∅ ∈ deltaChain Fl)
    (hF : ∀ V ∈ deltaChain Fl, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F :=
  no_weakORPair_of_deltaChain q F Fl
    (fun i => even_card_of_isAffineFlat (hFl i))
    (fun i => sum_eval_of_isAffineFlat q (Nat.lt_succ_self a) (hFl i))
    h0 hF

/-! ## Glued flats `F₁ Δ F₂` -/

lemma empty_mem_symmDiff_of_left {ι : Type} [DecidableEq ι]
    {F1 F2 : Finset (Finset ι)} (h1 : ∅ ∈ F1) (h2 : ∅ ∉ F2) :
    ∅ ∈ F1 ∆ F2 :=
  mem_symmDiff.2 (Or.inl ⟨h1, h2⟩)

lemma card_symmDiff_of_card_inter {α : Type} [DecidableEq α]
    {A B : Finset α} {n r : ℕ}
    (hA : A.card = n) (hB : B.card = n) (hinter : (A ∩ B).card = r)
    (hr : 2 * r ≤ n + n) :
    (A ∆ B).card = n + n - 2 * r := by
  have h := card_symmDiff_add_two_inter A B
  rw [hA, hB, hinter] at h
  omega

/-- **Glued-flat (`F₁ Δ F₂`) obstruction.** If `F₁` and `F₂` are affine
`(a+1)`-flats, the origin lies in `F₁` but not in `F₂`, and `F` vanishes on
every nonempty point of `F₁ Δ F₂`, then `(q, F)` is not a weak-OR pair. -/
theorem no_weakORPair_of_gluedFlats {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (F1 F2 : Finset (Finset ι))
    (h1 : IsAffineFlat (a + 1) F1) (h2 : IsAffineFlat (a + 1) F2)
    (hempty1 : ∅ ∈ F1) (hempty2 : ∅ ∉ F2)
    (hF : ∀ V ∈ F1 ∆ F2, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F := by
  let Fl : Fin 2 → Finset (Finset ι) := fun i => if i = 0 then F1 else F2
  have hFl : ∀ i, IsAffineFlat (a + 1) (Fl i) := by
    intro i
    by_cases hi : i = 0
    · simp [Fl, hi, h1]
    · simp [Fl, hi, h2]
  have hC : deltaChain Fl = F1 ∆ F2 := by
    unfold deltaChain Fl
    -- `univ` on `Fin 2` is `{0, 1}`.
    have huniv : (univ : Finset (Fin 2)) = {0, 1} := by
      ext i
      fin_cases i <;> simp
    rw [huniv]
    have h01 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by simp
    rw [fold_insert h01, fold_singleton]
    simp
  refine no_weakORPair_of_flatDeltaChain q F Fl hFl ?_ ?_
  · rw [hC]
    exact empty_mem_symmDiff_of_left hempty1 hempty2
  · intro V hV hne
    rw [hC] at hV
    exact hF V hV hne

lemma gluedFlats_card {ι : Type} [DecidableEq ι] {a : ℕ}
    {F1 F2 : Finset (Finset ι)}
    (h1 : IsAffineFlat (a + 1) F1) (h2 : IsAffineFlat (a + 1) F2)
    {r : ℕ} (hinter : (F1 ∩ F2).card = r)
    (hr : 2 * r ≤ 2 ^ (a + 1) + 2 ^ (a + 1)) :
    (F1 ∆ F2).card = 2 ^ (a + 1) + 2 ^ (a + 1) - 2 * r :=
  card_symmDiff_of_card_inter (card_of_isAffineFlat h1) (card_of_isAffineFlat h2)
    hinter hr

/-- Line-glued flats meet in two points, so `|F₁ Δ F₂| = 2^{a+2} - 4`.
At `a = 2` this weight is `12`. -/
theorem lineGlued_card {ι : Type} [DecidableEq ι] {a : ℕ}
    {F1 F2 : Finset (Finset ι)}
    (h1 : IsAffineFlat (a + 1) F1) (h2 : IsAffineFlat (a + 1) F2)
    (hinter : (F1 ∩ F2).card = 2) :
    (F1 ∆ F2).card = 2 ^ (a + 2) - 4 := by
  have hr : 2 * 2 ≤ 2 ^ (a + 1) + 2 ^ (a + 1) := by
    have : 2 ≤ 2 ^ (a + 1) := Nat.succ_le_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero a))
    omega
  have hcard := gluedFlats_card h1 h2 hinter hr
  have hpow : 2 ^ (a + 1) + 2 ^ (a + 1) = 2 ^ (a + 2) := by
    rw [← two_mul, pow_succ]
    ring
  have h4 : 2 * 2 = 4 := rfl
  rw [hcard, hpow, h4]

/-- Point-glued flats meet in one point, so `|F₁ Δ F₂| = 2^{a+2} - 2`.
At `a = 2` this weight is `14`. -/
theorem pointGlued_card {ι : Type} [DecidableEq ι] {a : ℕ}
    {F1 F2 : Finset (Finset ι)}
    (h1 : IsAffineFlat (a + 1) F1) (h2 : IsAffineFlat (a + 1) F2)
    (hinter : (F1 ∩ F2).card = 1) :
    (F1 ∆ F2).card = 2 ^ (a + 2) - 2 := by
  have hr : 2 * 1 ≤ 2 ^ (a + 1) + 2 ^ (a + 1) := by
    have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
  have hcard := gluedFlats_card h1 h2 hinter hr
  have hpow : 2 ^ (a + 1) + 2 ^ (a + 1) = 2 ^ (a + 2) := by
    rw [← two_mul, pow_succ]
    ring
  rw [hcard, hpow]

/-- **Line-glued corollary.** Two `(a+1)`-flats meeting in a line, glued
through the origin on the `F`-zero set, obstruct weak-OR. The glued set has
weight `2^{a+2} - 4`. -/
theorem no_weakORPair_of_lineGluedFlats {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (F1 F2 : Finset (Finset ι))
    (h1 : IsAffineFlat (a + 1) F1) (h2 : IsAffineFlat (a + 1) F2)
    (hempty1 : ∅ ∈ F1) (hempty2 : ∅ ∉ F2)
    (hinter : (F1 ∩ F2).card = 2)
    (hF : ∀ V ∈ F1 ∆ F2, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F ∧ (F1 ∆ F2).card = 2 ^ (a + 2) - 4 :=
  ⟨no_weakORPair_of_gluedFlats q F F1 F2 h1 h2 hempty1 hempty2 hF,
    lineGlued_card h1 h2 hinter⟩

/-- **Point-glued corollary.** Two `(a+1)`-flats meeting in a point, glued
through the origin on the `F`-zero set, obstruct weak-OR. The glued set has
weight `2^{a+2} - 2`. -/
theorem no_weakORPair_of_pointGluedFlats {ι : Type} [DecidableEq ι] {a b : ℕ}
    (q : Poly (ZMod 2) ι a) (F : Poly (ZMod 3) ι b)
    (F1 F2 : Finset (Finset ι))
    (h1 : IsAffineFlat (a + 1) F1) (h2 : IsAffineFlat (a + 1) F2)
    (hempty1 : ∅ ∈ F1) (hempty2 : ∅ ∉ F2)
    (hinter : (F1 ∩ F2).card = 1)
    (hF : ∀ V ∈ F1 ∆ F2, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F ∧ (F1 ∆ F2).card = 2 ^ (a + 2) - 2 :=
  ⟨no_weakORPair_of_gluedFlats q F F1 F2 h1 h2 hempty1 hempty2 hF,
    pointGlued_card h1 h2 hinter⟩

/-- Weight-`12` specialization of the line-glued obstruction at `a = 2`. -/
theorem no_weakORPair_of_lineGluedFlats_a2 {ι : Type} [DecidableEq ι] {b : ℕ}
    (q : Poly (ZMod 2) ι 2) (F : Poly (ZMod 3) ι b)
    (F1 F2 : Finset (Finset ι))
    (h1 : IsAffineFlat 3 F1) (h2 : IsAffineFlat 3 F2)
    (hempty1 : ∅ ∈ F1) (hempty2 : ∅ ∉ F2)
    (hinter : (F1 ∩ F2).card = 2)
    (hF : ∀ V ∈ F1 ∆ F2, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F ∧ (F1 ∆ F2).card = 12 := by
  have h := no_weakORPair_of_lineGluedFlats q F F1 F2 h1 h2 hempty1 hempty2 hinter hF
  refine ⟨h.1, ?_⟩
  simpa using h.2

/-- Weight-`14` specialization of the point-glued obstruction at `a = 2`. -/
theorem no_weakORPair_of_pointGluedFlats_a2 {ι : Type} [DecidableEq ι] {b : ℕ}
    (q : Poly (ZMod 2) ι 2) (F : Poly (ZMod 3) ι b)
    (F1 F2 : Finset (Finset ι))
    (h1 : IsAffineFlat 3 F1) (h2 : IsAffineFlat 3 F2)
    (hempty1 : ∅ ∈ F1) (hempty2 : ∅ ∉ F2)
    (hinter : (F1 ∩ F2).card = 1)
    (hF : ∀ V ∈ F1 ∆ F2, V.Nonempty → eval F V = 0) :
    ¬ WeakORPair q F ∧ (F1 ∆ F2).card = 14 := by
  have h := no_weakORPair_of_pointGluedFlats q F F1 F2 h1 h2 hempty1 hempty2 hinter hF
  refine ⟨h.1, ?_⟩
  simpa using h.2

end Mod6Statements
