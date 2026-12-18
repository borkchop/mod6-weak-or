import Mod6WeakOR.OriginSeparator
import Mod6WeakOR.CohenTalSharp
import Mathlib.FieldTheory.ChevalleyWarning

open Finset

namespace Mod6Statements

/-! ## Unconditional square-root degree for every normalized binary polynomial

Five steps, with no polar-rank hypothesis:

1. Chevalley–Warning over `F₂`: a family vanishing at the origin, whose degrees
   sum to less than the number of variables, has a nonzero common zero. The
   indicator `∏ (1 + fₜ)` has degree less than the dimension, so its sum over
   `F₂ˢ` is `0`, and the origin is already a zero.
2. `quad_disjoint_zero_subcube`: a normalized binary quadratic vanishes on every
   subset sum of `m` disjointly supported nonzero vectors, once
   `m (m + 5) / 2 ≤ N`.
3. `disjoint_zero_subcube_o_ge`: any `F₃` separator of a zero set containing
   those `2ᵐ` sums has degree at least `m`. Hence `quad_o_sqrt_lower`.
4. `deriv_separator_reduction`: an active shift replaces a degree-`d` separator
   of degree `K` by a separator of `Dₐq`, of degree at most `2K + 1`.
5. Iterating from a cubic, or from degree `d`, gives
   `2K + 1 ≥ m` and `2^{d-2} (K + 1) - 1 ≥ m`.
-/

/-- `P` is nonzero at the origin and vanishes on every nonzero zero of `q`. -/
def F3Sep {N a d : ℕ} (P : BoolPoly N d) (q : Poly (ZMod 2) (Fin N) a) : Prop :=
  bpEval P 0 ≠ 0 ∧ ∀ x, x ≠ 0 → polyEval q x = 0 → bpEval P x = 0

lemma quadEval_eq_polyEval {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2) (x : Fin N → ZMod 2) :
    quadEval q x = polyEval q x := rfl

lemma bSupp_eq_quadSupport {M : ℕ} (x : Fin M → ZMod 2) : bSupp x = quadSupport x := by
  ext i
  simp [bSupp, quadSupport]

lemma f3Sep_of_originSep {N a d : ℕ} {P : BoolPoly N d} {q : Poly (ZMod 2) (Fin N) a}
    (h : OriginSep P q) : F3Sep P q := by
  refine ⟨?_, ?_⟩
  · rw [h.1]
    decide
  · intro x hx hq
    apply h.2 x hx
    simpa [polyEval, bSupp_eq_quadSupport] using hq

def polyRew {N d1 d2 : ℕ} (h : d1 = d2) (q : Poly (ZMod 2) (Fin N) d1) :
    Poly (ZMod 2) (Fin N) d2 where
  coeff := q.coeff
  coeff_eq_zero := fun s hs => q.coeff_eq_zero s (by
    rcases hs with h0 | hlt
    · exact Or.inl h0
    · exact Or.inr (h.symm ▸ hlt))

lemma polyEval_polyRew {N d1 d2 : ℕ} (h : d1 = d2) (q : Poly (ZMod 2) (Fin N) d1)
    (x : Fin N → ZMod 2) : polyEval (polyRew h q) x = polyEval q x := rfl

lemma f3Sep_polyRew {N a b d : ℕ} (h : a = b) (P : BoolPoly N d)
    (q : Poly (ZMod 2) (Fin N) a) : F3Sep P (polyRew h q) ↔ F3Sep P q := by
  unfold F3Sep
  simp [polyEval_polyRew]

/-! ### 1. Chevalley–Warning over `F₂` -/

lemma rep_le {n d e : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} (hde : d ≤ e) (hf : Rep d f) :
    Rep e f := by
  obtain ⟨P, hP, hPf⟩ := hf
  exact ⟨P, le_trans hP hde, hPf⟩

lemma rep_mul {n d e : ℕ} {f g : (Fin n → ZMod 2) → ZMod 2} (hf : Rep d f) (hg : Rep e g) :
    Rep (d + e) (fun x => f x * g x) := by
  obtain ⟨P, hP, hPf⟩ := hf
  obtain ⟨Q, hQ, hQg⟩ := hg
  refine ⟨P * Q, ?_, fun x => ?_⟩
  · exact le_trans (MvPolynomial.totalDegree_mul P Q) (add_le_add hP hQ)
  · simp [MvPolynomial.eval_mul, hPf x, hQg x]

lemma rep_coord {s N : ℕ} (L : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) (i : Fin N) :
    Rep 1 (fun y => (L y) i) := by
  have h := rep_linear ((LinearMap.proj i).comp L)
  simpa [LinearMap.comp_apply] using h

lemma rep_quadEval_comp {s N : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (L : (Fin s → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2)) :
    Rep 2 (fun y => quadEval q (L y)) := by
  classical
  have hfun : (fun y => quadEval q (L y)) =
      fun y =>
        (∑ i : Fin N, q.coeff {i} * (L y) i) +
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            q.coeff {i, j} * ((L y) i * (L y) j) := by
    funext y
    simpa using quadEval_eq q (L y)
  rw [hfun]
  refine rep_add ?_ ?_
  · refine rep_sum 2 Finset.univ (fun i y => q.coeff {i} * (L y) i) ?_
    intro i _
    exact rep_le (by decide : 1 ≤ 2) (rep_const_mul (q.coeff {i}) (rep_coord L i))
  · refine rep_sum 2 Finset.univ
      (fun i y => ∑ j ∈ Finset.univ.filter (fun j => i < j),
        q.coeff {i, j} * ((L y) i * (L y) j)) ?_
    intro i _
    refine rep_sum 2 (Finset.univ.filter (fun j => i < j))
      (fun j y => q.coeff {i, j} * ((L y) i * (L y) j)) ?_
    intro j _
    exact rep_const_mul _ (rep_mul (rep_coord L i) (rep_coord L j))

/-- A family of `F₂` polynomials on `F₂ˢ` with `∑ deg fₜ < s` and `fₜ(0) = 0`
has a nonzero common zero. The packaged form of the indicator-sum argument is
`char_dvd_card_solutions_of_fintype_sum_lt`: the number of common zeros is even,
and the origin is one of them. -/
theorem f2_chevalley_nonzero {s : ℕ} {ι : Type} [Fintype ι] (deg : ι → ℕ)
    (f : ι → (Fin s → ZMod 2) → ZMod 2) (hf : ∀ i, Rep (deg i) (f i))
    (h0 : ∀ i, f i 0 = 0) (hsum : ∑ i, deg i < s) :
    ∃ v : Fin s → ZMod 2, v ≠ 0 ∧ ∀ i, f i v = 0 := by
  classical
  choose P hP he using hf
  have hdeg : ∑ i, (P i).totalDegree < Fintype.card (Fin s) := by
    rw [Fintype.card_fin]
    exact (Finset.sum_le_sum fun i _ => hP i).trans_lt hsum
  let Z := {v : Fin s → ZMod 2 // ∀ i, MvPolynomial.eval v (P i) = 0}
  have hdiv : 2 ∣ Fintype.card Z :=
    char_dvd_card_solutions_of_fintype_sum_lt (p := 2) (K := ZMod 2) (σ := Fin s) (f := P) hdeg
  let z : Z := ⟨0, fun i => (he i 0).trans (h0 i)⟩
  have hpos : 0 < Fintype.card Z := Fintype.card_pos_iff.mpr ⟨z⟩
  have hcard : 1 < Fintype.card Z := by
    obtain ⟨k, hk⟩ := hdiv
    omega
  obtain ⟨v, hv⟩ := Fintype.exists_ne_of_one_lt_card hcard z
  exact ⟨v.1, fun h => hv (Subtype.ext h), fun i => (he i v.1).symm.trans (v.2 i)⟩

/-! ### 2. Disjoint chunks and a quadratic zero subcube -/

def chunkStart (j : ℕ) : ℕ := j * (j + 5) / 2

lemma even_chunk_arg (j : ℕ) : Even (j * (j + 5)) := by
  rcases Nat.even_or_odd j with h | h
  · exact h.mul_right (j + 5)
  · have h5 : Odd 5 := by decide
    exact (h.add_odd h5).mul_left j

lemma chunkStart_succ (j : ℕ) : chunkStart j + (j + 3) = chunkStart (j + 1) := by
  unfold chunkStart
  refine (Nat.mul_left_cancel_iff (by decide : 0 < 2)).mp ?_
  rw [Nat.mul_add, Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_chunk_arg j)),
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (even_chunk_arg (j + 1)))]
  ring

lemma chunkStart_mono {a b : ℕ} (h : a ≤ b) : chunkStart a ≤ chunkStart b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · calc
        chunkStart a ≤ chunkStart b := ih (Nat.le_of_lt_succ hlt)
        _ ≤ chunkStart b + (b + 3) := Nat.le_add_right _ _
        _ = chunkStart (b + 1) := chunkStart_succ b
    · rfl

lemma triangle_ge_self (m : ℕ) : m ≤ m * (m + 5) / 2 := by
  have hmul : m * 2 ≤ m * (m + 5) := Nat.mul_le_mul_left m (by omega)
  have hdiv : m * 2 / 2 ≤ m * (m + 5) / 2 := Nat.div_le_div_right (c := 2) hmul
  have hleft : m * 2 / 2 = m := by
    rw [Nat.mul_comm, Nat.mul_div_cancel_left m (by decide : 0 < 2)]
  rwa [hleft] at hdiv

lemma m_le_triangle {m N : ℕ} (h : m * (m + 5) / 2 ≤ N) : m ≤ N :=
  le_trans (triangle_ge_self m) h

def chunkSet (N start size : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun t : Fin N => start ≤ t.val ∧ t.val < start + size)

lemma chunk_intervals_disjoint {N : ℕ} {i k : ℕ} (hik : i < k) :
    Disjoint (chunkSet N (chunkStart i) (i + 3)) (chunkSet N (chunkStart k) (k + 3)) := by
  rw [Finset.disjoint_left]
  intro t hi hk
  simp only [chunkSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
  have hle : chunkStart i + (i + 3) ≤ chunkStart k := by
    rw [chunkStart_succ]
    exact chunkStart_mono (Nat.succ_le_of_lt hik)
  omega

def inChunk {N start size : ℕ} (_h : start + size ≤ N) (y : Fin size → ZMod 2) :
    Fin N → ZMod 2 :=
  fun t =>
    if hrange : start ≤ t.val ∧ t.val < start + size then
      y ⟨t.val - start, by omega⟩
    else
      0

def inChunkLinear {N start size : ℕ} (h : start + size ≤ N) :
    (Fin size → ZMod 2) →ₗ[ZMod 2] (Fin N → ZMod 2) where
  toFun := inChunk h
  map_add' y1 y2 := by
    funext t
    by_cases hr : start ≤ t.val ∧ t.val < start + size
    · simp [inChunk, hr, Pi.add_apply]
    · simp [inChunk, hr]
  map_smul' c y := by
    funext t
    by_cases hr : start ≤ t.val ∧ t.val < start + size
    · simp [inChunk, hr, Pi.smul_apply, smul_eq_mul]
    · simp [inChunk, hr]

lemma inChunk_coord {N start size : ℕ} (h : start + size ≤ N) (y : Fin size → ZMod 2)
    (k : Fin size) :
    inChunk h y ⟨start + k.val, by have := k.isLt; omega⟩ = y k := by
  have hr : start ≤ start + k.val ∧ start + k.val < start + size := by
    constructor <;> omega
  simp [inChunk, hr]

lemma inChunk_eq_zero_iff {N start size : ℕ} (h : start + size ≤ N) (y : Fin size → ZMod 2) :
    inChunk h y = 0 ↔ y = 0 := by
  constructor
  · intro hz
    funext k
    have := congr_fun hz ⟨start + k.val, by have := k.isLt; omega⟩
    rwa [inChunk_coord h y k] at this
  · rintro rfl
    funext t
    unfold inChunk
    split <;> rfl

lemma bSupp_inChunk_subset {N start size : ℕ} (h : start + size ≤ N) (y : Fin size → ZMod 2) :
    bSupp (inChunk h y) ⊆ chunkSet N start size := by
  intro t ht
  by_cases hr : start ≤ t.val ∧ t.val < start + size
  · simp [chunkSet, hr]
  · have hne : inChunk h y t ≠ 0 := by simpa [mem_bSupp] using ht
    simp [inChunk, hr] at hne

lemma quadBilin_sum_left {N : ℕ} {ι : Type*} [DecidableEq ι] (q : Poly (ZMod 2) (Fin N) 2)
    (s : Finset ι) (v : ι → Fin N → ZMod 2) (y : Fin N → ZMod 2) :
    quadBilin q (∑ i ∈ s, v i) y = ∑ i ∈ s, quadBilin q (v i) y := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quadBilin_apply, quadBilinFun_add_left,
      ← quadBilin_apply, ← quadBilin_apply, ih]

lemma quadEval_blockSum_zero {N m : ℕ} (q : Poly (ZMod 2) (Fin N) 2)
    (v : Fin m → Fin N → ZMod 2) (hQ : ∀ i, quadEval q (v i) = 0)
    (hB : ∀ i k, i ≠ k → quadBilin q (v i) (v k) = 0) (S : Finset (Fin m)) :
    quadEval q (∑ i ∈ S, v i) = 0 := by
  classical
  induction S using Finset.induction with
  | empty => simp [quadEval_zero]
  | @insert a S ha ih =>
    have hBsum : quadBilin q (v a) (∑ i ∈ S, v i) = 0 := by
      rw [quadBilin_symm, quadBilin_sum_left]
      apply Finset.sum_eq_zero
      intro i hi
      exact hB i a (by
        intro hia
        exact ha (hia ▸ hi))
    rw [Finset.sum_insert ha, quadEval_add, ih, hQ a, hBsum]
    simp

lemma exists_isotropic_prefix {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2) :
    ∀ j, chunkStart j ≤ N →
      ∃ v : Fin j → Fin N → ZMod 2,
        (∀ i, v i ≠ 0) ∧
        (∀ i, bSupp (v i) ⊆ chunkSet N (chunkStart i.val) (i.val + 3)) ∧
        (∀ i, quadEval q (v i) = 0) ∧
        (∀ i k, i ≠ k → quadBilin q (v i) (v k) = 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
    · intro i; exact Fin.elim0 i
  | succ j ih =>
    intro hj
    have hj0 : chunkStart j ≤ N := le_trans (chunkStart_mono (Nat.le_succ j)) hj
    obtain ⟨prev, hnz, hsupp, hQ, hB⟩ := ih hj0
    have hfit : chunkStart j + (j + 3) ≤ N := by rwa [chunkStart_succ]
    let L := inChunkLinear hfit
    let eqs : Fin (j + 1) → (Fin (j + 3) → ZMod 2) → ZMod 2 :=
      Fin.cons (fun y => quadEval q (L y)) (fun i y => quadBilin q (prev i) (L y))
    let degs : Fin (j + 1) → ℕ := Fin.cons 2 (fun _ => 1)
    have hRep : ∀ i, Rep (degs i) (eqs i) := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [eqs, degs, Fin.cons_zero] using rep_quadEval_comp q L
      · intro i
        have hlin := rep_linear ((quadBilin q (prev i)).comp L)
        simp only [LinearMap.comp_apply] at hlin
        simpa [eqs, degs, Fin.cons_succ] using hlin
    have hvan : ∀ i, eqs i 0 = 0 := by
      intro i
      refine Fin.cases ?_ ?_ i
      · simp [eqs, Fin.cons_zero, map_zero, quadEval_zero]
      · intro i
        simp [eqs, Fin.cons_succ, map_zero]
    have hsum : ∑ i, degs i < j + 3 := by
      rw [Fin.sum_univ_succ]
      simp [degs, Fin.cons_zero, Fin.cons_succ, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      omega
    obtain ⟨y, hy, hall⟩ := f2_chevalley_nonzero degs eqs hRep hvan hsum
    let vnew : Fin N → ZMod 2 := L y
    have hvnew : vnew ≠ 0 := by
      intro h
      exact hy ((inChunk_eq_zero_iff hfit y).mp h)
    refine ⟨fun i => if h : i.val < j then prev ⟨i.val, h⟩ else vnew, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i.val < j
      · simp [h, hnz]
      · simp [h, hvnew]
    · intro i
      by_cases h : i.val < j
      · simpa [h] using hsupp ⟨i.val, h⟩
      · have hi : i.val = j := by have := i.isLt; omega
        have hsub : bSupp (L y) ⊆ chunkSet N (chunkStart j) (j + 3) := by
          simpa [L, inChunkLinear] using bSupp_inChunk_subset hfit y
        simpa [h, hi, vnew] using hsub
    · intro i
      by_cases h : i.val < j
      · simp [h, hQ]
      · have hall0 := hall 0
        simp [eqs, Fin.cons_zero] at hall0
        simpa [h, vnew, L] using hall0
    · intro i k hik
      by_cases hi : i.val < j <;> by_cases hk : k.val < j
      · simp only [hi, hk, dite_true]
        exact hB ⟨i.val, hi⟩ ⟨k.val, hk⟩ (by
          intro h
          apply hik
          exact Fin.ext (by simpa using congrArg Fin.val h))
      · have hk' : k.val = j := by have := k.isLt; omega
        have hallk := hall (Fin.succ ⟨i.val, hi⟩)
        simp only [eqs, Fin.cons_succ] at hallk
        simpa [hi, hk, hk', vnew, L] using hallk
      · have hi' : i.val = j := by have := i.isLt; omega
        have hallk := hall (Fin.succ ⟨k.val, hk⟩)
        simp only [eqs, Fin.cons_succ] at hallk
        rw [quadBilin_symm]
        simpa [hi, hk, hi', vnew, L] using hallk
      · have hi' : i.val = j := by have := i.isLt; omega
        have hk' : k.val = j := by have := k.isLt; omega
        exact absurd (Fin.ext (hi'.trans hk'.symm)) hik

/-- Normalized binary quadratics vanish on a disjoint zero subcube of rank `m`
whenever `m (m + 5) / 2 ≤ N`. -/
theorem quad_disjoint_zero_subcube {N : ℕ} (q : Poly (ZMod 2) (Fin N) 2) {m : ℕ}
    (hm : m * (m + 5) / 2 ≤ N) :
    ∃ v : Fin m → Fin N → ZMod 2,
      (∀ i, v i ≠ 0) ∧
      (∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k))) ∧
      (∀ S : Finset (Fin m), quadEval q (∑ i ∈ S, v i) = 0) := by
  have hstart : chunkStart m ≤ N := by simpa [chunkStart] using hm
  obtain ⟨v, hnz, hsupp, hQ, hB⟩ := exists_isotropic_prefix q m hstart
  refine ⟨v, hnz, ?_, fun S => quadEval_blockSum_zero q v hQ hB S⟩
  intro i k hik
  have hval : i.val ≠ k.val := by
    intro h
    exact hik (Fin.ext h)
  have hdis : Disjoint (chunkSet N (chunkStart i.val) (i.val + 3))
      (chunkSet N (chunkStart k.val) (k.val + 3)) := by
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact chunk_intervals_disjoint hlt
    · exact (chunk_intervals_disjoint hgt).symm
  exact hdis.mono (hsupp i) (hsupp k)

/-! ### 3. Degree of a separator on a disjoint zero subcube -/

def blockSum {N m : ℕ} (v : Fin m → Fin N → ZMod 2) (T : Finset (Fin m)) :
    Fin N → ZMod 2 :=
  ∑ i ∈ T, v i

def blocksOf {N m : ℕ} (v : Fin m → Fin N → ZMod 2) (s : Finset (Fin N)) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ t ∈ s, t ∈ bSupp (v i))

def supportCovered {N m : ℕ} (v : Fin m → Fin N → ZMod 2) (s : Finset (Fin N)) : Prop :=
  ∀ t ∈ s, ∃ i, t ∈ bSupp (v i)

lemma blocksOf_witness {N m : ℕ} (v : Fin m → Fin N → ZMod 2) {s : Finset (Fin N)} {i : Fin m}
    (hi : i ∈ blocksOf v s) : ∃ t, t ∈ s ∧ t ∈ bSupp (v i) := by
  simpa [blocksOf] using hi

lemma blockSum_apply {N m : ℕ} (v : Fin m → Fin N → ZMod 2) (T : Finset (Fin m))
    (t : Fin N) : blockSum v T t = ∑ i ∈ T, v i t := by
  simp [blockSum, Finset.sum_apply]

lemma blockSum_single {N m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    {T : Finset (Fin m)} {i : Fin m} {t : Fin N} (hi : i ∈ T) (ht : t ∈ bSupp (v i)) :
    blockSum v T t = v i t := by
  rw [blockSum_apply]
  refine Finset.sum_eq_single_of_mem i hi ?_
  intro k hk hne
  have hnot : t ∉ bSupp (v k) := (Finset.disjoint_left.mp (hdisj i k hne.symm)) ht
  simpa [mem_bSupp] using hnot

lemma subset_bSupp_blockSum_iff {N m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (s : Finset (Fin N)) (T : Finset (Fin m)) :
    s ⊆ bSupp (blockSum v T) ↔ supportCovered v s ∧ blocksOf v s ⊆ T := by
  constructor
  · intro hs
    refine ⟨?_, ?_⟩
    · intro t ht
      have hsum : blockSum v T t ≠ 0 := by simpa [mem_bSupp] using hs ht
      rw [blockSum_apply] at hsum
      obtain ⟨i, hiT, hiv⟩ : ∃ i ∈ T, v i t ≠ 0 := by
        by_contra hnone
        apply hsum
        apply Finset.sum_eq_zero
        intro i hi
        by_contra hne
        exact hnone ⟨i, hi, hne⟩
      exact ⟨i, by simpa [mem_bSupp] using hiv⟩
    · intro i hi
      obtain ⟨t, ht, htv⟩ := blocksOf_witness v hi
      by_contra hnot
      have hzero : blockSum v T t = 0 := by
        rw [blockSum_apply]
        apply Finset.sum_eq_zero
        intro k hk
        have hne : k ≠ i := by
          intro hki
          exact hnot (hki ▸ hk)
        have hnotk : t ∉ bSupp (v k) :=
          (Finset.disjoint_left.mp (hdisj i k (Ne.symm hne))) htv
        rw [mem_bSupp] at hnotk
        exact Classical.not_not.mp hnotk
      have : t ∉ bSupp (blockSum v T) := by simp [mem_bSupp, hzero]
      exact this (hs ht)
  · intro ⟨hcov, hsub⟩ t ht
    obtain ⟨i, hi⟩ := hcov t ht
    have hiB : i ∈ blocksOf v s := by
      rw [blocksOf]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, hi⟩⟩
    have hval := blockSum_single v hdisj (hsub hiB) hi
    have hne : v i t ≠ 0 := by simpa [mem_bSupp] using hi
    simpa [mem_bSupp, hval] using hne

lemma blocksOf_card_le {N m : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k))) (s : Finset (Fin N)) :
    (blocksOf v s).card ≤ s.card := by
  classical
  let t : {i // i ∈ blocksOf v s} → Fin N :=
    fun i => Classical.choose (blocksOf_witness v i.property)
  have ht : ∀ i, t i ∈ s := fun i => (Classical.choose_spec (blocksOf_witness v i.property)).1
  have hs : ∀ i, t i ∈ bSupp (v i.1) :=
    fun i => (Classical.choose_spec (blocksOf_witness v i.property)).2
  let f : {i // i ∈ blocksOf v s} ↪ {x // x ∈ s} :=
    ⟨fun i => ⟨t i, ht i⟩, by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      have hdis := hdisj a.1 b.1 (by simpa using hne)
      have hmem : t a ∈ bSupp (v b.1) := by
        have : t a = t b := congrArg Subtype.val hab
        rw [this]
        exact hs b
      exact (Finset.disjoint_left.mp hdis) (hs a) hmem⟩
  have hcard := Fintype.card_le_of_embedding f
  simpa [Fintype.card_coe] using hcard

lemma blockSum_ne_zero {N m : ℕ} (v : Fin m → Fin N → ZMod 2) (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k))) {T : Finset (Fin m)}
    (hT : T.Nonempty) : blockSum v T ≠ 0 := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨t, ht⟩ := Function.ne_iff.mp (hv i)
  have ht' : t ∈ bSupp (v i) := by simpa [mem_bSupp] using ht
  have hval := blockSum_single v hdisj hi ht'
  intro h0
  have : blockSum v T t = 0 := by simp [h0]
  rw [hval] at this
  exact ht this

lemma neg_pow_sub (c n : ℕ) (hn : n ≤ c) :
    (-1 : ZMod 3) ^ (c - n) = (-1) ^ c * (-1) ^ n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    cases c with
    | zero => omega
    | succ c =>
      have hn' : n ≤ c := by omega
      rw [show (c + 1) - (n + 1) = c - n by omega, ih c hn', pow_succ, pow_succ]
      ring

lemma sum_powerset_neg {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ A ∈ U.powerset, (-1 : ZMod 3) ^ A.card = (0 : ZMod 3) ^ U.card := by
  classical
  induction U using Finset.induction with
  | empty => simp
  | @insert a U ha ih =>
    rw [Finset.powerset_insert U a]
    have hdis : Disjoint U.powerset (U.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro s hs him
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp him
      exact ha ((Finset.mem_powerset.mp hs) (Finset.mem_insert_self a t))
    rw [Finset.sum_union hdis]
    have himg : ∑ s ∈ U.powerset.image (insert a), (-1 : ZMod 3) ^ s.card =
        ∑ s ∈ U.powerset, (-1 : ZMod 3) ^ (insert a s).card := by
      refine Finset.sum_image ?_
      intro s hs t ht hst
      have hsa : a ∉ s := fun hmem => ha ((Finset.mem_powerset.mp hs) hmem)
      have hta : a ∉ t := fun hmem => ha ((Finset.mem_powerset.mp ht) hmem)
      have herase := congrArg (fun u : Finset α => Finset.erase u a) hst
      simpa [Finset.erase_insert hsa, Finset.erase_insert hta] using herase
    rw [himg]
    have hcard : ∀ s ∈ U.powerset, (insert a s).card = s.card + 1 := by
      intro s hs
      rw [Finset.card_insert_of_notMem]
      exact fun h => ha ((Finset.mem_powerset.mp hs) h)
    have hpow : ∑ s ∈ U.powerset, (-1 : ZMod 3) ^ (insert a s).card =
        ∑ s ∈ U.powerset, (-1) ^ s.card * (-1) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [hcard s hs, pow_succ]
    have hS : ∑ s ∈ U.powerset, (-1 : ZMod 3) ^ s.card * (-1) =
        (∑ s ∈ U.powerset, (-1 : ZMod 3) ^ s.card) * (-1) :=
      (Finset.sum_mul _ _ _).symm
    rw [hpow, hS, ih]
    have hcard' : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem ha
    calc
      (0 : ZMod 3) ^ U.card + (0 : ZMod 3) ^ U.card * (-1)
          = (0 : ZMod 3) ^ U.card * (1 + -1) := by ring
      _ = 0 := by ring
      _ = (0 : ZMod 3) ^ (insert a U).card := by rw [hcard', pow_succ, mul_zero]

lemma sum_sign_superset {m : ℕ} (B : Finset (Fin m)) :
    ∑ T ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun T => B ⊆ T),
      (-1 : ZMod 3) ^ (m - T.card) =
    if B = Finset.univ then (1 : ZMod 3) else 0 := by
  classical
  set U := (Finset.univ : Finset (Fin m)) \ B with hU
  have hdis : Disjoint B U := by
    rw [hU]
    exact Finset.disjoint_sdiff
  have hunion : B ∪ U = Finset.univ := by
    simp [hU]
  have hcardm : m = B.card + U.card := by
    have hcu : (Finset.univ : Finset (Fin m)).card = B.card + U.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdis]
    simpa [Finset.card_univ, Fintype.card_fin] using hcu
  have hre :
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => B ⊆ T),
          (-1 : ZMod 3) ^ (m - T.card) =
        ∑ A ∈ U.powerset, (-1 : ZMod 3) ^ (m - (B ∪ A).card) := by
    refine Finset.sum_nbij' (fun T => T \ B) (fun A => B ∪ A) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hBT : B ⊆ T := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powerset]
      intro x hx
      have hx' : x ∈ T ∧ x ∉ B := by simpa [Finset.mem_sdiff] using hx
      simp [hU, hx'.2]
    · intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
    · intro T hT
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2
    · intro A hA
      have hAsub : A ⊆ U := Finset.mem_powerset.mp hA
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx, hxn⟩
        rcases hx with hx | hx
        · exact absurd hx hxn
        · exact hx
      · intro hx
        have hxn : x ∉ B := by
          have hxU : x ∈ Finset.univ \ B := by simpa [hU] using hAsub hx
          exact (Finset.mem_sdiff.mp hxU).2
        exact ⟨Or.inr hx, hxn⟩
    · intro T hT
      rw [Finset.union_sdiff_of_subset (Finset.mem_filter.mp hT).2]
  rw [hre]
  have hsum :
      ∑ A ∈ U.powerset, (-1 : ZMod 3) ^ (m - (B ∪ A).card) =
        (-1 : ZMod 3) ^ U.card * ∑ A ∈ U.powerset, (-1) ^ A.card := by
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAsub : A ⊆ U := Finset.mem_powerset.mp hA
    have hdisA : Disjoint B A := Finset.disjoint_of_subset_right hAsub hdis
    have hcards : (B ∪ A).card = B.card + A.card := Finset.card_union_of_disjoint hdisA
    have hAle : A.card ≤ U.card := Finset.card_le_card hAsub
    have hm : m - (B.card + A.card) = U.card - A.card := by omega
    rw [hcards, hm, neg_pow_sub _ _ hAle]
  rw [hsum, sum_powerset_neg]
  have hpow : (-1 : ZMod 3) ^ U.card * (0 : ZMod 3) ^ U.card = if U = ∅ then 1 else 0 := by
    by_cases hU0 : U = ∅
    · simp [hU0]
    · have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hU0)
      simp [hU0, zero_pow (Nat.ne_of_gt hpos)]
  rw [hpow]
  have hiff : U = ∅ ↔ B = Finset.univ := by
    constructor
    · intro h
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ B :=
        (Finset.sdiff_eq_empty_iff_subset).mp (by simpa [hU] using h)
      ext i
      exact ⟨fun _ => Finset.mem_univ i, fun hi => hsub hi⟩
    · intro h
      simp [hU, h]
  by_cases hB : B = Finset.univ
  · simp [hB, hiff]
  · have hU0 : U ≠ ∅ := by
      intro h
      exact hB ((hiff.mp h))
    simp [hB, hU0]

lemma sum_ite_superset {m : ℕ} (B : Finset (Fin m)) :
    ∑ T : Finset (Fin m), (if B ⊆ T then (-1 : ZMod 3) ^ (m - T.card) else 0) =
      if B = Finset.univ then (1 : ZMod 3) else 0 := by
  rw [← Finset.sum_filter]
  exact sum_sign_superset B

lemma bpEval_as_ite {M d : ℕ} (P : BoolPoly M d) (x : Fin M → ZMod 2) :
    bpEval P x = ∑ s : Finset (Fin M), if s ⊆ bSupp x then P.coeff s else 0 := by
  classical
  have hpow : (bSupp x).powerset = Finset.univ.filter (fun s => s ⊆ bSupp x) := by
    ext s
    simp
  unfold bpEval
  rw [hpow, Finset.sum_filter]

open Classical

lemma block_mobius_eq {N m d : ℕ} (P : BoolPoly N d) (v : Fin m → Fin N → ZMod 2)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k))) :
    ∑ T : Finset (Fin m), (-1 : ZMod 3) ^ (m - T.card) * bpEval P (blockSum v T) =
      ∑ s : Finset (Fin N),
        if supportCovered v s ∧ blocksOf v s = Finset.univ then P.coeff s else 0 := by
  classical
  have hstep :
      ∑ T : Finset (Fin m), (-1 : ZMod 3) ^ (m - T.card) * bpEval P (blockSum v T) =
        ∑ T : Finset (Fin m), ∑ s : Finset (Fin N),
          if s ⊆ bSupp (blockSum v T) then
            (-1 : ZMod 3) ^ (m - T.card) * P.coeff s else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [bpEval_as_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ⊆ bSupp (blockSum v T)
    · simp [hs]
    · simp [hs]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfac : ∀ T : Finset (Fin m),
      (if s ⊆ bSupp (blockSum v T) then (-1 : ZMod 3) ^ (m - T.card) * P.coeff s else 0) =
        P.coeff s * (if s ⊆ bSupp (blockSum v T) then (-1 : ZMod 3) ^ (m - T.card) else 0) := by
    intro T
    by_cases hs : s ⊆ bSupp (blockSum v T)
    · simp [hs, mul_comm]
    · simp [hs]
  simp_rw [hfac, ← Finset.mul_sum]
  have hcond : ∀ T : Finset (Fin m),
      s ⊆ bSupp (blockSum v T) ↔ supportCovered v s ∧ blocksOf v s ⊆ T :=
    fun T => subset_bSupp_blockSum_iff v hdisj s T
  simp_rw [hcond]
  by_cases hcov : supportCovered v s
  · have hrewrite : ∀ T : Finset (Fin m),
        (if supportCovered v s ∧ blocksOf v s ⊆ T then
          (-1 : ZMod 3) ^ (m - T.card) else 0) =
        if blocksOf v s ⊆ T then (-1 : ZMod 3) ^ (m - T.card) else 0 := by
      intro T
      by_cases hT : blocksOf v s ⊆ T
      · simp [hcov, hT]
      · simp [hcov, hT]
    have hinnerEq : ∑ T : Finset (Fin m),
        (if supportCovered v s ∧ blocksOf v s ⊆ T then
          (-1 : ZMod 3) ^ (m - T.card) else 0) =
        ∑ T : Finset (Fin m),
          (if blocksOf v s ⊆ T then (-1 : ZMod 3) ^ (m - T.card) else 0) := by
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : blocksOf v s ⊆ T
      · simp [hcov, hT]
      · simp [hcov, hT]
    rw [hinnerEq, sum_ite_superset]
    by_cases huniv : blocksOf v s = Finset.univ
    · have hboth : supportCovered v s ∧ blocksOf v s = Finset.univ := ⟨hcov, huniv⟩
      rw [ite_eq_left huniv, ite_eq_left hboth, mul_one]
    · have hnot : ¬ (supportCovered v s ∧ blocksOf v s = Finset.univ) := fun h => huniv h.2
      rw [ite_eq_right huniv, ite_eq_right hnot, mul_zero]
  · have hnotc : ¬ supportCovered v s := hcov
    have hsum0 : ∑ T : Finset (Fin m),
        (if supportCovered v s ∧ blocksOf v s ⊆ T then
          (-1 : ZMod 3) ^ (m - T.card) else 0) = 0 :=
      Finset.sum_eq_zero fun T _ => by
        have hneg : ¬ (supportCovered v s ∧ blocksOf v s ⊆ T) := fun h => hnotc h.1
        rw [ite_eq_right hneg]
    have hnotand : ¬ (supportCovered v s ∧ blocksOf v s = Finset.univ) := fun h => hnotc h.1
    rw [hsum0, mul_zero, ite_eq_right hnotand]

/-- A separator of a zero set that contains every subset sum of `m` disjointly
supported nonzero vectors has `F₃`-degree at least `m`. Substituting
`xₜ = yᵢ` on `supp vᵢ` (and `0` elsewhere) restricts `P` to a nonzero scalar
multiple of `δ₀` on `{0,1}ᵐ`, whose leading multilinear coefficient is nonzero. -/
theorem disjoint_zero_subcube_o_ge {N m a d : ℕ} (v : Fin m → Fin N → ZMod 2)
    (hv : ∀ i, v i ≠ 0)
    (hdisj : ∀ i k, i ≠ k → Disjoint (bSupp (v i)) (bSupp (v k)))
    (q : Poly (ZMod 2) (Fin N) a)
    (hzero : ∀ T : Finset (Fin m), polyEval q (blockSum v T) = 0)
    (P : BoolPoly N d) (hsep : F3Sep P q) : m ≤ d := by
  classical
  by_contra hlt
  have hd : d < m := Nat.lt_of_not_ge hlt
  let mobiusSum := ∑ T : Finset (Fin m),
    (-1 : ZMod 3) ^ (m - T.card) * bpEval P (blockSum v T)
  have hval : mobiusSum = (-1) ^ m * bpEval P 0 := by
    unfold mobiusSum
    rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin m)) (Finset.mem_univ _)]
    · simp [blockSum]
    · intro T _ hne
      have hTn : T.Nonempty := Finset.nonempty_of_ne_empty hne
      have hx : blockSum v T ≠ 0 := blockSum_ne_zero v hv hdisj hTn
      have hP : bpEval P (blockSum v T) = 0 := hsep.2 _ hx (hzero T)
      simp [hP]
  have hzeroMob : mobiusSum = 0 := by
    dsimp [mobiusSum]
    rw [block_mobius_eq P v hdisj]
    apply Finset.sum_eq_zero
    intro s _
    by_cases hs : supportCovered v s ∧ blocksOf v s = Finset.univ
    · rw [ite_eq_left hs]
      have hcard : m ≤ s.card := by
        have hle := blocksOf_card_le v hdisj s
        simpa [hs.2, Finset.card_univ, Fintype.card_fin] using hle
      exact P.deg_le s (by omega)
    · rw [ite_eq_right hs]
  have hne : ((-1 : ZMod 3) ^ m * bpEval P 0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by decide)) hsep.1
  exact hne (hval.symm.trans hzeroMob)

/-- Every normalized binary quadratic admits an `F₃` separator degree at least
`m`, whenever `m (m + 5) / 2 ≤ N`. -/
theorem quad_o_sqrt_lower {N d : ℕ} (q : Poly (ZMod 2) (Fin N) 2) (P : BoolPoly N d)
    (hsep : F3Sep P q) {m : ℕ} (hm : m * (m + 5) / 2 ≤ N) : m ≤ d := by
  obtain ⟨v, hv, hdisj, hzero⟩ := quad_disjoint_zero_subcube q hm
  exact disjoint_zero_subcube_o_ge v hv hdisj q
    (fun T => by simpa [blockSum, quadEval_eq_polyEval] using hzero T) P hsep

/-! ### 4. Derivative-separator reduction -/

def derivCoeff {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1)) (a : Fin N → ZMod 2)
    (u : Finset (Fin N)) : ZMod 2 :=
  ∑ w ∈ ((Finset.univ \ u).powerset.erase ∅), q.coeff (u ∪ w) * ∏ i ∈ w, a i

lemma derivCoeff_empty {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1)) (a : Fin N → ZMod 2) :
    derivCoeff q a ∅ = polyEval q a := by
  classical
  have hmono : ∀ w : Finset (Fin N), (∏ i ∈ w, a i) = mono w a := fun _ => rfl
  have h0 : q.coeff (∅ : Finset (Fin N)) * mono ∅ a = 0 := by
    simp [mono, q.coeff_eq_zero ∅ (Or.inl rfl)]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin N)))
    (fun s => q.coeff s * mono s a) (Finset.mem_univ ∅)
  rw [h0, zero_add] at hsplit
  calc
    derivCoeff q a ∅
        = ∑ w ∈ (Finset.univ.erase ∅), q.coeff w * mono w a := by
          simp [derivCoeff, Finset.sdiff_empty, Finset.powerset_univ, hmono]
    _ = ∑ s : Finset (Fin N), q.coeff s * mono s a := hsplit
    _ = polyEval q a := (polyEval_eq_sum q a).symm

lemma derivCoeff_of_card {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1)) (a : Fin N → ZMod 2)
    {u : Finset (Fin N)} (hu : d < u.card) : derivCoeff q a u = 0 := by
  classical
  unfold derivCoeff
  apply Finset.sum_eq_zero
  intro w hw
  have hwne : w ≠ ∅ := Finset.ne_of_mem_erase hw
  have hwsub : w ⊆ Finset.univ \ u := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hw)
  have hdis : Disjoint u w := by
    rw [Finset.disjoint_right]
    intro x hxw hxu
    have : x ∈ Finset.univ \ u := hwsub hxw
    simp at this
    exact this hxu
  have hcard : (u ∪ w).card = u.card + w.card := Finset.card_union_of_disjoint hdis
  have hwpos : 0 < w.card := Finset.card_pos.mpr (Finset.nonempty_of_ne_empty hwne)
  rw [q.coeff_eq_zero (u ∪ w) (Or.inr (by omega)), zero_mul]

lemma polyEval_shift_sum {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (a x : Fin N → ZMod 2) :
    polyEval q (x + a) + polyEval q x =
      ∑ s : Finset (Fin N), ∑ t ∈ s.powerset.erase s,
        q.coeff s * (∏ i ∈ s \ t, a i) * mono t x := by
  have hdd : ∀ s, mono s (x + a) + mono s x =
      ∑ t ∈ s.powerset.erase s, (∏ i ∈ s \ t, a i) * mono t x := by
    intro s
    have hsub : mono s (x + a) - mono s x = mono s (x + a) + mono s x :=
      CharTwo.sub_eq_add _ _
    have hmono := congrFun (dd_mono s a) x
    simp only [dd] at hmono
    rw [← hsub]
    exact hmono
  rw [polyEval_eq_sum, polyEval_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_add, hdd s, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

lemma shift_eq_derivCoeff {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (a x : Fin N → ZMod 2) :
    polyEval q (x + a) + polyEval q x = ∑ u : Finset (Fin N), derivCoeff q a u * mono u x := by
  classical
  rw [polyEval_shift_sum]
  let Sleft : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
    (Finset.univ : Finset (Finset (Fin N))).sigma (fun s => s.powerset.erase s)
  let Sright : Finset (Σ _ : Finset (Fin N), Finset (Fin N)) :=
    (Finset.univ : Finset (Finset (Fin N))).sigma
      (fun u => ((Finset.univ \ u).powerset.erase ∅))
  have hL : ∑ s : Finset (Fin N), ∑ t ∈ s.powerset.erase s,
        q.coeff s * (∏ i ∈ s \ t, a i) * mono t x =
      ∑ p ∈ Sleft, q.coeff p.1 * (∏ i ∈ p.1 \ p.2, a i) * mono p.2 x := by
    simpa only [Sleft] using
      Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin N)))
        (fun s => s.powerset.erase s)
        (fun s t => q.coeff s * (∏ i ∈ s \ t, a i) * mono t x)
  have hR : ∑ u : Finset (Fin N), derivCoeff q a u * mono u x =
      ∑ p ∈ Sright, q.coeff (p.1 ∪ p.2) * (∏ i ∈ p.2, a i) * mono p.1 x := by
    have hterm : ∑ u : Finset (Fin N), derivCoeff q a u * mono u x =
        ∑ u : Finset (Fin N), ∑ w ∈ ((Finset.univ \ u).powerset.erase ∅),
          (q.coeff (u ∪ w) * (∏ i ∈ w, a i)) * mono u x := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [derivCoeff, Finset.sum_mul]
    rw [hterm]
    simpa only [Sright] using
      Finset.sum_sigma' (Finset.univ : Finset (Finset (Fin N)))
        (fun u => ((Finset.univ \ u).powerset.erase ∅))
        (fun u w => (q.coeff (u ∪ w) * (∏ i ∈ w, a i)) * mono u x)
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun p (_hp : p ∈ Sleft) => (⟨p.2, p.1 \ p.2⟩ : Σ _ : Finset (Fin N), Finset (Fin N)))
    (fun p (_hp : p ∈ Sright) => (⟨p.1 ∪ p.2, p.1⟩ : Σ _ : Finset (Fin N), Finset (Fin N)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hsub : p.2 ⊆ p.1 := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hp'.2)
    have hne : p.2 ≠ p.1 := Finset.ne_of_mem_erase hp'.2
    have hwne : p.1 \ p.2 ≠ ∅ := by
      intro hempty
      exact hne (Finset.Subset.antisymm hsub ((Finset.sdiff_eq_empty_iff_subset).mp hempty))
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_erase, Finset.mem_powerset]
    refine ⟨hwne, ?_⟩
    intro x hx
    have hx' : x ∈ p.1 ∧ x ∉ p.2 := by simpa [Finset.mem_sdiff] using hx
    simp [hx'.2]
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hwsub : p.2 ⊆ Finset.univ \ p.1 :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase hp'.2)
    have hwne : p.2 ≠ ∅ := Finset.ne_of_mem_erase hp'.2
    have hne : p.1 ≠ p.1 ∪ p.2 := by
      obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty hwne
      have hxU : x ∈ Finset.univ \ p.1 := hwsub hx
      have hxn : x ∉ p.1 := (Finset.mem_sdiff.mp hxU).2
      intro h
      apply hxn
      rw [h]
      exact Finset.mem_union_right _ hx
    refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_erase, Finset.mem_powerset]
    exact ⟨hne, Finset.subset_union_left⟩
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hsub : p.2 ⊆ p.1 := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hp'.2)
    refine Sigma.ext ?_ ?_
    · exact Finset.union_sdiff_of_subset hsub
    · rfl
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hwsub : p.2 ⊆ Finset.univ \ p.1 :=
      Finset.mem_powerset.mp (Finset.mem_of_mem_erase hp'.2)
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx, hxn⟩
      rcases hx with hx | hx
      · exact absurd hx hxn
      · exact hx
    · intro hx
      have hxU : x ∈ Finset.univ \ p.1 := hwsub hx
      exact ⟨Or.inr hx, (Finset.mem_sdiff.mp hxU).2⟩
  · intro p hp
    have hp' := Finset.mem_sigma.mp hp
    have hsub : p.2 ⊆ p.1 := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hp'.2)
    rw [Finset.union_sdiff_of_subset hsub]

def derivPoly {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1)) (a : Fin N → ZMod 2) :
    Poly (ZMod 2) (Fin N) d where
  coeff u := if u = ∅ then 0 else derivCoeff q a u
  coeff_eq_zero := by
    intro u hu
    rcases hu with h0 | hlt
    · have : u = ∅ := Finset.card_eq_zero.mp h0
      simp [this]
    · by_cases hu0 : u = ∅
      · simp [hu0]
      · simp [hu0, derivCoeff_of_card q a hlt]

lemma polyEval_derivPoly {N d : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (a x : Fin N → ZMod 2) :
    polyEval (derivPoly q a) x = polyEval q (x + a) + polyEval q x + polyEval q a := by
  classical
  have hfull := shift_eq_derivCoeff q a x
  have hsplit : ∑ u : Finset (Fin N), derivCoeff q a u * mono u x =
      derivCoeff q a ∅ + ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        derivCoeff q a u * mono u x := by
    simp [mono]
  have hpoly : polyEval (derivPoly q a) x =
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
        derivCoeff q a u * mono u x := by
    rw [polyEval_eq_sum]
    have h0 : (derivPoly q a).coeff ∅ * mono ∅ x = 0 := by simp [derivPoly, mono]
    have hrest := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin N)))
      (fun u => (derivPoly q a).coeff u * mono u x) (Finset.mem_univ ∅)
    rw [h0, zero_add] at hrest
    rw [← hrest]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hne : u ≠ ∅ := Finset.ne_of_mem_erase hu
    simp [derivPoly, hne]
  rw [hpoly]
  have h := hfull
  rw [hsplit, derivCoeff_empty] at h
  have hrest : ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅,
      derivCoeff q a u * mono u x =
      polyEval q (x + a) + polyEval q x + polyEval q a := by
    have hcomm : polyEval q a +
        ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x =
        polyEval q (x + a) + polyEval q x := by
      simpa [add_comm] using h.symm
    have hqa : polyEval q a + polyEval q a = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [← two_mul, h2, zero_mul]
    calc
      ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x
          = ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x
            + 0 := (add_zero _).symm
      _ = ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x
            + (polyEval q a + polyEval q a) := by rw [hqa]
      _ = (∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x
            + polyEval q a) + polyEval q a := by rw [add_assoc]
      _ = (polyEval q a +
            ∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x)
            + polyEval q a := by rw [add_comm
              (∑ u ∈ (Finset.univ : Finset (Finset (Fin N))).erase ∅, derivCoeff q a u * mono u x)]
      _ = (polyEval q (x + a) + polyEval q x) + polyEval q a := by rw [hcomm]
  exact hrest

def bpOneSubVar {N : ℕ} (i : Fin N) : BoolPoly N 1 where
  coeff s := if s = ∅ then 1 else if s = {i} then -1 else 0
  deg_le := by
    intro s hs
    have hs0 : s ≠ ∅ := by
      intro h
      simp [h] at hs
    have hs1 : s ≠ {i} := by
      intro h
      simp [h, Finset.card_singleton] at hs
    simp [hs0, hs1]

lemma bpEval_oneSubVar {N : ℕ} (i : Fin N) (x : Fin N → ZMod 2) :
    bpEval (bpOneSubVar i) x = if x i = 0 then 1 else 0 := by
  classical
  unfold bpEval
  by_cases hx : x i = 0
  · rw [Finset.sum_eq_single (∅ : Finset (Fin N))]
    · simp [bpOneSubVar, hx]
    · intro s hs hne
      have hsub : s ⊆ bSupp x := Finset.mem_powerset.mp hs
      have hsi : i ∉ s := by
        intro h
        exact absurd hx (by simpa [mem_bSupp] using hsub h)
      have hsne : s ≠ {i} := fun h => hsi (by simp [h])
      simp [bpOneSubVar, hne, hsne]
    · intro hempty
      exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) hempty
  · have hx1 : x i = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hx
    have hi : i ∈ bSupp x := by simpa [mem_bSupp] using hx
    have hempty : (∅ : Finset (Fin N)) ∈ (bSupp x).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have hsing : ({i} : Finset (Fin N)) ∈ ((bSupp x).powerset).erase ∅ := by
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · simp
      · exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)
    rw [← Finset.add_sum_erase _ _ hempty, ← Finset.add_sum_erase _ _ hsing]
    have hrest : ∑ s ∈ (((bSupp x).powerset).erase ∅).erase {i}, (bpOneSubVar i).coeff s = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      have hs0 : s ≠ ∅ := by
        intro h
        have : s ∈ ((bSupp x).powerset).erase ∅ := Finset.mem_of_mem_erase hs
        simp [h] at this
      have hs1 : s ≠ {i} := by
        intro h
        simp [h] at hs
      simp [bpOneSubVar, hs0, hs1]
    rw [hrest, add_zero]
    have hne : ({i} : Finset (Fin N)) ≠ ∅ := by simp
    simp only [bpOneSubVar, hx, hne, ite_false]
    abel

noncomputable def shiftSeparator {N K : ℕ} (P : BoolPoly N K) (a : Fin N → ZMod 2)
    (i : Fin N) : BoolPoly N (2 * K + 1) :=
  bpCast (by omega) (bpMul (bpMul P (bpTranslate P a)) (bpOneSubVar i))

lemma bpEval_shiftSeparator {N K : ℕ} (P : BoolPoly N K) (a : Fin N → ZMod 2) (i : Fin N)
    (x : Fin N → ZMod 2) :
    bpEval (shiftSeparator P a i) x =
      bpEval P x * bpEval P (x + a) * bpEval (bpOneSubVar i) x := by
  simp [shiftSeparator, bpEval_cast, bpEval_mul, bpEval_translate]

def blockZeroPoly {N a : ℕ} : Poly (ZMod 2) (Fin N) a where
  coeff _ := 0
  coeff_eq_zero := fun _ _ => rfl

lemma polyEval_blockZeroPoly {N a : ℕ} (x : Fin N → ZMod 2) :
    polyEval (blockZeroPoly (N := N) (a := a)) x = 0 := by
  simp [polyEval, eval, blockZeroPoly]

def stdBasis {N : ℕ} (i : Fin N) : Fin N → ZMod 2 :=
  fun j => if j = i then 1 else 0

lemma bSupp_stdBasis {N : ℕ} (i : Fin N) : bSupp (stdBasis i) = {i} := by
  ext j
  by_cases hj : j = i
  · simp [bSupp, stdBasis, hj]
  · simp [bSupp, stdBasis, hj]

lemma stdBasis_ne_zero {N : ℕ} (i : Fin N) : stdBasis (N := N) i ≠ 0 := by
  intro h
  have := congr_fun h i
  simp [stdBasis] at this

lemma stdBasis_disjoint {N : ℕ} {i k : Fin N} (hik : i ≠ k) :
    Disjoint (bSupp (stdBasis i)) (bSupp (stdBasis k)) := by
  rw [bSupp_stdBasis, bSupp_stdBasis]
  simp [hik]

lemma boolPoly_delta_degree {N d : ℕ} (P : BoolPoly N d) (h0 : bpEval P 0 ≠ 0)
    (hvan : ∀ x, x ≠ 0 → bpEval P x = 0) : N ≤ d := by
  let v : Fin N → Fin N → ZMod 2 := stdBasis
  have hsep : F3Sep P (blockZeroPoly (N := N) (a := 0)) := ⟨h0, fun x hx _ => hvan x hx⟩
  exact disjoint_zero_subcube_o_ge v (fun i => stdBasis_ne_zero i)
    (fun i k hik => stdBasis_disjoint hik) blockZeroPoly (fun _ => polyEval_blockZeroPoly _) P hsep

lemma exists_one_coord {N : ℕ} {a : Fin N → ZMod 2} (ha : a ≠ 0) : ∃ i, a i = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  exact ⟨i, (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hi⟩

/-- Either `P` is a scalar multiple of `δ₀`, so its degree is the full `N`, or
some active `a` produces an `F₃` separator of the normalized derivative
`Dₐq(x) = q(x+a) + q(x) + 1` of degree at most `2K + 1`. -/
theorem deriv_separator_reduction {N d K : ℕ} (q : Poly (ZMod 2) (Fin N) (d + 1))
    (P : BoolPoly N K) (hsep : F3Sep P q) :
    N ≤ K ∨ ∃ a : Fin N → ZMod 2, ∃ G : BoolPoly N (2 * K + 1),
      polyEval q a = 1 ∧ F3Sep G (derivPoly q a) := by
  classical
  by_cases hcase : ∀ a, polyEval q a = 1 → bpEval P a = 0
  · left
    apply boolPoly_delta_degree P hsep.1
    intro x hx
    by_cases hq : polyEval q x = 0
    · exact hsep.2 x hx hq
    · exact hcase x ((by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hq)
  · right
    push Not at hcase
    obtain ⟨a, ha, hPa⟩ := hcase
    have ha0 : a ≠ 0 := by
      intro h
      have : polyEval q a = 0 := by simpa [h] using polyEval_zero q
      exact zero_ne_one (this.symm.trans ha)
    obtain ⟨i, hi⟩ := exists_one_coord ha0
    refine ⟨a, shiftSeparator P a i, ha, ?_⟩
    constructor
    · have hG := bpEval_shiftSeparator P a i 0
      simp only [zero_add] at hG
      have hfac : bpEval (bpOneSubVar i) 0 = 1 := by simp [bpEval_oneSubVar]
      rw [hG, hfac, mul_one]
      exact mul_ne_zero hsep.1 hPa
    · intro x hx hQx
      rw [bpEval_shiftSeparator, bpEval_oneSubVar]
      have hpoly := polyEval_derivPoly q a x
      rw [hQx, ha] at hpoly
      have hdiff : polyEval q (x + a) + polyEval q x = 1 := by
        have hcancel : ∀ b : ZMod 2, b + 1 = 0 → b = 1 := by decide
        exact hcancel _ hpoly.symm
      by_cases hxa : x = a
      · simp [hxa, hi]
      · have hxa0 : x + a ≠ 0 := by
          intro h
          apply hxa
          have hdouble : ∀ c : ZMod 2, c + c = 0 := by decide
          have hback : (x + a) + a = x := by
            funext j
            rw [add_assoc]
            simp [hdouble (a j)]
          rw [← hback, h, zero_add]
        have hsplit : polyEval q x = 0 ∨ polyEval q (x + a) = 0 := by
          have hbit : ∀ u v : ZMod 2, u + v = 1 → u = 0 ∨ v = 0 := by decide
          exact hbit _ _ (by rw [add_comm]; exact hdiff)
        rcases hsplit with hq0 | hqa0
        · have hP : bpEval P x = 0 := hsep.2 x hx hq0
          simp [hP]
        · have hP : bpEval P (x + a) = 0 := hsep.2 _ hxa0 hqa0
          simp [hP]

/-! ### 5. Square-root bounds with no polar-rank hypothesis -/

/-- Every normalized binary cubic has `F₃` separator degree `K` satisfying
`m ≤ 2K + 1` whenever `m (m + 5) / 2 ≤ N`. -/
theorem cubic_o_sqrt_lower {N K : ℕ} (q : Poly (ZMod 2) (Fin N) 3) (P : BoolPoly N K)
    (hsep : F3Sep P q) {m : ℕ} (hm : m * (m + 5) / 2 ≤ N) : m ≤ 2 * K + 1 := by
  have hdeg : 3 = 2 + 1 := by decide
  have hsep' : F3Sep P (polyRew hdeg q) := (f3Sep_polyRew hdeg P q).mpr hsep
  rcases deriv_separator_reduction (polyRew hdeg q) P hsep' with hK | ⟨_a, G, _ha, hG⟩
  · calc
      m ≤ N := m_le_triangle hm
      _ ≤ K := hK
      _ ≤ 2 * K + 1 := by omega
  · exact quad_o_sqrt_lower _ G hG hm

/-- Every mod-6 weak-OR pair whose binary half is a normalized cubic satisfies
`m ≤ 4k + 1` whenever `m (m + 5) / 2 ≤ N`. The separator is `1 - F²`. -/
theorem cubic_weakOR_sqrt_lower {N k : ℕ} (q : Poly (ZMod 2) (Fin N) 3)
    (F : Poly (ZMod 3) (Fin N) k) (hpair : WeakORPair q F) {m : ℕ}
    (hm : m * (m + 5) / 2 ≤ N) : m ≤ 4 * k + 1 := by
  have hsep : F3Sep (separatorOf F) q :=
    f3Sep_of_originSep (originSep_of_weakOR q F hpair)
  have h := cubic_o_sqrt_lower q (separatorOf F) hsep hm
  have hdeg : 2 * (2 * k) + 1 = 4 * k + 1 := by ring
  simpa [hdeg] using h

lemma poly_o_aux (r : ℕ) :
    ∀ (N K : ℕ) (q : Poly (ZMod 2) (Fin N) (r + 2)) (P : BoolPoly N K),
      F3Sep P q → ∀ {m : ℕ}, m * (m + 5) / 2 ≤ N → m ≤ 2 ^ r * (K + 1) - 1 := by
  induction r with
  | zero =>
    intro N K q P hsep m hm
    have h := quad_o_sqrt_lower q P hsep hm
    simpa [pow_zero] using h
  | succ r ih =>
    intro N K q P hsep m hm
    have hdeg : (r + 1) + 2 = (r + 2) + 1 := by omega
    have hsep' : F3Sep P (polyRew hdeg q) := (f3Sep_polyRew hdeg P q).mpr hsep
    rcases deriv_separator_reduction (polyRew hdeg q) P hsep' with hK | ⟨a, G, _ha, hG⟩
    · have hbound : K ≤ 2 ^ (r + 1) * (K + 1) - 1 := by
        have hone : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
        have hmul : K + 1 ≤ 2 ^ (r + 1) * (K + 1) := by
          calc
            K + 1 = 1 * (K + 1) := by ring
            _ ≤ 2 ^ (r + 1) * (K + 1) := Nat.mul_le_mul_right _ hone
        omega
      calc
        m ≤ N := m_le_triangle hm
        _ ≤ K := hK
        _ ≤ 2 ^ (r + 1) * (K + 1) - 1 := hbound
    · have h := ih N (2 * K + 1) (derivPoly (polyRew hdeg q) a) G hG hm
      have heq : 2 ^ r * ((2 * K + 1) + 1) = 2 ^ (r + 1) * (K + 1) := by ring
      calc
        m ≤ 2 ^ r * ((2 * K + 1) + 1) - 1 := h
        _ = 2 ^ (r + 1) * (K + 1) - 1 := by rw [heq]

/-- Every normalized binary polynomial of degree `d ≥ 2` has `F₃` separator
degree `K` satisfying `m ≤ 2^{d-2} (K + 1) - 1` whenever
`m (m + 5) / 2 ≤ N`. -/
theorem poly_o_sqrt_lower {N d K : ℕ} (hd : 2 ≤ d) (q : Poly (ZMod 2) (Fin N) d)
    (P : BoolPoly N K) (hsep : F3Sep P q) {m : ℕ} (hm : m * (m + 5) / 2 ≤ N) :
    m ≤ 2 ^ (d - 2) * (K + 1) - 1 := by
  have hr : d = (d - 2) + 2 := by omega
  have hsep' : F3Sep P (polyRew hr q) := (f3Sep_polyRew hr P q).mpr hsep
  exact poly_o_aux (d - 2) N K (polyRew hr q) P hsep' hm

/-- Every mod-6 weak-OR pair whose binary half has degree `d ≥ 2` satisfies
`m ≤ 2^{d-2} (2k + 1)` whenever `m (m + 5) / 2 ≤ N`. -/
theorem poly_weakOR_sqrt_lower {N d k : ℕ} (hd : 2 ≤ d) (q : Poly (ZMod 2) (Fin N) d)
    (F : Poly (ZMod 3) (Fin N) k) (hpair : WeakORPair q F) {m : ℕ}
    (hm : m * (m + 5) / 2 ≤ N) : m ≤ 2 ^ (d - 2) * (2 * k + 1) := by
  have hsep : F3Sep (separatorOf F) q :=
    f3Sep_of_originSep (originSep_of_weakOR q F hpair)
  have h := poly_o_sqrt_lower hd q (separatorOf F) hsep hm
  exact le_trans h (Nat.sub_le _ _)

end Mod6Statements
