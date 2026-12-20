import Mod6WeakOR.OriginSeparator

open Finset

namespace Mod6Statements
namespace CoupledEquiv

/-! ## Coupled weak-OR / origin-separator equivalence

`separatorOf` already sends a ternary partner `F` of degree `b` to the
origin separator `1 - F²` of degree `2b`. The converse sends an origin
separator `P` of degree `K` to the partner `1 - P`, of degree `K`, which is
identically `1` on the nonempty zero set of `q`. Bounds of the shape
`M ≤ f * b + c` and `M ≤ f * o(Z(q)) + c` therefore transfer into each
other, with the squaring step contributing the factor `2` on the way from
origin degree back to partner degree.
-/

/-- `1 - P` as a zero-constant polynomial. The empty coefficient is `0`;
every other coefficient is the negation of `P`'s. -/
def partnerOf {M K : ℕ} (P : BoolPoly M K) : Poly (ZMod 3) (Fin M) K where
  coeff s := if s = ∅ then 0 else -P.coeff s
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hdeg
    · simp [Finset.card_eq_zero.mp h0]
    · by_cases hempty : s = ∅
      · simp [hempty]
      · simp [hempty, P.deg_le s hdeg]

lemma partnerOf_coeff_empty {M K : ℕ} (P : BoolPoly M K) :
    (partnerOf P).coeff ∅ = 0 := by
  simp [partnerOf]

lemma eval_partnerOf {M K : ℕ} (P : BoolPoly M K) (h0 : P.coeff ∅ = 1)
    (V : Finset (Fin M)) :
    eval (partnerOf P) V = 1 - bpEval P (indicator V) := by
  classical
  have hpt : ∀ s, (partnerOf P).coeff s =
      (if s = ∅ then P.coeff ∅ else 0) - P.coeff s := by
    intro s
    by_cases hs : s = ∅
    · simp [partnerOf, hs]
    · simp [partnerOf, hs]
  rw [eval, bpEval_indicator, Finset.sum_congr rfl (fun s _ => hpt s),
    Finset.sum_sub_distrib]
  have hdelta : ∑ s ∈ V.powerset, (if s = ∅ then P.coeff ∅ else (0 : ZMod 3)) =
      P.coeff ∅ := by
    rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => P.coeff ∅)]
    simp
  rw [hdelta, h0]

/-- A weak-OR partner produces the origin separator `P = 1 - F²` of degree
`2 * b`. -/
theorem weakOR_to_origin_sep {M a b : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair q F) :
    OriginSep (separatorOf F) q ∧
      ∀ V : Finset (Fin M),
        bpEval (separatorOf F) (indicator V) = 1 - (eval F V) ^ 2 := by
  refine ⟨originSep_of_weakOR q F hpair, ?_⟩
  intro V
  simpa [bpEval, separatorOf, bSupp_indicator] using sum_oneSubSqCoeff F V

/-- An origin separator `P` of degree `K` produces the weak-OR partner
`F = 1 - P`, still of degree `K`. On every nonempty zero of `q`, `F` is `1`. -/
theorem origin_sep_to_weakOR {M a K : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (P : BoolPoly M K) (hsep : OriginSep P q) :
    WeakORPair q (partnerOf P) ∧
      ∀ V : Finset (Fin M),
        eval (partnerOf P) V = 1 - bpEval P (indicator V) ∧
          (V.Nonempty → eval q V = 0 → eval (partnerOf P) V = 1) := by
  have hconst : P.coeff ∅ = 1 := by
    rw [← bpEval_zero]
    exact hsep.1
  have heval : ∀ V, eval (partnerOf P) V = 1 - bpEval P (indicator V) :=
    fun V => eval_partnerOf P hconst V
  refine ⟨?_, ?_⟩
  · intro V hV ⟨hq, hF⟩
    have hx : indicator V ≠ 0 := by
      intro h0
      apply hV.ne_empty
      rw [← bSupp_indicator V, h0, bSupp_zero]
    have hP : bpEval P (indicator V) = 0 :=
      hsep.2 _ hx (by simpa [bSupp_indicator] using hq)
    have h1 : eval (partnerOf P) V = 1 := by
      rw [heval, hP]
      decide
    exact absurd hF (by simp [h1])
  · intro V
    refine ⟨heval V, ?_⟩
    intro hV hq
    have hx : indicator V ≠ 0 := by
      intro h0
      apply hV.ne_empty
      rw [← bSupp_indicator V, h0, bSupp_zero]
    have hP : bpEval P (indicator V) = 0 :=
      hsep.2 _ hx (by simpa [bSupp_indicator] using hq)
    rw [heval, hP]
    decide

/-! ## Origin degree and transfer of linear bounds -/

/-- `(-1)^{|s|}` over `ZMod 3`: the Möbius coefficients of the origin indicator. -/
def originCoeff {M : ℕ} (s : Finset (Fin M)) : ZMod 3 :=
  (-1 : ZMod 3) ^ s.card

lemma powerset_neg_sum {ι : Type} [DecidableEq ι] (V : Finset ι) :
    ∑ s ∈ V.powerset, (-1 : ZMod 3) ^ s.card = (0 : ZMod 3) ^ V.card := by
  induction V using Finset.induction with
  | empty => simp
  | @insert a V ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union (disjoint_insert_image a ha),
      Finset.sum_image (fun s hs t ht hst => insert_image_inj a ha hs ht hst)]
    have hsign : ∑ s ∈ V.powerset, (-1 : ZMod 3) ^ (insert a s).card =
        ∑ s ∈ V.powerset, (-1) * (-1 : ZMod 3) ^ s.card := by
      apply Finset.sum_congr rfl
      intro s hs
      have hnot : a ∉ s := fun h => ha ((Finset.mem_powerset.mp hs) h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ]
      ring
    rw [hsign, ← Finset.mul_sum, ih]
    cases hcard : V.card with
    | zero => simp
    | succ n =>
      simp [zero_pow (by omega : n + 1 ≠ 0)]

/-- The multilinear origin indicator, of degree at most `M`. -/
def originIndicator (M : ℕ) : BoolPoly M M where
  coeff := originCoeff
  deg_le := by
    intro s hs
    have hle : s.card ≤ M := by
      simpa [Fintype.card_fin] using Finset.card_le_univ s
    omega

lemma bpEval_originIndicator {M : ℕ} (x : Fin M → ZMod 2) :
    bpEval (originIndicator M) x = (0 : ZMod 3) ^ (bSupp x).card := by
  rw [bpEval]
  exact powerset_neg_sum (bSupp x)

lemma originIndicator_originSep {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    OriginSep (originIndicator M) q := by
  refine ⟨?_, ?_⟩
  · rw [bpEval_originIndicator, bSupp_zero]
    simp
  · intro x hx _
    have hpos : 0 < (bSupp x).card := by
      rw [Finset.card_pos]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, by simpa [mem_bSupp] using hi⟩
    rw [bpEval_originIndicator, zero_pow hpos.ne']

/-- Least degree of an origin separator of `Z(q)`. The origin indicator shows
the set of degrees is nonempty, so the infimum is attained. -/
noncomputable def originDegree {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) : ℕ :=
  sInf {K : ℕ | ∃ P : BoolPoly M K, OriginSep P q}

theorem originDegree_spec {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) :
    ∃ P : BoolPoly M (originDegree q), OriginSep P q := by
  have hne : ({K : ℕ | ∃ P : BoolPoly M K, OriginSep P q}).Nonempty :=
    ⟨M, originIndicator M, originIndicator_originSep q⟩
  simpa [originDegree] using Nat.sInf_mem hne

theorem originDegree_le_of_originSep {M a K : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (P : BoolPoly M K) (hsep : OriginSep P q) :
    originDegree q ≤ K := by
  unfold originDegree
  exact Nat.sInf_le ⟨P, hsep⟩

theorem originDegree_le_two_mul {M a b : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair q F) :
    originDegree q ≤ 2 * b :=
  originDegree_le_of_originSep q (separatorOf F) (originSep_of_weakOR q F hpair)

/-- A strict lower bound on the least origin degree is equivalent to a
pointed ternary dual certificate on the full Boolean cube. -/
theorem lt_originDegree_iff_certificate {M a : ℕ} (q : Poly (ZMod 2) (Fin M) a) (k : ℕ) :
    k < originDegree q ↔ ∃ μ, OriginSeparator.Certificate q k μ := by
  constructor
  · intro h
    apply (OriginSeparator.no_separator_iff q k).mp
    rintro ⟨P, hp⟩
    exact (not_le.mpr h) (originDegree_le_of_originSep q P hp)
  · rintro ⟨μ, h⟩
    obtain ⟨P, hp⟩ := originDegree_spec q
    exact lt_of_not_ge (fun hle => h.excludes hle P hp)

/-- A universal bound `M ≤ f * b + c` on weak-OR pairs of binary degree `d`
is equivalent, up to replacing `b` by `2b`, to the origin-degree bound
`M ≤ f * o(Z(q)) + c`. -/
theorem coupled_equiv_bound (d f c : ℕ) :
    ((∀ (M b : ℕ) (q : Poly (ZMod 2) (Fin M) d) (F : Poly (ZMod 3) (Fin M) b),
        WeakORPair q F → M ≤ f * b + c) →
      ∀ (M : ℕ) (q : Poly (ZMod 2) (Fin M) d),
        M ≤ f * originDegree q + c) ∧
    ((∀ (M : ℕ) (q : Poly (ZMod 2) (Fin M) d),
        M ≤ f * originDegree q + c) →
      ∀ (M b : ℕ) (q : Poly (ZMod 2) (Fin M) d) (F : Poly (ZMod 3) (Fin M) b),
        WeakORPair q F → M ≤ f * (2 * b) + c) := by
  constructor
  · intro hpair M q
    obtain ⟨P, hsep⟩ := originDegree_spec q
    have hF : WeakORPair q (partnerOf P) := (origin_sep_to_weakOR q P hsep).1
    simpa using hpair M (originDegree q) q (partnerOf P) hF
  · intro hsep M b q F hW
    have hdeg := originDegree_le_two_mul q F hW
    have hM := hsep M q
    exact le_trans hM (Nat.add_le_add_right (Nat.mul_le_mul_left f hdeg) c)

/-! ## Coordinate embedding -/

/-- Preimage of a set along an embedding of coordinates. -/
def pullSet {M M' : ℕ} (ι : Fin M ↪ Fin M') (s : Finset (Fin M')) : Finset (Fin M) :=
  Finset.univ.filter (fun i => ι i ∈ s)

lemma mem_pullSet {M M' : ℕ} {ι : Fin M ↪ Fin M'} {s : Finset (Fin M')} {i : Fin M} :
    i ∈ pullSet ι s ↔ ι i ∈ s := by
  simp [pullSet]

lemma pullSet_map {M M' : ℕ} (ι : Fin M ↪ Fin M') (s : Finset (Fin M)) :
    pullSet ι (s.map ι) = s := by
  ext i
  simp [mem_pullSet]

lemma map_pullSet_subset_range {M M' : ℕ} (ι : Fin M ↪ Fin M')
    {s : Finset (Fin M')} (hs : ∀ i ∈ s, i ∈ Set.range ι) :
    (pullSet ι s).map ι = s := by
  ext j
  simp only [Finset.mem_map, mem_pullSet]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hj
    obtain ⟨i, rfl⟩ := hs j hj
    exact ⟨i, hj, rfl⟩

/-- Restrict coefficients along an injective coordinate map. Degree is unchanged
because the embedding preserves cardinality. -/
def pullPoly {R : Type} [CommSemiring R] {M M' d : ℕ}
    (ι : Fin M ↪ Fin M') (P : Poly R (Fin M') d) : Poly R (Fin M) d where
  coeff s := P.coeff (s.map ι)
  coeff_eq_zero := by
    intro s hs
    have hcard : (s.map ι).card = s.card := Finset.card_map _
    exact P.coeff_eq_zero _ (by
      rcases hs with h0 | hlt
      · exact Or.inl (by simpa [hcard] using h0)
      · exact Or.inr (by simpa [hcard] using hlt))

lemma powerset_map_eq {M M' : ℕ} (ι : Fin M ↪ Fin M') (V : Finset (Fin M)) :
    V.powerset.map ⟨fun s => s.map ι, Finset.map_injective ι⟩ = (V.map ι).powerset := by
  ext t
  constructor
  · intro ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hs))
  · intro ht
    refine Finset.mem_map.mpr ⟨pullSet ι t, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro i hi
      have hι : ι i ∈ t := (mem_pullSet.mp hi)
      have hιV : ι i ∈ V.map ι := (Finset.mem_powerset.mp ht) hι
      obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hιV
      exact ι.injective hji ▸ hj
    · refine map_pullSet_subset_range ι ?_
      intro i hi
      have hiV := (Finset.mem_powerset.mp ht) hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hiV
      exact ⟨j, rfl⟩

lemma eval_pullPoly {R : Type} [CommSemiring R] {M M' d : ℕ}
    (ι : Fin M ↪ Fin M') (P : Poly R (Fin M') d) (V : Finset (Fin M)) :
    eval (pullPoly ι P) V = eval P (V.map ι) := by
  classical
  unfold eval pullPoly
  let e : Finset (Fin M) ↪ Finset (Fin M') :=
    ⟨fun s => s.map ι, Finset.map_injective ι⟩
  change ∑ s ∈ V.powerset, P.coeff (e s) = ∑ s ∈ (V.map ι).powerset, P.coeff s
  rw [← Finset.sum_map V.powerset e (fun t => P.coeff t)]
  have hpow : V.powerset.map e = (V.map ι).powerset := by
    simpa [e] using powerset_map_eq ι V
  rw [hpow]

def pullBool {M M' d : ℕ} (ι : Fin M ↪ Fin M') (P : BoolPoly M' d) : BoolPoly M d where
  coeff s := P.coeff (s.map ι)
  deg_le := fun s hs => P.deg_le _ (by simpa [Finset.card_map] using hs)

lemma bpEval_pullBool {M M' d : ℕ} (ι : Fin M ↪ Fin M') (P : BoolPoly M' d)
    (x : Fin M → ZMod 2) :
    bpEval (pullBool ι P) x = bpEval P (indicator ((bSupp x).map ι)) := by
  classical
  rw [bpEval, bpEval_indicator]
  unfold pullBool
  let e : Finset (Fin M) ↪ Finset (Fin M') :=
    ⟨fun s => s.map ι, Finset.map_injective ι⟩
  change ∑ s ∈ (bSupp x).powerset, P.coeff (e s) =
    ∑ t ∈ ((bSupp x).map ι).powerset, P.coeff t
  rw [← Finset.sum_map (bSupp x).powerset e (fun t => P.coeff t)]
  have hpow : (bSupp x).powerset.map e = ((bSupp x).map ι).powerset := by
    simpa [e] using powerset_map_eq ι (bSupp x)
  rw [hpow]

lemma indicator_map_ne_zero {M M' : ℕ} (ι : Fin M ↪ Fin M') {x : Fin M → ZMod 2}
    (hx : x ≠ 0) : indicator ((bSupp x).map ι) ≠ 0 := by
  intro h0
  obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx
  have hind := congrFun h0 (ι i)
  simp [indicator] at hind
  exact hind (mem_bSupp.mpr hxi)

/-- Fixing the coordinates outside the image of `ι` to `0` sends an origin
separator of `q` to an origin separator of the pulled-back polynomial, of
degree no larger than the original. -/
theorem origin_sep_monotone {M M' a K : ℕ} (ι : Fin M ↪ Fin M')
    (q : Poly (ZMod 2) (Fin M') a) (P : BoolPoly M' K) (hsep : OriginSep P q) :
    OriginSep (pullBool ι P) (pullPoly ι q) := by
  refine ⟨?_, ?_⟩
  · rw [bpEval_pullBool, bSupp_zero, Finset.map_empty]
    have h0 : indicator (∅ : Finset (Fin M')) = 0 := by
      ext i
      simp [indicator]
    rw [h0, hsep.1]
  · intro x hx hq
    rw [bpEval_pullBool]
    have hx' := indicator_map_ne_zero ι hx
    have hq' : eval q (bSupp (indicator ((bSupp x).map ι))) = 0 := by
      rw [bSupp_indicator, ← eval_pullPoly ι q, hq]
    exact hsep.2 _ hx' hq'

theorem originDegree_monotone {M M' a : ℕ} (ι : Fin M ↪ Fin M')
    (q : Poly (ZMod 2) (Fin M') a) :
    originDegree (pullPoly ι q) ≤ originDegree q := by
  obtain ⟨P, hP⟩ := originDegree_spec q
  exact originDegree_le_of_originSep _ (pullBool ι P) (origin_sep_monotone ι q P hP)

/-- The same coordinate restriction preserves weak-OR pairs, at the same degrees. -/
theorem weakOR_monotone {M M' a b : ℕ}
    (ι : Fin M ↪ Fin M')
    (q : Poly (ZMod 2) (Fin M') a) (F : Poly (ZMod 3) (Fin M') b)
    (hpair : WeakORPair q F) :
    WeakORPair (pullPoly ι q) (pullPoly ι F) := by
  intro V hV hboth
  have hcard : (V.map ι).card = V.card := Finset.card_map _
  have hne : (V.map ι).Nonempty := by
    rw [← Finset.card_pos, hcard]
    exact Finset.card_pos.mpr hV
  apply hpair _ hne
  constructor
  · rw [← eval_pullPoly ι q]
    exact hboth.1
  · rw [← eval_pullPoly ι F]
    exact hboth.2

/-! ### Symmetric polynomials are monotone in the number of variables -/

/-- Elementary symmetric polynomial `e₂` over `ZMod 2`. -/
def symE2 (M : ℕ) : Poly (ZMod 2) (Fin M) 2 where
  coeff s := if s.card = 2 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    have hne : s.card ≠ 2 := by
      rcases hs with h0 | hlt
      · omega
      · omega
    simp [hne]

/-- `e₁ + e₄` over `ZMod 2`. -/
def symE14 (M : ℕ) : Poly (ZMod 2) (Fin M) 4 where
  coeff s := if s.card = 1 ∨ s.card = 4 then 1 else 0
  coeff_eq_zero := by
    intro s hs
    have hne : ¬ (s.card = 1 ∨ s.card = 4) := by
      rcases hs with h0 | hlt
      · omega
      · omega
    simp [hne]

lemma originSep_coeff {M a₁ a₂ K : ℕ}
    {q₁ : Poly (ZMod 2) (Fin M) a₁} {q₂ : Poly (ZMod 2) (Fin M) a₂}
    (hcoeff : ∀ s, q₁.coeff s = q₂.coeff s) (P : BoolPoly M K) :
    OriginSep P q₁ ↔ OriginSep P q₂ := by
  have heval : ∀ V, eval q₁ V = eval q₂ V := by
    intro V
    unfold eval
    apply Finset.sum_congr rfl
    intro s _
    exact hcoeff s
  constructor <;> intro h
  · exact ⟨h.1, fun x hx hq => h.2 x hx (by simpa [heval] using hq)⟩
  · exact ⟨h.1, fun x hx hq => h.2 x hx (by simpa [heval] using hq)⟩

lemma originDegree_coeff {M a₁ a₂ : ℕ}
    {q₁ : Poly (ZMod 2) (Fin M) a₁} {q₂ : Poly (ZMod 2) (Fin M) a₂}
    (hcoeff : ∀ s, q₁.coeff s = q₂.coeff s) :
    originDegree q₁ = originDegree q₂ := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := originDegree_spec q₂
    have hP' : OriginSep P q₁ :=
      (originSep_coeff (fun s => (hcoeff s).symm) P).mp hP
    exact originDegree_le_of_originSep q₁ P hP'
  · obtain ⟨P, hP⟩ := originDegree_spec q₁
    have hP' : OriginSep P q₂ := (originSep_coeff hcoeff P).mp hP
    exact originDegree_le_of_originSep q₂ P hP'

lemma pull_symE2_coeff (M : ℕ) (s : Finset (Fin M)) :
    (pullPoly Fin.castSuccEmb (symE2 (M + 1))).coeff s = (symE2 M).coeff s := by
  simp [pullPoly, symE2, Finset.card_map]

lemma pull_symE14_coeff (M : ℕ) (s : Finset (Fin M)) :
    (pullPoly Fin.castSuccEmb (symE14 (M + 1))).coeff s = (symE14 M).coeff s := by
  simp [pullPoly, symE14, Finset.card_map]

/-- Setting the last variable of `e₂` to `0` recovers `e₂` on one fewer
variable, so the origin degree is monotone. -/
theorem symE2_originDegree_mono (M : ℕ) :
    originDegree (symE2 M) ≤ originDegree (symE2 (M + 1)) := by
  have hdeg : originDegree (symE2 M) =
      originDegree (pullPoly Fin.castSuccEmb (symE2 (M + 1))) :=
    originDegree_coeff (fun s => (pull_symE2_coeff M s).symm)
  rw [hdeg]
  exact originDegree_monotone Fin.castSuccEmb (symE2 (M + 1))

/-- Setting the last variable of `e₁ + e₄` to `0` recovers `e₁ + e₄`. -/
theorem symE14_originDegree_mono (M : ℕ) :
    originDegree (symE14 M) ≤ originDegree (symE14 (M + 1)) := by
  have hdeg : originDegree (symE14 M) =
      originDegree (pullPoly Fin.castSuccEmb (symE14 (M + 1))) :=
    originDegree_coeff (fun s => (pull_symE14_coeff M s).symm)
  rw [hdeg]
  exact originDegree_monotone Fin.castSuccEmb (symE14 (M + 1))

/-! ## Polynomials with a constant term

The period construction multiplies factors `1 - εⱼ`. Those factors have a
constant term, so they live one step above `Poly`. The finished period
polynomial has constant term `0` and lands back in `Poly`.
-/

structure CPoly (R : Type) [Zero R] (M d : ℕ) where
  coeff : Finset (Fin M) → R
  deg_le : ∀ s : Finset (Fin M), d < s.card → coeff s = 0

namespace CPoly

variable {R : Type} [Ring R] {M d d1 d2 : ℕ}

def eval (P : CPoly R M d) (V : Finset (Fin M)) : R :=
  ∑ s ∈ V.powerset, P.coeff s

lemma eval_empty (P : CPoly R M d) : P.eval ∅ = P.coeff ∅ := by
  simp [eval]

def const (c : R) : CPoly R M 0 where
  coeff s := if s = ∅ then c else 0
  deg_le := by
    intro s hs
    have hsne : s ≠ ∅ := by
      intro h
      simp [h] at hs
    simp [hsne]

lemma eval_const (c : R) (V : Finset (Fin M)) : (const (M := M) c).eval V = c := by
  classical
  unfold eval const
  rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => c)]
  simp

def cast (h : d1 = d2) (P : CPoly R M d1) : CPoly R M d2 where
  coeff := P.coeff
  deg_le := fun s hs => P.deg_le s (h ▸ hs)

lemma eval_cast (h : d1 = d2) (P : CPoly R M d1) (V : Finset (Fin M)) :
    (cast h P).eval V = P.eval V := rfl

def add (P Q : CPoly R M d) : CPoly R M d where
  coeff s := P.coeff s + Q.coeff s
  deg_le := fun s hs => by simp [P.deg_le s hs, Q.deg_le s hs]

def oneMinus (P : CPoly R M d) : CPoly R M d where
  coeff s := (if s = ∅ then 1 else 0) - P.coeff s
  deg_le := by
    intro s hs
    have hsne : s ≠ ∅ := by
      intro h
      simp [h] at hs
    simp [hsne, P.deg_le s hs]

lemma eval_oneMinus (P : CPoly R M d) (V : Finset (Fin M)) :
    (oneMinus P).eval V = 1 - P.eval V := by
  classical
  unfold eval oneMinus
  rw [Finset.sum_sub_distrib]
  have hdelta : ∑ s ∈ V.powerset, (if s = ∅ then (1 : R) else 0) = 1 := by
    rw [Finset.sum_ite_eq' V.powerset ∅ (fun _ => (1 : R))]
    simp
  rw [hdelta]

def mul (P : CPoly R M d1) (Q : CPoly R M d2) : CPoly R M (d1 + d2) where
  coeff s := ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
    if u ∪ v = s then P.coeff u * Q.coeff v else 0
  deg_le := by
    intro s hs
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro v _
    by_cases huv : u ∪ v = s
    · by_cases hud : d1 < u.card
      · simp [huv, P.deg_le u hud]
      · have hvd : d2 < v.card := by
          by_contra hvd
          have hle : s.card ≤ u.card + v.card := by
            rw [← huv]
            exact Finset.card_union_le u v
          omega
        simp [huv, Q.deg_le v hvd]
    · simp [huv]

lemma eval_mul (P : CPoly R M d1) (Q : CPoly R M d2) (V : Finset (Fin M)) :
    (mul P Q).eval V = P.eval V * Q.eval V := by
  classical
  unfold eval mul
  have hmain : ∑ s ∈ V.powerset, ∑ u ∈ s.powerset, ∑ v ∈ s.powerset,
        (if u ∪ v = s then P.coeff u * Q.coeff v else 0)
      = ∑ u ∈ V.powerset, ∑ v ∈ V.powerset, P.coeff u * Q.coeff v := by
    rw [← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to
        (g := fun p : Finset (Fin M) × Finset (Fin M) => p.1 ∪ p.2)
        (s := V.powerset ×ˢ V.powerset) (t := V.powerset)
        (f := fun p => P.coeff p.1 * Q.coeff p.2) ?_]
    · apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mem_powerset] at hs
      rw [Finset.sum_filter]
      trans ∑ u ∈ V.powerset, ∑ v ∈ s.powerset,
          (if u ∪ v = s then P.coeff u * Q.coeff v else 0)
      · apply Finset.sum_subset (Finset.powerset_mono.mpr hs)
        intro u _ hu
        have hu' : ¬ u ⊆ s := by
          intro h
          exact hu (Finset.mem_powerset.mpr h)
        apply Finset.sum_eq_zero
        intro v _
        by_cases huv : u ∪ v = s
        · exact absurd (huv ▸ Finset.subset_union_left) hu'
        · simp [huv]
      · trans ∑ u ∈ V.powerset, ∑ v ∈ V.powerset,
            (if u ∪ v = s then P.coeff u * Q.coeff v else 0)
        · apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_subset (Finset.powerset_mono.mpr hs)
          intro v _ hv
          have hv' : ¬ v ⊆ s := by
            intro h
            exact hv (Finset.mem_powerset.mpr h)
          by_cases huv : u ∪ v = s
          · exact absurd (huv ▸ Finset.subset_union_right) hv'
          · simp [huv]
        · exact (Finset.sum_product'
            (s := V.powerset) (t := V.powerset)
            (f := fun u v => if u ∪ v = s
              then P.coeff u * Q.coeff v else 0)).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
      rw [Finset.mem_powerset]
      exact Finset.union_subset hp.1 hp.2
  rw [hmain, Finset.sum_mul_sum]

def sq (P : CPoly R M d) : CPoly R M (2 * d) :=
  (mul P P).cast (Nat.two_mul d).symm

lemma eval_sq (P : CPoly R M d) (V : Finset (Fin M)) :
    (sq P).eval V = P.eval V * P.eval V := by
  rw [sq, eval_cast, eval_mul]

def toPoly (P : CPoly R M d) (h0 : P.coeff ∅ = 0) : Poly R (Fin M) d where
  coeff := P.coeff
  coeff_eq_zero := by
    intro s hs
    rcases hs with hcard | hdeg
    · simp [Finset.card_eq_zero.mp hcard, h0]
    · exact P.deg_le s hdeg

lemma eval_toPoly (P : CPoly R M d) (h0 : P.coeff ∅ = 0) (V : Finset (Fin M)) :
    Mod6Statements.eval (toPoly P h0) V = P.eval V := rfl

end CPoly

/-- Elementary symmetric polynomial of degree `k`, constant term included when
`k = 0`. -/
def elemSym (R : Type) [Ring R] (k M : ℕ) : CPoly R M k where
  coeff s := if s.card = k then 1 else 0
  deg_le := by
    intro s hs
    have hne : s.card ≠ k := by omega
    simp [hne]

lemma eval_elemSym {R : Type} [Ring R] (k M : ℕ) (V : Finset (Fin M)) :
    (elemSym R k M).eval V = (Nat.choose V.card k : R) := by
  classical
  unfold CPoly.eval elemSym
  rw [← Finset.sum_filter]
  rw [← Finset.powersetCard_eq_filter, Finset.sum_const, Finset.card_powersetCard]
  simp

/-! ## Base-`p` digits and the CRT period family

Lucas's theorem identifies `C(w, p^j)` with the `j`-th base-`p` digit of `w`.
The polynomial which is `0` exactly on weights divisible by `p^t` is the
product, over `j < t`, of the factors `1 - digit_j^{p-1}`. For `p = 2` the
exponent is `1`; for `p = 3` it is `2`. The two polynomials, of degrees
`2^t - 1` and `3^t - 1`, have no common nonempty zero on fewer than
`2^t * 3^t` coordinates.
-/

lemma choose_digit {p j w : ℕ} [Fact p.Prime] :
    Nat.choose w (p ^ j) ≡ (w / p ^ j) % p [MOD p] := by
  induction j generalizing w with
  | zero =>
    simp only [pow_zero, Nat.choose_one_right, Nat.div_one]
    exact (Nat.mod_modEq w p).symm
  | succ j ih =>
    have hp : 0 < p := Nat.Prime.pos Fact.out
    have hmodp : p ^ (j + 1) % p = 0 := by
      rw [pow_succ, Nat.mul_comm, Nat.mul_mod_right]
    have hdivp : p ^ (j + 1) / p = p ^ j := by
      rw [pow_succ, Nat.mul_comm]
      exact Nat.mul_div_right (p ^ j) hp
    have hstep :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := w) (k := p ^ (j + 1)) (p := p)
    have h1 : Nat.choose w (p ^ (j + 1)) ≡ Nat.choose (w / p) (p ^ j) [MOD p] := by
      simpa [hmodp, hdivp, Nat.choose_zero_right] using hstep
    have h2 := ih (w := w / p)
    have hdiv : (w / p) / p ^ j = w / p ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]
    exact h1.trans (by simpa [hdiv] using h2)

lemma choose_digit_zmod {p j w : ℕ} [Fact p.Prime] :
    (Nat.choose w (p ^ j) : ZMod p) = ((w / p ^ j) % p : ℕ) := by
  have h := choose_digit (p := p) (j := j) (w := w)
  have heq : Nat.choose w (p ^ j) % p = (w / p ^ j) % p := by
    simpa [Nat.ModEq, Nat.mod_mod] using h
  calc
    (Nat.choose w (p ^ j) : ZMod p)
        = ((Nat.choose w (p ^ j) % p : ℕ) : ZMod p) := (ZMod.natCast_mod _ _).symm
    _ = (((w / p ^ j) % p : ℕ) : ZMod p) := by rw [heq]

lemma dvd_two_pow_iff_digits (t w : ℕ) :
    2 ^ t ∣ w ↔ ∀ j, j < t → (w / 2 ^ j) % 2 = 0 := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    constructor
    · intro hdw j hj
      obtain ⟨k, rfl⟩ := hdw
      have hle : j ≤ t + 1 := by omega
      have hm : 1 ≤ t + 1 - j := by omega
      have hfac : 2 ^ (t + 1) * k = 2 ^ j * (2 ^ (t + 1 - j) * k) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle]
      rw [hfac, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
      have htwo : 2 ∣ 2 ^ (t + 1 - j) := by
        rw [show (2 : ℕ) = 2 ^ 1 by decide]
        exact Nat.pow_dvd_pow 2 hm
      exact Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans htwo (Nat.dvd_mul_right (2 ^ (t + 1 - j)) k))
    · intro hdig
      have h0 : w % 2 = 0 := by simpa using hdig 0 (by omega)
      have hw : w = 2 * (w / 2) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
      have hrest : ∀ j, j < t → ((w / 2) / 2 ^ j) % 2 = 0 := by
        intro j hj
        have hnext := hdig (j + 1) (by omega)
        simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using hnext
      obtain ⟨k, hk⟩ := (ih (w / 2)).2 hrest
      refine ⟨k, ?_⟩
      calc
        w = 2 * (w / 2) := hw
        _ = 2 * (2 ^ t * k) := by rw [hk]
        _ = 2 ^ (t + 1) * k := by rw [pow_succ', Nat.mul_assoc]

lemma dvd_three_pow_iff_digits (t w : ℕ) :
    3 ^ t ∣ w ↔ ∀ j, j < t → (w / 3 ^ j) % 3 = 0 := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    constructor
    · intro hdw j hj
      obtain ⟨k, rfl⟩ := hdw
      have hle : j ≤ t + 1 := by omega
      have hm : 1 ≤ t + 1 - j := by omega
      have hfac : 3 ^ (t + 1) * k = 3 ^ j * (3 ^ (t + 1 - j) * k) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle]
      have hpos : 0 < 3 ^ j := Nat.pow_pos (by decide)
      rw [hfac, Nat.mul_div_cancel_left _ hpos]
      have hthree : 3 ∣ 3 ^ (t + 1 - j) := by
        rw [show (3 : ℕ) = 3 ^ 1 by decide]
        exact Nat.pow_dvd_pow 3 hm
      exact Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans hthree (Nat.dvd_mul_right (3 ^ (t + 1 - j)) k))
    · intro hdig
      have h0 : w % 3 = 0 := by simpa using hdig 0 (by omega)
      have hw : w = 3 * (w / 3) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)).symm
      have hrest : ∀ j, j < t → ((w / 3) / 3 ^ j) % 3 = 0 := by
        intro j hj
        have hnext := hdig (j + 1) (by omega)
        simpa [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using hnext
      obtain ⟨k, hk⟩ := (ih (w / 3)).2 hrest
      refine ⟨k, ?_⟩
      calc
        w = 3 * (w / 3) := hw
        _ = 3 * (3 ^ t * k) := by rw [hk]
        _ = 3 ^ (t + 1) * k := by rw [pow_succ', Nat.mul_assoc]

/-- Number of coordinates strictly below the product of the two periods. -/
def periodN (t : ℕ) : ℕ := 2 ^ t * 3 ^ t - 1

lemma periodN_lt (t : ℕ) : periodN t < 2 ^ t * 3 ^ t := by
  have hpos : 0 < 2 ^ t * 3 ^ t := by positivity
  unfold periodN
  omega

lemma card_lt_period {t : ℕ} (V : Finset (Fin (periodN t))) :
    V.card < 2 ^ t * 3 ^ t := by
  have hle : V.card ≤ periodN t := by
    simpa [Fintype.card_fin] using Finset.card_le_univ V
  exact lt_of_le_of_lt hle (periodN_lt t)

lemma deg_succ_two (k : ℕ) : (2 ^ k - 1) + 2 ^ k = 2 ^ (k + 1) - 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ, Nat.mul_comm]
  omega

lemma deg_succ_three (k : ℕ) : (3 ^ k - 1) + 2 * 3 ^ k = 3 ^ (k + 1) - 1 := by
  have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  have hpow : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ, Nat.mul_comm]
  omega

def factor2 (t j : ℕ) (_hj : j < t) : CPoly (ZMod 2) (periodN t) (2 ^ j) :=
  CPoly.oneMinus (elemSym (ZMod 2) (2 ^ j) (periodN t))

def factor3 (t j : ℕ) (_hj : j < t) : CPoly (ZMod 3) (periodN t) (2 * 3 ^ j) :=
  CPoly.oneMinus (CPoly.sq (elemSym (ZMod 3) (3 ^ j) (periodN t)))

lemma eval_factor2 {t j : ℕ} (hj : j < t) (V : Finset (Fin (periodN t))) :
    (factor2 t j hj).eval V = 1 - ((V.card / 2 ^ j) % 2 : ℕ) := by
  rw [factor2, CPoly.eval_oneMinus, eval_elemSym, choose_digit_zmod]

lemma eval_factor2_eq_one {t j : ℕ} (hj : j < t) (V : Finset (Fin (periodN t))) :
    (factor2 t j hj).eval V = 1 ↔ (V.card / 2 ^ j) % 2 = 0 := by
  rw [eval_factor2]
  have hlt : (V.card / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases h : (V.card / 2 ^ j) % 2 <;> decide

lemma zmod3_sq_zero_iff (a : ZMod 3) : a ^ 2 = 0 ↔ a = 0 := by
  revert a; decide

lemma eval_factor3 {t j : ℕ} (hj : j < t) (V : Finset (Fin (periodN t))) :
    (factor3 t j hj).eval V =
      1 - ((V.card / 3 ^ j) % 3 : ℕ) * ((V.card / 3 ^ j) % 3 : ℕ) := by
  rw [factor3, CPoly.eval_oneMinus, CPoly.eval_sq, eval_elemSym, choose_digit_zmod]

lemma eval_factor3_eq_one {t j : ℕ} (hj : j < t) (V : Finset (Fin (periodN t))) :
    (factor3 t j hj).eval V = 1 ↔ (V.card / 3 ^ j) % 3 = 0 := by
  rw [eval_factor3]
  have hlt : (V.card / 3 ^ j) % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases h : (V.card / 3 ^ j) % 3 <;> decide

def prodFactors2 (t : ℕ) : ∀ k, k ≤ t → CPoly (ZMod 2) (periodN t) (2 ^ k - 1)
  | 0, _ => CPoly.const 1
  | k + 1, hk =>
    let prev := prodFactors2 t k (Nat.le_of_succ_le hk)
    let fac := factor2 t k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    (prev.mul fac).cast (deg_succ_two k)

def prodFactors3 (t : ℕ) : ∀ k, k ≤ t → CPoly (ZMod 3) (periodN t) (3 ^ k - 1)
  | 0, _ => CPoly.const 1
  | k + 1, hk =>
    let prev := prodFactors3 t k (Nat.le_of_succ_le hk)
    let fac := factor3 t k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
    (prev.mul fac).cast (deg_succ_three k)

lemma eval_prodFactors2_bit (t : ℕ) :
    ∀ k (hk : k ≤ t) (V : Finset (Fin (periodN t))),
      ((prodFactors2 t k hk).eval V = 0 ∨ (prodFactors2 t k hk).eval V = 1) ∧
        ((prodFactors2 t k hk).eval V = 1 ↔
          ∀ j, j < k → (V.card / 2 ^ j) % 2 = 0) := by
  intro k
  induction k with
  | zero =>
    intro hk V
    simp [prodFactors2, CPoly.eval_const]
  | succ k ih =>
    intro hk V
    have hk' : k ≤ t := Nat.le_of_succ_le hk
    have hj : k < t := lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have hrec : prodFactors2 t (k + 1) hk =
        ((prodFactors2 t k hk').mul (factor2 t k hj)).cast (deg_succ_two k) := rfl
    have hprev := ih hk' V
    have hfac := eval_factor2_eq_one hj V
    have hfacbit : (factor2 t k hj).eval V = 0 ∨ (factor2 t k hj).eval V = 1 := by
      rw [eval_factor2]
      have hlt : (V.card / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : (V.card / 2 ^ k) % 2 <;> decide
    rw [hrec, CPoly.eval_cast, CPoly.eval_mul]
    have hmul : ∀ a b : ZMod 2, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ((a * b = 0 ∨ a * b = 1) ∧ (a * b = 1 ↔ a = 1 ∧ b = 1)) := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hcomb := hmul _ _ hprev.1 hfacbit
    refine ⟨hcomb.1, ?_⟩
    rw [hcomb.2, hprev.2, hfac]
    constructor
    · rintro ⟨hall, hlast⟩
      intro j hj
      by_cases hjk : j < k
      · exact hall j hjk
      · have : j = k := by omega
        simpa [this] using hlast
    · intro hall
      exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall k (Nat.lt_succ_self k)⟩

lemma eval_prodFactors3_bit (t : ℕ) :
    ∀ k (hk : k ≤ t) (V : Finset (Fin (periodN t))),
      ((prodFactors3 t k hk).eval V = 0 ∨ (prodFactors3 t k hk).eval V = 1) ∧
        ((prodFactors3 t k hk).eval V = 1 ↔
          ∀ j, j < k → (V.card / 3 ^ j) % 3 = 0) := by
  intro k
  induction k with
  | zero =>
    intro hk V
    simp [prodFactors3, CPoly.eval_const]
  | succ k ih =>
    intro hk V
    have hk' : k ≤ t := Nat.le_of_succ_le hk
    have hj : k < t := lt_of_lt_of_le (Nat.lt_succ_self k) hk
    have hrec : prodFactors3 t (k + 1) hk =
        ((prodFactors3 t k hk').mul (factor3 t k hj)).cast (deg_succ_three k) := rfl
    have hprev := ih hk' V
    have hfac := eval_factor3_eq_one hj V
    have hfacbit : (factor3 t k hj).eval V = 0 ∨ (factor3 t k hj).eval V = 1 := by
      rw [eval_factor3]
      have hlt : (V.card / 3 ^ k) % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases h : (V.card / 3 ^ k) % 3 <;> decide
    rw [hrec, CPoly.eval_cast, CPoly.eval_mul]
    have hmul : ∀ a b : ZMod 3, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) →
        ((a * b = 0 ∨ a * b = 1) ∧ (a * b = 1 ↔ a = 1 ∧ b = 1)) := by
      intro a b ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    have hcomb := hmul _ _ hprev.1 hfacbit
    refine ⟨hcomb.1, ?_⟩
    rw [hcomb.2, hprev.2, hfac]
    constructor
    · rintro ⟨hall, hlast⟩
      intro j hj
      by_cases hjk : j < k
      · exact hall j hjk
      · have : j = k := by omega
        simpa [this] using hlast
    · intro hall
      exact ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall k (Nat.lt_succ_self k)⟩

def periodC2 (t : ℕ) : CPoly (ZMod 2) (periodN t) (2 ^ t - 1) :=
  CPoly.oneMinus (prodFactors2 t t le_rfl)

def periodC3 (t : ℕ) : CPoly (ZMod 3) (periodN t) (3 ^ t - 1) :=
  CPoly.oneMinus (prodFactors3 t t le_rfl)

lemma eval_periodC2 (t : ℕ) (V : Finset (Fin (periodN t))) :
    (periodC2 t).eval V = 0 ↔ 2 ^ t ∣ V.card := by
  rw [periodC2, CPoly.eval_oneMinus, dvd_two_pow_iff_digits]
  have hbit := eval_prodFactors2_bit t t le_rfl V
  have hsub : (1 : ZMod 2) - (prodFactors2 t t le_rfl).eval V = 0 ↔
      (prodFactors2 t t le_rfl).eval V = 1 := by
    rcases hbit.1 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsub, hbit.2]

lemma eval_periodC3 (t : ℕ) (V : Finset (Fin (periodN t))) :
    (periodC3 t).eval V = 0 ↔ 3 ^ t ∣ V.card := by
  rw [periodC3, CPoly.eval_oneMinus, dvd_three_pow_iff_digits]
  have hbit := eval_prodFactors3_bit t t le_rfl V
  have hsub : (1 : ZMod 3) - (prodFactors3 t t le_rfl).eval V = 0 ↔
      (prodFactors3 t t le_rfl).eval V = 1 := by
    rcases hbit.1 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hsub, hbit.2]

lemma periodC2_const (t : ℕ) : (periodC2 t).coeff ∅ = 0 := by
  have h := (eval_periodC2 t ∅).2 (dvd_zero _)
  simpa [CPoly.eval_empty] using h

lemma periodC3_const (t : ℕ) : (periodC3 t).coeff ∅ = 0 := by
  have h := (eval_periodC3 t ∅).2 (dvd_zero _)
  simpa [CPoly.eval_empty] using h

/-- Binary half: degree at most `2^t - 1`, zero exactly on weights divisible by `2^t`. -/
def periodPoly2 (t : ℕ) : Poly (ZMod 2) (Fin (periodN t)) (2 ^ t - 1) :=
  (periodC2 t).toPoly (periodC2_const t)

/-- Ternary half: degree at most `3^t - 1`, zero exactly on weights divisible by `3^t`. -/
def periodPoly3 (t : ℕ) : Poly (ZMod 3) (Fin (periodN t)) (3 ^ t - 1) :=
  (periodC3 t).toPoly (periodC3_const t)

lemma eval_periodPoly2 (t : ℕ) (V : Finset (Fin (periodN t))) :
    eval (periodPoly2 t) V = 0 ↔ 2 ^ t ∣ V.card := by
  rw [periodPoly2, CPoly.eval_toPoly]
  exact eval_periodC2 t V

lemma eval_periodPoly3 (t : ℕ) (V : Finset (Fin (periodN t))) :
    eval (periodPoly3 t) V = 0 ↔ 3 ^ t ∣ V.card := by
  rw [periodPoly3, CPoly.eval_toPoly]
  exact eval_periodC3 t V

lemma coprime_two_three_pow (t : ℕ) : Nat.Coprime (2 ^ t) (3 ^ t) := by
  cases t with
  | zero => decide
  | succ t =>
    rw [Nat.coprime_pow_left_iff (Nat.succ_pos t),
      Nat.coprime_pow_right_iff (Nat.succ_pos t)]
    decide

/-- For every `t`, the CRT pair on `2^t * 3^t - 1` coordinates is a weak-OR pair
of binary degree `≤ 2^t - 1` and ternary degree `≤ 3^t - 1`. -/
theorem period_weakOR (t : ℕ) : WeakORPair (periodPoly2 t) (periodPoly3 t) := by
  intro V hV ⟨h2, h3⟩
  have hd2 := (eval_periodPoly2 t V).1 h2
  have hd3 := (eval_periodPoly3 t V).1 h3
  have hdvd := Nat.Coprime.mul_dvd_of_dvd_of_dvd (coprime_two_three_pow t) hd2 hd3
  have hlt := card_lt_period V
  have hzero : V.card = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    have hpos : 0 < 2 ^ t * 3 ^ t := by positivity
    have hk0 : k = 0 := by
      by_contra hkpos
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkpos
      have hge : 2 ^ t * 3 ^ t ≤ V.card := by
        rw [hk]
        exact Nat.le_mul_of_pos_right _ hk1
      omega
    simp [hk, hk0]
  exact hV.ne_empty (Finset.card_eq_zero.mp hzero)

/-- The ratio `M / b` of this family exceeds `2^t` and is therefore unbounded in `t`. -/
theorem period_ratio (t : ℕ) (ht : 1 ≤ t) :
    2 ^ t * (3 ^ t - 1) < 2 ^ t * 3 ^ t - 1 := by
  have hmul : 2 ^ t * (3 ^ t - 1) = 2 ^ t * 3 ^ t - 2 ^ t := by
    simpa [Nat.mul_one] using Nat.mul_sub_left_distrib (2 ^ t) (3 ^ t) 1
  have hlt : 1 < 2 ^ t := by
    calc
      1 < 2 := by decide
      _ = 2 ^ 1 := by simp
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hbig : 1 < 2 ^ t * 3 ^ t :=
    Nat.lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hmul]
  exact Nat.sub_lt_sub_left hbig hlt

/-! ## A degree-`(1, 1)` pair, and why naive block substitution overshoots

`e₁` over `ZMod 2` and `e₁` over `ZMod 3` vanish together only on weights
divisible by `6`. On five bits that is only the origin, so the pair is a
weak-OR pair of degrees `(1, 1)`. Feeding five copies into itself, with the
inner partner squared, would be a weak-OR pair on `25` bits of binary degree
`1` and ternary degree `2`. `weakOR_ground_le` allows at most `4b + 1` points
when the binary degree is `1`, so no such pair exists. Digit composition, not
boolean substitution, is what produces the superlinear family above.
-/

def sumBit2 (M : ℕ) : Poly (ZMod 2) (Fin M) 1 :=
  (elemSym (ZMod 2) 1 M).toPoly (by simp [elemSym])

def sumBit3 (M : ℕ) : Poly (ZMod 3) (Fin M) 1 :=
  (elemSym (ZMod 3) 1 M).toPoly (by simp [elemSym])

lemma eval_sumBit2 (M : ℕ) (V : Finset (Fin M)) :
    eval (sumBit2 M) V = (V.card : ZMod 2) := by
  rw [sumBit2, CPoly.eval_toPoly, eval_elemSym, Nat.choose_one_right]

lemma eval_sumBit3 (M : ℕ) (V : Finset (Fin M)) :
    eval (sumBit3 M) V = (V.card : ZMod 3) := by
  rw [sumBit3, CPoly.eval_toPoly, eval_elemSym, Nat.choose_one_right]

theorem sumBit_weakOR_five : WeakORPair (sumBit2 5) (sumBit3 5) := by
  intro V hV ⟨h2, h3⟩
  have h2' : (2 : ℕ) ∣ V.card := by
    rw [eval_sumBit2] at h2
    exact (ZMod.natCast_eq_zero_iff V.card 2).1 h2
  have h3' : (3 : ℕ) ∣ V.card := by
    rw [eval_sumBit3] at h3
    exact (ZMod.natCast_eq_zero_iff V.card 3).1 h3
  have hdvd := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h2' h3'
  have hle : V.card ≤ 5 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ V
  have hzero : V.card = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by
      by_contra hkpos
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkpos
      have : 6 ≤ V.card := by
        rw [hk]
        exact Nat.le_mul_of_pos_right _ hk1
      omega
    simp [hk, hk0]
  exact hV.ne_empty (Finset.card_eq_zero.mp hzero)

theorem compose_degree_obstruction :
    ¬ ∃ (q : Poly (ZMod 2) (Fin 25) 1) (F : Poly (ZMod 3) (Fin 25) 2),
        WeakORPair q F := by
  intro ⟨q, F, h⟩
  have hle := weakOR_ground_le q F h
  omega

end CoupledEquiv
end Mod6Statements
