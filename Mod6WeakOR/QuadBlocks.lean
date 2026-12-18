import Mod6WeakOR.FanoTwo

open Finset

namespace Mod6Statements.Design

/-! # Block gates for quadratic forms

The degree-2 part of a quadratic is a graph. Two kinds of block have
exact ternary gates:

* a clique is the all-pairs form `C(wt,2) mod 2`, constant on Hamming
  weight mod 4;
* an independent set is a linear form, gated by `parity_gate`;
* a matching is a vertex-disjoint union of edges.

Gates multiply under XOR, which is the quadratic of a variable-disjoint
union of blocks. Origin-fixing substitutions built from `x ↦ 0` and
`x ↦ xⱼ` (and, for degree only, `x ↦ 1` and `x ↦ 1-xⱼ`) do not raise
the ternary degree. The 8-clique pulls back along any such substitution,
so every quadratic with that minor satisfies `γ ≥ 6`.

On 11 bits this settles linear forms, one-product quadratics, cliques,
and matchings. It does not settle an arbitrary quadratic: `γ ≤ 6` for
every quadratic on 11 variables stays open. The 8-clique has origin
degree `2 = ⌊8/3⌋`, so no linear lower bound `o(Z(Q)) ≥ c·N` with
`c > 1/3` holds for every N.
-/

variable {N k r : ℕ}

lemma low_mono {k l : ℕ} {f : Point N → ZMod 3} (h : k ≤ l) (hf : f ∈ low N k) :
    f ∈ low N l := by
  have hsub : low N k ≤ low N l := by
    apply Submodule.span_mono
    rintro g ⟨T, hT, he⟩
    exact ⟨T, hT.trans h, he⟩
  exact hsub hf

theorem gateAt_mono {q : Point N → ZMod 2} {k l : ℕ} (h : k ≤ l) (hg : GateAt q k) :
    GateAt q l := by
  obtain ⟨f, hf, h0, hv⟩ := hg
  exact ⟨f, low_mono h hf, h0, hv⟩

theorem gate_obstruction_slack {q : Point N → ZMod 2} {k r : ℕ}
    (hg : GateAt q k) (hs : PointSep q r) : N - k ≤ r := by
  have h := gate_obstruction hg hs
  omega

/-- A gate for each summand multiplies to a gate for their XOR.
Variable-disjoint blocks are the case in which the sum is the quadratic
of a disjoint union of graphs; the identity itself does not need disjointness. -/
theorem block_xor_gate {q₁ q₂ : Point N → ZMod 2} {k l : ℕ}
    (h₁ : GateAt q₁ k) (h₂ : GateAt q₂ l) :
    GateAt (fun x => q₁ x + q₂ x) (k + l) := by
  obtain ⟨f, hf, hf0, hf1⟩ := h₁
  obtain ⟨g, hg, hg0, hg1⟩ := h₂
  refine ⟨fun x => f x * g x, mixed_product hf hg, mul_ne_zero hf0 hg0, ?_⟩
  intro x hx
  show f x * g x = 0
  rcases zmod2_cases (q₁ x) with h | h <;> rcases zmod2_cases (q₂ x) with h' | h'
  · simp [h, h'] at hx
  · exact mul_eq_zero_of_right _ (hg1 x (by simp [h']))
  · exact mul_eq_zero_of_left (hf1 x (by simp [h])) _
  · have : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h, h', this] at hx

/-! ### Degree-1 boolean substitutions -/

inductive BitExpr (k : ℕ)
  | zero
  | one
  | copy (j : Fin k)
  | flip (j : Fin k)

def bitVars {k : ℕ} : BitExpr k → Finset (Fin k)
  | .zero => ∅
  | .one => ∅
  | .copy j => {j}
  | .flip j => {j}

def bitEval {k : ℕ} : BitExpr k → Point k → ZMod 2
  | .zero, _ => 0
  | .one, _ => 1
  | .copy j, x => x j
  | .flip j, x => 1 + x j

def substEval {k N : ℕ} (σ : Fin N → BitExpr k) (x : Point k) : Point N :=
  fun i => bitEval (σ i) x

def substVars {k N : ℕ} (σ : Fin N → BitExpr k) (T : Finset (Fin N)) : Finset (Fin k) :=
  T.biUnion fun i => bitVars (σ i)

lemma bitVars_card {k : ℕ} (b : BitExpr k) : (bitVars b).card ≤ 1 := by
  cases b <;> simp [bitVars]

lemma bitEval_agree {k : ℕ} (b : BitExpr k) {x y : Point k}
    (h : ∀ j ∈ bitVars b, x j = y j) : bitEval b x = bitEval b y := by
  cases b with
  | zero => rfl
  | one => rfl
  | copy j =>
      simpa [bitEval, bitVars] using h j (by simp [bitVars])
  | flip j =>
      simp only [bitEval, bitVars] at *
      exact congrArg (fun z : ZMod 2 => (1 : ZMod 2) + z) (h j (by simp))

lemma substVars_card {k N : ℕ} (σ : Fin N → BitExpr k) (T : Finset (Fin N)) :
    (substVars σ T).card ≤ T.card := by
  classical
  refine le_trans (card_biUnion_le (s := T) (t := fun i => bitVars (σ i))) ?_
  refine le_trans (sum_le_sum fun i _ => bitVars_card (σ i)) ?_
  simp

/-- `xᵢ = 0`, `xᵢ = 1`, `xᵢ = xⱼ`, and `xᵢ = 1 - xⱼ` do not raise degree. -/
theorem low_subst {k N d : ℕ} {f : Point N → ZMod 3} (hf : f ∈ low N d)
    (σ : Fin N → BitExpr k) :
    (fun x : Point k => f (substEval σ x)) ∈ low k d := by
  induction hf using Submodule.span_induction with
  | mem f h =>
      obtain ⟨T, hT, he⟩ := h
      refine Submodule.subset_span ⟨substVars σ T, le_trans (substVars_card σ T) hT, ?_⟩
      intro x y hxy
      apply he
      intro i hi
      exact bitEval_agree (σ i) fun j hj => hxy j (mem_biUnion.mpr ⟨i, hi, hj⟩)
  | zero => exact (low k d).zero_mem
  | add f g _ _ h₁ h₂ => exact (low k d).add_mem h₁ h₂
  | smul c f _ h => exact (low k d).smul_mem c h

/-- An origin-fixing substitution (`0` and `copy` only, in the cases used below)
pushes a gate forward onto the pulled-back function. -/
theorem gate_subst {k d : ℕ} {q : Point N → ZMod 2} (hg : GateAt q d)
    (σ : Fin N → BitExpr k) (h0 : substEval σ 0 = 0) :
    GateAt (fun x => q (substEval σ x)) d := by
  obtain ⟨f, hf, hf0, hv⟩ := hg
  refine ⟨fun x => f (substEval σ x), low_subst hf σ, ?_, ?_⟩
  · change f (substEval σ 0) ≠ 0
    rw [h0]
    exact hf0
  · intro x hx
    exact hv (substEval σ x) hx

/-! ### Cliques: the all-pairs quadratic -/

def pairSets (N : ℕ) : Finset (Finset (Fin N)) :=
  (univ : Finset (Fin N)).powerset.filter fun T => T.card = 2

def cliqueQuad {N : ℕ} (x : Point N) : ZMod 2 :=
  ∑ T ∈ pairSets N, mono T x

def elemSym {N : ℕ} (j : ℕ) (x : Point N) : ZMod 3 :=
  ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T.card = j), mon T x

def cliqueCoeff : ℕ → ZMod 3
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 0
  | 6 => 1
  | _ => 0

def cliqueGate {N : ℕ} (x : Point N) : ZMod 3 :=
  ∑ j ∈ range 7, cliqueCoeff j * elemSym j x

lemma elemSym_choose {N j : ℕ} (x : Point N) :
    elemSym j x = ((quadSupport x).card.choose j : ZMod 3) := by
  classical
  unfold elemSym
  simp only [mon]
  let S := quadSupport x
  let P := (univ : Finset (Fin N)).powerset.filter fun T => T.card = j
  have heq : P.filter (fun T => T ⊆ S) = powersetCard j S := by
    ext T
    simp only [P, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩⟩
  calc
    ∑ T ∈ P, (if T ⊆ S then (1 : ZMod 3) else 0)
        = ∑ T ∈ P.filter (fun T => T ⊆ S), (1 : ZMod 3) := by
          rw [sum_ite, sum_const_zero, add_zero]
    _ = ((powersetCard j S).card : ZMod 3) := by
          rw [heq, sum_const, nsmul_one]
    _ = (S.card.choose j : ZMod 3) := by
          rw [card_powersetCard]

lemma cliqueQuad_choose {N : ℕ} (x : Point N) :
    cliqueQuad x = ((quadSupport x).card.choose 2 : ZMod 2) := by
  classical
  unfold cliqueQuad
  simp only [mono_eq_ite]
  let S := quadSupport x
  have heq : (pairSets N).filter (fun T => T ⊆ S) = powersetCard 2 S := by
    ext T
    simp only [pairSets, mem_filter, mem_powerset, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨subset_univ _, h.2⟩, h.1⟩⟩
  calc
    ∑ T ∈ pairSets N, (if T ⊆ S then (1 : ZMod 2) else 0)
        = ∑ T ∈ (pairSets N).filter (fun T => T ⊆ S), (1 : ZMod 2) := by
          rw [sum_ite, sum_const_zero, add_zero]
    _ = ((powersetCard 2 S).card : ZMod 2) := by
          rw [heq, sum_const, nsmul_one]
    _ = (S.card.choose 2 : ZMod 2) := by
          rw [card_powersetCard]

lemma quadSupport_zero {N : ℕ} : quadSupport (0 : Point N) = ∅ := by
  ext i
  simp [quadSupport]

theorem cliqueQuad_zero {N : ℕ} : cliqueQuad (0 : Point N) = 0 := by
  rw [cliqueQuad_choose, quadSupport_zero]
  simp

theorem cliqueQuad_quadratic {N : ℕ} : DegLE 2 (cliqueQuad (N := N)) := by
  unfold cliqueQuad
  refine degLE_sum 2 (pairSets N) (fun T => mono T) ?_
  intro T hT
  have hc : T.card ≤ 2 := by
    simp only [pairSets, mem_filter] at hT
    exact le_of_eq hT.2
  exact degLE_mono 2 T hc

lemma choose_two_small (w : ℕ) (hw : w ≤ 17) :
    (w.choose 2 : ZMod 2) = if w % 4 = 2 ∨ w % 4 = 3 then 1 else 0 := by
  interval_cases w <;> decide

lemma clique_weight_vanish (w : ℕ) (hw : w ≤ 17) (hb : w % 4 = 2 ∨ w % 4 = 3) :
    ∑ j ∈ range 7, cliqueCoeff j * (w.choose j : ZMod 3) = 0 := by
  have hbad : w = 2 ∨ w = 3 ∨ w = 6 ∨ w = 7 ∨ w = 10 ∨ w = 11 ∨ w = 14 ∨ w = 15 := by
    omega
  rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma elemSym_low {N j : ℕ} : elemSym (N := N) j ∈ low N j := by
  have hs : elemSym (N := N) j =
      ∑ T ∈ (univ : Finset (Fin N)).powerset.filter (fun T => T.card = j), mon T := by
    funext x
    simp [elemSym, Finset.sum_apply]
  rw [hs]
  refine Submodule.sum_mem (low N j) ?_
  intro T hT
  have hc : T.card = j := by
    simp only [mem_filter] at hT
    exact hT.2
  exact mon_low (le_of_eq hc)

lemma cliqueGate_low {N : ℕ} : cliqueGate (N := N) ∈ low N 6 := by
  have hs : cliqueGate (N := N) =
      ∑ j ∈ range 7, cliqueCoeff j • elemSym (N := N) j := by
    funext x
    simp [cliqueGate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hs]
  refine Submodule.sum_mem (low N 6) ?_
  intro j hj
  have hj6 : j ≤ 6 := by
    simp only [mem_range] at hj
    omega
  exact (low N 6).smul_mem _ (low_mono hj6 (elemSym_low (j := j)))

lemma cliqueGate_zero {N : ℕ} : cliqueGate (0 : Point N) = 1 := by
  unfold cliqueGate
  have h (j : ℕ) : elemSym j (0 : Point N) = if j = 0 then 1 else 0 := by
    rw [elemSym_choose, quadSupport_zero]
    cases j with
    | zero => simp
    | succ j => simp
  simp only [h]
  decide

lemma cliqueGate_eq_weight {N : ℕ} (x : Point N) :
    cliqueGate x = ∑ j ∈ range 7, cliqueCoeff j * ((quadSupport x).card.choose j : ZMod 3) := by
  unfold cliqueGate
  apply sum_congr rfl
  intro j _
  rw [elemSym_choose]

lemma cliqueQuad_weight {N : ℕ} (x : Point N) (hx : (quadSupport x).card ≤ 17) :
    cliqueQuad x = 1 ↔ (quadSupport x).card % 4 = 2 ∨ (quadSupport x).card % 4 = 3 := by
  rw [cliqueQuad_choose, choose_two_small _ hx]
  constructor
  · intro h
    by_contra hb
    simp [hb] at h
  · intro h
    simp [h]

/-- Every clique on at most 17 vertices has a ternary gate of degree 6. -/
theorem clique_gate {N : ℕ} (hN : N ≤ 17) : GateAt (cliqueQuad (N := N)) 6 := by
  refine ⟨cliqueGate, cliqueGate_low, ?_, ?_⟩
  · simp [cliqueGate_zero]
  intro x hx
  have hw : (quadSupport x).card ≤ 17 := by
    have hc : (quadSupport x).card ≤ N := by simpa using card_le_univ (quadSupport x)
    exact hc.trans hN
  have hx1 : cliqueQuad x = 1 := (zmod2_cases (cliqueQuad x)).resolve_left hx
  have hbad : (quadSupport x).card % 4 = 2 ∨ (quadSupport x).card % 4 = 3 :=
    (cliqueQuad_weight x hw).mp hx1
  rw [cliqueGate_eq_weight]
  exact clique_weight_vanish _ hw hbad

/-! The degree-2 separator on 8 bits. It is `1 + 2(∑ xᵢ)²`, rewritten on
`{0,1}` as `e₀ + 2 e₁ + e₂`. Nonzero zeros of the 8-clique have weight
`1,4,5,8`, none divisible by 3. -/

def cliqueSep8 (x : Point 8) : ZMod 3 :=
  elemSym 0 x + (2 : ZMod 3) * elemSym 1 x + elemSym 2 x

lemma cliqueSep8_low : cliqueSep8 ∈ low 8 2 := by
  unfold cliqueSep8
  have h0 : elemSym (N := 8) 0 ∈ low 8 2 := low_mono (by decide) (elemSym_low (j := 0))
  have h1 : elemSym (N := 8) 1 ∈ low 8 2 := low_mono (by decide) (elemSym_low (j := 1))
  have h2 : elemSym (N := 8) 2 ∈ low 8 2 := low_mono (by decide) (elemSym_low (j := 2))
  exact (low 8 2).add_mem ((low 8 2).add_mem h0 ((low 8 2).smul_mem _ h1)) h2

lemma cliqueSep8_value (w : ℕ) (hw : w ≤ 8) (h0 : w ≠ 0)
    (hmod : w % 4 = 0 ∨ w % 4 = 1) :
    (w.choose 0 : ZMod 3) + 2 * (w.choose 1 : ZMod 3) + (w.choose 2 : ZMod 3) = 0 := by
  have hw' : w = 1 ∨ w = 4 ∨ w = 5 ∨ w = 8 := by omega
  rcases hw' with rfl | rfl | rfl | rfl <;> decide

lemma cliqueSep8_spec (x : Point 8) (hx : cliqueQuad x = 0) (hne : x ≠ 0) :
    cliqueSep8 x = 0 := by
  let w := (quadSupport x).card
  have hw : w ≤ 8 := by
    simpa [w] using card_le_univ (quadSupport x)
  have hw0 : w ≠ 0 := by
    intro hz
    apply hne
    ext i
    have : i ∉ quadSupport x := by
      rw [show quadSupport x = ∅ from card_eq_zero.mp hz]
      simp
    simpa [quadSupport] using this
  have hnot : ¬ (w % 4 = 2 ∨ w % 4 = 3) := by
    intro hb
    have h1 : cliqueQuad x = 1 := (cliqueQuad_weight x (hw.trans (by decide))).mpr hb
    simp [h1] at hx
  have hmod : w % 4 = 0 ∨ w % 4 = 1 := by
    have hlt : w % 4 < 4 := Nat.mod_lt _ (by decide)
    omega
  rw [show cliqueSep8 x = (w.choose 0 : ZMod 3) + 2 * (w.choose 1 : ZMod 3) + w.choose 2 from ?_]
  · exact cliqueSep8_value w hw hw0 hmod
  · simp [cliqueSep8, elemSym_choose, w]

theorem clique_pointSep_eight : PointSep (cliqueQuad (N := 8)) 2 := by
  refine ⟨cliqueSep8, ?_⟩
  refine ⟨cliqueSep8_low, ?_⟩
  refine ⟨cliqueQuad_zero, ?_, ?_⟩
  · simp [cliqueSep8, elemSym_choose, quadSupport_zero]
  · intro x _ hx hq
    exact cliqueSep8_spec x hq hx

theorem clique_not_five_eight : ¬ GateAt (cliqueQuad (N := 8)) 5 :=
  (gate_duality (q := cliqueQuad (N := 8)) cliqueQuad_zero (k := 5) (r := 2) (by decide)).mpr
    clique_pointSep_eight

/-- Padding the first eight coordinates is an origin-fixing substitution. -/
def padSubst {N : ℕ} (_hN : 8 ≤ N) : Fin N → BitExpr 8 :=
  fun i => if hi : (i : ℕ) < 8 then .copy ⟨i, hi⟩ else .zero

lemma pad_zero {N : ℕ} (hN : 8 ≤ N) : substEval (padSubst hN) 0 = 0 := by
  funext i
  simp only [substEval, padSubst, bitEval]
  split_ifs <;> rfl

lemma pad_coord {N : ℕ} (hN : 8 ≤ N) (x : Point 8) (i : Fin N) :
    substEval (padSubst hN) x i = if h : (i : ℕ) < 8 then x ⟨i, h⟩ else 0 := by
  simp only [substEval, padSubst, bitEval]
  split_ifs <;> rfl

lemma support_card_pad {N : ℕ} (hN : 8 ≤ N) (x : Point 8) :
    (quadSupport (substEval (padSubst hN) x)).card = (quadSupport x).card := by
  classical
  let e : Fin 8 ↪ Fin N :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hN⟩,
      fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have himg : quadSupport (substEval (padSubst hN) x) = (quadSupport x).map e := by
    ext j
    constructor
    · intro hj
      have hv := pad_coord hN x j
      simp only [quadSupport, mem_filter, mem_univ, true_and] at hj
      rw [hv] at hj
      by_cases h8 : (j : ℕ) < 8
      · simp only [h8, dite_true] at hj
        refine mem_map.mpr ⟨⟨j, h8⟩, ?_, ?_⟩
        · simpa [quadSupport] using hj
        · apply Fin.ext
          rfl
      · simp only [h8, dite_false] at hj
        exfalso
        exact hj rfl
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
      have hi8 : ((e i) : ℕ) < 8 := i.isLt
      have hv := pad_coord hN x (e i)
      simp only [quadSupport, mem_filter, mem_univ, true_and]
      rw [hv]
      simp only [hi8, dite_true]
      have hi' : (⟨(e i).val, hi8⟩ : Fin 8) = i := Fin.ext rfl
      simpa [hi', quadSupport] using hi
  rw [himg, card_map]

lemma cliqueQuad_pad {N : ℕ} (hN : 8 ≤ N) (x : Point 8) :
    cliqueQuad (substEval (padSubst hN) x) = cliqueQuad x := by
  rw [cliqueQuad_choose, cliqueQuad_choose, support_card_pad hN]

/-- Every clique on at least 8 vertices has gate degree at least 6. -/
theorem clique_not_five {N : ℕ} (hN : 8 ≤ N) : ¬ GateAt (cliqueQuad (N := N)) 5 := by
  intro hg
  have hg8 := gate_subst hg (padSubst hN) (pad_zero hN)
  have heq : (fun x => cliqueQuad (substEval (padSubst hN) x)) = cliqueQuad (N := 8) :=
    funext (cliqueQuad_pad hN)
  rw [heq] at hg8
  exact clique_not_five_eight hg8

theorem clique_gate_exact {N : ℕ} (h8 : 8 ≤ N) (hN : N ≤ 17) :
    GateAt (cliqueQuad (N := N)) 6 ∧ ¬ GateAt (cliqueQuad (N := N)) 5 ∧
      ∀ t, GateAt (cliqueQuad (N := N)) t → 6 ≤ t := by
  refine ⟨clique_gate hN, clique_not_five h8, ?_⟩
  intro t ht
  by_contra hlt
  have ht5 : t ≤ 5 := by omega
  exact clique_not_five h8 (gateAt_mono ht5 ht)

theorem clique_origin {N : ℕ} (h8 : 8 ≤ N) (hN : N ≤ 17) :
    PointSep (cliqueQuad (N := N)) (N - 6) ∧
      ∀ s, PointSep (cliqueQuad (N := N)) s → N - 6 ≤ s := by
  refine ⟨?_, ?_⟩
  · exact (gate_duality cliqueQuad_zero (k := 5) (r := N - 6) (by omega)).mp (clique_not_five h8)
  · intro s hs
    exact gate_obstruction_slack (clique_gate hN) hs

/-- The quadratic separator bound `⌊N/3⌋` is achieved by the 8-clique. -/
theorem clique_third_sharp :
    PointSep (cliqueQuad (N := 8)) (8 / 3) ∧
      ¬ PointSep (cliqueQuad (N := 8)) (8 / 3 - 1) := by
  have h := clique_origin (N := 8) (by decide) (by decide)
  have h2 : 8 / 3 = 2 := by decide
  have h1 : 8 / 3 - 1 = 1 := by decide
  rw [h2, h1]
  refine ⟨h.1, ?_⟩
  intro hs
  have := h.2 1 hs
  omega

/-- Any quadratic with an origin-fixing degree-1 minor equal to the 8-clique
has gate degree at least 6. -/
theorem clique_minor_gate {q : Point N → ZMod 2} (σ : Fin N → BitExpr 8)
    (h0 : substEval σ 0 = 0) (hq : ∀ x, q (substEval σ x) = cliqueQuad x) :
    ¬ GateAt q 5 := by
  intro hg
  have hsub := gate_subst hg σ h0
  have heq : (fun x => q (substEval σ x)) = cliqueQuad (N := 8) := funext hq
  rw [heq] at hsub
  exact clique_not_five_eight hsub

/-! ### Matchings -/

def matchY (r : ℕ) (i : Fin r) : Fin (2 * r) := ⟨2 * i.val, by omega⟩

def matchZ (r : ℕ) (i : Fin r) : Fin (2 * r) := ⟨2 * i.val + 1, by omega⟩

def matchQuad (r : ℕ) (x : Point (2 * r)) : ZMod 2 :=
  ∑ i : Fin r, x (matchY r i) * x (matchZ r i)

def matchFactor (r : ℕ) (i : Fin r) (x : Point (2 * r)) : ZMod 3 :=
  1 + (2 : ZMod 3) * mon ({matchY r i} : Finset (Fin (2 * r))) x

def matchGate (r : ℕ) (x : Point (2 * r)) : ZMod 3 :=
  ∏ i : Fin r, matchFactor r i x

lemma matchFactor_low (r : ℕ) (i : Fin r) : matchFactor r i ∈ low (2 * r) 1 := by
  have hconst : (fun _ : Point (2 * r) => (1 : ZMod 3)) ∈ low (2 * r) 1 := by
    have h : (fun _ : Point (2 * r) => (1 : ZMod 3)) =
        mon (∅ : Finset (Fin (2 * r))) := by
      funext x
      simp [mon]
    rw [h]
    exact low_mono (by decide) (mon_low (T := (∅ : Finset (Fin (2 * r)))) (k := 1) (by simp))
  have hmon : mon ({matchY r i} : Finset (Fin (2 * r))) ∈ low (2 * r) 1 :=
    mon_low (T := {matchY r i}) (k := 1) (by simp)
  have hmem := (low (2 * r) 1).add_mem hconst ((low (2 * r) 1).smul_mem (2 : ZMod 3) hmon)
  change (fun x => (1 : ZMod 3) + (2 : ZMod 3) * mon ({matchY r i} : Finset (Fin (2 * r))) x) ∈
    low (2 * r) 1
  convert hmem using 1

lemma matchGate_low (r : ℕ) : matchGate r ∈ low (2 * r) r := by
  unfold matchGate
  let prodOn (s : Finset (Fin r)) := fun x : Point (2 * r) => ∏ i ∈ s, matchFactor r i x
  have h : ∀ s : Finset (Fin r), prodOn s ∈ low (2 * r) s.card := by
    intro s
    induction s using Finset.induction with
    | empty =>
        have h1 : (fun _ : Point (2 * r) => (1 : ZMod 3)) =
            mon (∅ : Finset (Fin (2 * r))) := by
          funext x; simp [mon]
        simp only [prodOn, prod_empty]
        rw [h1]
        exact low_mono (Nat.zero_le _) (mon_low (T := (∅ : Finset (Fin (2 * r)))) (by simp))
    | @insert i s hi ih =>
        have hm : prodOn (insert i s) =
            fun x => matchFactor r i x * prodOn s x := by
          funext x
          simp [prodOn, prod_insert hi]
        rw [hm]
        have hmul := mixed_product (matchFactor_low r i) ih
        have hc : 1 + s.card = (insert i s).card := by
          rw [card_insert_of_notMem hi]
          omega
        have hmul' : matchFactor r i * prodOn s ∈ low (2 * r) (insert i s).card := by
          simpa [hc] using hmul
        change (fun x => matchFactor r i x * prodOn s x) ∈ low (2 * r) (insert i s).card
        convert hmul' using 1
  simpa [prodOn] using h univ

lemma matchQuad_hot {r : ℕ} {x : Point (2 * r)} (hx : matchQuad r x = 1) :
    ∃ i, x (matchY r i) = 1 := by
  classical
  by_contra h
  push Not at h
  have h0 : matchQuad r x = 0 := by
    apply sum_eq_zero
    intro i _
    have hy : x (matchY r i) = 0 := by
      have hne : x (matchY r i) ≠ 1 := h i
      rcases zmod2_cases (x (matchY r i)) with hz | ho
      · exact hz
      · exact absurd ho hne
    simp [hy]
  simp [h0] at hx

lemma matchGate_zero (r : ℕ) : matchGate r 0 ≠ 0 := by
  unfold matchGate matchFactor
  simp [mon, quadSupport_zero]

theorem match_gate (r : ℕ) : GateAt (matchQuad r) r := by
  refine ⟨matchGate r, matchGate_low r, matchGate_zero r, ?_⟩
  intro x hx
  have hx1 : matchQuad r x = 1 := (zmod2_cases (matchQuad r x)).resolve_left hx
  obtain ⟨i, hi⟩ := matchQuad_hot hx1
  have hfac : matchFactor r i x = 0 := by
    have hsub : ({matchY r i} : Finset (Fin (2 * r))) ⊆ quadSupport x := by
      intro j hj
      simp only [mem_singleton] at hj
      simp [hj, quadSupport, hi]
    have hmon : mon ({matchY r i} : Finset (Fin (2 * r))) x = 1 := by
      simp [mon, hsub]
    simp only [matchFactor, hmon]
    decide
  unfold matchGate
  exact Finset.prod_eq_zero (mem_univ i) hfac

/-- A matching on `N = 2r` bits has origin degree at least `N/2`. -/
theorem match_origin (r s : ℕ) (hs : PointSep (matchQuad r) s) : r ≤ s := by
  have h := gate_obstruction_slack (match_gate r) hs
  omega

/-! ### Clique block plus a disjoint matching -/

def coordCast {n N : ℕ} (h : n ≤ N) (i : Fin n) : Fin N := ⟨i.val, by omega⟩

def viewFirst {n N : ℕ} (h : n ≤ N) (x : Point N) : Point n :=
  fun i => x (coordCast h i)

lemma low_along {n N d : ℕ} (h : n ≤ N) {f : Point n → ZMod 3} (hf : f ∈ low n d) :
    (fun x : Point N => f (viewFirst h x)) ∈ low N d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨T, hT, he⟩ := hf
      let e : Fin n ↪ Fin N := ⟨coordCast h, fun a b hab => Fin.ext (by simpa [coordCast] using congrArg Fin.val hab)⟩
      refine Submodule.subset_span ⟨T.map e, ?_, ?_⟩
      · rw [card_map]
        exact hT
      · intro x y hxy
        apply he
        intro i hi
        exact hxy (e i) (mem_map.mpr ⟨i, hi, rfl⟩)
  | zero => exact (low N d).zero_mem
  | add f g _ _ h₁ h₂ => exact (low N d).add_mem h₁ h₂
  | smul c f _ hf => exact (low N d).smul_mem c hf

theorem clique_pad_gate {n N : ℕ} (hn : n ≤ 17) (h : n ≤ N) :
    GateAt (fun x : Point N => cliqueQuad (viewFirst h x)) 6 := by
  obtain ⟨f, hf, h0, hv⟩ := clique_gate hn
  refine ⟨fun x => f (viewFirst h x), low_along h hf, ?_, ?_⟩
  · change f (viewFirst h 0) ≠ 0
    have hz : viewFirst h (0 : Point N) = 0 := by
      funext i
      simp [viewFirst]
    rw [hz]
    exact h0
  · intro x hx
    exact hv _ hx

def tailPoint {n r : ℕ} (x : Point (n + 2 * r)) : Point (2 * r) :=
  fun i => x ⟨n + i.val, by omega⟩

def tailMatch (n r : ℕ) (x : Point (n + 2 * r)) : ZMod 2 :=
  matchQuad r (tailPoint x)

lemma low_tail {n r d : ℕ} {f : Point (2 * r) → ZMod 3} (hf : f ∈ low (2 * r) d) :
    (fun x : Point (n + 2 * r) => f (tailPoint x)) ∈ low (n + 2 * r) d := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨T, hT, he⟩ := hf
      let e : Fin (2 * r) ↪ Fin (n + 2 * r) :=
        ⟨fun i => ⟨n + i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      refine Submodule.subset_span ⟨T.map e, ?_, ?_⟩
      · rw [card_map]; exact hT
      · intro x y hxy
        apply he
        intro i hi
        exact hxy (e i) (mem_map.mpr ⟨i, hi, rfl⟩)
  | zero => exact (low _ d).zero_mem
  | add f g _ _ h₁ h₂ => exact (low _ d).add_mem h₁ h₂
  | smul c f _ hf => exact (low _ d).smul_mem c hf

/-- A clique on the first `n ≤ 17` coordinates, XOR a matching on the rest. -/
theorem clique_match_block {n r : ℕ} (hn : n ≤ 17) :
    GateAt (fun x : Point (n + 2 * r) =>
      cliqueQuad (viewFirst (Nat.le_add_right n (2 * r)) x) + tailMatch n r x) (6 + r) := by
  apply block_xor_gate
  · exact clique_pad_gate hn (Nat.le_add_right n (2 * r))
  · obtain ⟨f, hf, h0, hv⟩ := match_gate r
    refine ⟨fun x => f (tailPoint x), low_tail hf, ?_, ?_⟩
    · change f (tailPoint (0 : Point (n + 2 * r))) ≠ 0
      have hz : tailPoint (0 : Point (n + 2 * r)) = 0 := by
        funext i
        simp [tailPoint]
      rw [hz]
      exact h0
    · intro x hx
      exact hv _ hx

/-! ### Linear blocks and one-product quadratics on 11 bits -/

theorem linear_block_eleven (T : Finset (Fin 11)) :
    GateAt (fun x : Point 11 => ∑ i ∈ T, x i) 6 := by
  obtain ⟨g, hg, h0, hv⟩ := parity_gate T
  have hle : (T.card + 1) / 2 ≤ 6 := by
    have hc : T.card ≤ 11 := by simpa using card_le_univ T
    omega
  exact ⟨g, low_mono hle hg, h0, hv⟩

theorem linear_block_origin (T : Finset (Fin 11)) (s : ℕ)
    (hs : PointSep (fun x : Point 11 => ∑ i ∈ T, x i) s) : 5 ≤ s := by
  have h := gate_obstruction (linear_block_eleven T) hs
  omega

lemma half_bound_left (a b c : ℕ) (h : a + b + c ≤ 10) :
    a / 2 + (b + 1) / 2 + (c + 1) / 2 ≤ 6 := by
  have h1 : 2 * (a / 2) ≤ a := by
    have := Nat.div_add_mod a 2
    have := Nat.mod_lt a (by decide : 0 < 2)
    omega
  have h2 : 2 * ((b + 1) / 2) ≤ b + 1 := by
    have := Nat.div_add_mod (b + 1) 2
    have := Nat.mod_lt (b + 1) (by decide : 0 < 2)
    omega
  have h3 : 2 * ((c + 1) / 2) ≤ c + 1 := by
    have := Nat.div_add_mod (c + 1) 2
    have := Nat.mod_lt (c + 1) (by decide : 0 < 2)
    omega
  have hs : 2 * (a / 2 + (b + 1) / 2 + (c + 1) / 2) ≤ a + (b + 1) + (c + 1) := by
    rw [Nat.mul_add, Nat.mul_add]
    exact add_le_add (add_le_add h1 h2) h3
  have : a + (b + 1) + (c + 1) ≤ 12 := by omega
  omega

lemma half_bound_mid (a b c : ℕ) (h : a + b + c ≤ 10) :
    (a + 1) / 2 + b / 2 + (c + 1) / 2 ≤ 6 := by
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using half_bound_left b a c (by omega)

lemma half_bound_right (a b c : ℕ) (h : a + b + c ≤ 10) :
    (a + 1) / 2 + (b + 1) / 2 + c / 2 ≤ 6 := by
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using half_bound_left c a b (by omega)

lemma half_bound_down (a b c : ℕ) (h : a + b + c ≤ 10) :
    a / 2 + b / 2 + c / 2 ≤ 6 := by
  have h1 : 2 * (a / 2) ≤ a := by
    have := Nat.div_add_mod a 2
    have := Nat.mod_lt a (by decide : 0 < 2)
    omega
  have h2 : 2 * (b / 2) ≤ b := by
    have := Nat.div_add_mod b 2
    have := Nat.mod_lt b (by decide : 0 < 2)
    omega
  have h3 : 2 * (c / 2) ≤ c := by
    have := Nat.div_add_mod c 2
    have := Nat.mod_lt c (by decide : 0 < 2)
    omega
  have hs : 2 * (a / 2 + b / 2 + c / 2) ≤ a + b + c := by
    rw [Nat.mul_add, Nat.mul_add]
    exact add_le_add (add_le_add h1 h2) h3
  omega

lemma three_signs_six {A B C : Idx N} (hsum : A.card + B.card + C.card ≤ 10) :
    ∃ f ∈ low N 6, f 0 ≠ 0 ∧ ∀ x, f x ≠ 0 →
      (∑ j ∈ A, x j) = ∑ j ∈ C, x j ∧ (∑ j ∈ B, x j) = ∑ j ∈ C, x j := by
  obtain ⟨a, ha, u, hu, ha0, heu⟩ := split_sign A
  obtain ⟨b, hb, v, hv, hb0, hev⟩ := split_sign B
  obtain ⟨c, hc, w, hw', hc0, hew⟩ := split_sign C
  have h1 : a * b * c ∈ low N 6 :=
    low_mono (half_bound_down _ _ _ hsum) (mixed_product (mixed_product ha hb) hc)
  have h2 : a * v * w ∈ low N 6 :=
    low_mono (half_bound_left _ _ _ hsum) (mixed_product (mixed_product ha hv) hw')
  have h3 : u * b * w ∈ low N 6 :=
    low_mono (half_bound_mid _ _ _ hsum) (mixed_product (mixed_product hu hb) hw')
  have h4 : u * v * c ∈ low N 6 :=
    low_mono (half_bound_right _ _ _ hsum) (mixed_product (mixed_product hu hv) hc)
  refine ⟨_, (low N 6).add_mem ((low N 6).add_mem ((low N 6).add_mem h1 h2) h3) h4, ?_, ?_⟩
  · simp [heu, hev, hew, signSum, ha0, hb0, hc0]
    exact (by decide : (1 : ZMod 3) + 1 + 1 + 1 ≠ 0)
  intro x hx
  simp only [Pi.add_apply, Pi.mul_apply, heu, hev, hew] at hx
  have he : (1 : ZMod 3) + signSum B x * signSum C x + signSum A x * signSum C x +
      signSum A x * signSum B x ≠ 0 := by
    intro hz
    apply hx
    linear_combination a x * b x * c x * hz
  let s := fun z : ZMod 2 => if z = 0 then (1 : ZMod 3) else -1
  exact (by unfold s; decide : ∀ i j k, 1 + s j * s k + s i * s k + s i * s j ≠ 0 → i = k ∧ j = k)
    _ _ _ he

lemma two_form_gate_eleven (L R : Form 11) {i : Fin 11}
    (hl : L (Pi.single i 1) = 0) (hr : R (Pi.single i 1) = 0)
    (hz : ∀ x, L x = 0 → R x = 0 → q x = 0) : GateAt q 6 := by
  have hsum : (jointBits L R 1 0).card + (jointBits L R 0 1).card +
      (jointBits L R 1 1).card ≤ 10 := by
    have hlt := joint_count L R hl hr
    omega
  obtain ⟨f, hf, h0, he⟩ := three_signs_six hsum
  refine ⟨f, hf, h0, fun x hx => ?_⟩
  by_contra hf'
  obtain ⟨h1, h2⟩ := he x hf'
  apply hx
  apply hz
  · rw [joint_eval L R, h1]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  have h3 (u v) : jointBits R L u v = jointBits L R v u := by
    ext
    simp [jointBits, and_comm]
  rw [joint_eval R L, h3, h3, h2]
  exact (by decide : ∀ a : ZMod 2, a + a = 0) _

/-- Every one-product quadratic on 11 bits that vanishes at a coordinate vector
has gate degree at most 6. -/
theorem one_product_gate_eleven {q : Point 11 → ZMod 2} (hp : oneProduct q) {i : Fin 11}
    (hi : q (Pi.single i 1) = 0) : GateAt q 6 := by
  obtain ⟨L, R, S, h⟩ := hp
  rw [h] at hi
  by_cases hl : L (Pi.single i 1) = 0
  · apply two_form_gate_eleven L S hl (by simpa [hl] using hi)
    intro x h1 h2
    simp [h, h1, h2]
  by_cases hr : R (Pi.single i 1) = 0
  · apply two_form_gate_eleven R S hr (by simpa [hr] using hi)
    intro x h1 h2
    simp [h, h1, h2]
  have h1 := (zmod2_cases _).resolve_left hl
  have h2 := (zmod2_cases _).resolve_left hr
  rw [h1, h2, one_mul] at hi
  apply two_form_gate_eleven (i := i) (L + R) (L + S)
    (by rw [LinearMap.add_apply, h1, h2]; decide) (by rw [LinearMap.add_apply, h1, hi])
  intro x hx hy
  rw [h]
  exact (by decide : ∀ a b c : ZMod 2, a + b = 0 → a + c = 0 → a * b + c = 0) _ _ _ hx hy

theorem one_product_basis_not_costly {q : Point 11 → ZMod 2} (h0 : q 0 = 0) {i : Fin 11}
    (hp : oneProduct (polarD q (Pi.single i 1))) :
    ¬ Costly q (Pi.single i 1) := by
  intro hc
  have hg : GateAt (polarD q (Pi.single i 1)) 6 :=
    one_product_gate_eleven hp (polarD_self h0 (Pi.single i 1))
  have hle : 6 ≤ gateBudget 11 := by
    unfold gateBudget
    decide
  exact hc.2 (gateAt_mono hle hg)

theorem linear_basis_not_costly {q : Point 11 → ZMod 2} {i : Fin 11}
    {T : Finset (Fin 11)} (hT : polarD q (Pi.single i 1) = fun x => ∑ j ∈ T, x j) :
    ¬ Costly q (Pi.single i 1) := by
  intro hc
  have hg : GateAt (polarD q (Pi.single i 1)) 6 := by
    rw [hT]
    exact linear_block_eleven T
  have hle : 6 ≤ gateBudget 11 := by
    unfold gateBudget
    decide
  exact hc.2 (gateAt_mono hle hg)

end Mod6Statements.Design
