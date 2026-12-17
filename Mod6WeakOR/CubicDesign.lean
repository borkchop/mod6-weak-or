import Mod6WeakOR.CohenTalCubic

open Finset

namespace Mod6Statements
namespace Design

/-! # Pointed designs by translation and degree descent

For a binary zero set, translate a ternary separator and multiply it by the
original separator. On the zero set of the complemented binary derivative
there are at most two surviving points. Fixing one coordinate removes the
second one. All dimensions below count free coordinates of a face.

This adapts the XOR overlap argument of `IntrinsicZeroSet.xor_bound` in the
pequalnp research tree to the local function model and dualizes it to designs.
-/

abbrev Point (N : ℕ) := Fin N → ZMod 2

variable {N k r : ℕ}

/-- The span of functions of at most k bits. This contains every degree-k
multilinear polynomial, including those with arbitrary constant term. -/
def low (N k : ℕ) : Submodule (ZMod 3) (Point N → ZMod 3) :=
  Submodule.span (ZMod 3) {f | ∃ T : Finset (Fin N), T.card ≤ k ∧
    ∀ x y : Point N, (∀ i ∈ T, x i = y i) → f x = f y}

lemma translate (a : Point N) {f : Point N → ZMod 3} (hf : f ∈ low N k) :
    (fun x => f (x + a)) ∈ low N k := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T, hT, he⟩ := h
    refine Submodule.subset_span ⟨T, hT, fun x y hxy => he _ _ ?_⟩
    intro i hi
    simp [hxy i hi]
  | zero => exact (low N k).zero_mem
  | add f g _ _ h₁ h₂ => exact (low N k).add_mem h₁ h₂
  | smul c f _ h => exact (low N k).smul_mem c h

lemma product {f g : Point N → ZMod 3} (hf : f ∈ low N k) (hg : g ∈ low N k) :
    f * g ∈ low N (k + k) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T, hT, he⟩ := h
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨U, hU, he'⟩ := h
      refine Submodule.subset_span ⟨T ∪ U, (card_union_le _ _).trans
        (add_le_add hT hU), ?_⟩
      intro x y hxy
      exact congrArg₂ (· * ·) (he x y fun i hi => hxy i (mem_union_left _ hi))
        (he' x y fun i hi => hxy i (mem_union_right _ hi))
    | zero => simp
    | add g₁ g₂ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul c g _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add f₁ f₂ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul c f _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- The coordinate face containing the origin with free coordinates U. -/
def OnFace (U : Finset (Fin N)) (x : Point N) := ∀ i ∉ U, x i = 0

def vec (s : Finset (Fin N)) : Point N := fun i => if i ∈ s then 1 else 0

def alt (U : Finset (Fin N)) (f : Point N → ZMod 3) : ZMod 3 :=
  ∑ s ∈ U.powerset, (-1 : ZMod 3) ^ s.card * f (vec s)

lemma alt_zero {U : Finset (Fin N)} {f : Point N → ZMod 3}
    (hf : f ∈ low N k) (hk : k < U.card) : alt U f = 0 := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨T, hT, he⟩ := h
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.mp
      (show ¬ U ⊆ T from fun h => (hk.trans_le (card_le_card h)).not_ge hT)
    unfold alt
    rw [← insert_erase hi, Finset.sum_powerset_insert (notMem_erase i U), ← sum_add_distrib]
    apply sum_eq_zero
    intro s hs
    have his : i ∉ s := fun h => notMem_erase i U (mem_powerset.mp hs h)
    have heq : f (vec (insert i s)) = f (vec s) := by
      apply he
      intro j hj
      have hji : j ≠ i := fun h => hiT (h ▸ hj)
      simp [vec, hji]
    simp [card_insert_of_notMem his, pow_succ, heq]
  | zero => simp [alt]
  | add f g _ _ h₁ h₂ =>
    simpa [alt, mul_add, sum_add_distrib] using congrArg₂ (· + ·) h₁ h₂
  | smul c f _ h =>
    simpa [alt, Finset.mul_sum, mul_left_comm c] using congrArg (c * ·) h

/-- A delta on a face has degree at least its dimension. -/
lemma delta_bound {U : Finset (Fin N)} {f : Point N → ZMod 3}
    (hf : f ∈ low N k) (h0 : f 0 ≠ 0)
    (h : ∀ x, OnFace U x → x ≠ 0 → f x = 0) : U.card ≤ k := by
  by_contra! hk
  apply h0
  have ha := alt_zero hf hk
  unfold alt at ha
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset U))] at ha
  · have he : vec (∅ : Finset (Fin N)) = 0 := by ext i; simp [vec]
    simpa [he] using ha
  · intro s hs hne
    have hU : OnFace U (vec s) := by
      intro i hi
      have his : i ∉ s := fun his => hi (mem_powerset.mp hs his)
      simp [vec, his]
    obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hne
    have hn : vec s ≠ 0 := fun he => by simpa [vec, hi] using congrFun he i
    rw [h _ hU hn, mul_zero]

/-- On the face U, f isolates the origin among the zeros of q. -/
structure Isolates (U : Finset (Fin N)) (q : Point N → ZMod 2)
    (f : Point N → ZMod 3) : Prop where
  origin : q 0 = 0
  value : f 0 ≠ 0
  vanishes : ∀ x, OnFace U x → x ≠ 0 → q x = 0 → f x = 0

variable {U : Finset (Fin N)} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

/-- The complemented derivative vanishes on a pair iff
exactly one endpoint is a zero of q. The erased bit prevents x + a = 0. -/
theorem Isolates.descend (h : Isolates U q f) {a : Point N} (ha : OnFace U a)
    (hne : a ≠ 0) (hfa : f a ≠ 0) {i : Fin N} (hi : a i ≠ 0) :
    Isolates (U.erase i) (fun x => dd a q x + 1) (f * fun x => f (x + a)) := by
  have hqa : q a ≠ 0 := fun he => hfa (h.vanishes a ha hne he)
  constructor
  · simp only [dd, zero_add, h.origin]
    exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b - 0 + 1 = 0) _ hqa
  · simpa using mul_ne_zero h.value hfa
  intro x hx hx0 hD
  have hxU : OnFace U x := fun j hj => hx j fun hj' => hj (mem_of_mem_erase hj')
  have hxa : OnFace U (x + a) := by
    intro j hj
    simp [hxU j hj, ha j hj]
  have hxane : x + a ≠ 0 := by
    intro he
    apply hi
    simpa [hx i (notMem_erase i U)] using congrFun he i
  by_cases hq : q x = 0
  · exact mul_eq_zero_of_left (h.vanishes x hxU hx0 hq) _
  have hqa' := (by decide : ∀ b c : ZMod 2, b ≠ 0 → c - b + 1 = 0 → c = 0)
    (q x) (q (x + a)) hq hD
  exact mul_eq_zero_of_right _ (h.vanishes _ hxa hxane hqa')

/-- Direct bound for every binary degree, with no rank or symmetry hypothesis. -/
theorem separator_bound (hq : DegLE r q) (hf : f ∈ low N k)
    (h : Isolates U q f) : U.card ≤ 2 ^ r * k + r := by
  induction r generalizing k U q f with
  | zero =>
    simpa using delta_bound hf h.value
      (fun x hx hn => h.vanishes x hx hn ((hq x 0).trans h.origin))
  | succ r ih =>
    by_cases hex : ∃ a, OnFace U a ∧ a ≠ 0 ∧ f a ≠ 0
    · obtain ⟨a, ha, hn, hfa⟩ := hex
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
      have hiU : i ∈ U := Classical.byContradiction fun h' => hi (ha i h')
      have hd := degLE_add r _ _ (hq a) (degLE_const r 1)
      have hb := ih hd (product hf (translate a hf)) (h.descend ha hn hfa hi)
      rw [card_erase_of_mem hiU, mul_add] at hb
      rw [pow_succ, mul_assoc, two_mul, mul_add]
      omega
    · have hb := delta_bound hf h.value
        (fun x hx hn => Classical.byContradiction fun hf' => hex ⟨x, hx, hn, hf'⟩)
      have he : k ≤ 2 ^ (r+1) * k := Nat.le_mul_of_pos_left k (by positivity)
      omega


/-- Boolean monomials, including the constant column at T = ∅. -/
def mon (T : Finset (Fin N)) (x : Point N) : ZMod 3 :=
  if T ⊆ quadSupport x then 1 else 0

lemma mon_low {T : Finset (Fin N)} (hT : T.card ≤ k) : mon T ∈ low N k := by
  refine Submodule.subset_span ⟨T, hT, ?_⟩
  intro x y h
  have he : T ⊆ quadSupport x ↔ T ⊆ quadSupport y := by
    simp only [Finset.subset_iff, quadSupport, mem_filter, mem_univ, true_and]
    exact ⟨fun hx i hi => (h i hi) ▸ hx hi, fun hy i hi => (h i hi).symm ▸ hy hi⟩
  simp [mon, he]

/-- Evaluation matrix column space over the ternary field. -/
def columns (S : Finset (Point N)) (k : ℕ) : Submodule (ZMod 3) (S → ZMod 3) :=
  Submodule.span (ZMod 3) (Set.range (fun t : {T : Finset (Fin N) // T.card ≤ k} =>
    fun x : S => mon t.val x.val))

lemma lift_column {S : Finset (Point N)} {v : S → ZMod 3} (h : v ∈ columns S k) :
    ∃ g ∈ low N k, ∀ x : S, g x = v x := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t, rfl⟩ := hv
    exact ⟨mon t.val, mon_low t.property, fun _ => rfl⟩
  | zero => exact ⟨0, (low N k).zero_mem, fun _ => rfl⟩
  | add v w _ _ hv hw =>
    obtain ⟨f, hf, he⟩ := hv
    obtain ⟨g, hg, he'⟩ := hw
    exact ⟨f + g, (low N k).add_mem hf hg, fun x => congrArg₂ (· + ·) (he x) (he' x)⟩
  | smul c v _ hv =>
    obtain ⟨f, hf, he⟩ := hv
    exact ⟨c • f, (low N k).smul_mem c hf, fun x => congrArg (c • ·) (he x)⟩

/-- The explicit subset of zeros supported on a specified coordinate face. -/
def zeros (Q : Poly (ZMod 2) (Fin N) r) (U : Finset (Fin N)) : Finset (Point N) :=
  univ.filter (fun x => quadSupport x ⊆ U ∧ polyEval Q x = 0)

lemma mem_zeros {Q : Poly (ZMod 2) (Fin N) r} {x : Point N} :
    x ∈ zeros Q U ↔ OnFace U x ∧ polyEval Q x = 0 := by
  simp only [zeros, mem_filter, mem_univ, true_and]
  refine and_congr_left' ⟨?_, ?_⟩
  · intro hs i hi
    by_contra hn
    exact hi (hs (by simp [quadSupport, hn]))
  · intro hx i hi
    by_contra hn
    simp [quadSupport, hx i hn] at hi

def origin (Q : Poly (ZMod 2) (Fin N) r) (U : Finset (Fin N)) : ↥(zeros Q U) :=
  ⟨0, mem_zeros.mpr ⟨fun _ _ => rfl, polyEval_zero Q⟩⟩

theorem delta_not_mem (Q : Poly (ZMod 2) (Fin N) r) (h : 2 ^ r * k + r < U.card) :
    Pi.single (origin Q U) (1 : ZMod 3) ∉ columns (zeros Q U) k := by
  intro he
  obtain ⟨g, hg, hg'⟩ := lift_column he
  apply h.not_ge
  apply separator_bound (degLE_polyEval Q) hg
  refine ⟨polyEval_zero Q, ?_, ?_⟩
  · have ho := hg' (origin Q U)
    rw [Pi.single_eq_same] at ho
    exact ne_zero_of_eq_one ho
  · intro x hx hne hq
    let z : ↥(zeros Q U) := ⟨x, mem_zeros.mpr ⟨hx, hq⟩⟩
    have hz : z ≠ origin Q U := fun e => hne (congrArg Subtype.val e)
    exact (hg' z).trans (Pi.single_eq_of_ne hz _)



/-- A pointed design is normalized at the marked point and annihilates
every monomial through degree k, including the constant monomial. -/
def HasDesign (S : Finset (Point N)) (z : S) (k : ℕ) : Prop :=
  ∃ w : S → ZMod 3, w z = 1 ∧ ∀ T : Finset (Fin N), T.card ≤ k →
    ∑ x : S, w x * mon T x.val = 0

/-- Linear separation gives the actual weights, normalized at z. -/
theorem weights {S : Finset (Point N)} {z : S}
    (h : Pi.single z (1 : ZMod 3) ∉ columns S k) : HasDesign S z k := by
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_notMem h
  let b : S → S → ZMod 3 := fun x => Pi.single x 1
  refine ⟨fun x => (L (b z))⁻¹ * L (b x), inv_mul_cancel₀ hL, ?_⟩
  intro T hT
  let v : S → ZMod 3 := fun x => mon T x.val
  have hv : v ∈ columns S k := Submodule.subset_span ⟨⟨T, hT⟩, rfl⟩
  have he : ∑ x : S, v x • b x = v := by
    funext y
    simp [Finset.sum_apply, b, Pi.single_apply, mul_ite]
  have hLv : L v = 0 := LinearMap.mem_ker.mp (hker hv)
  conv_rhs => rw [← mul_zero ((L (b z))⁻¹), ← hLv, ← he, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul, smul_eq_mul]
  change _ * _ * v x = _ * (v x * _)
  ring

theorem face_design (Q : Poly (ZMod 2) (Fin N) r) (h : 2 ^ r * k + r < U.card) :
    HasDesign (zeros Q U) (origin Q U) k :=
  weights (delta_not_mem Q h)

lemma zeros_card (Q : Poly (ZMod 2) (Fin N) r) (U : Finset (Fin N)) :
    (zeros Q U).card ≤ 2 ^ U.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn quadSupport
  · intro x hx
    exact mem_powerset.mpr (mem_filter.mp hx).2.1
  · intro x _ y _ he
    funext i
    have hi : i ∈ quadSupport x ↔ i ∈ quadSupport y := by rw [he]
    simp [quadSupport] at hi
    exact (by decide : ∀ b c : ZMod 2, (b ≠ 0 ↔ c ≠ 0) → b = c) _ _ hi

/-- Lane A. Column nonmembership on the entire zero set. -/
theorem cubic_delta_not_mem (Q : Cubic N) (h : 8 * k + 3 < N) :
    Pi.single (origin Q univ) (1 : ZMod 3) ∉ columns (zeros Q univ) k := by
  apply delta_not_mem
  simpa using h

/-- The full zero set supports a normalized design. -/
theorem cubic_design (Q : Cubic N) (h : 8 * k + 3 < N) :
    HasDesign (zeros Q univ) (origin Q univ) k :=
  weights (cubic_delta_not_mem Q h)

/-- Lane B. Take all zeros on any face of dimension 8k + 4. -/
theorem cubic_small_design (Q : Cubic N) (h : 8 * k + 4 ≤ N) :
    ∃ V : Finset (Fin N), V.card = 8 * k + 4 ∧
      (zeros Q V).card ≤ 2 ^ (8 * k + 4) ∧ HasDesign (zeros Q V) (origin Q V) k := by
  obtain ⟨V, -, hV⟩ := exists_subset_card_eq
    (show 8 * k + 4 ≤ (univ : Finset (Fin N)).card by simpa using h)
  refine ⟨V, hV, by simpa [hV] using zeros_card Q V, face_design Q ?_⟩
  rw [hV]
  norm_num


/-- The guaranteed degree, with the small-N condition explicit. -/
theorem cubic_linear_design (Q : Cubic N) (hN : 4 ≤ N) :
    HasDesign (zeros Q univ) (origin Q univ) ((N - 4) / 8) :=
  cubic_design Q (by omega)

/-- A numerical comparison to the layer of monomials of degree exactly k. -/
lemma face_size_vs_choose (hk : 4 ≤ k) (hN : 1025 * k ≤ N) :
    2 ^ k * 2 ^ (8 * k + 4) ≤ N.choose k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  calc
    k.factorial * (2 ^ k * 2 ^ (8 * k + 4))
        ≤ k ^ k * 2 ^ (10 * k) := by
            rw [← pow_add]
            exact Nat.mul_le_mul (Nat.factorial_le_pow k)
              (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (k * 1024) ^ k := by rw [pow_mul, ← mul_pow]; rfl
    _ ≤ (N + 1 - k) ^ k := Nat.pow_le_pow_left (by omega) k
    _ ≤ N.descFactorial k := Nat.pow_sub_le_descFactorial N k
    _ = _ := Nat.descFactorial_eq_factorial_mul_choose N k

/-- An exponential gap between the support budget and the ambient column count. -/
theorem cubic_sparse_design (Q : Cubic N) (hk : 4 ≤ k) (hN : 1025 * k ≤ N) :
    ∃ V : Finset (Fin N), V.card = 8 * k + 4 ∧
      2 ^ k * (zeros Q V).card ≤ N.choose k ∧ HasDesign (zeros Q V) (origin Q V) k := by
  obtain ⟨V, hV, hc, hw⟩ := cubic_small_design (k := k) Q (by omega)
  exact ⟨V, hV, (Nat.mul_le_mul_left _ hc).trans (face_size_vs_choose hk hN), hw⟩

/-- The repository's zero-constant polynomial evaluation is in the low-degree span. -/
lemma eval_low (F : Poly (ZMod 3) (Fin N) k) :
    (fun x => eval F (quadSupport x)) ∈ low N k := by
  have he : (fun x => eval F (quadSupport x)) =
      ∑ T : Finset (Fin N), F.coeff T • mon T := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    unfold eval
    congr 1
    ext T
    simp [Finset.mem_powerset]
  rw [he]
  apply Submodule.sum_mem
  intro T _
  by_cases hT : T.card ≤ k
  · exact Submodule.smul_mem _ _ (mon_low hT)
  · simp [F.coeff_eq_zero T (Or.inr (by omega))]

/-- In particular one can take an arbitrary constant plus a repository polynomial. -/
theorem polynomial_bound (Q : Poly (ZMod 2) (Fin N) r)
    (F : Poly (ZMod 3) (Fin N) k) (c : ZMod 3) (hc : c ≠ 0)
    (h : ∀ x : Point N, x ≠ 0 → polyEval Q x = 0 → c + eval F (quadSupport x) = 0) :
    N ≤ 2 ^ r * k + r := by
  have hconst : (fun _ : Point N => c) ∈ low N k :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  have hi : Isolates univ (polyEval Q) (fun x => c + eval F (quadSupport x)) := by
    refine ⟨polyEval_zero Q, ?_, fun x _ => h x⟩
    simpa [quadSupport, eval, F.coeff_eq_zero ∅ (Or.inl rfl)] using hc
  simpa using separator_bound (degLE_polyEval Q) ((low N k).add_mem hconst (eval_low F)) hi

/-- The indicator 1 - F² turns an ordinary weak-OR pair into a separator. -/
theorem weakOR_bound {Q : Poly (ZMod 2) (Fin N) r} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : N ≤ 2 ^ (r + 1) * k + r := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hg : g ∈ low N k := eval_low F
  have hc : (1 : Point N → ZMod 3) ∈ low N (k + k) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  have hp := (low N (k + k)).sub_mem hc (product hg hg)
  have hi : Isolates univ (polyEval Q) (1 - g * g) := by
    refine ⟨polyEval_zero Q, ?_, ?_⟩
    · simp [g, quadSupport, eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
    intro x _ hx hq
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hn : (quadSupport x).Nonempty := ⟨i, by simpa [quadSupport] using hi⟩
    have hfx : g x ≠ 0 := fun he => h _ hn ⟨hq, he⟩
    exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1 - c * c = 0) _ hfx
  rw [pow_succ, mul_assoc, two_mul]
  simpa using separator_bound (degLE_polyEval Q) hp hi

theorem cubic_weakOR_bound {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : N ≤ 16 * k + 3 :=
  weakOR_bound h

end Design
end Mod6Statements
