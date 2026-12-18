import Mod6WeakOR.KernelAcid
import Mod6WeakOR.OriginSeparator

open Finset

namespace Mod6Statements.Design

/-! ## Shift gates past degree 2

The quadratic proof uses that `D_a q` is linear, so one parity gate of
degree `⌈wt(B(·,a))/2⌉` kills it, and the three weights in an additive
triple sum to at most `2N`. For a cubic, `D_a q` is an arbitrary
zero-constant quadratic on a hyperplane (the polynomial `x₀ · e₂` has
`D_{e₀} = e₂`). A uniform gate of degree `⌈N/2⌉` is then false, and so is
the stronger budget

`gateBudget N = N - 2⌊N/4⌋`

that would still contradict a separator of degree `⌊N/4⌋ - 1`.

What the budget does give, with no extra input, is the shape of the
argument. An active shift whose derivative admits a gate of degree `γ`
costs `N - 1 ≤ 2k + γ`. Every separator of degree `k` with
`2k < N - 1` has an active additive triple. Therefore a separator of
degree `k` is impossible once every additive triple has one shift of gate
degree `≤ γ` and `2k + γ < N - 1`. For `γ = gateBudget N` and
`k + 1 ≤ ⌊N/4⌋` the numerical inequality is strict (`2k + γ ≤ N - 2`).

`SumFreeGate` is that triple hypothesis. It is not proved here.
`experiments/shift_polarization.py` checks it for `e₁+e₂+e₃`, for random
and minimal cubics through `M = 8`, and for `x₀·e₂`, whose individual
gates do exceed the budget but never on all three shifts of a triple.
Four-point shifts do not have the same gap: `four_shift_weights_attain_full`
puts weight `M` on every vector of a simplex.
-/

variable {N k γ : ℕ}

def deriv (q : Point N → ZMod 2) (a x : Point N) : ZMod 2 :=
  q (x + a) + q x + q a

/-- A degree-`γ` function, nonzero at the origin, vanishing wherever the
normalized derivative equals `1`. -/
def HasShiftGate (q : Point N → ZMod 2) (a : Point N) (γ : ℕ) : Prop :=
  ∃ G ∈ low N γ, G 0 ≠ 0 ∧ ∀ x, deriv q a x = 1 → G x = 0

/-- Every additive triple has a shift of gate degree at most `γ`. -/
abbrev SumFreeGate (q : Point N → ZMod 2) (γ : ℕ) : Prop :=
  ∀ a b : Point N, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
    HasShiftGate q a γ ∨ HasShiftGate q b γ ∨ HasShiftGate q (a + b) γ

variable {q : Point N → ZMod 2} {f : Point N → ZMod 3}

lemma shift_gate_weight (hf : f ∈ low N k) (h : Isolates univ q f)
    {a : Point N} (ha : a ≠ 0) (hfa : f a ≠ 0) (hG : HasShiftGate q a γ) :
    N - 1 ≤ k + k + γ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨G, hG, hG0, hGvan⟩ := hG
  have hu : OnFace univ a := by simp [OnFace]
  have hd := h.descend hu ha hfa hi
  have hqa : q a ≠ 0 := fun e => hfa (h.vanishes a hu ha e)
  have hqa1 : q a = 1 :=
    (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) _ hqa
  have hl := mixed_product (product hf (translate a hf)) hG
  have hs : ((univ : Finset (Fin N)).erase i).card = N - 1 := by simp
  rw [← hs]
  apply delta_bound hl (mul_ne_zero hd.value hG0)
  intro x hx hn
  rw [Pi.mul_apply]
  by_cases hb : deriv q a x = 1
  · exact mul_eq_zero_of_right _ (hGvan x hb)
  · apply mul_eq_zero_of_left
    apply hd.vanishes x hx hn
    have hbit : deriv q a x = 0 :=
      (by decide : ∀ c : ZMod 2, c ≠ 1 → c = 0) _ hb
    exact (by decide : ∀ u v w : ZMod 2, w = 1 → u + v + w = 0 → u - v + 1 = 0)
      _ _ _ hqa1 hbit

lemma exists_active_triple (hf : f ∈ low N k) (h0 : f 0 ≠ 0)
    (hk : k + k < N - 1) :
    ∃ a b : Point N, a ≠ 0 ∧ b ≠ 0 ∧ a + b ≠ 0 ∧
      f a ≠ 0 ∧ f b ≠ 0 ∧ f (a + b) ≠ 0 := by
  obtain ⟨a, _, ha, hfa⟩ := next_point hf h0 (U := univ) (by simp; omega)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  have hprod : (f * fun x => f (x + a)) 0 ≠ 0 := by simpa using mul_ne_zero h0 hfa
  obtain ⟨b, hb, hb0, hfb⟩ := next_point (product hf (translate a hf)) hprod
    (U := univ.erase i) (by simp; omega)
  have hab0 : b + a ≠ 0 := by
    intro e
    apply hi
    simpa [hb i (notMem_erase _ _)] using congrFun e i
  rw [Pi.mul_apply] at hfb
  refine ⟨a, b, ha, hb0, ?_, hfa, left_ne_zero_of_mul hfb, ?_⟩
  · simpa [add_comm] using hab0
  · simpa [add_comm] using (right_ne_zero_of_mul hfb)

theorem no_separator_of_uniform_gate (hf : f ∈ low N k) (h : Isolates univ q f)
    (hgate : ∀ a : Point N, a ≠ 0 → HasShiftGate q a γ)
    (hγ : k + k + γ < N - 1) : False := by
  obtain ⟨a, _, ha, hfa⟩ := next_point hf h.value (U := univ) (by simp; omega)
  exact (Nat.lt_irrefl _) (Nat.lt_of_le_of_lt (shift_gate_weight hf h ha hfa (hgate a ha)) hγ)

theorem no_separator_of_sumfree_gate (hf : f ∈ low N k) (h : Isolates univ q f)
    (hgate : SumFreeGate q γ) (hγ : k + k + γ < N - 1) : False := by
  obtain ⟨a, b, ha, hb, hab, hfa, hfb, hfab⟩ :=
    exists_active_triple hf h.value (by omega)
  rcases hgate a b ha hb hab with hGa | hGb | hGab
  · exact (Nat.lt_irrefl _) (Nat.lt_of_le_of_lt (shift_gate_weight hf h ha hfa hGa) hγ)
  · exact (Nat.lt_irrefl _) (Nat.lt_of_le_of_lt (shift_gate_weight hf h hb hfb hGb) hγ)
  · exact (Nat.lt_irrefl _) (Nat.lt_of_le_of_lt (shift_gate_weight hf h hab hfab hGab) hγ)

/-- `N - 2⌊N/4⌋`. A gate of this degree still contradicts degree `⌊N/4⌋ - 1`. -/
def gateBudget (N : ℕ) : ℕ := N - 2 * (N / 4)

theorem gateBudget_strict {N k : ℕ} (hk : k + 1 ≤ N / 4) :
    k + k + gateBudget N < N - 1 := by
  unfold gateBudget
  have hone : 1 ≤ N / 4 := by omega
  have hN : 4 * (N / 4) ≤ N := Nat.mul_div_le N 4
  have htwo : 2 ≤ 2 * (N / 4) := by omega
  have hmul : 2 * (N / 4) ≤ N := by omega
  have hk2 : k + k + 2 ≤ 2 * (N / 4) := by
    have := Nat.mul_le_mul_left 2 hk
    omega
  omega

end Mod6Statements.Design

namespace Mod6Statements.Embedding

open Design

/-- Conditional quarter bound. `SumFreeGate (polyEval q) (gateBudget N)`
says every additive triple of directions has one derivative killed by a
gate of degree `N - 2⌊N/4⌋`. Under that hypothesis the origin degree is
at least `⌊N/4⌋`, for a binary polynomial of any degree. -/
theorem origin_quarter_of_sumfree_gate {N d : ℕ} (q : Poly (ZMod 2) (Fin N) d)
    (hgate : SumFreeGate (polyEval q) (gateBudget N)) {k : ℕ}
    (ho : OriginLE (zeros q) k) : N / 4 ≤ k := by
  by_contra hlt
  have hk : k + 1 ≤ N / 4 := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  obtain ⟨f, hf, he⟩ := lift_origin_columns ho
  apply no_separator_of_sumfree_gate (q := polyEval q) hf ?_ hgate (gateBudget_strict hk)
  refine ⟨polyEval_zero q, ?_, ?_⟩
  · have hz : quadSupport (0 : Design.Point N) ∈ zeros q :=
      mem_filter.mpr ⟨mem_univ _, by simpa [polyEval] using polyEval_zero q⟩
    rw [he 0 hz]
    simp [quadSupport]
  intro x _ hx hq
  have hn : quadSupport x ≠ ∅ := by
    intro heq
    apply hx
    ext i
    by_contra h
    have hi : i ∈ quadSupport x := mem_filter.mpr ⟨mem_univ _, h⟩
    simp [heq] at hi
  rw [he x (mem_filter.mpr ⟨mem_univ _, hq⟩)]
  simp [hn]

end Mod6Statements.Embedding

namespace Mod6Statements

/-- `M / t ≤ K` rearranges to `M ≤ t K + (t - 1)`. -/
theorem fraction_ground_le {M t K : ℕ} (ht : 0 < t) (h : M / t ≤ K) :
    M ≤ t * K + (t - 1) := by
  have hmod : M % t ≤ t - 1 := by
    have := Nat.mod_lt M ht
    omega
  calc
    M = t * (M / t) + M % t := (Nat.div_add_mod M t).symm
    _ ≤ t * K + (t - 1) := Nat.add_le_add (Nat.mul_le_mul_left t h) hmod

/-- If every origin separator of `q` has degree at least `⌊M/(a+1)⌋`, a
weak-OR pair satisfies `M ≤ (a+1)·(2b) + a`. The separator `1 - F²` has
degree at most `2b`. -/
theorem weakOR_ground_le_of_origin_lower {M a b : ℕ}
    (q : Poly (ZMod 2) (Fin M) a) (F : Poly (ZMod 3) (Fin M) b)
    (hpair : WeakORPair q F)
    (hlower : ∀ d, ∀ P : BoolPoly M d, OriginSep P q → M / (a + 1) ≤ d) :
    M ≤ (a + 1) * (2 * b) + a := by
  have hdiv : M / (a + 1) ≤ 2 * b :=
    hlower (2 * b) (separatorOf F) (originSep_of_weakOR q F hpair)
  simpa [Nat.add_sub_cancel] using
    fraction_ground_le (t := a + 1) (by omega) hdiv

/-- The symmetric case of the fraction bound: degree `d` on both sides
gives `M ≤ 2d² + 3d`. -/
theorem symmetric_sqrt_ground {M d : ℕ} (h : M / (d + 1) ≤ 2 * d) :
    M ≤ 2 * d * d + 3 * d := by
  have hM := fraction_ground_le (t := d + 1) (by omega) h
  have hpoly : (d + 1) * (2 * d) + d = 2 * d * d + 3 * d := by ring
  have hsub : d + 1 - 1 = d := by omega
  rw [hsub] at hM
  rwa [hpoly] at hM

/-! ## Which shift configurations polarize

A nonzero linear form on `F₂³` is nonzero on exactly four of the seven
nonzero points, so seven Hamming weights in a 3-flat sum to at most `4M`.
Three weights in an additive pair sum to at most `2M`, and in fact no
coordinate can be nonzero on all three. A simplex of four vectors does
not have either restriction: `1+1+1 = 1` in `F₂`, so the constant-`1`
vector is a simplex whose four weights are all `M`.
-/

lemma additive_pair_not_all_nonzero (x y : ZMod 2) :
    ¬ (x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0) := by
  revert x y
  decide

lemma simplex_bits_can_all_be_nonzero :
    ∃ x y z : ZMod 2, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y + z ≠ 0 :=
  ⟨1, 1, 1, by decide, by decide, by decide, by decide⟩

theorem hamWt_fano {M : ℕ} (u v w : Fin M → ZMod 2) :
    hamWt u + hamWt v + hamWt w + hamWt (u + v) + hamWt (u + w) +
      hamWt (v + w) + hamWt (u + v + w) ≤ 4 * M := by
  have hcoord : ∀ x y z : ZMod 2,
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) + (if z ≠ 0 then 1 else 0) +
        (if x + y ≠ 0 then 1 else 0) + (if x + z ≠ 0 then 1 else 0) +
        (if y + z ≠ 0 then 1 else 0) + (if x + y + z ≠ 0 then 1 else 0) ≤ 4 := by
    decide
  have hsum := congrArg (fun n => n)
    (show hamWt u + hamWt v + hamWt w + hamWt (u + v) + hamWt (u + w) +
        hamWt (v + w) + hamWt (u + v + w) =
      ∑ i, ((if u i ≠ 0 then 1 else 0) + (if v i ≠ 0 then 1 else 0) +
        (if w i ≠ 0 then 1 else 0) + (if (u + v) i ≠ 0 then 1 else 0) +
        (if (u + w) i ≠ 0 then 1 else 0) + (if (v + w) i ≠ 0 then 1 else 0) +
        (if (u + v + w) i ≠ 0 then 1 else 0)) by
      simp [hamWt_eq_sum, Finset.sum_add_distrib, add_assoc])
  calc
    hamWt u + hamWt v + hamWt w + hamWt (u + v) + hamWt (u + w) +
        hamWt (v + w) + hamWt (u + v + w)
      = ∑ i, ((if u i ≠ 0 then 1 else 0) + (if v i ≠ 0 then 1 else 0) +
          (if w i ≠ 0 then 1 else 0) + (if (u + v) i ≠ 0 then 1 else 0) +
          (if (u + w) i ≠ 0 then 1 else 0) + (if (v + w) i ≠ 0 then 1 else 0) +
          (if (u + v + w) i ≠ 0 then 1 else 0)) := hsum
    _ ≤ ∑ _i : Fin M, 4 := Finset.sum_le_sum fun i _ =>
      hcoord (u i) (v i) (w i)
    _ = 4 * M := by simp [Finset.sum_const, Finset.card_univ, mul_comm]

lemma hamWt_const_one {M : ℕ} :
    hamWt (fun _ : Fin M => (1 : ZMod 2)) = M := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [hamWt, h1]

theorem four_shift_weights_attain_full (M : ℕ) :
    ∃ u v w : Fin M → ZMod 2,
      hamWt u = M ∧ hamWt v = M ∧ hamWt w = M ∧ hamWt (u + v + w) = M := by
  let o : Fin M → ZMod 2 := fun _ => 1
  have hsum : o + o + o = o := by
    funext i
    simp [o]
    decide
  refine ⟨o, o, o, hamWt_const_one, hamWt_const_one, hamWt_const_one, ?_⟩
  simpa [hsum] using (hamWt_const_one (M := M))

/-! ## The cubic polar does polarize

`T(eⱼ, eₖ, a)` is the coefficient of `xⱼ xₖ` in the quadratic part of
`D_a`, and it is linear in `a` for a cubic. Each ordered pair therefore
behaves like a Hamming coordinate. The counts below ignore the diagonal,
which vanishes. They do not force `⌊M/4⌋`: the same counting for
quadratics gives `≤ 2M` and does not by itself force `⌊M/3⌋`.
-/

def cubicEdge {N : ℕ} (q : Cubic N) (a : Fin N → ZMod 2) (j k : Fin N) : ZMod 2 :=
  T3 (polyEval q) (Pi.single j 1) (Pi.single k 1) a

lemma cubicEdge_add {N : ℕ} (q : Cubic N) (a b : Fin N → ZMod 2) (j k : Fin N) :
    cubicEdge q (a + b) j k = cubicEdge q a j k + cubicEdge q b j k := by
  simpa [cubicEdge] using
    T3_add3 (degLE_polyEval q) (Pi.single j 1) (Pi.single k 1) a b

lemma cubicEdge_diag {N : ℕ} (q : Cubic N) (a : Fin N → ZMod 2) (j : Fin N) :
    cubicEdge q a j j = 0 :=
  T3_self12 (polyEval q) (Pi.single j 1) a

/-- Ordered pairs `(j, k)` on which the polarized coefficient is nonzero. -/
def edgeHits {N : ℕ} (q : Cubic N) (a : Fin N → ZMod 2) : ℕ :=
  ∑ j : Fin N, ∑ k : Fin N, if cubicEdge q a j k ≠ 0 then 1 else 0

theorem edgeHits_additive_triple {N : ℕ} (q : Cubic N) (a b : Fin N → ZMod 2) :
    edgeHits q a + edgeHits q b + edgeHits q (a + b) ≤ 2 * N * (N - 1) := by
  have hbit : ∀ x y : ZMod 2,
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) +
        (if x + y ≠ 0 then 1 else 0) ≤ 2 := by decide
  have hpt : ∀ j k,
      ((if cubicEdge q a j k ≠ 0 then 1 else 0) +
        (if cubicEdge q b j k ≠ 0 then 1 else 0) +
        (if cubicEdge q (a + b) j k ≠ 0 then 1 else 0)) ≤
      if j ≠ k then 2 else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp [cubicEdge_diag]
    · have hrhs : (if j ≠ k then (2 : ℕ) else 0) = 2 := by simp [hjk]
      rw [hrhs, cubicEdge_add q a b j k]
      exact hbit _ _
  have hrow : ∀ j : Fin N, (∑ k, if j ≠ k then (2 : ℕ) else 0) = 2 * (N - 1) := by
    intro j
    have hswap : (∑ k, if j ≠ k then (2 : ℕ) else 0) =
        ∑ k, if k ≠ j then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : j = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
    rw [hswap, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun k => k ≠ j)).card = N - 1 := by
      have hcomp : univ.filter (fun k => k ≠ j) = univ.erase j := by
        ext k
        simp [Finset.mem_erase]
      rw [hcomp, Finset.card_erase_of_mem (mem_univ j), Finset.card_univ]
      simp [Fintype.card_fin]
    rw [hcard, Nat.mul_comm]
    norm_cast
  calc
    edgeHits q a + edgeHits q b + edgeHits q (a + b)
      = ∑ j, ∑ k, ((if cubicEdge q a j k ≠ 0 then 1 else 0) +
          (if cubicEdge q b j k ≠ 0 then 1 else 0) +
          (if cubicEdge q (a + b) j k ≠ 0 then 1 else 0)) := by
        simp [edgeHits, Finset.sum_add_distrib, add_assoc]
    _ ≤ ∑ j, ∑ k, if j ≠ k then 2 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum fun k _ => hpt j k
    _ = ∑ _j : Fin N, 2 * (N - 1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hrow j
    _ = 2 * N * (N - 1) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring

theorem edgeHits_fano {N : ℕ} (q : Cubic N) (a b c : Fin N → ZMod 2) :
    edgeHits q a + edgeHits q b + edgeHits q c + edgeHits q (a + b) +
      edgeHits q (a + c) + edgeHits q (b + c) + edgeHits q (a + b + c) ≤
      4 * N * (N - 1) := by
  have hcoord : ∀ x y z : ZMod 2,
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) + (if z ≠ 0 then 1 else 0) +
        (if x + y ≠ 0 then 1 else 0) + (if x + z ≠ 0 then 1 else 0) +
        (if y + z ≠ 0 then 1 else 0) + (if x + y + z ≠ 0 then 1 else 0) ≤ 4 := by
    decide
  have hpt : ∀ j k,
      ((if cubicEdge q a j k ≠ 0 then 1 else 0) +
        (if cubicEdge q b j k ≠ 0 then 1 else 0) +
        (if cubicEdge q c j k ≠ 0 then 1 else 0) +
        (if cubicEdge q (a + b) j k ≠ 0 then 1 else 0) +
        (if cubicEdge q (a + c) j k ≠ 0 then 1 else 0) +
        (if cubicEdge q (b + c) j k ≠ 0 then 1 else 0) +
        (if cubicEdge q (a + b + c) j k ≠ 0 then 1 else 0)) ≤
      if j ≠ k then 4 else 0 := by
    intro j k
    by_cases hjk : j = k
    · subst hjk
      simp [cubicEdge_diag]
    · have hrhs : (if j ≠ k then (4 : ℕ) else 0) = 4 := by simp [hjk]
      have habc : cubicEdge q (a + b + c) j k =
          cubicEdge q a j k + cubicEdge q b j k + cubicEdge q c j k := by
        rw [cubicEdge_add q (a + b) c j k, cubicEdge_add q a b j k]
      rw [hrhs, cubicEdge_add q a b j k, cubicEdge_add q a c j k,
        cubicEdge_add q b c j k, habc]
      exact hcoord _ _ _
  have hrow : ∀ j : Fin N, (∑ k, if j ≠ k then (4 : ℕ) else 0) = 4 * (N - 1) := by
    intro j
    have hswap : (∑ k, if j ≠ k then (4 : ℕ) else 0) =
        ∑ k, if k ≠ j then 4 else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : j = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
    rw [hswap, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (univ.filter (fun k => k ≠ j)).card = N - 1 := by
      have hcomp : univ.filter (fun k => k ≠ j) = univ.erase j := by
        ext k
        simp [Finset.mem_erase]
      rw [hcomp, Finset.card_erase_of_mem (mem_univ j), Finset.card_univ]
      simp [Fintype.card_fin]
    rw [hcard, Nat.mul_comm]
    norm_cast
  calc
    edgeHits q a + edgeHits q b + edgeHits q c + edgeHits q (a + b) +
        edgeHits q (a + c) + edgeHits q (b + c) + edgeHits q (a + b + c)
      = ∑ j, ∑ k, ((if cubicEdge q a j k ≠ 0 then 1 else 0) +
          (if cubicEdge q b j k ≠ 0 then 1 else 0) +
          (if cubicEdge q c j k ≠ 0 then 1 else 0) +
          (if cubicEdge q (a + b) j k ≠ 0 then 1 else 0) +
          (if cubicEdge q (a + c) j k ≠ 0 then 1 else 0) +
          (if cubicEdge q (b + c) j k ≠ 0 then 1 else 0) +
          (if cubicEdge q (a + b + c) j k ≠ 0 then 1 else 0)) := by
        simp [edgeHits, Finset.sum_add_distrib, add_assoc]
    _ ≤ ∑ j, ∑ k, if j ≠ k then 4 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum fun k _ => hpt j k
    _ = ∑ _j : Fin N, 4 * (N - 1) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hrow j
    _ = 4 * N * (N - 1) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      ring

theorem cubic_edge_hits_not_all_heavy {N : ℕ} (q : Cubic N) :
    ¬ ∃ a b : Fin N → ZMod 2,
      2 * N * (N - 1) / 3 < edgeHits q a ∧
      2 * N * (N - 1) / 3 < edgeHits q b ∧
      2 * N * (N - 1) / 3 < edgeHits q (a + b) := by
  intro ⟨a, b, ha, hb, hab⟩
  have hsum := edgeHits_additive_triple q a b
  have hgt : 2 * N * (N - 1) < 3 * (2 * N * (N - 1) / 3 + 1) := by
    have hdiv := Nat.div_add_mod (2 * N * (N - 1)) 3
    have hmod : (2 * N * (N - 1)) % 3 < 3 := Nat.mod_lt _ (by decide)
    omega
  have hthree : 3 * (2 * N * (N - 1) / 3 + 1) ≤
      edgeHits q a + edgeHits q b + edgeHits q (a + b) := by
    omega
  omega

end Mod6Statements
