import Mod6WeakOR.PolarRankSix
import Mod6WeakOR.CubicNonFlat
import Mod6WeakOR.KernelAcid
import Mod6WeakOR.EvenCube

open Finset
open scoped symmDiff

namespace Mod6Statements.Design
open FourParity

/-! ## Class-adapted shift gain

A polar column repeated on a class of size `m` is one of two shapes.

* **Foldable.** The class is a zero of the quotient form, or it carries the
  full parity linear twist of a hot quotient value. The core origin
  indicator is then a gate of degree `d`, independent of `m`. The gain
  below the four-parity ceiling `(N+5)/2` tends to infinity with `m`, and
  one active derivative of this shape gives the weak-OR bound
  `N ≤ 4k + d + 1`.
* **Hot, untwisted.** The face of the class is a coordinate parity. Every
  gate has degree at least `(m+1)/2`. Against the four-parity ceiling on a
  codimension-6 core, the gain is exactly `5` at the parity floor and
  therefore at most `5` for every `m`. Multiplicity does not improve the
  budget by an unbounded amount.

The Codex witness
`q₀(y) = ∑ yᵢ + y₀y₂ + y₁y₃ + y₅(y₂+y₃+y₄)`, `v = e₂+e₃+e₄`, is hot, so it
sits in the second case.
-/

variable {N k d m : ℕ}

lemma low_mono_here {k l : ℕ} {f : Point N → ZMod 3} (h : k ≤ l) (hf : f ∈ low N k) :
    f ∈ low N l := low_mono h hf

/-- A product of coordinate zero-indicators depends on those coordinates only. -/
lemma zeroFactor_low (S : Finset (Fin N)) :
    (∏ i ∈ S, ((1 : Point N → ZMod 3) - mon {i})) ∈ low N S.card := by
  induction S using Finset.induction with
  | empty =>
    simp
    exact Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, card_insert_of_notMem hi]
    have hmon : mon {i} ∈ low N 1 := mon_low (by simp)
    have hone : (1 : Point N → ZMod 3) ∈ low N 1 :=
      low_mono_here (by decide : (0 : ℕ) ≤ 1)
        (Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩)
    have hfac : (1 : Point N → ZMod 3) - mon {i} ∈ low N 1 :=
      (low N 1).sub_mem hone hmon
    have hm := mixed_product hfac ih
    simpa [Nat.add_comm, mul_comm] using hm

lemma zeroFactor_spec (S : Finset (Fin N)) (x : Point N) :
    (∏ i ∈ S, ((1 : Point N → ZMod 3) - mon {i})) x =
      if ∀ i ∈ S, x i = 0 then 1 else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Pi.mul_apply, Pi.sub_apply, ih]
    by_cases hx : x a = 0
    · simp [mon, quadSupport, hx]
    · have hx1 : x a = 1 := (zmod2_cases (x a)).resolve_left hx
      simp [mon, quadSupport, hx1]

/-- If every one of `q` meets a fixed coordinate set `S`, the zero-indicator
of `S` is a gate of degree `|S|`. -/
theorem support_gate (q : Point N → ZMod 2) (S : Finset (Fin N))
    (h : ∀ x, q x = 1 → ∃ i ∈ S, x i = 1) :
    GateAt q S.card := by
  refine ⟨_, zeroFactor_low S, ?_, ?_⟩
  · rw [zeroFactor_spec]
    simp
  intro x hx
  have hx1 : q x = 1 := (zmod2_cases (q x)).resolve_left hx
  obtain ⟨i, hi, hxi⟩ := h x hx1
  rw [zeroFactor_spec]
  have : ¬ ∀ j ∈ S, x j = 0 := fun h0 => one_ne_zero (hxi.symm.trans (h0 i hi))
  simp [this]

/-! ### Foldable repeated columns -/

def coreEmb (i : Fin d) : Fin (d + m) := Fin.castAdd m i

def fiberEmb (j : Fin m) : Fin (d + m) := Fin.natAdd d j

def fiberSum (x : Point (d + m)) : ZMod 2 := ∑ j : Fin m, x (fiberEmb j)

def corePart (x : Point (d + m)) : Point d := fun i => x (coreEmb i)

/-- Pull back a core function along `x ↦ x_core + parity(z) · v`, plus an
optional parity twist on the repeated class. -/
def pullQ (q : Point d → ZMod 2) (v : Point d) (eps : ZMod 2)
    (x : Point (d + m)) : ZMod 2 :=
  q (fun i => corePart x i + fiberSum x * v i) + eps * fiberSum x

lemma pullQ_core_zero (q : Point d → ZMod 2) (v : Point d) (eps : ZMod 2)
    {x : Point (d + m)} (hx : ∀ i, corePart x i = 0) :
    pullQ q v eps x = q (fun i => fiberSum x * v i) + eps * fiberSum x := by
  unfold pullQ
  have hcore : corePart x = 0 := by
    funext i
    exact hx i
  rw [hcore]
  simp

lemma pullQ_fold_face (q : Point d → ZMod 2) (v : Point d) (eps : ZMod 2)
    (hq0 : q 0 = 0) (hfold : eps = 0 ∧ q v = 0 ∨ eps = 1 ∧ q v = 1)
    {x : Point (d + m)} (hx : ∀ i, corePart x i = 0) :
    pullQ q v eps x = 0 := by
  rw [pullQ_core_zero q v eps hx]
  rcases zmod2_cases (fiberSum x) with hp | hp
  · have hz : (fun i : Fin d => fiberSum x * v i) = 0 := by
      funext i
      simp [hp]
    rw [hz, hq0, hp, mul_zero, add_zero]
  · have hvfun : (fun i : Fin d => fiberSum x * v i) = v := by
      funext i
      simp [hp]
    rw [hvfun, hp, mul_one]
    rcases hfold with ⟨he, hvv⟩ | ⟨he, hvv⟩
    · rw [he, hvv]; decide
    · rw [he, hvv]; decide

/-- A foldable repeated class has a gate of degree `d` for every multiplicity.
The degree does not grow with `m`, so the slack below `(N/2)` tends to
infinity. -/
theorem fold_repeated_gate (q : Point d → ZMod 2) (v : Point d) (eps : ZMod 2)
    (hq0 : q 0 = 0) (hfold : eps = 0 ∧ q v = 0 ∨ eps = 1 ∧ q v = 1) :
    GateAt (pullQ (m := m) q v eps) d := by
  have hinj : Function.Injective (coreEmb (d := d) (m := m)) := by
    intro a b h
    apply Fin.ext
    have hval : (coreEmb a).val = (coreEmb b).val := congrArg Fin.val h
    simpa [coreEmb, Fin.castAdd] using hval
  let S : Finset (Fin (d + m)) := (univ : Finset (Fin d)).map ⟨coreEmb, hinj⟩
  have hS : S.card = d := by
    rw [card_map, card_univ, Fintype.card_fin]
  have hg := support_gate (pullQ q v eps) S ?_
  · rw [hS] at hg
    exact hg
  · intro x hx
    have hcore : ¬ ∀ i, corePart x i = 0 := by
      intro hz
      exact one_ne_zero ((hx.symm.trans (pullQ_fold_face q v eps hq0 hfold hz)))
    push Not at hcore
    obtain ⟨i, hi⟩ := hcore
    have hi1 : x (coreEmb i) = 1 := (zmod2_cases (x (coreEmb i))).resolve_left hi
    refine ⟨coreEmb i, ?_, hi1⟩
    simp [S]

/-- One active derivative with a gate of degree `G` costs `4k + G` in a
weak-OR pair, because `1 - F²` has degree `2k`. -/
theorem active_gate_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    {G : ℕ} {a : Point N}
    (hpair : WeakORPair Q F) (ha : a ≠ 0) (_hq : polyEval Q a = 1)
    (hF : eval F (quadSupport a) = 0)
    (hg : GateAt (polarD (polyEval Q) a) G) :
    N ≤ 4 * k + G + 1 := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hgmem : g ∈ low N k := eval_low F
  have hone : (1 : Point N → ZMod 3) ∈ low N (k + k) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  let sep : Point N → ZMod 3 := fun x => 1 - g x * g x
  have hsep : sep ∈ low N (k + k) :=
    (low N (k + k)).sub_mem hone (product hgmem hgmem)
  have hi : Isolates univ (polyEval Q) sep := by
    refine ⟨polyEval_zero Q, ?_, ?_⟩
    · simp [sep, g, quadSupport, eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
    intro x _ hx hq0
    obtain ⟨i, i0⟩ := Function.ne_iff.mp hx
    have hn : (quadSupport x).Nonempty := ⟨i, by simpa [quadSupport] using i0⟩
    have hfx : g x ≠ 0 := fun he => hpair _ hn ⟨hq0, he⟩
    exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1 - c * c = 0) _ hfx
  have hact : active sep a := ⟨ha, by simp [sep, g, hF]⟩
  have hdeg := separator_degree_of_one_gate hg hact hsep hi
  have hkk : k + k = 2 * k := by omega
  rw [hkk] at hdeg
  omega

/-- On `Point (d+m)`, a foldable pullback derivative yields `d+m ≤ 4k+d+1`. -/
theorem fold_repeated_weakOR {Q : Cubic (d + m)} {F : Poly (ZMod 3) (Fin (d + m)) k}
    {a : Point (d + m)} (q : Point d → ZMod 2) (v : Point d) (eps : ZMod 2)
    (hpair : WeakORPair Q F) (ha : a ≠ 0) (hq : polyEval Q a = 1)
    (hF : eval F (quadSupport a) = 0) (hq0 : q 0 = 0)
    (hfold : eps = 0 ∧ q v = 0 ∨ eps = 1 ∧ q v = 1)
    (heq : polarD (polyEval Q) a = pullQ q v eps) :
    d + m ≤ 4 * k + d + 1 := by
  have hg : GateAt (polarD (polyEval Q) a) d := by
    rw [heq]
    exact fold_repeated_gate q v eps hq0 hfold
  exact active_gate_weakOR hpair ha hq hF hg

/-! ### Four-parity ceiling

Every polar-rank-`≤ 6` derivative has a gate of degree `(N+5)/2`, by pinning
the origin in a Witt reduction and balancing four parities. A hot repeated
class of codimension 6 cannot beat that ceiling by more than the gap down to
the parity-fiber floor `(m+1)/2`, which is exactly 5. -/

theorem polar_rank_six_gate (hq : DegLE 3 q) (h0 : q 0 = 0) (a : Point N)
    (hr : polarRank hq a ≤ 6) :
    GateAt (polarD q a) ((N + 5) / 2) := by
  obtain ⟨L, _, hL⟩ := pinned_deriv_forms (m := 4) hq h0 a 0 (polarD_origin h0 a) (by omega)
  have hg := four_parity_gate (LinearMap.pi L)
    (fun x hx => hL x (fun i => congrFun hx i))
  apply gateAt_mono _ hg
  have hz : (FourParity.fiber (LinearMap.pi L) 0).card ≤ N := by
    simpa using card_le_univ (FourParity.fiber (LinearMap.pi L) 0)
  exact Nat.div_le_div_right (Nat.sub_le (N + 5) _)

/-- The four-parity ceiling sits exactly 5 above the parity-fiber floor
when the core has six coordinates. -/
private lemma half_linear (k : ℕ) :
    (2 * k + 11) / 2 = k + 5 ∧ (2 * k + 1) / 2 = k ∧
      (2 * k + 12) / 2 = k + 6 ∧ (2 * k + 2) / 2 = k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h11, h1, h12, h2⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 2 * (k + 1) + 11 = 2 * k + 11 + 2 := by omega
      rw [this, Nat.add_div_right (2 * k + 11) (by decide), h11]
    · have : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
      rw [this, Nat.add_div_right (2 * k + 1) (by decide), h1]
    · have : 2 * (k + 1) + 12 = 2 * k + 12 + 2 := by omega
      rw [this, Nat.add_div_right (2 * k + 12) (by decide), h12]
    · have : 2 * (k + 1) + 2 = 2 * k + 2 + 2 := by omega
      rw [this, Nat.add_div_right (2 * k + 2) (by decide), h2]

theorem hot_fiber_gain_le (m : ℕ) : (m + 11) / 2 = (m + 1) / 2 + 5 := by
  obtain h0 | h1 := Nat.mod_two_eq_zero_or_one m
  · have hm : m = 2 * (m / 2) := by
      have h := (Nat.div_add_mod m 2).symm
      simpa [h0, Nat.mul_comm] using h
    rw [hm]
    have h := half_linear (m / 2)
    rw [h.1, h.2.1]
  · have hm : m = 2 * (m / 2) + 1 := by
      have h := (Nat.div_add_mod m 2).symm
      simpa [h1, Nat.mul_comm] using h
    rw [hm]
    have h := half_linear (m / 2)
    have hleft : 2 * (m / 2) + 1 + 11 = 2 * (m / 2) + 12 := by omega
    have hright : 2 * (m / 2) + 1 + 1 = 2 * (m / 2) + 2 := by omega
    rw [hleft, hright, h.2.2.1, h.2.2.2]

end Mod6Statements.Design
