import Mod6WeakOR.ShiftGainScaling

open Finset

namespace Mod6Statements.Design

/-! ## Integrating the costly repeated column

The hot pullback
`Q(x,z) = q₀(x + v · parity(z))` with `v = e₂+e₃+e₄` is a derivative of the
normalized cubic `x₆ · (Q + 1)`. Every derivative of this cubic has polar
rank at most 6, because translation by each vector of the radical that is
invisible to `x₆` fixes the cubic, and there are `m - 1 = N - 7` independent
such vectors. Polar rank is even, so it is at most 6.

The same factor `x₆` makes the cubic vanish on a coordinate hyperplane.
A weak-OR partner therefore restricts to a function on `N - 1` bits which is
zero only at the origin, and every such function has degree at least
`⌈(N - 1) / 2⌉`. In particular there is no partner of degree `2`, and none of
degree `⌊N / 8⌋` for `N ≥ 8`.
-/

def witnessV : Point 6 := fun i => if i.val = 2 ∨ i.val = 3 ∨ i.val = 4 then 1 else 0

def q0 (y : Point 6) : ZMod 2 :=
  y ⟨0, by decide⟩ + y ⟨1, by decide⟩ + y ⟨2, by decide⟩ + y ⟨3, by decide⟩ +
    y ⟨4, by decide⟩ + y ⟨5, by decide⟩ +
    y ⟨0, by decide⟩ * y ⟨2, by decide⟩ +
    y ⟨1, by decide⟩ * y ⟨3, by decide⟩ +
    y ⟨5, by decide⟩ * (y ⟨2, by decide⟩ + y ⟨3, by decide⟩ + y ⟨4, by decide⟩)

lemma q0_zero : q0 0 = 0 := by decide

lemma q0_witnessV : q0 witnessV = 1 := by decide

variable {m : ℕ}

def witnessCore (i : Fin 6) : Fin (6 + m) := Fin.castAdd m i

def witnessFiber (j : Fin m) : Fin (6 + m) := Fin.natAdd 6 j

def witnessParity (x : Point (6 + m)) : ZMod 2 := ∑ j : Fin m, x (witnessFiber j)

def witnessY (x : Point (6 + m)) : Point 6 :=
  fun i => x (witnessCore i) + witnessParity x * witnessV i

/-- The Codex repeated-column quadratic, multiplicity `m`. -/
def witnessQ (x : Point (6 + m)) : ZMod 2 := q0 (witnessY x)

lemma witnessQ_origin : witnessQ (m := m) 0 = 0 := by
  unfold witnessQ
  have : witnessY (0 : Point (6 + m)) = 0 := by
    funext i
    simp [witnessY, witnessParity]
  rw [this, q0_zero]

lemma witness_ray (p : ZMod 2) : q0 (fun i => p * witnessV i) = p := by
  rcases zmod2_cases p with rfl | rfl
  · have : (fun i : Fin 6 => (0 : ZMod 2) * witnessV i) = 0 := by
      funext i; simp
    rw [this, q0_zero]
  · simpa using q0_witnessV

/-- On the core-zero face the witness is the parity of the repeated class. -/
lemma witness_face_parity {x : Point (6 + m)} (hx : ∀ i, x (witnessCore i) = 0) :
    witnessQ x = witnessParity x := by
  unfold witnessQ
  have hφ : witnessY x = fun i => witnessParity x * witnessV i := by
    funext i
    simp [witnessY, hx i]
  rw [hφ]
  exact witness_ray (witnessParity x)

def witnessL (x : Point (6 + m)) : ZMod 2 :=
  if h : 0 < m then x (witnessFiber ⟨0, h⟩) else 0

/-- `x₆ · (Q + 1)`, the canonical cubic integral of the witness. -/
def witnessCube (x : Point (6 + m)) : ZMod 2 := witnessL x * (witnessQ x + 1)

lemma witnessL_coord (hm : 0 < m) (x : Point (6 + m)) :
    witnessL x = x (witnessFiber ⟨0, hm⟩) := by
  simp [witnessL, hm]


/-- The witness column is hot, so the foldable-shift hypothesis does not apply. -/
theorem witness_not_fold : ¬ (q0 witnessV = 0) := by
  rw [q0_witnessV]
  decide

end Mod6Statements.Design
