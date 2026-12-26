/-
  Iteration of the odd section return map.
-/
import KnuthEx225.OddCover

namespace KnuthEx225

def oddIter (m : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => oddIter m n (oddNext m p.1 p.2)

theorem oddIter_succ (m n y z : Nat) :
    oddIter m (n + 1) (y, z) = oddIter m n (oddNext m y z) :=
  rfl

theorem oddIter_apply_succ (m n y z : Nat) :
    oddIter m (n + 1) (y, z) =
      oddNext m (oddIter m n (y, z)).1 (oddIter m n (y, z)).2 := by
  induction n generalizing y z with
  | zero => rfl
  | succ n ih =>
    change oddIter m (n + 1) (oddNext m y z) =
      oddNext m (oddIter m (n + 1) (y, z)).1 (oddIter m (n + 1) (y, z)).2
    rw [ih (oddNext m y z).1 (oddNext m y z).2]
    rfl

theorem oddIter_add (m a b : Nat) (p : Nat × Nat) :
    oddIter m (a + b) p = oddIter m b (oddIter m a p) := by
  induction b generalizing p with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, oddIter_succ, ih]
    have hcomm : oddIter m a (oddNext m p.1 p.2) =
        oddNext m (oddIter m a p).1 (oddIter m a p).2 := by
      have h1 := oddIter_succ m a p.1 p.2
      have h2 := oddIter_apply_succ m a p.1 p.2
      exact h1.symm.trans h2
    rw [hcomm]
    exact (oddIter_succ m b (oddIter m a p).1 (oddIter m a p).2).symm

theorem oddIter_bounds (m n y z : Nat) (hm : m > 1) (hm11 : 11 ≤ m) (hy : y < m) (hz : z < m) :
    (oddIter m n (y, z)).1 < m ∧ (oddIter m n (y, z)).2 < m := by
  induction n generalizing y z with
  | zero => exact ⟨hy, hz⟩
  | succ n ih =>
    have hb := oddNext_bounds m y z hm hm11 hy hz
    exact ih (oddNext m y z).1 (oddNext m y z).2 hb.1 hb.2

theorem oddIter_one (m y z : Nat) : oddIter m 1 (y, z) = oddNext m y z :=
  rfl

end KnuthEx225
