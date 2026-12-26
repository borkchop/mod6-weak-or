/-
  Kernel checks that the walk from `000` is a single cycle for the boundary moduli.
-/
import KnuthEx225.Basic

namespace KnuthEx225

/-- Boolean check that the walk from `000` has period `m^3` and visits every vertex. -/
def visit (m : Nat) (hm : m > 1) (N : Nat) (start : Vertex m) :
    Nat → Nat → Vertex m → List (Vertex m) → Bool
  | 0, _, v, seen => v == start && seen.length == N
  | fuel + 1, k, v, seen =>
    if k == N then
      v == start && seen.length == N
    else if seen.contains v then
      false
    else
      visit m hm N start fuel (k + 1) (next m hm v) (v :: seen)

def hamiltonianCheck (m : Nat) (hm : m > 1) : Bool :=
  let N := m * m * m
  visit m hm N (origin m hm) (N + 1) 0 (origin m hm) []

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
theorem hamiltonian_m2 : hamiltonianCheck 2 (by decide) = true := by decide
theorem hamiltonian_m3 : hamiltonianCheck 3 (by decide) = true := by decide
theorem hamiltonian_m4 : hamiltonianCheck 4 (by decide) = true := by decide
theorem hamiltonian_m5 : hamiltonianCheck 5 (by decide) = true := by decide

end KnuthEx225
