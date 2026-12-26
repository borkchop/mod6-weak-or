/-
  Hamiltonian cycle of SB(m, 3) for every modulus greater than 1.
-/
import KnuthEx225.EvenCycle
import KnuthEx225.OddHamiltonian

namespace KnuthEx225

/-- For every `m > 1`, the walk from `000` is a single cycle of length `m^3`. -/
theorem sb3_hamiltonian (m : Nat) (hm : m > 1) :
    (∀ v, ∃ k, k < m * m * m ∧ iterate (next m hm) k (origin m hm) = v) ∧
      iterate (next m hm) (m * m * m) (origin m hm) = origin m hm := by
  by_cases h10 : m ≤ 10
  · exact sb3_hamiltonian_small m hm h10
  · by_cases heven : m % 2 = 0
    · exact sb3_hamiltonian_even m hm heven
    · have hodd : m % 2 = 1 := by omega
      have hm11 : 11 ≤ m := by omega
      exact sb3_hamiltonian_odd m hm hodd hm11

end KnuthEx225
