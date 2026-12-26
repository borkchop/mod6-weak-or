/-
  Hamiltonian statement for the checked moduli, and the orbit form of the cycle.
-/
import KnuthEx225.Small

namespace KnuthEx225

theorem small_cover (m : Nat) (hm : m > 1) (h2 : 2 ≤ m) (h10 : m ≤ 10) :
    sectionCoverCheck m hm = true := by
  have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases this with h | h | h | h | h | h | h | h | h
  · subst h; exact sectionCover_m2
  · subst h; exact sectionCover_m3
  · subst h; exact sectionCover_m4
  · subst h; exact sectionCover_m5
  · subst h; exact sectionCover_m6
  · subst h; exact sectionCover_m7
  · subst h; exact sectionCover_m8
  · subst h; exact sectionCover_m9
  · subst h; exact sectionCover_m10

theorem small_orbit_hits (m : Nat) (hm : m > 1) (h10 : m ≤ 10) :
    ∀ v, ∃ k, orbit m hm k = v := by
  have h2 : 2 ≤ m := by omega
  have hcover := small_cover m hm h2 h10
  have hhits := hits_of_section_cover m hm (sectionCoverCheck_sound m hm hcover)
  intro v
  exact hhits v

/-- For `2 ≤ m ≤ 10`, the walk from `000` is a single cycle of length `m^3`. -/
theorem sb3_hamiltonian_small (m : Nat) (hm : m > 1) (h10 : m ≤ 10) :
    (∀ v, ∃ k, k < m * m * m ∧ iterate (next m hm) k (origin m hm) = v) ∧
      iterate (next m hm) (m * m * m) (origin m hm) = origin m hm := by
  have h := hits_all_hamiltonian m hm (small_orbit_hits m hm h10)
  exact ⟨h.1, h.2.1⟩

end KnuthEx225
