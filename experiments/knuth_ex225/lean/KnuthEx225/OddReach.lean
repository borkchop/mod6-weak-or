/-
  Every odd section point reaches the slice `y = 0`.
-/
import KnuthEx225.OddIter

namespace KnuthEx225

def oddHitsFuel (m : Nat) : Nat → Nat → Nat → Bool
  | 0, y, _ => y == 0
  | fuel + 1, y, z =>
    if y == 0 then true
    else oddHitsFuel m fuel (oddNext m y z).1 (oddNext m y z).2

theorem oddHitsFuel_zero (m z : Nat) (fuel : Nat) : oddHitsFuel m fuel 0 z = true := by
  cases fuel <;> simp [oddHitsFuel]

theorem oddHitsFuel_succ_of (m fuel y z : Nat) (hy0 : y ≠ 0)
    (h : oddHitsFuel m fuel (oddNext m y z).1 (oddNext m y z).2 = true) :
    oddHitsFuel m (fuel + 1) y z = true := by
  simp [oddHitsFuel, hy0, h]

theorem oddHitsFuel_mono (m fuel y z : Nat) (h : oddHitsFuel m fuel y z = true) :
    oddHitsFuel m (fuel + 1) y z = true := by
  induction fuel generalizing y z with
  | zero =>
    simp [oddHitsFuel] at h
    simp [oddHitsFuel, h]
  | succ fuel ih =>
    by_cases hy0 : y = 0
    · simp [oddHitsFuel, hy0]
    · have h' : oddHitsFuel m fuel (oddNext m y z).1 (oddNext m y z).2 = true := by
        simpa [oddHitsFuel, hy0] using h
      have := ih (oddNext m y z).1 (oddNext m y z).2 h'
      simpa [oddHitsFuel, hy0] using this

theorem oddHitsFuel_mono_add (m fuel extra y z : Nat)
    (h : oddHitsFuel m fuel y z = true) :
    oddHitsFuel m (fuel + extra) y z = true := by
  induction extra with
  | zero => simpa using h
  | succ extra ih =>
    have := oddHitsFuel_mono m (fuel + extra) y z ih
    simpa [Nat.add_assoc] using this

/-- A concrete return path yields a hit within any larger fuel. -/
theorem oddHitsFuel_of_iter (m fuel n y z : Nat)
    (hn : n ≤ fuel) (hhit : (oddIter m n (y, z)).1 = 0) :
    oddHitsFuel m fuel y z = true := by
  induction n generalizing fuel y z with
  | zero =>
    have hy0 : y = 0 := by simpa [oddIter] using hhit
    cases fuel with
    | zero => simp [oddHitsFuel, hy0]
    | succ fuel => simp [oddHitsFuel, hy0]
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      by_cases hy0 : y = 0
      · simp [oddHitsFuel, hy0]
      · have hn' : n ≤ fuel := by omega
        have hhit' : (oddIter m n (oddNext m y z)).1 = 0 := by
          simpa [oddIter] using hhit
        have := ih fuel (oddNext m y z).1 (oddNext m y z).2 hn' hhit'
        simpa [oddHitsFuel, hy0] using this



theorem oddIter_high_low_climb (m y z : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hym : y < m) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) :
    oddIter m (m - y) (y, z) = (0, z + 1) := by
  have hmain : ∀ t y, m - y = t → m / 2 + 1 ≤ y → y < m →
      oddIter m t (y, z) = (0, z + 1) := by
    intro t
    induction t with
    | zero =>
      intro y ht hyk hym
      omega
    | succ t ih =>
      intro y ht hyk hym
      by_cases hlast : y + 1 < m
      · have hnext := oddNext_high_low m y z hm11 hyk hz2 hzk hlast
        have ht' : m - (y + 1) = t := by omega
        have hrec := ih (y + 1) ht' (by omega) (by omega)
        rw [oddIter_succ, hnext]
        exact hrec
      · have hyend : y = m - 1 := by omega
        have ht1 : t = 0 := by omega
        subst hyend
        subst ht1
        have hnext := oddNext_last_low m z hm11 hz2 hzk
        simpa [oddIter] using hnext
  exact hmain (m - y) y rfl hyk hym

theorem odd_reaches_high_col0 (m y : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hym : y < m) :
    ∃ n, (oddIter m n (y, 0)).1 = 0 := by
  by_cases hlast : y + 1 < m
  · refine ⟨1, ?_⟩
    have hy0 : y ≠ 0 := by omega
    have hnext := oddNext_col0_high m y hy0 (by omega) hlast
    simp [oddIter_one, hnext]
  · have hyend : y = m - 1 := by omega
    subst hyend
    refine ⟨1, ?_⟩
    simp [oddIter_one, oddNext_col0_last m hm11]

theorem odd_reaches_high_low (m y z : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hym : y < m) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) :
    ∃ n, (oddIter m n (y, z)).1 = 0 := by
  refine ⟨m - y, ?_⟩
  have := oddIter_high_low_climb m y z hm11 hyk hym hz2 hzk
  simp [this]

end KnuthEx225
