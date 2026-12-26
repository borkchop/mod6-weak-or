/-
  Even middle rows `2 ≤ y < k` and columns `2 ≤ z ≤ k - 2`.
-/
import KnuthEx225.EvenY1Return

namespace KnuthEx225

def midClimb (m y z t : Nat) (ht : t < m) (hy : y + t - 1 < m) (hz : z + t < m) : Vertex m :=
  { x := t, y := y + t - 1, z := z + t, hx := ht, hy := hy, hz := hz }

/-- One climb block on an even middle row, while both moving coordinates stay at most `k`. -/
theorem midclimb_block (m : Nat) (hm : m > 1) (hm4 : 4 ≤ m)
    (y z t : Nat) (hy2 : 2 ≤ y) (hz2 : 2 ≤ z)
    (ht1 : 1 ≤ t) (hsec : y + t - 1 ≤ m / 2 + 1) (hthird : z + t ≤ m / 2 + 1)
    (hnextSec : y + t ≤ m / 2 + 1) (hnextThird : z + t + 1 ≤ m / 2 + 1) :
    next m hm (next m hm (next m hm
        (midClimb m y z t (by omega) (by omega) (by omega)))) =
      midClimb m y z (t + 1) (by omega) (by omega) (by omega) := by
  let a := midClimb m y z t (by omega) (by omega) (by omega)
  have hb0 : bump m a.y a.z = true := by
    by_cases ht : t = 1
    · subst ht
      -- second coordinate is `y`, which may be below `k`
      by_cases hyk : y < m / 2 + 1
      · simpa [a, midClimb] using bump_of_low_row m y (z + 1) hyk (by omega) (by omega)
      · have : y = m / 2 + 1 := by omega
        subst this
        simpa [a, midClimb] using bump_high_high m (m / 2 + 1) (z + 1) hm (by omega) (by omega)
    · by_cases hlow : y + t - 1 < m / 2 + 1
      · simpa [a, midClimb] using bump_of_low_row m (y + t - 1) (z + t) hlow (by omega) (by omega)
      · have : y + t - 1 = m / 2 + 1 := by omega
        rw [show a.y = y + t - 1 by simp [a, midClimb], show a.z = z + t by simp [a, midClimb], this]
        exact bump_high_high m (m / 2 + 1) (z + t) hm (by omega) (by omega)
  let b : Vertex m :=
    { x := y + t - 1, y := z + t, z := t + 1
      hx := by omega, hy := by omega, hz := by omega }
  have hab : next m hm a = b := by
    apply Vertex.ext
    · simp [next_x, a, b, midClimb]
    · simp [next_y, a, b, midClimb]
    · have hz' := next_z_bump m hm a hb0
      change (next m hm a).z = t + 1
      rw [hz']
      simp [a, midClimb, Nat.mod_eq_of_lt (show t + 1 < m by omega)]
  have hb1 : bump m b.y b.z = true := by
    by_cases hlow : z + t < m / 2 + 1
    · simpa [b] using bump_of_low_row m (z + t) (t + 1) hlow (by omega) (by omega)
    · have : z + t = m / 2 + 1 := by omega
      rw [show b.y = z + t by simp [b], this]
      exact bump_high_high m (m / 2 + 1) (t + 1) hm (by omega) (by omega)
  let c : Vertex m :=
    { x := z + t, y := t + 1, z := y + t
      hx := by omega, hy := by omega, hz := by omega }
  have hbc : next m hm b = c := by
    apply Vertex.ext
    · simp [next_x, b, c]
    · simp [next_y, b, c]
    · have hz' := next_z_bump m hm b hb1
      change (next m hm b).z = y + t
      rw [hz']
      have : y + t - 1 + 1 = y + t := by omega
      simp [b, this, Nat.mod_eq_of_lt (show y + t < m by omega)]
  have hb2 : bump m c.y c.z = true := by
    by_cases hlow : t + 1 < m / 2 + 1
    · simpa [c] using bump_of_low_row m (t + 1) (y + t) hlow (by omega) (by omega)
    · have : t + 1 = m / 2 + 1 := by omega
      rw [show c.y = t + 1 by simp [c], this]
      exact bump_high_high m (m / 2 + 1) (y + t) hm (by omega) (by omega)
  have hstep : next m hm c = midClimb m y z (t + 1) (by omega) (by omega) (by omega) := by
    apply Vertex.ext
    · simp [next_x, c, midClimb]
    · rw [next_y]
      change c.z = y + (t + 1) - 1
      simp [c]
    · have hz' := next_z_bump m hm c hb2
      change (next m hm c).z = z + (t + 1)
      rw [hz']
      have hlt : z + t + 1 < m := by omega
      have : (c.x + 1) % m = z + t + 1 := by
        simp [c, Nat.mod_eq_of_lt hlt]
      rw [this]
      omega
  rw [hab, hbc, hstep]

end KnuthEx225

