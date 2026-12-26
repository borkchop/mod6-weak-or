/-
  Explicit inverse of the odd section return map.
-/
import KnuthEx225.OddCycle

namespace KnuthEx225

/-- Preimage of `(a, b)` under the odd return map. -/
def oddPre (m a b : Nat) : Nat × Nat :=
  let k := m / 2 + 1
  let h := m / 2
  if a = 0 then
    if b = 0 then (m - 1, 0)
    else if b = 1 then (0, 0)
    else if b = 2 then (m - 1, m - 1)
    else if b ≤ k then (m - 1, b - 1)
    else (b - 1, 0)
  else if b = 0 then (0, a)
  else if a = 1 then
    if b = 1 then (1, 0)
    else if b ≤ h then (b, 0)
    else if b = k then (h, m - 1)
    else (b - 1, m - 1)
  else if b = 1 then
    if a = 2 then (m - 1, 1)
    else if a ≤ k + 1 then (a - 1, 1)
    else if a = m - 1 then (m - 1, m - 2)
    else (m - 1, a - 1)
  else if a = m - 1 ∧ b = k then (m - 2, 1)
  else if a = 2 ∧ b ≤ h then (b - 1, m - 1)
  else if a = 2 ∧ b = m - 1 then (m - 2, m - 2)
  else if a = 2 then (b - 1, m - 2)
  else if b = 2 ∧ a ≤ h then (1, m - a + 1)
  else if a = k ∧ (b = k + 1 ∨ b = k + 2) then (1, b - 2)
  else if a = k ∧ k + 3 ≤ b then (b - 2, 1)
  else if a = k ∧ b ≤ h then (b, k)
  else if a = k ∧ b = k then (h, h)
  else if a = h ∧ b = k then (k, k)
  else if a ≤ h - 1 ∧ b = k then (h, m - a)
  else if k + 1 ≤ a ∧ b ≤ h then (a - 1, b)
  else if a = h ∧ b = m - 1 then (m - 1, k)
  else if a = h ∧ k + 1 ≤ b then (b, k)
  else if a ≤ h ∧ b ≤ h then (b - 1, m - a + 1)
  else if k ≤ a ∧ k ≤ b then
    if b ≤ a then (m - a, m - b) else (m - a + 1, m - b + 1)
  else (b - 1, m - a)



theorem oddPre_origin (m : Nat) :
    oddPre m (oddNext m 0 0).1 (oddNext m 0 0).2 = (0, 0) := by
  rw [oddNext_origin]
  simp [oddPre]

theorem oddPre_row0 (m z : Nat) (hz0 : z ≠ 0) :
    oddPre m (oddNext m 0 z).1 (oddNext m 0 z).2 = (0, z) := by
  rw [oddNext_row0 m z hz0]
  simp [oddPre, hz0]

theorem oddPre_col0_low (m y : Nat) (hy0 : y ≠ 0) (hyk : y < m / 2 + 1) :
    oddPre m (oddNext m y 0).1 (oddNext m y 0).2 = (y, 0) := by
  rw [oddNext_col0_low m y hy0 hyk]
  unfold oddPre
  have ha : (1 : Nat) ≠ 0 := by omega
  simp [ha, hy0]
  by_cases hy1 : y = 1
  · subst hy1; simp
  · have hyh : y ≤ m / 2 := by omega
    simp [hy1, hyh]

theorem oddPre_col0_high (m y : Nat) (hm11 : 11 ≤ m) (hy0 : y ≠ 0)
    (hyk : ¬ y < m / 2 + 1) (hylast : y + 1 < m) :
    oddPre m (oddNext m y 0).1 (oddNext m y 0).2 = (y, 0) := by
  rw [oddNext_col0_high m y hy0 hyk hylast]
  have hb0 : y + 1 ≠ 0 := by omega
  have hb1 : y + 1 ≠ 1 := by omega
  have hb2 : y + 1 ≠ 2 := by omega
  have hbk : ¬ y + 1 ≤ m / 2 + 1 := by omega
  have hy' : y + 1 - 1 = y := by omega
  unfold oddPre
  simp [hb0, hb1, hb2, hbk, hy']
  omega

theorem oddPre_col0_last (m : Nat) (hm11 : 11 ≤ m) :
    oddPre m (oddNext m (m - 1) 0).1 (oddNext m (m - 1) 0).2 = (m - 1, 0) := by
  rw [oddNext_col0_last m hm11]
  simp [oddPre]

end KnuthEx225
