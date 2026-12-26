/-
  Odd section return map for `m ≥ 11`.
-/
import KnuthEx225.OddCol1Hi
import KnuthEx225.OddLow
import KnuthEx225.OddShort
import KnuthEx225.Hamiltonian

namespace KnuthEx225

/-- Coordinate form of the odd first-return map. -/
def oddNext (m y z : Nat) : Nat × Nat :=
  if y = 0 ∧ z = 0 then (0, 1)
  else if y = 0 then (z, 0)
  else if z = 0 then
    if y < m / 2 + 1 then (1, y)
    else if y + 1 < m then (0, y + 1)
    else (0, 0)
  else if y = 1 ∧ z = 1 then (m - 1, m - 1)
  else if z = 1 then
    if y ≤ m / 2 + 1 then (y + 1, 1)
    else if y + 2 < m then (m / 2 + 1, y + 2)
    else if y + 1 < m then (m - 1, m / 2 + 1)
    else (2, 1)
  else if m / 2 + 1 ≤ y ∧ z < m / 2 + 1 then
    if y + 1 < m then (y + 1, z) else (0, z + 1)
  else if y = m - 1 ∧ z = m / 2 + 1 then (m / 2, m - 1)
  else if y = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m then (z + 1, 1)
  else if y = m - 1 ∧ z = m - 1 then (0, 2)
  else if m / 2 + 1 ≤ y ∧ z = m / 2 + 1 then (m / 2, y)
  else if m / 2 + 1 ≤ y ∧ z = m - 1 then (1, y + 1)
  else if m / 2 + 1 ≤ y then (m - z, y + 1)
  else if z = m - 1 ∧ y ≤ m / 2 - 1 then (2, y + 1)
  else if z = m - 1 ∧ y = m / 2 then (1, m / 2 + 1)
  else if y = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1 then (m - 1, m - z)
  else if y = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1 then (m / 2 + 1, z + 2)
  else if y = 1 then (m - z + 1, 2)
  else if z = m / 2 + 1 then (m / 2 + 1, y)
  else if z = m / 2 then (m - y, m / 2 + 1)
  else if m / 2 + 2 ≤ z ∧ y ≤ m / 2 - 1 then (m - z + 1, y + 1)
  else if m / 2 + 2 ≤ z ∧ y = m / 2 then (m - z, m / 2 + 1)
  else if 2 ≤ y ∧ 2 ≤ z ∧ z ≤ m / 2 - 1 then
    if y ≤ z then (m - y, m - z) else (m - y + 1, m - z + 1)
  else (y, z)

theorem oddNext_bounds (m y z : Nat) (hm : m > 1) (hm11 : 11 ≤ m) (hy : y < m) (hz : z < m) :
    (oddNext m y z).1 < m ∧ (oddNext m y z).2 < m := by
  by_cases h00 : y = 0 ∧ z = 0
  · simp [oddNext, if_pos h00]; omega
  · by_cases hy0 : y = 0
    · simp [oddNext, if_neg h00, if_pos hy0]; omega
    · by_cases hz0 : z = 0
      · by_cases hyk : y < m / 2 + 1
        · simp [oddNext, if_neg h00, if_neg hy0, if_pos hz0, if_pos hyk]; omega
        · by_cases hylast : y + 1 < m
          · simp [oddNext, if_neg h00, if_neg hy0, if_pos hz0, if_neg hyk, if_pos hylast]; omega
          · simp [oddNext, if_neg h00, if_neg hy0, if_pos hz0, if_neg hyk, if_neg hylast]; omega
      · by_cases h11 : y = 1 ∧ z = 1
        · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_pos h11]; omega
        · by_cases hz1 : z = 1
          · by_cases hyk : y ≤ m / 2 + 1
            · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos hz1, if_pos hyk]
              have hk : m / 2 + 1 < m := by omega
              have : y + 1 < m := by omega
              exact ⟨this, by omega⟩
            · by_cases hylow : y + 2 < m
              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos hz1, if_neg hyk, if_pos hylow]; omega
              · by_cases hylast : y + 1 < m
                · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos hz1, if_neg hyk, if_neg hylow, if_pos hylast]; omega
                · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos hz1, if_neg hyk, if_neg hylow, if_neg hylast]; omega
          · by_cases hhigh : m / 2 + 1 ≤ y ∧ z < m / 2 + 1
            · by_cases hylast : y + 1 < m
              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_pos hhigh, if_pos hylast]; omega
              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_pos hhigh, if_neg hylast]; omega
            · by_cases hlastk : y = m - 1 ∧ z = m / 2 + 1
              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_pos hlastk]; omega
              · by_cases hlasthi : y = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m
                · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_pos hlasthi]; omega
                · by_cases hlastlast : y = m - 1 ∧ z = m - 1
                  · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_pos hlastlast]; omega
                  · by_cases hcolk : m / 2 + 1 ≤ y ∧ z = m / 2 + 1
                    · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_pos hcolk]; omega
                    · by_cases hlastcol : m / 2 + 1 ≤ y ∧ z = m - 1
                      · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_pos hlastcol]; omega
                      · by_cases hyk : m / 2 + 1 ≤ y
                        · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_pos hyk]; omega
                        · by_cases hlowlast : z = m - 1 ∧ y ≤ m / 2 - 1
                          · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_pos hlowlast]; omega
                          · by_cases hhalflast : z = m - 1 ∧ y = m / 2
                            · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_pos hhalflast]; omega
                            · by_cases hy1lo : y = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1
                              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_pos hy1lo]
                                have hz2 : 2 ≤ z := hy1lo.2.1
                                have : m - z < m := Nat.sub_lt (by omega) (by omega)
                                exact ⟨by omega, this⟩
                              · by_cases hy1hi : y = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1
                                · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_pos hy1hi]; omega
                                · by_cases hy1 : y = 1
                                  · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_pos hy1]; omega
                                  · by_cases hzk : z = m / 2 + 1
                                    · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_pos hzk]; omega
                                    · by_cases hzh : z = m / 2
                                      · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_pos hzh]; omega
                                      · by_cases hmidhi : m / 2 + 2 ≤ z ∧ y ≤ m / 2 - 1
                                        · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_neg hzh, if_pos hmidhi]; omega
                                        · by_cases hhalfhi : m / 2 + 2 ≤ z ∧ y = m / 2
                                          · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_neg hzh, if_neg hmidhi, if_pos hhalfhi]; omega
                                          · by_cases hlow : 2 ≤ y ∧ 2 ≤ z ∧ z ≤ m / 2 - 1
                                            · by_cases hyz : y ≤ z
                                              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_neg hzh, if_neg hmidhi, if_neg hhalfhi, if_pos hlow, if_pos hyz]; omega
                                              · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_neg hzh, if_neg hmidhi, if_neg hhalfhi, if_pos hlow, if_neg hyz]; omega
                                            · simp [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_neg hzh, if_neg hmidhi, if_neg hhalfhi, if_neg hlow]; omega

theorem oddNext_origin (m : Nat) : oddNext m 0 0 = (0, 1) := by
  rw [oddNext, if_pos (show (0 : Nat) = 0 ∧ (0 : Nat) = 0 from ⟨rfl, rfl⟩)]

theorem oddNext_row0 (m z : Nat) (hz0 : z ≠ 0) : oddNext m 0 z = (z, 0) := by
  have h00 : ¬ ((0 : Nat) = 0 ∧ z = 0) := by intro h; exact hz0 h.2
  rw [oddNext, if_neg h00, if_pos (rfl : (0 : Nat) = 0)]

theorem oddNext_col0_low (m y : Nat) (hy0 : y ≠ 0) (hyk : y < m / 2 + 1) :
    oddNext m y 0 = (1, y) := by
  have h00 : ¬ (y = 0 ∧ (0 : Nat) = 0) := by intro h; exact hy0 h.1
  rw [oddNext, if_neg h00, if_neg hy0, if_pos (rfl : (0 : Nat) = 0), if_pos hyk]

theorem oddNext_col0_high (m y : Nat) (hy0 : y ≠ 0) (hyk : ¬ y < m / 2 + 1) (hylast : y + 1 < m) :
    oddNext m y 0 = (0, y + 1) := by
  have h00 : ¬ (y = 0 ∧ (0 : Nat) = 0) := by intro h; exact hy0 h.1
  rw [oddNext, if_neg h00, if_neg hy0, if_pos (rfl : (0 : Nat) = 0), if_neg hyk, if_pos hylast]

theorem oddNext_col0_last (m : Nat) (hm11 : 11 ≤ m) : oddNext m (m - 1) 0 = (0, 0) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have h00 : ¬ (m - 1 = 0 ∧ (0 : Nat) = 0) := by intro h; exact hy0 h.1
  have hyk : ¬ m - 1 < m / 2 + 1 := by omega
  have hylast : ¬ m - 1 + 1 < m := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_pos (rfl : (0 : Nat) = 0), if_neg hyk, if_neg hylast]

theorem oddNext_one_one (m : Nat) (hm11 : 11 ≤ m) : oddNext m 1 1 = (m - 1, m - 1) := by
  have h00 : ¬ ((1 : Nat) = 0 ∧ (1 : Nat) = 0) := by omega
  have hy0 : (1 : Nat) ≠ 0 := by omega
  have hz0 : (1 : Nat) ≠ 0 := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_pos (show (1 : Nat) = 1 ∧ (1 : Nat) = 1 from ⟨rfl, rfl⟩)]

theorem oddNext_col1_low (m y : Nat) (hm11 : 11 ≤ m) (hy2 : 2 ≤ y) (hyk : y ≤ m / 2 + 1) :
    oddNext m y 1 = (y + 1, 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : (1 : Nat) ≠ 0 := by omega
  have h00 : ¬ (y = 0 ∧ (1 : Nat) = 0) := by omega
  have h11 : ¬ (y = 1 ∧ (1 : Nat) = 1) := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos (rfl : (1 : Nat) = 1), if_pos hyk]

theorem oddNext_col1_mid (m y : Nat) (hm11 : 11 ≤ m) (hyk : m / 2 + 2 ≤ y) (hylow : y + 2 < m) :
    oddNext m y 1 = (m / 2 + 1, y + 2) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : (1 : Nat) ≠ 0 := by omega
  have h00 : ¬ (y = 0 ∧ (1 : Nat) = 0) := by omega
  have h11 : ¬ (y = 1 ∧ (1 : Nat) = 1) := by omega
  have hyk' : ¬ y ≤ m / 2 + 1 := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos (rfl : (1 : Nat) = 1), if_neg hyk', if_pos hylow]

theorem oddNext_col1_penult (m : Nat) (hm11 : 11 ≤ m) :
    oddNext m (m - 2) 1 = (m - 1, m / 2 + 1) := by
  have hy0 : m - 2 ≠ 0 := by omega
  have hz0 : (1 : Nat) ≠ 0 := by omega
  have h00 : ¬ (m - 2 = 0 ∧ (1 : Nat) = 0) := by omega
  have h11 : ¬ (m - 2 = 1 ∧ (1 : Nat) = 1) := by omega
  have hyk : ¬ m - 2 ≤ m / 2 + 1 := by omega
  have hylow : ¬ m - 2 + 2 < m := by omega
  have hylast : m - 2 + 1 < m := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos (rfl : (1 : Nat) = 1),
    if_neg hyk, if_neg hylow, if_pos hylast]

theorem oddNext_col1_last (m : Nat) (hm11 : 11 ≤ m) : oddNext m (m - 1) 1 = (2, 1) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : (1 : Nat) ≠ 0 := by omega
  have h00 : ¬ (m - 1 = 0 ∧ (1 : Nat) = 0) := by omega
  have h11 : ¬ (m - 1 = 1 ∧ (1 : Nat) = 1) := by omega
  have hyk : ¬ m - 1 ≤ m / 2 + 1 := by omega
  have hylow : ¬ m - 1 + 2 < m := by omega
  have hylast : ¬ m - 1 + 1 < m := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_pos (rfl : (1 : Nat) = 1),
    if_neg hyk, if_neg hylow, if_neg hylast]

theorem oddNext_high_low (m y z : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) (hylast : y + 1 < m) :
    oddNext m y z = (y + 1, z) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ z = 0) := by omega
  have h11 : ¬ (y = 1 ∧ z = 1) := by omega
  have hhigh : m / 2 + 1 ≤ y ∧ z < m / 2 + 1 := ⟨hyk, hzk⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_pos hhigh, if_pos hylast]

theorem oddNext_last_low (m z : Nat) (hm11 : 11 ≤ m) (hz2 : 2 ≤ z) (hzk : z < m / 2 + 1) :
    oddNext m (m - 1) z = (0, z + 1) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (m - 1 = 0 ∧ z = 0) := by omega
  have h11 : ¬ (m - 1 = 1 ∧ z = 1) := by omega
  have hyk : m / 2 + 1 ≤ m - 1 := by omega
  have hhigh : m / 2 + 1 ≤ m - 1 ∧ z < m / 2 + 1 := ⟨hyk, hzk⟩
  have hylast : ¬ m - 1 + 1 < m := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_pos hhigh, if_neg hylast]

theorem oddNext_last_k (m : Nat) (hm11 : 11 ≤ m) :
    oddNext m (m - 1) (m / 2 + 1) = (m / 2, m - 1) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : m / 2 + 1 ≠ 0 := by omega
  have hz1 : m / 2 + 1 ≠ 1 := by omega
  have h00 : ¬ (m - 1 = 0 ∧ m / 2 + 1 = 0) := by omega
  have h11 : ¬ (m - 1 = 1 ∧ m / 2 + 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ m - 1 ∧ m / 2 + 1 < m / 2 + 1) := by omega
  have hlastk : m - 1 = m - 1 ∧ m / 2 + 1 = m / 2 + 1 := ⟨rfl, rfl⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_pos hlastk]

theorem oddNext_last_high (m z : Nat) (hm11 : 11 ≤ m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddNext m (m - 1) z = (z + 1, 1) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (m - 1 = 0 ∧ z = 0) := by omega
  have h11 : ¬ (m - 1 = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ m - 1 ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ (m - 1 = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : m - 1 = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m := ⟨rfl, hzk, hzlast⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk, if_pos hlasthi]

theorem oddNext_last_last (m : Nat) (hm11 : 11 ≤ m) : oddNext m (m - 1) (m - 1) = (0, 2) := by
  have hy0 : m - 1 ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have h00 : ¬ (m - 1 = 0 ∧ m - 1 = 0) := by omega
  have h11 : ¬ (m - 1 = 1 ∧ m - 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ m - 1 ∧ m - 1 < m / 2 + 1) := by omega
  have hlastk : ¬ (m - 1 = m - 1 ∧ m - 1 = m / 2 + 1) := by omega
  have hlasthi : ¬ (m - 1 = m - 1 ∧ m / 2 + 2 ≤ m - 1 ∧ m - 1 + 1 < m) := by omega
  have hlastlast : m - 1 = m - 1 ∧ m - 1 = m - 1 := ⟨rfl, rfl⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_pos hlastlast]

theorem oddNext_high_k (m y : Nat) (hm11 : 11 ≤ m) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) :
    oddNext m y (m / 2 + 1) = (m / 2, y) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m / 2 + 1 ≠ 0 := by omega
  have hz1 : m / 2 + 1 ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ m / 2 + 1 = 0) := by omega
  have h11 : ¬ (y = 1 ∧ m / 2 + 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ m / 2 + 1 < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ m / 2 + 1 ∧ m / 2 + 1 + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ m / 2 + 1 = m - 1) := by omega
  have hcolk : m / 2 + 1 ≤ y ∧ m / 2 + 1 = m / 2 + 1 := ⟨hyk, rfl⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_pos hcolk]

theorem oddNext_high_lastcol (m y : Nat) (hm11 : 11 ≤ m) (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) :
    oddNext m y (m - 1) = (1, y + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ m - 1 = 0) := by omega
  have h11 : ¬ (y = 1 ∧ m - 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ m - 1 < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ m - 1 = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ m - 1 ∧ m - 1 + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ m - 1 = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ m - 1 = m / 2 + 1) := by omega
  have hlastcol : m / 2 + 1 ≤ y ∧ m - 1 = m - 1 := ⟨hyk, rfl⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_pos hlastcol]

theorem oddNext_high_hi (m y z : Nat) (hm11 : 11 ≤ m)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddNext m y z = (m - z, y + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ z = 0) := by omega
  have h11 : ¬ (y = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ y ∧ z = m - 1) := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_pos hyk]

theorem oddNext_lastcol_low (m y : Nat) (hm11 : 11 ≤ m) (hy1 : 1 ≤ y) (hyhalf : y ≤ m / 2 - 1) :
    oddNext m y (m - 1) = (2, y + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ m - 1 = 0) := by omega
  have h11 : ¬ (y = 1 ∧ m - 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ m - 1 < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ m - 1 = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ m - 1 ∧ m - 1 + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ m - 1 = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ m - 1 = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ y ∧ m - 1 = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ y := by omega
  have hlowlast : m - 1 = m - 1 ∧ y ≤ m / 2 - 1 := ⟨rfl, hyhalf⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_pos hlowlast]

theorem oddNext_lastcol_half (m : Nat) (hm11 : 11 ≤ m) :
    oddNext m (m / 2) (m - 1) = (1, m / 2 + 1) := by
  have hy0 : m / 2 ≠ 0 := by omega
  have hz0 : m - 1 ≠ 0 := by omega
  have hz1 : m - 1 ≠ 1 := by omega
  have h00 : ¬ (m / 2 = 0 ∧ m - 1 = 0) := by omega
  have h11 : ¬ (m / 2 = 1 ∧ m - 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ m / 2 ∧ m - 1 < m / 2 + 1) := by omega
  have hlastk : ¬ (m / 2 = m - 1 ∧ m - 1 = m / 2 + 1) := by omega
  have hlasthi : ¬ (m / 2 = m - 1 ∧ m / 2 + 2 ≤ m - 1 ∧ m - 1 + 1 < m) := by omega
  have hlastlast : ¬ (m / 2 = m - 1 ∧ m - 1 = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ m / 2 ∧ m - 1 = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ m / 2 ∧ m - 1 = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hlowlast : ¬ (m - 1 = m - 1 ∧ m / 2 ≤ m / 2 - 1) := by omega
  have hhalflast : m - 1 = m - 1 ∧ m / 2 = m / 2 := ⟨rfl, rfl⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast, if_pos hhalflast]

theorem oddNext_y1_low (m z : Nat) (hm11 : 11 ≤ m) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    oddNext m 1 z = (m - 1, m - z) := by
  have hy0 : (1 : Nat) ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ ((1 : Nat) = 0 ∧ z = 0) := by omega
  have h11 : ¬ ((1 : Nat) = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ 1 ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ ((1 : Nat) = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ ((1 : Nat) = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ ((1 : Nat) = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ 1 ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ 1 ∧ z = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hlowlast : ¬ (z = m - 1 ∧ (1 : Nat) ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (z = m - 1 ∧ (1 : Nat) = m / 2) := by omega
  have hy1lo : (1 : Nat) = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1 := ⟨rfl, hz2, hzlo⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_pos hy1lo]

theorem oddNext_y1_hi (m z : Nat) (hm11 : 11 ≤ m) (hzlo : m / 2 ≤ z) (hzhi : z ≤ m / 2 + 1) :
    oddNext m 1 z = (m / 2 + 1, z + 2) := by
  have hy0 : (1 : Nat) ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ ((1 : Nat) = 0 ∧ z = 0) := by omega
  have h11 : ¬ ((1 : Nat) = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ 1 ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ ((1 : Nat) = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ ((1 : Nat) = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ ((1 : Nat) = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ 1 ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ 1 ∧ z = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hlowlast : ¬ (z = m - 1 ∧ (1 : Nat) ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (z = m - 1 ∧ (1 : Nat) = m / 2) := by omega
  have hy1lo : ¬ ((1 : Nat) = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1) := by omega
  have hy1hi : (1 : Nat) = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1 := ⟨rfl, hzlo, hzhi⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_neg hy1lo, if_pos hy1hi]

theorem oddNext_y1_rest (m z : Nat) (hm11 : 11 ≤ m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddNext m 1 z = (m - z + 1, 2) := by
  have hy0 : (1 : Nat) ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ ((1 : Nat) = 0 ∧ z = 0) := by omega
  have h11 : ¬ ((1 : Nat) = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ 1 ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ ((1 : Nat) = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ ((1 : Nat) = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ ((1 : Nat) = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ 1 ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ 1 ∧ z = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ 1 := by omega
  have hlowlast : ¬ (z = m - 1 ∧ (1 : Nat) ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (z = m - 1 ∧ (1 : Nat) = m / 2) := by omega
  have hy1lo : ¬ ((1 : Nat) = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1) := by omega
  have hy1hi : ¬ ((1 : Nat) = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1) := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_pos (rfl : (1 : Nat) = 1)]

theorem oddNext_mid_k (m y : Nat) (hm11 : 11 ≤ m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    oddNext m y (m / 2 + 1) = (m / 2 + 1, y) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m / 2 + 1 ≠ 0 := by omega
  have hz1 : m / 2 + 1 ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ m / 2 + 1 = 0) := by omega
  have h11 : ¬ (y = 1 ∧ m / 2 + 1 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ m / 2 + 1 < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ m / 2 + 1 = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ m / 2 + 1 ∧ m / 2 + 1 + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ m / 2 + 1 = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ m / 2 + 1 = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ y ∧ m / 2 + 1 = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ y := by omega
  have hlowlast : ¬ (m / 2 + 1 = m - 1 ∧ y ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (m / 2 + 1 = m - 1 ∧ y = m / 2) := by omega
  have hy1lo : ¬ (y = 1 ∧ 2 ≤ m / 2 + 1 ∧ m / 2 + 1 ≤ m / 2 - 1) := by omega
  have hy1hi : ¬ (y = 1 ∧ m / 2 ≤ m / 2 + 1 ∧ m / 2 + 1 ≤ m / 2 + 1) := by omega
  have hy1 : y ≠ 1 := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_pos (rfl : m / 2 + 1 = m / 2 + 1)]

theorem oddNext_mid_half (m y : Nat) (hm11 : 11 ≤ m) (hy2 : 2 ≤ y) (hyh : y ≤ m / 2) :
    oddNext m y (m / 2) = (m - y, m / 2 + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : m / 2 ≠ 0 := by omega
  have hz1 : m / 2 ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ m / 2 = 0) := by omega
  have h11 : ¬ (y = 1 ∧ m / 2 = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ m / 2 < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ m / 2 = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ m / 2 ∧ m / 2 + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ m / 2 = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ m / 2 = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ y ∧ m / 2 = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ y := by omega
  have hlowlast : ¬ (m / 2 = m - 1 ∧ y ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (m / 2 = m - 1 ∧ y = m / 2) := by omega
  have hy1lo : ¬ (y = 1 ∧ 2 ≤ m / 2 ∧ m / 2 ≤ m / 2 - 1) := by omega
  have hy1hi : ¬ (y = 1 ∧ m / 2 ≤ m / 2 ∧ m / 2 ≤ m / 2 + 1) := by omega
  have hy1 : y ≠ 1 := by omega
  have hzk : m / 2 ≠ m / 2 + 1 := by omega
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzk, if_pos (rfl : m / 2 = m / 2)]

theorem oddNext_mid_hi (m y z : Nat) (hm11 : 11 ≤ m)
    (hy2 : 2 ≤ y) (hyhalf : y ≤ m / 2 - 1) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddNext m y z = (m - z + 1, y + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ z = 0) := by omega
  have h11 : ¬ (y = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ y ∧ z = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ y := by omega
  have hlowlast : ¬ (z = m - 1 ∧ y ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (z = m - 1 ∧ y = m / 2) := by omega
  have hy1lo : ¬ (y = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1) := by omega
  have hy1hi : ¬ (y = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1) := by omega
  have hy1 : y ≠ 1 := by omega
  have hzkcol : z ≠ m / 2 + 1 := by omega
  have hzhalf : z ≠ m / 2 := by omega
  have hmidhi : m / 2 + 2 ≤ z ∧ y ≤ m / 2 - 1 := ⟨hzk, hyhalf⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzkcol, if_neg hzhalf, if_pos hmidhi]

theorem oddNext_half_hi (m z : Nat) (hm11 : 11 ≤ m) (hzk : m / 2 + 2 ≤ z) (hzlast : z + 1 < m) :
    oddNext m (m / 2) z = (m - z, m / 2 + 1) := by
  have hy0 : m / 2 ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (m / 2 = 0 ∧ z = 0) := by omega
  have h11 : ¬ (m / 2 = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ m / 2 ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ (m / 2 = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ (m / 2 = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ (m / 2 = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ m / 2 ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ m / 2 ∧ z = m - 1) := by omega
  have hyk : ¬ m / 2 + 1 ≤ m / 2 := by omega
  have hlowlast : ¬ (z = m - 1 ∧ m / 2 ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (z = m - 1 ∧ m / 2 = m / 2) := by omega
  have hy1lo : ¬ (m / 2 = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1) := by omega
  have hy1hi : ¬ (m / 2 = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1) := by omega
  have hy1 : m / 2 ≠ 1 := by omega
  have hzkcol : z ≠ m / 2 + 1 := by omega
  have hzhalf : z ≠ m / 2 := by omega
  have hmidhi : ¬ (m / 2 + 2 ≤ z ∧ m / 2 ≤ m / 2 - 1) := by omega
  have hhalfhi : m / 2 + 2 ≤ z ∧ m / 2 = m / 2 := ⟨hzk, rfl⟩
  rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
    if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk, if_neg hlowlast,
    if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzkcol, if_neg hzhalf, if_neg hmidhi,
    if_pos hhalfhi]

theorem oddNext_mid_low (m y z : Nat) (hm11 : 11 ≤ m)
    (hy2 : 2 ≤ y) (hyk : y < m / 2 + 1) (hz2 : 2 ≤ z) (hzlo : z ≤ m / 2 - 1) :
    oddNext m y z = if y ≤ z then (m - y, m - z) else (m - y + 1, m - z + 1) := by
  have hy0 : y ≠ 0 := by omega
  have hz0 : z ≠ 0 := by omega
  have hz1 : z ≠ 1 := by omega
  have h00 : ¬ (y = 0 ∧ z = 0) := by omega
  have h11 : ¬ (y = 1 ∧ z = 1) := by omega
  have hhigh : ¬ (m / 2 + 1 ≤ y ∧ z < m / 2 + 1) := by omega
  have hlastk : ¬ (y = m - 1 ∧ z = m / 2 + 1) := by omega
  have hlasthi : ¬ (y = m - 1 ∧ m / 2 + 2 ≤ z ∧ z + 1 < m) := by omega
  have hlastlast : ¬ (y = m - 1 ∧ z = m - 1) := by omega
  have hcolk : ¬ (m / 2 + 1 ≤ y ∧ z = m / 2 + 1) := by omega
  have hlastcol : ¬ (m / 2 + 1 ≤ y ∧ z = m - 1) := by omega
  have hyk' : ¬ m / 2 + 1 ≤ y := by omega
  have hlowlast : ¬ (z = m - 1 ∧ y ≤ m / 2 - 1) := by omega
  have hhalflast : ¬ (z = m - 1 ∧ y = m / 2) := by omega
  have hy1lo : ¬ (y = 1 ∧ 2 ≤ z ∧ z ≤ m / 2 - 1) := by omega
  have hy1hi : ¬ (y = 1 ∧ m / 2 ≤ z ∧ z ≤ m / 2 + 1) := by omega
  have hy1 : y ≠ 1 := by omega
  have hzkcol : z ≠ m / 2 + 1 := by omega
  have hzhalf : z ≠ m / 2 := by omega
  have hmidhi : ¬ (m / 2 + 2 ≤ z ∧ y ≤ m / 2 - 1) := by omega
  have hhalfhi : ¬ (m / 2 + 2 ≤ z ∧ y = m / 2) := by omega
  have hlow : 2 ≤ y ∧ 2 ≤ z ∧ z ≤ m / 2 - 1 := ⟨hy2, hz2, hzlo⟩
  by_cases hyz : y ≤ z
  · rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
      if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk', if_neg hlowlast,
      if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzkcol, if_neg hzhalf, if_neg hmidhi,
      if_neg hhalfhi, if_pos hlow, if_pos hyz]
  · rw [oddNext, if_neg h00, if_neg hy0, if_neg hz0, if_neg h11, if_neg hz1, if_neg hhigh, if_neg hlastk,
      if_neg hlasthi, if_neg hlastlast, if_neg hcolk, if_neg hlastcol, if_neg hyk', if_neg hlowlast,
      if_neg hhalflast, if_neg hy1lo, if_neg hy1hi, if_neg hy1, if_neg hzkcol, if_neg hzhalf, if_neg hmidhi,
      if_neg hhalfhi, if_pos hlow, if_neg hyz]

/-- The odd first return is the explicit section map. -/
theorem odd_firstReturn (m : Nat) (hm : m > 1) (hodd : m % 2 = 1) (hm11 : 11 ≤ m)
    (y z : Nat) (hy : y < m) (hz : z < m) :
    firstReturn m hm y z hy hz =
      sectionPoint m (oddNext m y z).1 (oddNext m y z).2
        (oddNext_bounds m y z hm hm11 hy hz).1
        (oddNext_bounds m y z hm hm11 hy hz).2 hm := by
  by_cases hy0 : y = 0
  · subst hy0
    by_cases hz0 : z = 0
    · subst hz0
      have hnext := oddNext_origin m
      simp [hnext]
      simpa [sectionPoint] using return_origin m hm
    · have hnext := oddNext_row0 m z hz0
      simp [hnext]
      simpa [sectionPoint] using return_row0 m hm z hz hz0
  · by_cases hz0 : z = 0
    · subst hz0
      have hy1 : 1 ≤ y := by omega
      by_cases hyk : y < m / 2 + 1
      · have hnext := oddNext_col0_low m y hy0 hyk
        simp [hnext]
        simpa [sectionPoint] using return_col0_low m hm y hy hy1 hyk
      · have hyk' : m / 2 + 1 ≤ y := by omega
        by_cases hylast : y + 1 < m
        · have hnext := oddNext_col0_high m y hy0 hyk hylast
          simp [hnext]
          simpa [sectionPoint] using return_col0_high m hm y hy hyk' hylast
        · have hyend : y = m - 1 := by omega
          subst hyend
          have hnext := oddNext_col0_last m hm11
          simp [hnext]
          simpa [sectionPoint] using return_col0_last m hm (by omega)
    · by_cases hz1 : z = 1
      · subst hz1
        by_cases hy1 : y = 1
        · subst hy1
          have hnext := oddNext_one_one m hm11
          simp [hnext]
          simpa [sectionPoint] using return_one_one m hm (by omega)
        · have hy2 : 2 ≤ y := by omega
          by_cases hyk : y ≤ m / 2 + 1
          · have hylast : y + 1 < m := by omega
            have hnext := oddNext_col1_low m y hm11 hy2 hyk
            simp [hnext]
            have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ m / 2 + 2 ≤ y) := by omega
            simpa [sectionPoint] using return_col1_mid m hm y hy hy2 hylast hex
          · have hyk' : m / 2 + 2 ≤ y := by omega
            by_cases hylow : y + 2 < m
            · have hnext := oddNext_col1_mid m y hm11 hyk' hylow
              simp [hnext]
              simpa [sectionPoint] using return_odd_col1_mid m hm hodd hm11 y hy hyk' hylow
            · by_cases hylast : y + 1 < m
              · have hyend : y = m - 2 := by omega
                subst hyend
                have hnext := oddNext_col1_penult m hm11
                simp [hnext]
                simpa [sectionPoint] using return_odd_col1_penult m hm hodd hm11
              · have hyend : y = m - 1 := by omega
                subst hyend
                have hnext := oddNext_col1_last m hm11
                simp [hnext]
                simpa [sectionPoint] using return_odd_last_row_one m hm hodd hm11
      · by_cases hyk : m / 2 + 1 ≤ y
        · by_cases hzk : z < m / 2 + 1
          · have hz2 : 2 ≤ z := by omega
            by_cases hylast : y + 1 < m
            · have hnext := oddNext_high_low m y z hm11 hyk hz2 hzk hylast
              simp [hnext]
              have hex : ¬ (m % 2 = 1 ∧ 7 ≤ m ∧ z = 1 ∧ m / 2 + 2 ≤ y) := by omega
              simpa [sectionPoint] using
                return_high_mid m hm y z hy hz hyk hylast (by omega) hzk hex
            · have hyend : y = m - 1 := by omega
              subst hyend
              have hnext := oddNext_last_low m z hm11 hz2 hzk
              simp [hnext]
              simpa [sectionPoint] using
                return_odd_last_row_low m hm hodd hm11 z hz hz2 hzk
          · have hzk' : m / 2 + 1 ≤ z := by omega
            by_cases hyend : y = m - 1
            · subst hyend
              by_cases hzkcol : z = m / 2 + 1
              · subst hzkcol
                have hnext := oddNext_last_k m hm11
                simp [hnext]
                simpa [sectionPoint] using
                  return_odd_high_colk m hm hodd hm11 (m - 1) (by omega) (by omega)
              · by_cases hzlast : z + 1 < m
                · have hzk2 : m / 2 + 2 ≤ z := by omega
                  have hnext := oddNext_last_high m z hm11 hzk2 hzlast
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_odd_last_row_high m hm hodd hm11 z hz hzk2 hzlast
                · have hzend : z = m - 1 := by omega
                  subst hzend
                  have hnext := oddNext_last_last m hm11
                  simp [hnext]
                  simpa [sectionPoint] using return_odd_last_row_last m hm hodd hm11
            · have hylast : y + 1 < m := by omega
              by_cases hzkcol : z = m / 2 + 1
              · subst hzkcol
                have hnext := oddNext_high_k m y hm11 hyk hylast
                simp [hnext]
                simpa [sectionPoint] using return_odd_high_colk m hm hodd hm11 y hy hyk
              · by_cases hzlast : z = m - 1
                · subst hzlast
                  have hnext := oddNext_high_lastcol m y hm11 hyk hylast
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_odd_high_lastcol m hm hodd hm11 y hy hyk hylast
                · have hzk2 : m / 2 + 2 ≤ z := by omega
                  have hzlt : z + 1 < m := by omega
                  have hnext := oddNext_high_hi m y z hm11 hyk hylast hzk2 hzlt
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_odd_high_hi m hm hodd hm11 y z hy hz hyk hylast hzk2 hzlt
        · have hylow : y < m / 2 + 1 := by omega
          have hy1 : 1 ≤ y := by omega
          by_cases hzlast : z = m - 1
          · subst hzlast
            by_cases hyhalf : y ≤ m / 2 - 1
            · have hnext := oddNext_lastcol_low m y hm11 hy1 hyhalf
              simp [hnext]
              simpa [sectionPoint] using
                return_odd_lastcol_low m hm hodd hm11 y hy hy1 hyhalf
            · have hyh : y = m / 2 := by omega
              subst hyh
              have hnext := oddNext_lastcol_half m hm11
              simp [hnext]
              simpa [sectionPoint] using return_odd_lastcol_half m hm hodd hm11
          · by_cases hyone : y = 1
            · subst hyone
              by_cases hzlo : z ≤ m / 2 - 1
              · have hz2 : 2 ≤ z := by omega
                have hnext := oddNext_y1_low m z hm11 hz2 hzlo
                simp [hnext]
                simpa [sectionPoint] using return_odd_y1_low m hm hodd hm11 z hz hz2 hzlo
              · by_cases hzhi : z ≤ m / 2 + 1
                · have hzhalf : m / 2 ≤ z := by omega
                  have hnext := oddNext_y1_hi m z hm11 hzhalf hzhi
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_odd_y1_hi m hm hodd hm11 z hz hzhalf hzhi
                · have hzk2 : m / 2 + 2 ≤ z := by omega
                  have hzlt : z + 1 < m := by omega
                  have hnext := oddNext_y1_rest m z hm11 hzk2 hzlt
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_odd_mid_hi m hm hodd hm11 1 z (by omega) hz (by omega) (by omega) hzk2 hzlt
            · have hy2 : 2 ≤ y := by omega
              by_cases hzkcol : z = m / 2 + 1
              · subst hzkcol
                have hyh : y ≤ m / 2 := by omega
                have hnext := oddNext_mid_k m y hm11 hy2 hyh
                simp [hnext]
                simpa [sectionPoint] using
                  return_odd_mid_colk m hm hodd hm11 y hy hy2 hyh
              · by_cases hzhalf : z = m / 2
                · subst hzhalf
                  have hyh : y ≤ m / 2 := by omega
                  have hnext := oddNext_mid_half m y hm11 hy2 hyh
                  simp [hnext]
                  simpa [sectionPoint] using
                    return_odd_mid_half m hm hodd hm11 y hy hy2 hyh
                · by_cases hzk2 : m / 2 + 2 ≤ z
                  · have hzlt : z + 1 < m := by omega
                    by_cases hyhalf : y ≤ m / 2 - 1
                    · have hnext := oddNext_mid_hi m y z hm11 hy2 hyhalf hzk2 hzlt
                      simp [hnext]
                      simpa [sectionPoint] using
                        return_odd_mid_hi m hm hodd hm11 y z hy hz hy1 hyhalf hzk2 hzlt
                    · have hyh : y = m / 2 := by omega
                      subst hyh
                      have hnext := oddNext_half_hi m z hm11 hzk2 hzlt
                      simp [hnext]
                      simpa [sectionPoint] using
                        return_odd_half_hi m hm hodd hm11 z hz hzk2 hzlt
                  · have hz2 : 2 ≤ z := by omega
                    have hzlo : z ≤ m / 2 - 1 := by omega
                    have hnext := oddNext_mid_low m y z hm11 hy2 (by omega) hz2 hzlo
                    by_cases hyz : y ≤ z
                    · have hret := return_odd_mid_low m hm hm11 y z hy hz hy2 (by omega) hz2 hzlo
                      simp [hyz] at hret
                      simp [hnext, hyz, hret, sectionPoint]
                    · have hret := return_odd_mid_low m hm hm11 y z hy hz hy2 (by omega) hz2 hzlo
                      simp [hyz] at hret
                      simp [hnext, hyz, hret, sectionPoint]

end KnuthEx225
