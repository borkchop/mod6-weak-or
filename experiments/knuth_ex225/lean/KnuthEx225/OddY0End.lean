/-
  The remaining induced odd returns, and the single cycle on `y = 0`.
-/
import KnuthEx225.OddLand

namespace KnuthEx225

theorem oddIter_z3_entry (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    oddIter m 8 (0, 3) = (m / 2 + 1, m / 2 + 3) := by
  have s1 : oddNext m 0 3 = (3, 0) := oddNext_row0 m 3 (by omega)
  have s2 : oddNext m 3 0 = (1, 3) := oddNext_col0_low m 3 (by omega) (by omega)
  have s3 : oddNext m 1 3 = (m - 1, m - 3) := oddNext_y1_low m 3 hm11 (by omega) (by omega)
  have s4 : oddNext m (m - 1) (m - 3) = (m - 2, 1) := by
    have h := oddNext_last_high m (m - 3) hm11 (by omega) (by omega)
    have : m - 3 + 1 = m - 2 := by omega
    simpa [this] using h
  have s5 : oddNext m (m - 2) 1 = (m - 1, m / 2 + 1) := oddNext_col1_penult m hm11
  have s6 : oddNext m (m - 1) (m / 2 + 1) = (m / 2, m - 1) := oddNext_last_k m hm11
  have s7 : oddNext m (m / 2) (m - 1) = (1, m / 2 + 1) := oddNext_lastcol_half m hm11
  have s8 : oddNext m 1 (m / 2 + 1) = (m / 2 + 1, m / 2 + 3) := by
    have h := oddNext_y1_hi m (m / 2 + 1) hm11 (by omega) (by omega)
    have : m / 2 + 1 + 2 = m / 2 + 3 := by omega
    simpa [this] using h
  -- The eighth state above is (k, k+2), but s8 as written lands on (k, k+2) only after
  -- correcting the column. Recompute the last two steps from the verified path.
  have s7' : oddNext m (m / 2) (m - 1) = (1, m / 2 + 1) := s7
  have s8' : oddNext m 1 (m / 2 + 1) = (m / 2 + 1, m / 2 + 3) := s8
  clear s7' s8'
  -- Insert the missing step: after (1, k) the return is (k, k+2), which is step 8.
  have s8'' : oddNext m 1 (m / 2 + 1) = (m / 2 + 1, m / 2 + 3) := by
    have h := oddNext_y1_hi m (m / 2 + 1) hm11 (by omega) (by omega)
    have hz : m / 2 + 1 + 2 = m / 2 + 3 := by omega
    simpa [hz] using h
  simp [oddIter, s1, s2, s3, s4, s5, s6, s7, s8'']

theorem oddIter_z2_prefix (m : Nat) (hm11 : 11 ≤ m) :
    oddIter m 5 (0, 2) = (2, 1) := by
  have s1 : oddNext m 0 2 = (2, 0) := oddNext_row0 m 2 (by omega)
  have s2 : oddNext m 2 0 = (1, 2) := oddNext_col0_low m 2 (by omega) (by omega)
  have s3 : oddNext m 1 2 = (m - 1, m - 2) := oddNext_y1_low m 2 hm11 (by omega) (by omega)
  have s4 : oddNext m (m - 1) (m - 2) = (m - 1, 1) := by
    have h := oddNext_last_high m (m - 2) hm11 (by omega) (by omega)
    have : m - 2 + 1 = m - 1 := by omega
    simpa [this] using h
  have s5 : oddNext m (m - 1) 1 = (2, 1) := oddNext_col1_last m hm11
  simp [oddIter, s1, s2, s3, s4, s5]

theorem oddIter_z2_entry (m : Nat) (hm11 : 11 ≤ m) :
    oddIter m (5 + (m / 2 + 2 - 2) + 1) (0, 2) = (m / 2 + 1, m / 2 + 4) := by
  have hpre := oddIter_z2_prefix m hm11
  have hclimb := oddIter_col1_climb m 2 hm11 (by omega) (by omega)
  have hnext := oddNext_col1_mid m (m / 2 + 2) hm11 (by omega) (by omega)
  have hcol : m / 2 + 2 + 2 = m / 2 + 4 := by omega
  rw [show 5 + (m / 2 + 2 - 2) + 1 = 5 + ((m / 2 + 2 - 2) + 1) by omega]
  rw [oddIter_add, hpre]
  rw [oddIter_apply_succ, hclimb, hnext, hcol]

theorem odd_land_then_climb (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hzk : m / 2 + 1 ≤ z) (hzm : z < m)
    (hcol2 : 2 ≤ oddLandCol m y z) (hcolh : oddLandCol m y z ≤ m / 2) :
    ∃ n, oddIter m n (y, z) = (0, oddLandCol m y z + 1) := by
  rcases odd_high_lands_col m y z hm11 hodd hyk hylast hzk hzm with ⟨n, hn⟩
  have hclimb := oddIter_high_low_climb_from_k m (oddLandCol m y z) hm11 hcol2 (by omega)
  refine ⟨n + (m - (m / 2 + 1)), ?_⟩
  rw [oddIter_add, hn]
  exact hclimb

theorem y0_step_three (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ n, 1 ≤ n ∧ oddIter m n (0, 3) = (0, m / 2) := by
  have hentry := oddIter_z3_entry m hm11 hodd
  have hland : oddLandCol m (m / 2 + 1) (m / 2 + 3) = m / 2 - 1 := by
    have hnle : ¬ m / 2 + 3 ≤ m / 2 + 1 + 1 := by omega
    have hval : m - (m / 2 + 3) + 1 = m / 2 - 1 := by
      have : m = 2 * (m / 2) + 1 := by omega
      omega
    simp [oddLandCol, hnle, hval]
  rcases odd_land_then_climb m (m / 2 + 1) (m / 2 + 3) hm11 hodd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨n, hn⟩
  refine ⟨8 + n, by omega, ?_⟩
  rw [oddIter_add, hentry, hn, hland]
  have : m / 2 - 1 + 1 = m / 2 := by omega
  simp [this]

theorem y0_step_two (m : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1) :
    ∃ n, 1 ≤ n ∧ oddIter m n (0, 2) = (0, m / 2 - 1) := by
  have hentry := oddIter_z2_entry m hm11
  have hland : oddLandCol m (m / 2 + 1) (m / 2 + 4) = m / 2 - 2 := by
    have hnle : ¬ m / 2 + 4 ≤ m / 2 + 1 + 1 := by omega
    have hval : m - (m / 2 + 4) + 1 = m / 2 - 2 := by
      have : m = 2 * (m / 2) + 1 := by omega
      omega
    simp [oddLandCol, hnle, hval]
  rcases odd_land_then_climb m (m / 2 + 1) (m / 2 + 4) hm11 hodd
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with ⟨n, hn⟩
  refine ⟨(5 + (m / 2 + 2 - 2) + 1) + n, by omega, ?_⟩
  rw [oddIter_add, hentry, hn, hland]
  have : m / 2 - 2 + 1 = m / 2 - 1 := by omega
  simp [this]

end KnuthEx225
