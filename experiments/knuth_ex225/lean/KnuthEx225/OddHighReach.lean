/-
  High rows of the odd return map reach row `k` on a low column.
-/
import KnuthEx225.OddHighReduce

namespace KnuthEx225

theorem odd_high_lands (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hzk : m / 2 + 1 ≤ z) (hzm : z < m) :
    ∃ n col, 2 ≤ col ∧ col ≤ m / 2 ∧ oddIter m n (y, z) = (m / 2 + 1, col) := by
  let mu := (m - 1 - y) + (z - (m / 2 + 1))
  have hmain : ∀ t y z, (m - 1 - y) + (z - (m / 2 + 1)) = t →
      m / 2 + 1 ≤ y → y + 1 < m → m / 2 + 1 ≤ z → z < m →
      ∃ n col, 2 ≤ col ∧ col ≤ m / 2 ∧ oddIter m n (y, z) = (m / 2 + 1, col) := by
    intro t
    induction t with
    | zero =>
      intro y z ht hyk hylast hzk hzm
      -- measure zero means y = m-2 and z = k, which is handled below only if that lands.
      -- The zero case is included in the uniform argument, so use the same case split.
      by_cases hzk0 : z = m / 2 + 1
      · subst hzk0
        by_cases hy0 : y = m / 2 + 1
        · subst hy0
          refine ⟨2, m / 2, by omega, by omega, ?_⟩
          exact oddIter_kk m hm11
        · have hyk' : m / 2 + 2 ≤ y := by omega
          refine ⟨3, m - y, by omega, by omega, ?_⟩
          exact oddIter_yk m y hm11 hyk' hylast
      · by_cases hz1 : z = m / 2 + 2
        · subst hz1
          by_cases hy0 : y = m / 2 + 1
          · subst hy0
            refine ⟨5, m / 2, by omega, by omega, ?_⟩
            exact oddIter_k_succ m hm11 hodd
          · have hyk' : m / 2 + 2 ≤ y := by omega
            refine ⟨6, m - y, by omega, by omega, ?_⟩
            exact oddIter_y_succ m y hm11 hodd hyk' hylast
        · have hz2 : m / 2 + 3 ≤ z := by omega
          have hblock := oddIter_high_block m y z hm11 hodd hyk hylast hz2 hzm
          -- A column at least `k+2` makes the measure at least 2, so it cannot be zero.
          omega
    | succ t ih =>
      intro y z ht hyk hylast hzk hzm
      by_cases hzk0 : z = m / 2 + 1
      · subst hzk0
        by_cases hy0 : y = m / 2 + 1
        · subst hy0
          refine ⟨2, m / 2, by omega, by omega, oddIter_kk m hm11⟩
        · have hyk' : m / 2 + 2 ≤ y := by omega
          refine ⟨3, m - y, by omega, by omega, oddIter_yk m y hm11 hyk' hylast⟩
      · by_cases hz1 : z = m / 2 + 2
        · subst hz1
          by_cases hy0 : y = m / 2 + 1
          · subst hy0
            refine ⟨5, m / 2, by omega, by omega, oddIter_k_succ m hm11 hodd⟩
          · have hyk' : m / 2 + 2 ≤ y := by omega
            refine ⟨6, m - y, by omega, by omega, oddIter_y_succ m y hm11 hodd hyk' hylast⟩
        · have hz2 : m / 2 + 3 ≤ z := by omega
          have hblock := oddIter_high_block m y z hm11 hodd hyk hylast hz2 hzm
          by_cases hle : z ≤ y + 1
          · have hnext : oddIter m 3 (y, z) = (y, z - 1) := by simpa [hle] using hblock
            have hz' : m / 2 + 1 ≤ z - 1 := by omega
            have hzm' : z - 1 < m := by omega
            have ht' : (m - 1 - y) + ((z - 1) - (m / 2 + 1)) = t := by omega
            rcases ih y (z - 1) ht' hyk hylast hz' hzm' with ⟨n, col, hc1, hc2, hn⟩
            refine ⟨3 + n, col, hc1, hc2, ?_⟩
            rw [oddIter_add, hnext]
            exact hn
          · have hnext : oddIter m 3 (y, z) = (y + 1, z) := by simpa [hle] using hblock
            have hy' : m / 2 + 1 ≤ y + 1 := by omega
            have hyl' : y + 1 + 1 < m := by omega
            have ht' : (m - 1 - (y + 1)) + (z - (m / 2 + 1)) = t := by omega
            rcases ih (y + 1) z ht' hy' hyl' hzk hzm with ⟨n, col, hc1, hc2, hn⟩
            refine ⟨3 + n, col, hc1, hc2, ?_⟩
            rw [oddIter_add, hnext]
            exact hn
  exact hmain mu y z rfl hyk hylast hzk hzm

end KnuthEx225
