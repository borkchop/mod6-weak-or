/-
  Exact landing column of high odd rows.
-/
import KnuthEx225.OddY0Mid

namespace KnuthEx225

def oddLandCol (m y z : Nat) : Nat :=
  if z ≤ y + 1 then m - y else m - z + 1

theorem odd_high_lands_col (m y z : Nat) (hm11 : 11 ≤ m) (hodd : m % 2 = 1)
    (hyk : m / 2 + 1 ≤ y) (hylast : y + 1 < m) (hzk : m / 2 + 1 ≤ z) (hzm : z < m) :
    ∃ n, oddIter m n (y, z) = (m / 2 + 1, oddLandCol m y z) := by
  let mu := (m - 1 - y) + (z - (m / 2 + 1))
  have hmain : ∀ t y z, (m - 1 - y) + (z - (m / 2 + 1)) = t →
      m / 2 + 1 ≤ y → y + 1 < m → m / 2 + 1 ≤ z → z < m →
      ∃ n, oddIter m n (y, z) = (m / 2 + 1, oddLandCol m y z) := by
    intro t
    induction t with
    | zero =>
      intro y z ht hyk hylast hzk hzm
      omega
    | succ t ih =>
      intro y z ht hyk hylast hzk hzm
      by_cases hzk0 : z = m / 2 + 1
      · subst hzk0
        by_cases hy0 : y = m / 2 + 1
        · subst hy0
          refine ⟨2, ?_⟩
          have hland : oddLandCol m (m / 2 + 1) (m / 2 + 1) = m / 2 := by
            have : m - (m / 2 + 1) = m / 2 := by omega
            simp [oddLandCol, this]
          rw [hland]
          exact oddIter_kk m hm11
        · have hyk' : m / 2 + 2 ≤ y := by omega
          refine ⟨3, ?_⟩
          have hland : oddLandCol m y (m / 2 + 1) = m - y := by
            have : m / 2 + 1 ≤ y + 1 := by omega
            simp [oddLandCol, this]
          rw [hland]
          exact oddIter_yk m y hm11 hyk' hylast
      · by_cases hz1 : z = m / 2 + 2
        · subst hz1
          by_cases hy0 : y = m / 2 + 1
          · subst hy0
            refine ⟨5, ?_⟩
            have hland : oddLandCol m (m / 2 + 1) (m / 2 + 2) = m / 2 := by
              have hle : m / 2 + 2 ≤ m / 2 + 1 + 1 := by omega
              have : m - (m / 2 + 1) = m / 2 := by omega
              simp [oddLandCol, hle, this]
            rw [hland]
            exact oddIter_k_succ m hm11 hodd
          · have hyk' : m / 2 + 2 ≤ y := by omega
            refine ⟨6, ?_⟩
            have hland : oddLandCol m y (m / 2 + 2) = m - y := by
              have : m / 2 + 2 ≤ y + 1 := by omega
              simp [oddLandCol, this]
            rw [hland]
            exact oddIter_y_succ m y hm11 hodd hyk' hylast
        · have hz2 : m / 2 + 3 ≤ z := by omega
          have hblock := oddIter_high_block m y z hm11 hodd hyk hylast hz2 hzm
          by_cases hle : z ≤ y + 1
          · have hnext : oddIter m 3 (y, z) = (y, z - 1) := by simpa [hle] using hblock
            have hz' : m / 2 + 1 ≤ z - 1 := by omega
            have hzm' : z - 1 < m := by omega
            have ht' : (m - 1 - y) + ((z - 1) - (m / 2 + 1)) = t := by omega
            rcases ih y (z - 1) ht' hyk hylast hz' hzm' with ⟨n, hn⟩
            refine ⟨3 + n, ?_⟩
            have hland : oddLandCol m y (z - 1) = oddLandCol m y z := by
              unfold oddLandCol
              by_cases hprev : z - 1 ≤ y + 1
              · have : z ≤ y + 1 := by omega
                simp [this, hprev]
              · omega
            rw [oddIter_add, hnext, hn, hland]
          · have hnext : oddIter m 3 (y, z) = (y + 1, z) := by simpa [hle] using hblock
            have hy' : m / 2 + 1 ≤ y + 1 := by omega
            have hyl' : y + 1 + 1 < m := by omega
            have ht' : (m - 1 - (y + 1)) + (z - (m / 2 + 1)) = t := by omega
            rcases ih (y + 1) z ht' hy' hyl' hzk hzm with ⟨n, hn⟩
            refine ⟨3 + n, ?_⟩
            have hland : oddLandCol m (y + 1) z = oddLandCol m y z := by
              unfold oddLandCol
              have hnle : ¬ z ≤ y + 1 := hle
              by_cases hnextle : z ≤ y + 2
              · have hz : z = y + 2 := by omega
                subst hz
                simp
                omega
              · simp [hnle, hnextle]
            rw [oddIter_add, hnext, hn, hland]
  exact hmain mu y z rfl hyk hylast hzk hzm

end KnuthEx225
