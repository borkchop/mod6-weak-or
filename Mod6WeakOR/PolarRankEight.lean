import Mod6WeakOR.PolarRankGeneral

open Finset

namespace Mod6Statements.Design
open MultiParity
open RankLadder

/-! Polar rank at most 8. Five equations and the imbalance-9 gate give a
linear bound `N ≤ 8k + 10`, and the 32 label classes beat slope 8. -/

variable {N k : ℕ}

theorem polar_rank_eight_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 8) :
    N ≤ 8 * k + 10 := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have hsep := RankLadder.pinned_separator five_parity_spec (by decide) (degLE_polyEval Q)
    (fun a ha => by have := hr a ha; omega) hf hi
  omega

theorem polar_rank_eight_density_weakOR {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F)
    (hr : ∀ a, polyEval Q a = 1 → polarRank (degLE_polyEval Q) a ≤ 8) :
    1986 * N ≤ 15880 * k + 21835 := by
  obtain ⟨f, hf, hi⟩ := weakOR_pointSep h
  have hden := RankLadder.density_separator five_parity_spec (by decide) (degLE_polyEval Q)
    (fun a ha => by have := hr a ha; omega) hf hi
  have hc : classConst 5 = 1985 := by unfold classConst; norm_num
  rw [hc] at hden
  have hmul : 4 * (2 * k) + 9 + 2 = 8 * k + 11 := by ring
  rw [hmul] at hden
  have hexp : 1985 * (8 * k + 11) = 15880 * k + 21835 := by ring
  rwa [hexp] at hden

theorem polar_rank_eight_beats_eight : 15880 < 1986 * 8 := by norm_num

end Mod6Statements.Design
