import Mod6WeakOR.CubicDesign
import Mod6WeakOR.KernelAcid
import Mod6WeakOR.DerivativeBlockLower
import Mathlib.Data.Nat.Choose.Sum

/-!
# Universal design ceilings versus the Tardos–Barrington threshold

The translation bound `Design.weakOR_bound` applies to every binary
polynomial of degree at most `d` and every ternary partner of degree at
most `d`. The resulting ceiling is `d * (2^{d+1} + 1)`. The exact
Tardos–Barrington threshold obtained by restricting the ternary component
first is `(d+1) * (2^{d+1} - 1)`. For every `d ≥ 2` the design ceiling is
strictly smaller.

The dual form is equally uniform: whenever `N` exceeds the design ceiling,
every degree-`d` binary zero set carries a ternary design through degree
`2d`.
-/

open Finset
open Mod6Statements.Design

namespace Mod6Statements
namespace Wave24f

/-- Exact Tardos–Barrington threshold for modulus 6 after restricting the
ternary factor first: a degree-`d` weak representation is impossible for
every `N ≥ tbThreshold d`. -/
def tbThreshold (d : ℕ) : ℕ := (d + 1) * (2 ^ (d + 1) - 1)

/-- Universal design ceiling coming from `weakOR_bound`. -/
def designCeiling (d : ℕ) : ℕ := d * (2 ^ (d + 1) + 1)

lemma choose_pred_mul (d i : ℕ) :
    (d + 1 - i) * (d + 1).choose i = (d + 1) * d.choose i := by
  have h := Nat.choose_mul_succ_eq d i
  -- `d.choose i * (d+1) = (d+1).choose i * (d+1-i)`
  simpa [mul_comm] using h.symm

/-- Hockey/binomial identity used by the Tardos–Barrington sum. -/
lemma tb_sum_eq (d : ℕ) :
    ∑ i ∈ Icc 1 d, (d + 1 - i) * (d + 1).choose i = (d + 1) * (2 ^ d - 1) := by
  have hterm : ∀ i ∈ Icc 1 d,
      (d + 1 - i) * (d + 1).choose i = (d + 1) * d.choose i :=
    fun i _ => choose_pred_mul d i
  rw [sum_congr rfl hterm, ← mul_sum]
  have htot : ∑ i ∈ range (d + 1), d.choose i = 2 ^ d := Nat.sum_range_choose d
  have h0 : (0 : ℕ) ∈ range (d + 1) := mem_range.mpr (Nat.succ_pos d)
  have herase : (range (d + 1)).erase 0 = Icc 1 d := by
    ext i
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  have hsplit : ∑ i ∈ range (d + 1), d.choose i =
      (∑ i ∈ (range (d + 1)).erase 0, d.choose i) + d.choose 0 :=
    (sum_erase_add _ _ h0).symm
  rw [herase, Nat.choose_zero_right, htot] at hsplit
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hsum : ∑ i ∈ Icc 1 d, d.choose i = 2 ^ d - 1 := by omega
  rw [hsum]

lemma tbThreshold_eq_paper (d : ℕ) :
    tbThreshold d =
      (d + 1) + 2 * ∑ i ∈ Icc 1 d, (d + 1 - i) * (d + 1).choose i := by
  rw [tb_sum_eq]
  unfold tbThreshold
  have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have h2 : 1 ≤ 2 * 2 ^ d := by omega
  have hL : (d + 1) * (2 * 2 ^ d - 1) = (d + 1) * (2 ^ (d + 1) - 1) := by
    rw [hpow]
  rw [← hL]
  zify [hpos, h2]
  ring

lemma two_mul_add_two_le_pow {d : ℕ} (hd : 2 ≤ d) : 2 * d + 2 ≤ 2 ^ (d + 1) := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hpow : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ, mul_comm]
    rw [hpow]
    have : 2 * (d + 1) + 2 = (2 * d + 2) + 2 := by ring
    omega

lemma designCeiling_lt_tbThreshold {d : ℕ} (hd : 2 ≤ d) :
    designCeiling d < tbThreshold d := by
  have hpow : 2 ≤ 2 ^ (d + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hbound : 2 * d + 2 ≤ 2 ^ (d + 1) := two_mul_add_two_le_pow hd
  have hgap : 0 < 2 ^ (d + 1) - (2 * d + 1) := by omega
  have heq : designCeiling d + (2 ^ (d + 1) - (2 * d + 1)) = tbThreshold d := by
    unfold designCeiling tbThreshold
    have h1 : 1 ≤ 2 ^ (d + 1) := by omega
    have h2 : 2 * d + 1 ≤ 2 ^ (d + 1) := by omega
    zify [h1, h2]
    ring
  omega

/-- Universal weak-OR ceiling: every degree-`d` pair satisfies
`N ≤ d * (2^{d+1} + 1)`. -/
theorem weakOR_design_ceiling {N d : ℕ}
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N ≤ designCeiling d := by
  have hbound := weakOR_bound (r := d) (k := d) h
  unfold designCeiling
  have heq : 2 ^ (d + 1) * d + d = d * (2 ^ (d + 1) + 1) := by ring
  omega

/-- The design ceiling beats the Tardos–Barrington threshold for every
degree at least 2. -/
theorem weakOR_lt_tbThreshold {N d : ℕ} (hd : 2 ≤ d)
    (Q : Poly (ZMod 2) (Fin N) d) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N < tbThreshold d :=
  (weakOR_design_ceiling Q F h).trans_lt (designCeiling_lt_tbThreshold hd)

/-- Universal dual: past the design ceiling, every degree-`d` binary zero
set supports a ternary design through degree `2d`. -/
theorem universal_dual {N d : ℕ}
    (Q : Poly (ZMod 2) (Fin N) d)
    (hN : designCeiling d < N) :
    HasDesign (zeros Q univ) (origin Q univ) (2 * d) := by
  apply face_design
  have hceil : d * (2 ^ (d + 1) + 1) < N := hN
  have heq : 2 ^ d * (2 * d) + d = d * (2 ^ (d + 1) + 1) := by
    rw [pow_succ]
    ring
  have : 2 ^ d * (2 * d) + d < (univ : Finset (Fin N)).card := by
    simpa [heq] using hceil
  exact this

/-- Quadratic strengthening: a degree-2 binary factor forces ternary
separator degree at least `N/3`, hence `N/3 ≤ 2d`. -/
theorem quadratic_partner_ceiling {N d : ℕ}
    (Q : Poly (ZMod 2) (Fin N) 2) (F : Poly (ZMod 3) (Fin N) d)
    (h : WeakORPair Q F) : N / 3 ≤ 2 * d := by
  let g : Point N → ZMod 3 := fun x => eval F (quadSupport x)
  have hg : g ∈ low N d := eval_low F
  have hc : (1 : Point N → ZMod 3) ∈ low N (d + d) :=
    Submodule.subset_span ⟨∅, by simp, fun _ _ _ => rfl⟩
  have hp := (low N (d + d)).sub_mem hc (product hg hg)
  have hi : Isolates univ (polyEval Q) (1 - g * g) := by
    refine ⟨polyEval_zero Q, ?_, ?_⟩
    · simp [g, quadSupport, eval, F.coeff_eq_zero ∅ (Or.inl rfl)]
    intro x _ hx hq
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have hn : (quadSupport x).Nonempty := ⟨i, by simpa [quadSupport] using hi⟩
    have hfx : g x ≠ 0 := fun he => h _ hn ⟨hq, he⟩
    exact (by decide : ∀ c : ZMod 3, c ≠ 0 → 1 - c * c = 0) _ hfx
  have hqiso : Isolates univ (quadEval Q) (1 - g * g) := by
    refine ⟨?_, hi.value, ?_⟩
    · simpa [quadEval_eq_polyEval] using hi.origin
    · intro x hxU hx hq
      exact hi.vanishes x hxU hx (by simpa [quadEval_eq_polyEval] using hq)
  have hsep := quadratic_separator (q := Q) (k := d + d) hp hqiso
  simpa [two_mul] using hsep

end Wave24f
end Mod6Statements
