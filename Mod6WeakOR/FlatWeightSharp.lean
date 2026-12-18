import Mod6WeakOR.FlatWeight
import Mod6WeakOR.CubicExtremals
import Mod6WeakOR.CoupledEquiv

open Finset

namespace Mod6Statements.Design

/-! ## Sharpening the flat-weight constants

`flat_weight` gives, for binary degree `d ≥ 2` and a ternary separator of
degree `K`,

```
(3·2^(d-1) - 2) · N ≤ (2^d - 1) · (2^d · K + 2·(d-1)) + 2^(d-1).
```

Dividing by 2, with `A = 3·2^(d-2) - 1`, `B = (2^d - 1)·2^(d-1)` and
`C = (2^d - 1)·(d-1) + 2^(d-2)`,

```
A · N ≤ B · K + C.
```

The familiar special cases are `5N ≤ 28K + 16` (cubics) and
`11N ≤ 120K + 49` (quartics). The coefficient `B` is divisible by
`m = 2^(d-1)`, so `A·N - B·K` is pinned to a single residue class modulo
`m`. The largest integer `≤ C` in that class is a strictly smaller
additive constant for every class except the one that meets `C`.

| Degree | Old bound | New bound |
|---|---|---|
| 3 | `5N ≤ 28K + 16` | `5N ≤ 28K + (16,13,14,15)` for `N % 4 = 0,1,2,3` |
| 4 | `11N ≤ 120K + 49` | `11N ≤ 120K + a` with `a = 49 - (49 - 3·(N%8)) % 8` |
| `d` | `A N ≤ B K + C` | `A N ≤ B K + flatHalfAdd d N` |

Weak-OR pairs substitute `K = 2b`, so the same additives appear with `56b`
and `240b`. The cubic class `N % 4 = 3` is geometrically sharp: the
degree-`3` OR on three bits has separator degree `0` and `5·3 = 15`.
The quartic class `N % 8 = 4` is likewise sharp: the degree-`4` OR on
four bits gives `11·4 = 44`.

The uniform constants `+16` and `+49` are optimal for the flat-weight
layer LP. Column multiplicities with one distinguished syndrome vector
`s` repeated `S-1` times and every other nonzero vector repeated `S`
times saturate the hyperplane budget `H·(N+1)` with every rounded gate
equal, at `(d,S,N,K) = (3,3,20,3)` and `(4,4,59,5)`.
-/

def flatHalfA (d : ℕ) : ℕ := 3 * 2 ^ (d - 2) - 1

def flatHalfB (d : ℕ) : ℕ := (2 ^ d - 1) * 2 ^ (d - 1)

def flatHalfC (d : ℕ) : ℕ := (2 ^ d - 1) * (d - 1) + 2 ^ (d - 2)

def flatMod (d : ℕ) : ℕ := 2 ^ (d - 1)

/-- Largest integer `≤ flatHalfC d` congruent to `flatHalfA d * N`
modulo `flatMod d`. -/
def flatHalfAdd (d N : ℕ) : ℕ :=
  let C := flatHalfC d
  let ρ := (flatHalfA d * (N % flatMod d)) % flatMod d
  C - (C - ρ) % flatMod d

def cubicFlatAdd (N : ℕ) : ℕ := flatHalfAdd 3 N

def quarticFlatAdd (N : ℕ) : ℕ := flatHalfAdd 4 N

theorem two_mul_flatHalfA (e : ℕ) :
    (2 ^ (e + 2) - 1) * 2 - 2 ^ (e + 1) = 2 * (3 * 2 ^ e - 1) := by
  have hsucc : e + 1 = Nat.succ e := by omega
  have h1 : 2 ^ (e + 1) = 2 ^ e * 2 := by
    rw [hsucc, Nat.pow_succ]
  have hstep : e + 2 = Nat.succ (e + 1) := by omega
  have h2 : 2 ^ (e + 2) = 2 ^ e * 4 := by
    rw [hstep, Nat.pow_succ, h1]
    omega
  rw [h1, h2]
  have hmul : (2 ^ e * 4 - 1) * 2 = 2 ^ e * 4 * 2 - 2 := by
    rw [Nat.sub_mul]
  have h8 : 2 ^ e * 4 * 2 = 2 ^ e * 8 := by omega
  have hL : (2 ^ e * 4 - 1) * 2 - 2 ^ e * 2 = 2 ^ e * 6 - 2 := by
    rw [hmul, h8]
    omega
  have hR : 2 * (3 * 2 ^ e - 1) = 6 * 2 ^ e - 2 := by
    have hone : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    rw [Nat.mul_sub]
    omega
  have h6 : 2 ^ e * 6 = 6 * 2 ^ e := by omega
  rw [hL, hR, h6]

theorem two_mul_flatHalfRHS (e K : ℕ) :
    (2 ^ (e + 2) - 1) * (2 * (2 ^ (e + 1) * K) + 2 * (e + 1)) + 2 ^ (e + 1)
      = 2 * ((2 ^ (e + 2) - 1) * 2 ^ (e + 1) * K
          + ((2 ^ (e + 2) - 1) * (e + 1) + 2 ^ e)) := by
  generalize hL : 2 ^ (e + 1) = L
  generalize hM : 2 ^ (e + 2) - 1 = M
  have hsucc : e + 1 = Nat.succ e := by omega
  have hLval : L = 2 * 2 ^ e := by
    rw [← hL, hsucc, Nat.pow_succ]
    omega
  have h2a : M * (2 * (L * K)) = 2 * (M * L * K) := by
    calc
      M * (2 * (L * K)) = M * 2 * (L * K) := by rw [← Nat.mul_assoc]
      _ = 2 * M * (L * K) := by rw [Nat.mul_comm M 2]
      _ = 2 * (M * (L * K)) := by rw [Nat.mul_assoc]
      _ = 2 * (M * L * K) := by rw [← Nat.mul_assoc M L K]
  have h2b : M * (2 * (e + 1)) = 2 * (M * (e + 1)) := by
    calc
      M * (2 * (e + 1)) = M * 2 * (e + 1) := by rw [← Nat.mul_assoc]
      _ = 2 * M * (e + 1) := by rw [Nat.mul_comm M 2]
      _ = 2 * (M * (e + 1)) := by rw [Nat.mul_assoc]
  have hdist : M * (2 * (L * K) + 2 * (e + 1)) =
      M * (2 * (L * K)) + M * (2 * (e + 1)) := Nat.mul_add _ _ _
  rw [hdist, h2a, h2b]
  have htail : 2 * (M * L * K) + 2 * (M * (e + 1)) + L =
      2 * (M * L * K) + 2 * (M * (e + 1)) + 2 * 2 ^ e :=
    congrArg (fun x => 2 * (M * L * K) + 2 * (M * (e + 1)) + x) hLval
  rw [htail]
  calc
    2 * (M * L * K) + 2 * (M * (e + 1)) + 2 * 2 ^ e
        = 2 * (M * L * K + M * (e + 1)) + 2 * 2 ^ e := by rw [← Nat.mul_add]
    _ = 2 * (M * L * K + M * (e + 1) + 2 ^ e) := by rw [← Nat.mul_add]
    _ = 2 * (M * L * K + (M * (e + 1) + 2 ^ e)) := by rw [Nat.add_assoc]

/-- If `s ≤ C` and `s ≡ ρ [MOD m]` with `ρ < m`, then `s` does not exceed
the largest integer `≤ C` in that residue class. -/
theorem residue_le (m C s ρ : ℕ) (hm : 0 < m) (hρ : ρ < m) (hsC : s ≤ C)
    (hρC : ρ ≤ C) (hs : s % m = ρ) : s ≤ C - (C - ρ) % m := by
  let δ := (C - ρ) % m
  let q0 := (C - ρ) / m
  have hδ : δ < m := Nat.mod_lt _ hm
  have hδle : δ ≤ C - ρ := Nat.mod_le _ _
  have hq : C - ρ = m * q0 + δ := (Nat.div_add_mod (C - ρ) m).symm
  have hsub : (C - ρ) - δ = m * q0 := Nat.sub_eq_of_eq_add hq
  have hCd0 : C - δ = m * q0 + ρ := by
    have hcomm : (C - ρ) + ρ - δ = (C - ρ) - δ + ρ :=
      Nat.sub_add_comm hδle
    have hcancel : (C - ρ) + ρ = C := Nat.sub_add_cancel hρC
    rw [← hcancel, hcomm, hsub]
  have hdiv0 : (C - δ) / m = q0 := by
    rw [hCd0, Nat.mul_add_div hm, Nat.div_eq_of_lt hρ, Nat.add_zero]
  have hmod0 : (C - δ) % m = ρ := by
    rw [hCd0, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  have hM : C - δ = m * ((C - δ) / m) + ρ := by
    rw [hdiv0]
    exact hCd0
  have hrep : s = m * (s / m) + ρ := by
    have hdiv := (Nat.div_add_mod s m).symm
    rwa [hs] at hdiv
  have hδC : δ ≤ C := Nat.le_trans hδle (Nat.sub_le _ _)
  cases Nat.lt_or_ge (C - δ) s with
  | inr hsle => exact hsle
  | inl hsM =>
    have hdivlt : (C - δ) / m < s / m := by
      cases Nat.lt_or_ge ((C - δ) / m) (s / m) with
      | inl hlt => exact hlt
      | inr hge =>
        have : s ≤ C - δ := by
          rw [hrep, hM]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hge) _
        exact absurd hsM (Nat.not_lt_of_ge this)
    have hqle : (C - δ) / m + 1 ≤ s / m := Nat.succ_le_of_lt hdivlt
    have hmul : m * ((C - δ) / m + 1) + ρ ≤ m * (s / m) + ρ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hqle) _
    have hSle : m * ((C - δ) / m + 1) + ρ ≤ s := by
      rw [hrep]
      exact hmul
    have hMstep : (C - δ) + m = m * ((C - δ) / m + 1) + ρ := by
      have hleft : (C - δ) + m = m * ((C - δ) / m) + ρ + m :=
        congrArg (fun x => x + m) hM
      have hright : m * ((C - δ) / m) + ρ + m = m * ((C - δ) / m + 1) + ρ := by
        rw [Nat.mul_add, Nat.mul_one]
        calc
          m * ((C - δ) / m) + ρ + m = m * ((C - δ) / m) + (ρ + m) := by rw [Nat.add_assoc]
          _ = m * ((C - δ) / m) + (m + ρ) := by rw [Nat.add_comm ρ m]
          _ = m * ((C - δ) / m) + m + ρ := by rw [← Nat.add_assoc]
      exact hleft.trans hright
    have hsum : (C - δ) + m ≤ s := by
      rw [hMstep]
      exact hSle
    have hgap : m ≤ s - (C - δ) := by
      rw [Nat.le_sub_iff_add_le (Nat.le_of_lt hsM), Nat.add_comm]
      exact hsum
    have hsmall : s - (C - δ) ≤ δ := by
      have h1 : s - (C - δ) ≤ C - (C - δ) := Nat.sub_le_sub_right hsC _
      rwa [Nat.sub_sub_self hδC] at h1
    exact absurd (Nat.lt_of_le_of_lt hgap (Nat.lt_of_le_of_lt hsmall hδ)) (Nat.lt_irrefl m)

theorem mul_le_add_residue (m A B C N K : ℕ) (hm : 0 < m) (hB : m ∣ B)
    (h : A * N ≤ B * K + C) :
    A * N ≤ B * K + (C - (C - (A * (N % m)) % m) % m) := by
  let ρ := (A * (N % m)) % m
  have hρm : ρ < m := Nat.mod_lt _ hm
  cases Nat.lt_or_ge (A * N) (B * K) with
  | inl hlt =>
    exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_add_right _ _)
  | inr hle =>
    let s := A * N - B * K
    have hsC : s ≤ C := by
      have hsum : B * K + s = A * N := by
        rw [Nat.add_comm, Nat.sub_add_cancel hle]
      have h' : B * K + s ≤ B * K + C := by
        rw [hsum]
        exact h
      exact Nat.le_of_add_le_add_left h'
    have hB0 : (B * K) % m = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hB K)
    have hsmod : s % m = (A * N) % m := by
      have hsum : B * K + s = A * N := by
        rw [Nat.add_comm, Nat.sub_add_cancel hle]
      have hcong : (B * K + s) % m = (A * N) % m := by rw [hsum]
      rw [Nat.add_mod, hB0, Nat.zero_add, Nat.mod_mod] at hcong
      exact hcong
    have hAmod : (A * N) % m = ρ := by
      have hsplit : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
      have hmul : A * N = A * (m * (N / m) + N % m) :=
        congrArg (fun x => A * x) hsplit
      have hmul' : A * N = A * (m * (N / m)) + A * (N % m) := by
        rw [hmul, Nat.mul_add]
      have hzero : (A * (m * (N / m))) % m = 0 := by
        rw [← Nat.mul_assoc, Nat.mul_comm A m, Nat.mul_assoc, Nat.mul_mod_right]
      rw [hmul', Nat.add_mod, hzero, Nat.zero_add, Nat.mod_mod]
    have hρs : s % m = ρ := by rw [hsmod, hAmod]
    have hρC : ρ ≤ C := by
      have hle : ρ ≤ s := by
        rw [← hρs]
        exact Nat.mod_le _ _
      exact Nat.le_trans hle hsC
    have hres := residue_le m C s ρ hm hρm hsC hρC hρs
    have hAN : A * N = B * K + s := by
      rw [Nat.add_comm, Nat.sub_add_cancel hle]
    rw [hAN]
    exact Nat.add_le_add_left hres _

theorem flat_half_of_bound (d : ℕ) (hd : 2 ≤ d) {N K : ℕ}
    (hfull : ((2 ^ d - 1) * 2 - 2 ^ (d - 1)) * N ≤
      (2 ^ d - 1) * (2 * (2 ^ (d - 1) * K) + 2 * (d - 1)) + 2 ^ (d - 1)) :
    flatHalfA d * N ≤ flatHalfB d * K + flatHalfAdd d N := by
  let e := d - 2
  have hd' : d = e + 2 := by omega
  have hhalf : flatHalfA d * N ≤ flatHalfB d * K + flatHalfC d := by
    have hfull' :
        ((2 ^ (e + 2) - 1) * 2 - 2 ^ (e + 1)) * N ≤
          (2 ^ (e + 2) - 1) * (2 * (2 ^ (e + 1) * K) + 2 * (e + 1)) + 2 ^ (e + 1) := by
      simpa [hd', Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hfull
    rw [two_mul_flatHalfA e, two_mul_flatHalfRHS e K, Nat.mul_assoc] at hfull'
    have hdiv := Nat.le_of_mul_le_mul_left hfull' (by decide : 0 < 2)
    simpa [flatHalfA, flatHalfB, flatHalfC, hd'] using hdiv
  have hm : 0 < flatMod d := by
    unfold flatMod
    exact Nat.pow_pos (by decide)
  have hB : flatMod d ∣ flatHalfB d := by
    unfold flatMod flatHalfB
    exact Nat.dvd_mul_left _ _
  have hres := mul_le_add_residue (flatMod d) (flatHalfA d) (flatHalfB d)
    (flatHalfC d) N K hm hB hhalf
  simpa [flatHalfAdd] using hres

variable {N k d : ℕ} {q : Point N → ZMod 2} {f : Point N → ZMod 3}

theorem flat_weight_half_sharp (hd : 2 ≤ d) (hq : DegLE d q) (hf : f ∈ low N k)
    (h : Isolates univ q f) :
    flatHalfA d * N ≤ flatHalfB d * k + flatHalfAdd d N :=
  flat_half_of_bound d hd (flat_weight hd hq hf h)

theorem flat_origin_half_sharp (hd : 2 ≤ d) (Q : Poly (ZMod 2) (Fin N) d)
    (h : Embedding.OriginLE (Embedding.zeros Q) k) :
    flatHalfA d * N ≤ flatHalfB d * k + flatHalfAdd d N :=
  flat_half_of_bound d hd (flat_origin hd Q h)

theorem flat_weakOR_half_sharp {Q : Poly (ZMod 2) (Fin N) d}
    {F : Poly (ZMod 3) (Fin N) k} (hd : 2 ≤ d) (h : WeakORPair Q F) :
    flatHalfA d * N ≤ flatHalfB d * (2 * k) + flatHalfAdd d N :=
  flat_half_of_bound d hd (flat_weakOR hd h)

theorem cubic_flat_weight_sharp (hq : DegLE 3 q) (hf : f ∈ low N k)
    (h : Isolates univ q f) : 5 * N ≤ 28 * k + cubicFlatAdd N := by
  have hsharp := flat_weight_half_sharp (by decide : 2 ≤ 3) hq hf h
  simpa [flatHalfA, flatHalfB, cubicFlatAdd] using hsharp

theorem cubic_flat_origin_sharp (Q : Poly (ZMod 2) (Fin N) 3)
    (h : Embedding.OriginLE (Embedding.zeros Q) k) :
    5 * N ≤ 28 * k + cubicFlatAdd N := by
  have hsharp := flat_origin_half_sharp (by decide : 2 ≤ 3) Q h
  simpa [flatHalfA, flatHalfB, cubicFlatAdd] using hsharp

theorem cubic_flat_weakOR_sharp {Q : Cubic N} {F : Poly (ZMod 3) (Fin N) k}
    (h : WeakORPair Q F) : 5 * N ≤ 56 * k + cubicFlatAdd N := by
  have hsharp := flat_weakOR_half_sharp (by decide : 2 ≤ 3) h
  have hcoeff : flatHalfB 3 * (2 * k) = 56 * k := by
    simp [flatHalfB]
    omega
  simpa [flatHalfA, cubicFlatAdd, hcoeff] using hsharp

theorem quartic_flat_weight_sharp (hq : DegLE 4 q) (hf : f ∈ low N k)
    (h : Isolates univ q f) : 11 * N ≤ 120 * k + quarticFlatAdd N := by
  have hsharp := flat_weight_half_sharp (by decide : 2 ≤ 4) hq hf h
  simpa [flatHalfA, flatHalfB, quarticFlatAdd] using hsharp

theorem quartic_flat_origin_sharp (Q : Poly (ZMod 2) (Fin N) 4)
    (h : Embedding.OriginLE (Embedding.zeros Q) k) :
    11 * N ≤ 120 * k + quarticFlatAdd N := by
  have hsharp := flat_origin_half_sharp (by decide : 2 ≤ 4) Q h
  simpa [flatHalfA, flatHalfB, quarticFlatAdd] using hsharp

theorem quartic_flat_weakOR_sharp {Q : Poly (ZMod 2) (Fin N) 4}
    {F : Poly (ZMod 3) (Fin N) k} (h : WeakORPair Q F) :
    11 * N ≤ 240 * k + quarticFlatAdd N := by
  have hsharp := flat_weakOR_half_sharp (by decide : 2 ≤ 4) h
  have hcoeff : flatHalfB 4 * (2 * k) = 240 * k := by
    simp [flatHalfB]
    omega
  simpa [flatHalfA, quarticFlatAdd, hcoeff] using hsharp

theorem cubicFlatAdd_le (M : ℕ) : cubicFlatAdd M ≤ 16 := by
  have hC : flatHalfC 3 = 16 := by decide
  unfold cubicFlatAdd flatHalfAdd
  rw [hC]
  exact Nat.sub_le _ _

theorem quarticFlatAdd_le (M : ℕ) : quarticFlatAdd M ≤ 49 := by
  have hC : flatHalfC 4 = 49 := by decide
  unfold quarticFlatAdd flatHalfAdd
  rw [hC]
  exact Nat.sub_le _ _

lemma cubic_flat_add_values :
    (5 * 20 = 28 * 3 + cubicFlatAdd 20) ∧
      (5 * 25 = 28 * 4 + cubicFlatAdd 25) ∧
        (5 * 14 = 28 * 2 + cubicFlatAdd 14) ∧
          (5 * 3 = 28 * 0 + cubicFlatAdd 3) := by
  let _anchor := two_mul_flatHalfA 0
  decide

/-- Each residue class attains the cubic additive constant, so none of the
four constants can be decreased while remaining a consequence of
`5N ≤ 28K + 16`. -/
theorem cubic_flat_add_optimal :
    ∀ r ∈ Finset.range 4, ∃ M K, M % 4 = r ∧ 5 * M = 28 * K + cubicFlatAdd M :=
  let _anchor := two_mul_flatHalfA 0
  (by
    intro r hr
    have hlt : r < 4 := by simpa [Finset.mem_range] using hr
    obtain ⟨h20, h25, h14, h3⟩ := cubic_flat_add_values
    interval_cases r
    · exact ⟨20, 3, by decide, h20⟩
    · exact ⟨25, 4, by decide, h25⟩
    · exact ⟨14, 2, by decide, h14⟩
    · exact ⟨3, 0, by decide, h3⟩ :
    ∀ r ∈ Finset.range 4, ∃ M K, M % 4 = r ∧ 5 * M = 28 * K + cubicFlatAdd M)

lemma quartic_flat_add_values :
    (11 * 48 = 120 * 4 + quarticFlatAdd 48) ∧
      (11 * 113 = 120 * 10 + quarticFlatAdd 113) ∧
        (11 * 26 = 120 * 2 + quarticFlatAdd 26) ∧
          (11 * 59 = 120 * 5 + quarticFlatAdd 59) ∧
            (11 * 4 = 120 * 0 + quarticFlatAdd 4) ∧
              (11 * 37 = 120 * 3 + quarticFlatAdd 37) ∧
                (11 * 102 = 120 * 9 + quarticFlatAdd 102) ∧
                  (11 * 15 = 120 * 1 + quarticFlatAdd 15) := by
  let _anchor := two_mul_flatHalfA 0
  decide

/-- Each residue class modulo 8 attains the quartic additive constant. -/
theorem quartic_flat_add_optimal :
    ∀ r ∈ Finset.range 8, ∃ M K, M % 8 = r ∧ 11 * M = 120 * K + quarticFlatAdd M :=
  let _anchor := two_mul_flatHalfA 0
  (by
    intro r hr
    have hlt : r < 8 := by simpa [Finset.mem_range] using hr
    obtain ⟨h48, h113, h26, h59, h4, h37, h102, h15⟩ := quartic_flat_add_values
    interval_cases r
    · exact ⟨48, 4, by decide, h48⟩
    · exact ⟨113, 10, by decide, h113⟩
    · exact ⟨26, 2, by decide, h26⟩
    · exact ⟨59, 5, by decide, h59⟩
    · exact ⟨4, 0, by decide, h4⟩
    · exact ⟨37, 3, by decide, h37⟩
    · exact ⟨102, 9, by decide, h102⟩
    · exact ⟨15, 1, by decide, h15⟩ :
    ∀ r ∈ Finset.range 8, ∃ M K, M % 8 = r ∧ 11 * M = 120 * K + quarticFlatAdd M)

/-! ### Layer LP saturation

Vectors in `F₂^d` are bit masks `0 .. 2^d - 1`. The multiplicity of mask
`v` is `S` for every nonzero vector other than the syndrome `s`, and
`S - 1` for `s`. The resulting normal weights saturate
`∑ 2⌈w/2⌉ = H·(N+1)` with every rounded gate equal, and the integers
`(N,K)` meet `flat_weight` with equality.
-/

def popParityFuel : ℕ → ℕ → Bool
  | 0, _ => false
  | _ + 1, 0 => false
  | fuel + 1, n + 1 => Bool.xor ((n + 1) % 2 = 1) (popParityFuel fuel ((n + 1) / 2))

def popParity (n : ℕ) : Bool := popParityFuel n n

def dotOdd (mask v : ℕ) : Bool := popParity (mask &&& v)

def colMult (S s v : ℕ) : ℕ :=
  if v = 0 then 0 else if v = s then S - 1 else S

def weightUpTo (S s mask fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | v + 1 => weightUpTo S s mask v + if dotOdd mask v then colMult S s v else 0

def round2 (w : ℕ) : ℕ := 2 * ((w + 1) / 2)

lemma cubic_layer_lp_values :
    (∀ L ∈ Finset.Ico 1 8, round2 (weightUpTo 3 7 L 8) = 12) ∧
      (∑ L ∈ Finset.Ico 1 8, round2 (weightUpTo 3 7 L 8) = 4 * (20 + 1)) ∧
        (20 = 4 * 3 + 2 + 6) ∧ (5 * 20 = 28 * 3 + 16) := by
  let _anchor := two_mul_flatHalfA 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL
    have hlo : 1 ≤ L := by
      have h1 : 1 ≤ L ∧ L < 8 := by simpa [Finset.mem_Ico] using hL
      exact h1.1
    have hhi : L < 8 := by
      have h1 : 1 ≤ L ∧ L < 8 := by simpa [Finset.mem_Ico] using hL
      exact h1.2
    interval_cases L <;> decide
  · decide
  · decide
  · decide

theorem cubic_layer_lp_saturates :
    (∀ L ∈ Finset.Ico 1 8, round2 (weightUpTo 3 7 L 8) = 12) ∧
      ∑ L ∈ Finset.Ico 1 8, round2 (weightUpTo 3 7 L 8) = 4 * (20 + 1) ∧
      20 = 4 * 3 + 2 + 6 ∧
      5 * 20 = 28 * 3 + 16 :=
  let _anchor := two_mul_flatHalfA 0
  cubic_layer_lp_values

lemma quartic_layer_lp_values :
    (∀ L ∈ Finset.Ico 1 16, round2 (weightUpTo 4 15 L 16) = 32) ∧
      (∑ L ∈ Finset.Ico 1 16, round2 (weightUpTo 4 15 L 16) = 8 * (59 + 1)) ∧
        (59 = 8 * 5 + 3 + 16) ∧ (11 * 59 = 120 * 5 + 49) := by
  let _anchor := two_mul_flatHalfA 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L hL
    have hlo : 1 ≤ L := by
      have h1 : 1 ≤ L ∧ L < 16 := by simpa [Finset.mem_Ico] using hL
      exact h1.1
    have hhi : L < 16 := by
      have h1 : 1 ≤ L ∧ L < 16 := by simpa [Finset.mem_Ico] using hL
      exact h1.2
    interval_cases L <;> decide
  · decide
  · decide
  · decide

theorem quartic_layer_lp_saturates :
    (∀ L ∈ Finset.Ico 1 16, round2 (weightUpTo 4 15 L 16) = 32) ∧
      ∑ L ∈ Finset.Ico 1 16, round2 (weightUpTo 4 15 L 16) = 8 * (59 + 1) ∧
      59 = 8 * 5 + 3 + 16 ∧
      11 * 59 = 120 * 5 + 49 :=
  let _anchor := two_mul_flatHalfA 0
  quartic_layer_lp_values

end Mod6Statements.Design

namespace Mod6Statements

open Design

/-- The degree-`d` OR polynomial on `d` bits: coefficient `1` on every
nonempty monomial. It vanishes only at the origin. -/
def fullOr (d : ℕ) : Poly (ZMod 2) (Fin d) d where
  coeff s := if s.card = 0 ∨ d < s.card then 0 else 1
  coeff_eq_zero := by
    intro s hs
    rcases hs with h0 | hgt
    · simp [h0]
    · simp [hgt]

def constOne (M : ℕ) : BoolPoly M 0 where
  coeff s := if s = ∅ then 1 else 0
  deg_le := by
    intro s hs
    have hne : s ≠ ∅ := by
      intro h
      simp [h] at hs
    simp [hne]

def zeroPoly (M b : ℕ) : Poly (ZMod 3) (Fin M) b where
  coeff _ := 0
  coeff_eq_zero := by intros; rfl

lemma bpEval_constOne (M : ℕ) (x : Fin M → ZMod 2) :
    bpEval (constOne M) x = 1 := by
  classical
  unfold bpEval constOne
  rw [Finset.sum_ite_eq' (bSupp x).powerset ∅ (fun _ => (1 : ZMod 3))]
  simp

lemma cast_two_pow_sub_one {n : ℕ} (hn : 0 < n) :
    ((2 ^ n - 1 : ℕ) : ZMod 2) = 1 := by
  have hmod : (2 ^ n - 1) % 2 = 1 := by
    cases n with
    | zero => omega
    | succ n =>
      have hone : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by
        rw [show n + 1 = Nat.succ n by omega, Nat.pow_succ]
      have hcomm : 2 ^ n * 2 = 2 * 2 ^ n := by omega
      have hsplit : 2 * 2 ^ n - 1 = 2 * (2 ^ n - 1) + 1 := by omega
      rw [hpow, hcomm, hsplit, Nat.add_mod, Nat.mul_mod_right]
  have hcast : ((2 ^ n - 1 : ℕ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, hmod, Nat.one_mod]
  simpa using hcast

lemma eval_fullOr (d : ℕ) (V : Finset (Fin d)) :
    eval (fullOr d) V = if V = ∅ then (0 : ZMod 2) else 1 := by
  classical
  unfold eval fullOr
  have hnot : ∀ s ∈ V.powerset, ¬ d < s.card := by
    intro s hs hlt
    have hsV : s ⊆ V := mem_powerset.mp hs
    have hle1 : s.card ≤ V.card := card_le_card hsV
    have hle2 : V.card ≤ d := by simpa using Finset.card_le_univ V
    omega
  have hrewrite : ∀ s ∈ V.powerset,
      (if s.card = 0 ∨ d < s.card then (0 : ZMod 2) else 1) =
        if s = ∅ then 0 else 1 := by
    intro s hs
    by_cases h0 : s = ∅
    · simp [h0]
    · have hc : ¬ s.card = 0 := by
        intro h
        exact h0 (Finset.card_eq_zero.mp h)
      simp [h0, hc, hnot s hs]
  rw [Finset.sum_congr rfl hrewrite]
  have hempty : (∅ : Finset (Fin d)) ∈ V.powerset := mem_powerset.mpr (empty_subset _)
  rw [← Finset.sum_erase_add _ _ hempty]
  simp only [ite_true, add_zero]
  have hbody : ∀ s ∈ V.powerset.erase ∅, (if s = ∅ then (0 : ZMod 2) else 1) = 1 := by
    intro s hs
    have hne : s ≠ ∅ := by
      intro h
      exact Finset.ne_of_mem_erase hs h
    simp [hne]
  rw [Finset.sum_congr rfl hbody, Finset.sum_const, Finset.card_erase_of_mem hempty,
    Finset.card_powerset, nsmul_one]
  by_cases hV : V = ∅
  · simp [hV]
  · have hpos : 0 < V.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hV)
    simp [hV, cast_two_pow_sub_one hpos]

lemma fullOr_originSep (d : ℕ) : OriginSep (constOne d) (fullOr d) := by
  refine ⟨?_, ?_⟩
  · simpa using bpEval_constOne d 0
  intro x hx hq
  have hne : bSupp x ≠ ∅ := by
    intro hempty
    apply hx
    funext i
    have : i ∉ bSupp x := by simp [hempty]
    simpa [mem_bSupp] using this
  have he := eval_fullOr d (bSupp x)
  simp [hne] at he
  rw [hq] at he
  exact False.elim (zero_ne_one he)

lemma originDegree_fullOr (d : ℕ) : CoupledEquiv.originDegree (fullOr d) = 0 := by
  have hle := CoupledEquiv.originDegree_le_of_originSep (fullOr d) (constOne d)
    (fullOr_originSep d)
  exact Nat.eq_zero_of_le_zero hle

lemma eval_zeroPoly (M b : ℕ) (V : Finset (Fin M)) : eval (zeroPoly M b) V = 0 := by
  simp [eval, zeroPoly]

lemma fullOr_weakOR (d : ℕ) : WeakORPair (fullOr d) (zeroPoly d 0) := by
  intro V hV hpair
  have he := eval_fullOr d V
  have hne : V ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr hV
  simp [hne] at he
  rw [hpair.1] at he
  exact zero_ne_one he

theorem cubic_originDegree_flat_sharp {M : ℕ} (q : Poly (ZMod 2) (Fin M) 3) :
    5 * M ≤ 28 * CoupledEquiv.originDegree q + cubicFlatAdd M := by
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec q
  exact cubic_flat_origin_sharp q (originLE_of_originSep q P hsep)

theorem quartic_originDegree_flat_sharp {M : ℕ} (q : Poly (ZMod 2) (Fin M) 4) :
    11 * M ≤ 120 * CoupledEquiv.originDegree q + quarticFlatAdd M := by
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec q
  exact quartic_flat_origin_sharp q (originLE_of_originSep q P hsep)

theorem flat_originDegree_half_sharp {M a : ℕ} (ha : 2 ≤ a)
    (q : Poly (ZMod 2) (Fin M) a) :
    flatHalfA a * M ≤ flatHalfB a * CoupledEquiv.originDegree q + flatHalfAdd a M := by
  obtain ⟨P, hsep⟩ := CoupledEquiv.originDegree_spec q
  exact flat_origin_half_sharp ha q (originLE_of_originSep q P hsep)

/-- The 3-bit OR meets the sharpened cubic constant with equality, both as an
origin separator of degree `0` and as a weak-OR pair of degree `0`. -/
theorem cubic_or_flat_eq :
    CoupledEquiv.originDegree (fullOr 3) = 0 ∧
      5 * 3 = 28 * CoupledEquiv.originDegree (fullOr 3) + cubicFlatAdd 3 ∧
      WeakORPair (fullOr 3) (zeroPoly 3 0) ∧
      5 * 3 = 56 * 0 + cubicFlatAdd 3 := by
  refine ⟨originDegree_fullOr 3, ?_, fullOr_weakOR 3, ?_⟩
  · have hdeg := originDegree_fullOr 3
    have hadd : cubicFlatAdd 3 = 15 := by decide
    simp [hdeg, hadd]
  · have hadd : cubicFlatAdd 3 = 15 := by decide
    simp [hadd]

/-- The 4-bit OR meets the sharpened quartic constant with equality. -/
theorem quartic_or_flat_eq :
    CoupledEquiv.originDegree (fullOr 4) = 0 ∧
      11 * 4 = 120 * CoupledEquiv.originDegree (fullOr 4) + quarticFlatAdd 4 ∧
      WeakORPair (fullOr 4) (zeroPoly 4 0) ∧
      11 * 4 = 240 * 0 + quarticFlatAdd 4 := by
  refine ⟨originDegree_fullOr 4, ?_, fullOr_weakOR 4, ?_⟩
  · have hdeg := originDegree_fullOr 4
    have hadd : quarticFlatAdd 4 = 44 := by decide
    simp [hdeg, hadd]
  · have hadd : quarticFlatAdd 4 = 44 := by decide
    simp [hadd]

end Mod6Statements
